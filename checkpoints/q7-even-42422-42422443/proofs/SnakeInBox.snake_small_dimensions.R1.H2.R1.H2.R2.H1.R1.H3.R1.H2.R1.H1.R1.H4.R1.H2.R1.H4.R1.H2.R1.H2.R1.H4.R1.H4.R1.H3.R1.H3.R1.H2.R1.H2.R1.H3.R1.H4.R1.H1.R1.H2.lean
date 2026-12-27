import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s38573 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375425) (lf 7010591500505180471332) (lf 286725)) (node (lf 1035920284480454790) (lf 1117004866834595916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228259873) (lf 981886979388424246) (lf 4228259873) (lf 4228259873)) (node (lf 131407143297191) (lf 6789122473134578204686) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2885787659) (lf 3359091) (lf 1153024871048380472) (lf 2885787659)) (node (lf 130303739076749) (lf 138546787516421) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 9371981919621785370682) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 6789194534027151147028) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422724115) (lf 95666437537838) (lf 1153040265822011472) (lf 3422724115)) (node (lf 12148170915) (lf 927836088755142700) (lf 12148170915) (lf 12148170915)) (node (lf 8191291231262545068174) (lf 9372081016405773746266) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775456441) (lf 999895884366594096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12684894349) (lf 1144013270459334708) (lf 12684894349) (lf 12684894349)) (node (lf 103916399648923) (lf 9298140893534214635566) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 972859992280072204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 7010591495007622332442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3408207) (lf 6936804525309719674918) (lf 1597575)) (node (lf 12416524455) (lf 1135020364721520718) (lf 12416524455) (lf 12416524455)) (node (lf 14161600707) (lf 119852807929910) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 7674638246268285353998) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 8191327247407931654200) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 783720896786710572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140427) (lf 1135019264605601868) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577312605488510795824) (lf 140747421220884) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 1035923580867362862) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103916265447603) (lf 9150620983040286703660) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448521) (lf 87970997362720) (lf 14027448521) (lf 14027448521)) (node (lf 2089211) (lf 972880883672088636) (lf 2089211) (lf 2089211))) (node (node (lf 6375858203) (lf 9060614198) (lf 6375858203) (lf 6375858203)) (node (lf 68723570860077) (lf 1116991671687888948) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 7010591487311040937996) (lf 1826911) (lf 1826911)) (node (lf 3490067) (lf 999883785980575770) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1153049059096592422) (lf 1105927)) (node (lf 3959775243) (lf 138546787303431) (lf 3959775243) (lf 3959775243)) (node (lf 47834057990211) (lf 1135043453861691446) (lf 47834057990211) (lf 47834057990211)) (node (lf 811051) (lf 8560145012202737745934) (lf 811051) (lf 811051))) (node (node (lf 81605370723237347941498886) (lf 9060614149) (lf 1153040264479834172) (lf 81605370723237347941498886)) (node (lf 8781442908838841073806) (lf 8043591158634331406380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1117005965339312206) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 792721505414152224) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 837768495797583924) (lf 3825475609) (lf 3825475609)) (node (lf 11437512784544570728486) (lf 837765192095285294) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564237461) (lf 140754334122032) (lf 14564237461) (lf 14564237461)) (node (lf 139105000063164) (lf 1044943975268286534) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11476983971) (lf 981886979388424197) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 9150503893848021368884) (lf 1564735) (lf 1564735)) (node (lf 14967054545) (lf 140746884349964) (lf 14967054545) (lf 14967054545)) (node (lf 3227943) (lf 7305739403486046912544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384583) (lf 3506535) (lf 1153029268558086192) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1144034161046044762) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 9298086856935755857978) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 792716007721795604) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288604689) (lf 981879285827190828) (lf 8191291225207982391364) (lf 3288604689)) (node (lf 97318524526761) (lf 837764094462738476) (lf 97318524526761) (lf 97318524526761)) (node (lf 100949364581849158054887438) (lf 1135026961187029078) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986798647) (lf 1044925283570614308) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127819) (lf 1035926877187244037) (lf 6107127819) (lf 6107127819)) (node (lf 136901614280857) (lf 918829987267182638) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549287205854838808) (lf 140754334384208) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9445881521099734106334) (lf 6789122479731647971354) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 927853678659469317) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 981883682330198068) (lf 8523341883) (lf 8523341883)) (node (lf 15906709701) (lf 936831195395260430) (lf 15906709701) (lf 15906709701)) (node (lf 3473717) (lf 1153030366995988512) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 1153025969217847332) (lf 286727)) (node (lf 2751782949) (lf 1144026463994478597) (lf 2751782949) (lf 2751782949)) (node (lf 3825606689) (lf 1135009369000722486) (lf 3825606689) (lf 3825606689)) (node (lf 1071984270166769830) (lf 8191075022739054264334) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10403029131) (lf 3252619) (lf 8560145035292481929272) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 139646903238768) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521035) (lf 9298276008120105762874) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 7674674278363839266836) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 837765197262700590) (lf 1153043564356943952) (lf 12013707411)) (node (lf 837768498751226002) (lf 981879282807259180) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8781650092016033906830) (lf 9298276032309361573990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956054201) (lf 882806692101259320) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103364831690900) (lf 113254932594693) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015911211163) (lf 1116988373153480750) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 6493974566855176880140) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 8560117997202043240474) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1153022670817132582) (lf 1335443)) (node (lf 15637749925) (lf 119852807929861) (lf 15637749925) (lf 15637749925)) (node (lf 1459205866317692932) (lf 138546787303478) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016073) (lf 6936804512115580141582) (lf 16712016073) (lf 16712016073))) (node (node (lf 11610988683) (lf 3383707) (lf 1153043562746331192) (lf 11610988683)) (node (lf 97318524510351) (lf 783720898934194220) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458688525) (lf 9298140910026889052236) (lf 51132458688525) (lf 51132458688525)) (node (lf 958563) (lf 828747003898298394) (lf 958563) (lf 958563))) (node (node (lf 12147957909) (lf 1116988374160179246) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447573) (lf 9298276000423524368428) (lf 103916265447573) (lf 103916265447573)) (node (lf 941365585509941392) (lf 104463671779390) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329366109) (lf 140750106050620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1288081174635479054) (lf 138547391594550) (lf 1288081174635479054) (lf 1288081174635479054)) (node (lf 68723570810925) (lf 7600896326860307644468) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451407) (lf 1153022669072302092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277077) (lf 1153011675298037792) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3490139) (lf 8191183127821809025072) (lf 1171591)) (node (lf 11611234443) (lf 1035947767908483077) (lf 11611234443) (lf 11611234443)) (node (lf 98531217785703672605851654) (lf 918836584336949306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 8191237152325639897102) (lf 2056429) (lf 2056429))) (node (node (lf 927820697673220230) (lf 783720902088310828) (lf 1153049060572987452) (lf 927820697673220230)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 9150566958536455831630) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389599349) (lf 882793497961725984) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 918833289090400308) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 1116988373153005614) (lf 66524279136309) (lf 66524279136309)) (node (lf 14094467220) (lf 1130517868027969592) (lf 14094467220) (lf 14094467220)) (node (lf 14093884496544902398014) (lf 999913476552638544) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351717) (lf 1035930177937129530) (lf 1351717) (lf 1351717)) (node (lf 8523341883) (lf 8043708256622689763380) (lf 8523341883) (lf 8523341883)) (node (lf 14966988961) (lf 7674512145478718750734) (lf 14966988961) (lf 14966988961)) (node (lf 3391789) (lf 8560118000500578123808) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384581) (lf 3359083) (lf 8191291214212866113584) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 126452897808486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 102262098280506) (lf 7047159881) (lf 7047159881)) (node (lf 2072813) (lf 936831195797913620) (lf 2072813) (lf 2072813))) (node (node (lf 10805715087) (lf 94566926385196) (lf 1153049061109858372) (lf 10805715087)) (node (lf 797232803100295312) (lf 9150422824656682041388) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300559) (lf 136347495825494) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783975) (lf 855775198732337190) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 98964972896308) (lf 12550627467) (lf 12550627467)) (node (lf 1116994424494424216) (lf 8486430111093989425198) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777817) (lf 5903597691702104670220) (lf 1777817) (lf 1777817)) (node (lf 9408965512754617893054) (lf 1153009475872096282) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 112155958018055) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551866543) (lf 1035926877858742324) (lf 140200551866543) (lf 140200551866543)) (node (lf 15839592644) (lf 1044917586452348942) (lf 15839592644) (lf 15839592644)) (node (lf 3424567) (lf 8560226086891635212320) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 1153035864822644772) (lf 548875)) (node (lf 3288670245) (lf 981897977524863054) (lf 3288670245) (lf 3288670245)) (node (lf 1441185969645944864) (lf 1135019264605519926) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66528037642343) (lf 1153011674090078222) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3449251) (lf 7674737348549831868472) (lf 11476787339)) (node (lf 1433647) (lf 1135043454599921784) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8043708269816829296716) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 8560136008302017871892) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 927837189676056622) (lf 140752387293276) (lf 14161207443)) (node (lf 31339638464533) (lf 1135001672419557420) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434513) (lf 1144052852273938544) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410315055288) (lf 101165136838712) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214813711) (lf 119852807667717) (lf 2214813711) (lf 2214813711)) (node (lf 9224218816401005428890) (lf 9372080992216517935150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331803290) (lf 1153009474932572172) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326217) (lf 7305766421785276301338) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106501) (lf 3424599) (lf 8560145025396877279270) (lf 106501)) (node (lf 8560118009301034123428) (lf 126452897726550) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1614019) (lf 1135026961187029046) (lf 1614019) (lf 1614019)) (node (lf 893027) (lf 828740402936217614) (lf 893027) (lf 893027))) (node (node (lf 13758505101) (lf 3506559) (lf 8191210156016643063868) (lf 13758505101)) (node (lf 131404458762415) (lf 9150368781461153497132) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458639373) (lf 1135019264605814860) (lf 51132458639373) (lf 51132458639373)) (node (lf 974931) (lf 936833394955386906) (lf 974931) (lf 974931))) (node (node (lf 83573018345606) (lf 1144009971790233646) (lf 83573018345606) (lf 83573018345606)) (node (lf 846777897163571348) (lf 6862999539014284247086) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586579) (lf 846764697520144416) (lf 6107586579) (lf 6107586579)) (node (lf 14020088513050675347516) (lf 104463671722046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 270353) (lf 139646903238710) (lf 270353) (lf 270353)) (node (lf 12685107373) (lf 837768494254080052) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 8191210129628363997196) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 6789194540624220913696) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204807) (lf 3277149) (lf 846773493143404592) (lf 204807)) (node (lf 12550758563) (lf 119855828041818) (lf 12550758563) (lf 12550758563)) (node (lf 1035941177416278150) (lf 9150503897146556252218) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958059) (lf 936826793993306126) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 94567060127788) (lf 8560226103384309628990) (lf 1187857)) (node (lf 3288719377) (lf 94563771793452) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 1117005965339525198) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 87970997305376) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 98961818288133) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136297) (lf 7600896323561772761134) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426915254343) (lf 140749837197368) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304358953183) (lf 1044953870872936536) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10773132750418740527108) (lf 1116994970222804997) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516143) (lf 9371873829932193398836) (lf 516143) (lf 516143)) (node (lf 17248755873) (lf 720658413281083406) (lf 17248755873) (lf 17248755873)) (node (lf 3408175) (lf 8560136014899087638560) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646737) (lf 3285391) (lf 140749300269104) (lf 1646737)) (node (lf 103915460059277) (lf 1135033558861054054) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012103) (lf 8486484160886587736122) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 5903651739295679725588) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 1116987274648551468) (lf 8560226107782356140102) (lf 11879456909)) (node (lf 1466419) (lf 918828887755554860) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 1144050653250650198) (lf 131405666967695) (lf 131405666967695)) (node (lf 13872496543863466164312) (lf 140748629655590) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797013) (lf 1116991671687872519) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665770) (lf 9371873826633658515502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 720658413146865676) (lf 1794139) (lf 1794139)) (node (lf 141304291885304) (lf 7010510430214329516058) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 56628003266595) (lf 1035940071326973957) (lf 56628003266595) (lf 56628003266595)) (node (lf 139650796044462) (lf 1135006070466281524) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 6789095451536813932558) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 999887084515459104) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 6936768496512700645414) (lf 1335429)) (node (lf 7046832169) (lf 113258758275150) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 113257214492726) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 1153012773601722382) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 936849883737489464) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1144052852273938437) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 981896874993303628) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 8191246162823429537812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 981880385204600878) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9150566939844758159404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396576851988690042896) (lf 846754801915494414) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 855787293360242748) (lf 1040507) (lf 1040507))) (node (node (lf 6375612431) (lf 126452897726518) (lf 6375612431) (lf 6375612431)) (node (lf 4094124077) (lf 98961818304564) (lf 4094124077) (lf 4094124077)) (node (lf 191321265094732) (lf 7674593209172499939340) (lf 191321265094732) (lf 191321265094732)) (node (lf 3326221) (lf 1153030366593335322) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155205) (lf 3211609) (lf 1153035864956862502) (lf 1155205)) (node (lf 3959791659) (lf 136348368306262) (lf 3959791659) (lf 3959791659)) (node (lf 1679557) (lf 1135033558256894006) (lf 1679557) (lf 1679557)) (node (lf 909411) (lf 1153024868229808142) (lf 909411) (lf 909411))) (node (node (lf 1171471) (lf 112159246352389) (lf 8560181066288524214332) (lf 1171471)) (node (lf 131403384938639) (lf 6862999537914772619308) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9372081008709192351820) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 1044919786012475418) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 98959670804487) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 8043591159733843034158) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569923) (lf 936845486160740400) (lf 14698569923) (lf 14698569923)) (node (lf 141304224653501) (lf 936857584211198022) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2617548835) (lf 927843783054671877) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 7600977391653600460852) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587355) (lf 1153030365653811212) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 8191147090228696973344) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598021) (lf 3359079) (lf 8191210149419573297200) (lf 598021)) (node (lf 26941055082509) (lf 1135026961187028997) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 8043708259921224646714) (lf 5436416071) (lf 5436416071)) (node (lf 1126030764565676202) (lf 1153043559927758862) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5435957263) (lf 918828887084204039) (lf 1153043563148984382) (lf 5435957263)) (node (lf 62125695672337) (lf 1135001672419295276) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232238784527) (lf 9372062995410194464846) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523800679) (lf 792723704437407780) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 981883680853491717) (lf 14564139161) (lf 14564139161)) (node (lf 8120639529) (lf 837765195719196718) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856248672326) (lf 936853182742134846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358756543) (lf 17181098076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11342749859) (lf 1135009369000722439) (lf 11342749859) (lf 11342749859)) (node (lf 4228341815) (lf 1116991671688151092) (lf 4228341815) (lf 4228341815)) (node (lf 140752388292768) (lf 846759202847686670) (lf 140752388292768) (lf 140752388292768)) (node (lf 3211569) (lf 1153025968949411872) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793767374980) (lf 3457393) (lf 7674692312553558081592) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 136347495825413) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 9371927876426256826426) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 7674566191972782178324) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 1144008872278605868) (lf 999907975236386886) (lf 14027202705)) (node (lf 3691405347) (lf 9150503889449974857772) (lf 3691405347) (lf 3691405347)) (node (lf 122609439662223) (lf 1135026961187209306) (lf 122609439662223) (lf 122609439662223)) (node (lf 13872496542763149099064) (lf 891809493309505584) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684845205) (lf 1135006070465789959) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124557991190806554) (lf 1135002771931185198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398212635) (lf 846759202713468940) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 7010555466210603302938) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952419553286) (lf 112159246647372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228358193) (lf 9372080995515052818484) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 8559982882616152113166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473723) (lf 8560036937906308562980) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 7674674287159932289060) (lf 548869)) (node (lf 1035923583082487942) (lf 1135019264605519877) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4094107697) (lf 1035930175722176566) (lf 4094107697) (lf 4094107697)) (node (lf 135805189808295) (lf 7010483402019495477262) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5033271307) (lf 3391859) (lf 7674701319752812838968) (lf 5033271307)) (node (lf 130304812884109) (lf 138547391594608) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1116994970223247418) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 7674638249566820237332) (lf 7449927727) (lf 7449927727))) (node (node (lf 10109185075051814354963) (lf 95666571755566) (lf 999913472794525776) (lf 10109185075051814354963)) (node (lf 12148170899) (lf 9150512896649229615148) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 1117019159479058534) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775325369) (lf 140749300744240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12684796045) (lf 102263641554998) (lf 12684796045) (lf 12684796045)) (node (lf 103916399583387) (lf 1035923579323858990) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 999881590044344332) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 7674674281662374150170) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3440975) (lf 7010591501604692099110) (lf 1204363)) (node (lf 15637749927) (lf 1135020364855738446) (lf 15637749927) (lf 15637749927)) (node (lf 945866985711370435) (lf 126450683002934) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15638257865) (lf 792711605917188110) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797121270128132100) (lf 3506557) (lf 999900278654992440) (lf 9887797121270128132100)) (node (lf 91277957943850287122137102) (lf 6862972516317008347180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 1144026463994560588) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488242360368) (lf 1153049057888632852) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 95666438012974) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 1116987273641852972) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 96767090384944) (lf 14027448465) (lf 14027448465)) (node (lf 2056411) (lf 103364160094268) (lf 2056411) (lf 2056411))) (node (node (lf 6375858191) (lf 136348368306230) (lf 6375858191) (lf 6375858191)) (node (lf 4094074925) (lf 1135006070465806388) (lf 4094074925) (lf 4094074925)) (node (lf 52232909938767) (lf 7674674273965792755724) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178773) (lf 1153043560733065242) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3391835) (lf 6936804530807277813808) (lf 122887)) (node (lf 11745468587) (lf 138547525812310) (lf 11745468587) (lf 11745468587)) (node (lf 56630151012419) (lf 1144050653250650166) (lf 56630151012419) (lf 56630151012419)) (node (lf 614443) (lf 1153025967741452302) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 136348502523909) (lf 999902477678247996) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 8486313016404165951532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1135020364117229646) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 828750302433181728) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 918833285130780677) (lf 5972959257) (lf 5972959257)) (node (lf 11437512784544503578662) (lf 95663283421230) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14497235140) (lf 846777891659677752) (lf 14497235140) (lf 14497235140)) (node (lf 2089087) (lf 140750777139270) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 981886982408585274) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 9298077846437966217268) (lf 4228341815) (lf 4228341815)) (node (lf 17248805081) (lf 1153049057351761932) (lf 17248805081) (lf 17248805081)) (node (lf 3309863) (lf 7674674284960909033504) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3539303) (lf 7674737344151785357360) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1144034161180262490) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028805) (lf 9371873833230728282170) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 828744804740825108) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 1035922479140667397) (lf 1153035866970128452) (lf 5436088337)) (node (lf 97318524526737) (lf 8043618180232095678508) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465358) (lf 1144034160575987798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 140748495437860) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 1035926879268028468) (lf 6107389979) (lf 6107389979)) (node (lf 101716906541208) (lf 918829989012013102) (lf 101716906541208) (lf 101716906541208)) (node (lf 1549304248486395928) (lf 999917871176597592) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 9445881521099734106302) (lf 7010483408616565243930) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11611218085) (lf 927853682484691020) (lf 11611218085) (lf 11611218085)) (node (lf 4228309039) (lf 9150566944242804670516) (lf 4228309039) (lf 4228309039)) (node (lf 15906709669) (lf 972859992414289934) (lf 15906709669) (lf 15906709669)) (node (lf 3522869) (lf 7969930276531855818784) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 7674728330355460833316) (lf 548871)) (node (lf 3288670247) (lf 1144026464464650316) (lf 3288670247) (lf 3288670247)) (node (lf 11806195463340117327904) (lf 1144016568389681206) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1108013067185733798) (lf 1153009475066789902) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 11476770955) (lf 3375481) (lf 1153025970560024632) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 139647037456496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893214411) (lf 9372062984415078187066) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 8560117993903508357140) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 918829990421299246) (lf 1153049061915164752) (lf 14161191059)) (node (lf 1482805) (lf 1035922479141011500) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 9372081023002843512934) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 891813891356016696) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103364831690892) (lf 113258757996598) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150620029098) (lf 1135002771931398190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 6789122472035066576908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 1153022670011826202) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1153024869840420902) (lf 1597587)) (node (lf 12416589993) (lf 119855693643862) (lf 12416589993) (lf 12416589993)) (node (lf 1459208065542299652) (lf 139646433148982) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16712016041) (lf 7010591488410552565774) (lf 16712016041) (lf 16712016041))) (node (node (lf 13758472331) (lf 3408255) (lf 1153049060304551992) (lf 13758472331)) (node (lf 105015240155303) (lf 8043564137036567134252) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132727140421) (lf 9371927886321861476428) (lf 51132727140421) (lf 51132727140421)) (node (lf 958547) (lf 855768601662570522) (lf 958547) (lf 958547))) (node (node (lf 1253525) (lf 1135002771930857477) (lf 1253525) (lf 1253525)) (node (lf 101716973625493) (lf 9372062976718496792620) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 17181098083) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 891817189890900030) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1288081174635429902) (lf 138546787041287) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 103916399665325) (lf 837768492509249588) (lf 103916399665325) (lf 103916399665325)) (node (lf 6376087631) (lf 7010609501709550452748) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 6789149504627947126816) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3539291) (lf 8560118009296671146032) (lf 1237127)) (node (lf 11745452195) (lf 1035947770123173978) (lf 11745452195) (lf 11745452195)) (node (lf 927851487757353094) (lf 8043699252721969889338) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941707) (lf 891790797719519246) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 783720902222528556) (lf 8191246185913173721150) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 9371756731943835041836) (lf 3288719405) (lf 3288719405)) (node (lf 1062963875027697804) (lf 9298140911126400680014) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121131061) (lf 891800697216483360) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393367) (lf 927840484519739397) (lf 12416393367) (lf 12416393367)) (node (lf 3825655849) (lf 1135002771930923054) (lf 3825655849) (lf 3825655849)) (node (lf 14497120404) (lf 101161714286648) (lf 14497120404) (lf 14497120404)) (node (lf 14093884496544365527102) (lf 1044949472826425424) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88253503491431971867082756) (lf 102262098051077) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 927840486801653812) (lf 4228309039) (lf 4228309039)) (node (lf 17248805025) (lf 8559955861018387841038) (lf 17248805025) (lf 17248805025)) (node (lf 3457325) (lf 1153022670414479392) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646725) (lf 3391851) (lf 1153035865627951152) (lf 1646725)) (node (lf 97318390292621) (lf 1117019159478976517) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 1116994970223034426) (lf 13490512069) (lf 13490512069)) (node (lf 1941709) (lf 999881590581215252) (lf 1941709) (lf 1941709))) (node (node (lf 11879456911) (lf 94567060602924) (lf 7969930297422576746566) (lf 11879456911)) (node (lf 97318457409680) (lf 9297996777246626889772) (lf 97318457409680) (lf 97318457409680)) (node (lf 122609573945543) (lf 138546787516502) (lf 122609573945543) (lf 122609573945543)) (node (lf 2039929) (lf 891803995751366694) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 98965107114036) (lf 14698111115) (lf 14698111115)) (node (lf 136351858360472) (lf 927837188266770478) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711884953) (lf 7674485122781442850828) (lf 16711884953) (lf 16711884953)) (node (lf 17249067261) (lf 7305649328194964455450) (lf 17249067261) (lf 17249067261))) (node (node (lf 1368103) (lf 981896874993221637) (lf 1368103) (lf 1368103)) (node (lf 12819316910) (lf 9150620987438333214772) (lf 12819316910) (lf 12819316910)) (node (lf 15839592612) (lf 140747555848206) (lf 15839592612) (lf 15839592612)) (node (lf 3473719) (lf 1153035864554209312) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 140748494962724) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1035941170838618117) (lf 3825541157) (lf 3825541157)) (node (lf 1441185969377509408) (lf 1144026463994478646) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 62129454243913) (lf 6494001589552452780046) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3473785) (lf 8191246182614638837816) (lf 13624270987)) (node (lf 26941189349415) (lf 1144050653250650117) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198019) (lf 927853680941187148) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 1153024868632461332) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 927837189810274350) (lf 140753058463836) (lf 12013756563)) (node (lf 33538661720085) (lf 1144008871808516140) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843418185) (lf 9372081032898448162936) (lf 62127843418185) (lf 62127843418185)) (node (lf 1121531562716496056) (lf 999900282413105208) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4228128795) (lf 119855693643830) (lf 4228128795) (lf 4228128795)) (node (lf 9224227823600260169882) (lf 837768490630168628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 6936714439023520940044) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 855768597770256410) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3473751) (lf 1153025969352065062) (lf 172037)) (node (lf 1400875) (lf 8926396502) (lf 1400875) (lf 1400875)) (node (lf 13758963909) (lf 1144034160575987766) (lf 13758963909) (lf 13758963909)) (node (lf 1007725) (lf 8191183109130111352846) (lf 1007725) (lf 1007725))) (node (node (lf 112711552868493) (lf 3539327) (lf 1153025970828460092) (lf 112711552868493)) (node (lf 131403519221903) (lf 9297942734051098345516) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551661581) (lf 1144026463994773580) (lf 59928551661581) (lf 59928551661581)) (node (lf 974899) (lf 972862191974416410) (lf 974899) (lf 974899))) (node (node (lf 83573018345606) (lf 1144009971924451374) (lf 83573018345606) (lf 83573018345606)) (node (lf 828761849185206420) (lf 7527082325669036064814) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794259) (lf 936839988602601510) (lf 1794259) (lf 1794259)) (node (lf 14020088513050675216444) (lf 999903580947988542) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319065) (lf 139647037456438) (lf 1319065) (lf 1319065)) (node (lf 139100906021037) (lf 9150422829054728552500) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523604055) (lf 1153025967607234572) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 6936768493214165762080) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335879) (lf 3342685) (lf 8191201142220318539824) (lf 335879)) (node (lf 12550758539) (lf 1117012562409111557) (lf 12550758539) (lf 12550758539)) (node (lf 1035941177349128326) (lf 9298077849736501100602) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056395) (lf 1153035863346249742) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 837764097616855084) (lf 1153035866567475262) (lf 1140973581)) (node (lf 7583703087) (lf 981879282806997036) (lf 7583703087) (lf 7583703087)) (node (lf 52232238784587) (lf 1135020364117442638) (lf 52232238784587) (lf 52232238784587)) (node (lf 8121147495) (lf 999887088273571872) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 98964972683316) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136281) (lf 837765193974366254) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151174) (lf 140754334187576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953151) (lf 140751985098840) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10773132750418941878276) (lf 1116994971229945914) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8523341871) (lf 981883680853770292) (lf 8523341871) (lf 8523341871)) (node (lf 17248690337) (lf 738672811790598158) (lf 17248690337) (lf 17248690337)) (node (lf 3440943) (lf 1153024869437767712) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384601) (lf 3375473) (lf 1153043562209460272) (lf 1384601)) (node (lf 103915728511141) (lf 1135033558995271782) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399365) (lf 981886980865081402) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 8559982885914686996500) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1135001672419213317) (lf 1153035867104346182) (lf 14026940557)) (node (lf 3691421747) (lf 8043699245025388494892) (lf 3691421747) (lf 3691421747)) (node (lf 122609439695047) (lf 1144052852273938518) (lf 122609439695047) (lf 122609439695047)) (node (lf 13872496543863466164280) (lf 828759098526203952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797005) (lf 1116991672695062580) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550665754) (lf 1035923578652639278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189267) (lf 738672811656380428) (lf 52233044189267) (lf 52233044189267)) (node (lf 3162371) (lf 7305658335394219212826) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 1035940073541779532) (lf 56628540203047) (lf 56628540203047)) (node (lf 17047216302) (lf 1144013269855240244) (lf 17047216302) (lf 17047216302)) (node (lf 57731273252903) (lf 7010456380421731205134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 140748226527264) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 7305703377987562766374) (lf 1138823)) (node (lf 7046897705) (lf 1117005965339246597) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 1117005965339246646) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 6789194530728616263694) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3391869) (lf 8191291218610912624696) (lf 1155085)) (node (lf 34637770711055) (lf 1144052852743716988) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 1035940071327055948) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 7969930269934786052116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243006692703223812) (lf 981880385338818606) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568007182266614972436) (lf 9298140892434703007788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396716465226405969936) (lf 855762001170251790) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1007707) (lf 882808891124514876) (lf 1007707) (lf 1007707))) (node (node (lf 6375858209) (lf 7516635141) (lf 6375858209) (lf 6375858209)) (node (lf 8389107771) (lf 981883680853508148) (lf 8389107771) (lf 8389107771)) (node (lf 191323345494106) (lf 6789194529629104635916) (lf 191323345494106) (lf 191323345494106)) (node (lf 3162383) (lf 7969930273233320935450) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3227993) (lf 999890383050342438) (lf 1220741)) (node (lf 3020251147) (lf 136348502523990) (lf 3020251147) (lf 3020251147)) (node (lf 1630279) (lf 136347495825462) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 7305766415188206534670) (lf 909387) (lf 909387))) (node (node (lf 5301739535) (lf 9060401157) (lf 1153030368875036732) (lf 5301739535)) (node (lf 131404458745999) (lf 7527082324569524437036) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 981897974504931406) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 140747824349210) (lf 2056439) (lf 2056439))) (node (node (lf 2214797333) (lf 98965106638900) (lf 2214797333) (lf 2214797333)) (node (lf 11437260579666835947558) (lf 810743597954924590) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14698569875) (lf 936845487771353136) (lf 14698569875) (lf 14698569875)) (node (lf 140754468946156) (lf 972886381230227526) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 11208532131) (lf 927843786880041018) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 918833285802065972) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 7969930265536739541004) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 1153018272367902752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869320014184452) (lf 3408231) (lf 1153025970023153712) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1135026961791287386) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 8486430117691059191866) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1153049057485979662) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 927836090298646572) (lf 1153049060707205182) (lf 2214731789)) (node (lf 7583703081) (lf 1144008871808253996) (lf 7583703081) (lf 7583703081)) (node (lf 52232104501263) (lf 9372081009808703979598) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800663) (lf 828752501456437284) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 981883683739484212) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639513) (lf 9150422825756193669166) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 972881979761164350) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 1044957169407819870) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517413499043) (lf 1135009369739460666) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705591) (lf 1135006070466068532) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752388227232) (lf 855766402102444046) (lf 140752388227232) (lf 140752388227232)) (node (lf 3375413) (lf 7674728328156437577760) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3482023) (lf 846777891189915704) (lf 1138699)) (node (lf 130304007577741) (lf 136348368306288) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 1035930176393625658) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 7969714097152671875092) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 1144008872412823596) (lf 1153043563685855302) (lf 7674638256168252850316)) (node (lf 3691405331) (lf 9298077842039919706156) (lf 3691405331) (lf 3691405331)) (node (lf 131405532684431) (lf 1144034160576168026) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956300009) (lf 936845489583292464) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12684845197) (lf 1135006071204577332) (lf 12684845197) (lf 12684845197)) (node (lf 105016045559987) (lf 8486484154289517969454) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909905947) (lf 855766401968226316) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 8191147086930162090010) (lf 3416479) (lf 3416479))) (node (node (lf 127005338427555) (lf 1117004865827602437) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228358177) (lf 918836583665713206) (lf 4228358177) (lf 4228358177)) (node (lf 131407277777095) (lf 1153006176531857422) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 6789194542823244169252) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 1153024869706203172) (lf 90119)) (node (lf 1035923583015338118) (lf 1135019265209892940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094107681) (lf 102262098051126) (lf 4094107681) (lf 4094107681)) (node (lf 1108016365787996358) (lf 7674566188674247294990) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1812062219) (lf 3424627) (lf 855785090444673080) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 138547525812336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 1135009369001164858) (lf 6107553867) (lf 6107553867)) (node (lf 8523735119) (lf 1153018271562596372) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 837765197128482862) (lf 140751447752784) (lf 10134659219)) (node (lf 12550824099) (lf 9298086849239174463532) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297806) (lf 1135033558256975974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956185305) (lf 846777895082229816) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 846764701211852940) (lf 112155286749189) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911276715) (lf 9150620984139798331438) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825607806998102042) (lf 1044917586318131212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 828747000005984282) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3457359) (lf 7674674288259443916838) (lf 1335435)) (node (lf 11879653541) (lf 1144027563506122757) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 7516897334) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 8191147080333092323342) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797121270329483268) (lf 3539325) (lf 140749837140024) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 7527055302971760164908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132458688581) (lf 981896876469731404) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312604388730732592) (lf 720660612841209882) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 95666572230702) (lf 1220755) (lf 1220755)) (node (lf 103915996995749) (lf 1135001672419770412) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 101165136896056) (lf 14027432137) (lf 14027432137)) (node (lf 2056379) (lf 999902481436360764) (lf 2056379) (lf 2056379))) (node (node (lf 1288081174635479066) (lf 136348502523958) (lf 1288081174635479066) (lf 1288081174635479066)) (node (lf 8389107765) (lf 1144013269854765108) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 8191183108030599725068) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 1153049058291286042) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3440987) (lf 7010591507102250238000) (lf 319495)) (node (lf 11611234467) (lf 139646433148933) (lf 11611234467) (lf 11611234467)) (node (lf 56630687948871) (lf 1144052852273938486) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 7305793436785970806798) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198697611) (lf 138547525812229) (lf 140750105575484) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 810742498443296812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 1144027563506188366) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 846764700942696480) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 918833288956182580) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 1035923578652377134) (lf 1515577) (lf 1515577)) (node (lf 14497235092) (lf 846777893270290488) (lf 14497235092) (lf 14497235092)) (node (lf 14093884496544902529118) (lf 972891878788366416) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 1035930175722176517) (lf 12013887651) (lf 12013887651)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 14967054497) (lf 675621317495652366) (lf 14967054497) (lf 14967054497)) (node (lf 3326247) (lf 7969822190140798730272) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187973) (lf 3260777) (lf 8191246178216592326704) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 126451354222597) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 981886979388653626) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 846759203250339860) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 1035922481355735084) (lf 140750642446404) (lf 5436219409)) (node (lf 797232803100295312) (lf 8486340038001930223660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929432590) (lf 126451354222678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114800375) (lf 792724803949035558) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 136351858458792) (lf 9298077843139431333934) (lf 136351858458792) (lf 136351858458792)) (node (lf 1777865) (lf 140752387334238) (lf 1777865) (lf 1777865)) (node (lf 9445881521099733975230) (lf 7674566195271317061658) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12148088997) (lf 112155958018053) (lf 12148088997) (lf 12148088997)) (node (lf 8523341879) (lf 9298140896832749518900) (lf 8523341879) (lf 8523341879)) (node (lf 15637979301) (lf 82472902295566) (lf 15637979301) (lf 15637979301)) (node (lf 3359031) (lf 936836689597956128) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 8191246171619522560036) (lf 155659)) (node (lf 3825541159) (lf 1144026464598868044) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010416) (lf 112155958018102) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1108016365720617126) (lf 7674584203072756809742) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624254603) (lf 3408249) (lf 7674728341350577111096) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1135043453861691397) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980291) (lf 9372080998813587701818) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 1153022669609173012) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 918829990555516974) (lf 999917870841036888) (lf 10403111059)) (node (lf 33538930286629) (lf 94565516886060) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434573) (lf 1135043453861691504) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153058410315186392) (lf 936849887629803576) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103364428988556) (lf 8926183478) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150620029082) (lf 1144009971320356910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868874) (lf 7674566187574735667212) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260681) (lf 7010609509406131847194) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3342673) (lf 7305766428382346068006) (lf 1597603)) (node (lf 15637815465) (lf 119852807929863) (lf 15637815465) (lf 15637815465)) (node (lf 13758931139) (lf 119854284357686) (lf 13758931139) (lf 13758931139)) (node (lf 1117020816129196200) (lf 7305739393590442262542) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112711552835723) (lf 3441023) (lf 7674701321951836094524) (lf 112711552835723)) (node (lf 97318524477583) (lf 8486285994806401679404) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 1035940071998275660) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 882790199426842650) (lf 958515) (lf 958515))) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 103915996881045) (lf 9372080991117006307372) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 17181925526) (lf 6107619411) (lf 6107619411)) (node (lf 68726792364093) (lf 936853186164686910) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1318945) (lf 138547525812278) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 1153024868095590412) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 7010510433512864399392) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3195229) (lf 1153022671488221232) (lf 1368199)) (node (lf 12550791339) (lf 119854284357637) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 8486421110491804434490) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 8191246159524894654478) (lf 1941675) (lf 1941675))) (node (node (lf 927837190414786694) (lf 810742494416699397) (lf 1153030369009254462) (lf 927837190414786694)) (node (lf 62125695688749) (lf 837764092583657516) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062962225558880396) (lf 9371927887421373104206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 936836693490270240) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 927840488210939956) (lf 14563877015) (lf 14563877015)) (node (lf 3825655833) (lf 1144009971319881774) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 999900278990553144) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457101795695841518534718) (lf 140751448227920) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773096719422698307588) (lf 102263507779642) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 516151) (lf 9150512901047276126260) (lf 516151) (lf 516151)) (node (lf 17248755921) (lf 1153002877996924942) (lf 17248755921) (lf 17248755921)) (node (lf 3522861) (lf 7010609512704666730528) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3457387) (lf 1153040263674527792) (lf 1253521)) (node (lf 103915460059301) (lf 1117019160485757030) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399367) (lf 1135009369000951866) (lf 14027399367) (lf 14027399367)) (node (lf 1941677) (lf 1044917586855002132) (lf 1941677) (lf 1941677))) (node (node (lf 14026940559) (lf 1116987273641295877) (lf 936857580318883910) (lf 14026940559)) (node (lf 97318457376912) (lf 9371783753541599313964) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858267791) (lf 139646433362006) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528305946681) (lf 999890386808455206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 1116991671687872517) (lf 14698373275) (lf 14698373275)) (node (lf 1116994424494424216) (lf 9150512897748741242926) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711885001) (lf 7231790286609372577804) (lf 16711885001) (lf 16711885001)) (node (lf 17249067257) (lf 8560027925209495666714) (lf 17249067257) (lf 17249067257))) (node (node (lf 56627600613411) (lf 981896877879017548) (lf 56627600613411) (lf 56627600613411)) (node (lf 139650796044462) (lf 9298194940028278063156) (lf 139650796044462) (lf 139650796044462)) (node (lf 15570862244) (lf 5903651735997144842254) (lf 15570862244) (lf 15570862244)) (node (lf 3506487) (lf 8560262115688654241824) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1153049058962374692) (lf 1138821)) (node (lf 7046766629) (lf 1035941173053407310) (lf 7046766629) (lf 7046766629)) (node (lf 1441184869865881632) (lf 113255469662262) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500755017) (lf 7010510423617259749390) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476885643) (lf 3187075) (lf 1153030368606601272) (lf 11476885643)) (node (lf 26941189349391) (lf 1144050653720461432) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698537163) (lf 9150512914241415659596) (lf 14698537163) (lf 14698537163)) (node (lf 16040714415) (lf 7969849205141493235732) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 95666437799982) (lf 1153049062854688862) (lf 14161240211)) (node (lf 64324987297813) (lf 8486484153190006341676) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418129) (lf 846753702403866636) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153058409375531192) (lf 1044936278686892088) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375612443) (lf 119855827861558) (lf 6375612443) (lf 6375612443)) (node (lf 1548349) (lf 918833285130797108) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 7674584201973245181964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3490135) (lf 1153030367398641702) (lf 303109)) (node (lf 3154485291) (lf 9060614230) (lf 3154485291) (lf 3154485291)) (node (lf 13758963909) (lf 126451354222646) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 8560117990604973473806) (lf 893003) (lf 893003))) (node (node (lf 13758734477) (lf 98965106622469) (lf 1153029269363392572) (lf 13758734477)) (node (lf 105015105904783) (lf 9371729710346070769708) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947140) (lf 9298276018015710412876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 84672462422042) (lf 811059) (lf 811059))) (node (node (lf 10201784454) (lf 98959670804485) (lf 10201784454) (lf 10201784454)) (node (lf 846776247694688404) (lf 7600869301964008489006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728707) (lf 828759095103651888) (lf 1728707) (lf 1728707)) (node (lf 14020088513050138345532) (lf 1044939577221775422) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1319057) (lf 918836587491065914) (lf 1319057) (lf 1319057)) (node (lf 16980091067) (lf 9297996781644673400884) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 1153029266142167052) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 7010555469509138186272) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598023) (lf 3318163) (lf 1153024870511509552) (lf 598023)) (node (lf 1417261) (lf 1117012563281772634) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 1153040261392826382) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 837764097751072812) (lf 999903577189875774) (lf 2214731791)) (node (lf 3288703017) (lf 94565516623916) (lf 3288703017) (lf 3288703017)) (node (lf 52232238784583) (lf 1144027563506401358) (lf 52232238784583) (lf 52232238784583)) (node (lf 8121147479) (lf 1044923084547358752) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 98961818288135) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 8043618181331607306286) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822162) (lf 855787289937690684) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141304358887647) (lf 122055857782876) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 95119098552483) (lf 1135009369000722437) (lf 95119098552483) (lf 95119098552483)) (node (lf 1040447) (lf 1035926877187522612) (lf 1040447) (lf 1040447)) (node (lf 140752388292816) (lf 792716007319142414) (lf 140752388292816) (lf 140752388292816)) (node (lf 3457327) (lf 855771896305139744) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646745) (lf 3408241) (lf 1153049059767681072) (lf 1646745)) (node (lf 97318390243469) (lf 1144040757645852677) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 9150566947541339553850) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 6789122476433113088020) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1135001673023848492) (lf 8560262136579375169606) (lf 11879587985)) (node (lf 3959857203) (lf 8486421102795223040044) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 1035947768579670106) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466033208) (lf 855780696290476080) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684894363) (lf 1135006070465789957) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550600218) (lf 95665028513838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 792716007184924684) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 6789194537325686030362) (lf 3227907) (lf 3227907))) (node (node (lf 88858040197222780681601030) (lf 112157702848517) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650796044462) (lf 9298276004821570879540) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 7674539167076483022862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 1153043561135718432) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 8560081975002093977638) (lf 1204359)) (node (lf 11342766245) (lf 1117005966346223694) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 1135020364117164086) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757367775272) (lf 7010555459613533536270) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 8560226100085774745656) (lf 9887652990688889487364)) (node (lf 91276186993368266130636814) (lf 1144052852877934716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8043708269824413548682) (lf 112157702930508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577312605488510992432) (lf 1153035863748902932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1035923578652311557) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 9371927868729675431980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448525) (lf 936826794463068174) (lf 14027448525) (lf 14027448525)) (node (lf 1007675) (lf 891816090379272252) (lf 1007675) (lf 1007675))) (node (node (lf 4228079631) (lf 8926396470) (lf 4228079631) (lf 4228079631)) (node (lf 33539064504365) (lf 1035926877187260468) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567320846287716428) (lf 7674638245168773726220) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3211535) (lf 1153035864151556122) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3277145) (lf 140748629180454) (lf 1351813)) (node (lf 3959808043) (lf 138546787303429) (lf 3959808043) (lf 3959808043)) (node (lf 47834058006599) (lf 138546787516470) (lf 47834058006599) (lf 47834058006599)) (node (lf 909355) (lf 7674701296663068655630) (lf 909355) (lf 909355))) (node (node (lf 5301723147) (lf 119855827861509) (lf 8560226102284798001212) (lf 5301723147)) (node (lf 7010555477762724118670) (lf 7600869300864496861228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 1035941170838683726) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 738678309885607968) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 837768490630152197) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 9150395804158429397038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564352197) (lf 999895880944042032) (lf 14564352197) (lf 14564352197)) (node (lf 1153060609606910140) (lf 108861718233158) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11476967587) (lf 102260353220613) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 8043699249423435006004) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612367) (lf 1153035863212032012) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 6936804522011184791584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187975) (lf 3424615) (lf 7674728336952530599984) (lf 1187975)) (node (lf 33538124849165) (lf 1135026961187028999) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 927843785336537146) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 693636815919464468) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 94567060389932) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 7583703057) (lf 7527109346167288709164) (lf 7583703057) (lf 7583703057)) (node (lf 61028197523471) (lf 119854284357718) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523800631) (lf 936838892513525796) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 981883680853491719) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 9297996778346138517550) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882121) (lf 140754334236734) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310257855) (lf 140752387752030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11611185315) (lf 1144016568389681157) (lf 11611185315) (lf 11611185315)) (node (lf 4228341807) (lf 1144013269855027252) (lf 4228341807) (lf 4228341807)) (node (lf 140751985574048) (lf 882787999866716174) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391797) (lf 8560172043696106668064) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006739467) (lf 3506545) (lf 8191201146618365050936) (lf 1006739467)) (node (lf 103915460010125) (lf 136347495825415) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 9150620990736868098106) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 8560009907512451268628) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 810743599364210734) (lf 1153049061244076102) (lf 1204243)) (node (lf 3959840803) (lf 9371864818334892130348) (lf 3959840803) (lf 3959840803)) (node (lf 131406606491791) (lf 9298276025712291807322) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303956299993) (lf 972874286602321968) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805747853) (lf 1144013269854748677) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 981880383795314734) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 891795198987255820) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 1153018271965249562) (lf 3449251) (lf 3449251))) (node (node (lf 783718705347707014) (lf 1117004866700378188) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228325425) (lf 927843783054671926) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777063) (lf 6051252710184853962766) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 7674638258362913259556) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 8560145024297365651492) (lf 155655)) (node (lf 1384489) (lf 1135019265344110668) (lf 1384489) (lf 1384489)) (node (lf 4094042145) (lf 1116994970222805046) (lf 4094042145) (lf 4094042145)) (node (lf 1108016365787996326) (lf 7969714093854136991758) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9597722763) (lf 3539315) (lf 8191210153817619808312) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 139646433361925) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 1144016568390123578) (lf 6107521091) (lf 6107521091)) (node (lf 8523735087) (lf 7010591491709087449108) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403094675) (lf 837765192095219719) (lf 8560289163674697580624) (lf 10403094675)) (node (lf 12550824083) (lf 9371873825534146887724) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125265038) (lf 1144040757645934694) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956185273) (lf 855785094336987192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87971266199692) (lf 112159246352438) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911276699) (lf 9298194936729743179822) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 140747555831820) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 8191183115727181119514) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3490127) (lf 8560118003799113007142) (lf 1597579)) (node (lf 12416524453) (lf 1144027564110495822) (lf 12416524453) (lf 12416524453)) (node (lf 11953832472922519257092) (lf 136347495612470) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835915977) (lf 1153018271159943182) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731940491) (lf 3359103) (lf 8560289150480558047288) (lf 9731940491)) (node (lf 105015240155307) (lf 7600842279266732589100) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 9150566957436944203852) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 792718206879268890) (lf 974965) (lf 974965))) (node (node (lf 12147925139) (lf 1116988374025961518) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 1144008871808729132) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432081) (lf 103364160151612) (lf 14027432081) (lf 14027432081)) (node (lf 2072701) (lf 1044938477710147644) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844508686) (lf 138546787041285) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8389107757) (lf 7527109350565335220276) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 8560117989505461846028) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 7010501426313609642016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3473755) (lf 7231952435987167510576) (lf 581639)) (node (lf 12550774955) (lf 139647037456470) (lf 12550774955) (lf 12550774955)) (node (lf 98530627489893313900199942) (lf 7600977394952135344186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 7674728318260832927758) (lf 1958125) (lf 1958125))) (node (node (lf 783705509597364358) (lf 139647037456389) (lf 1153043563014766652) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 9150395803058917769260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697860) (lf 981897975981359182) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 137455463973042) (lf 855771900197453856) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 10268893333) (lf 918833285130780679) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 95665028251694) (lf 3825655861) (lf 3825655861)) (node (lf 118761350267028) (lf 855785090914435128) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902529086) (lf 114359276372048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 801734203301724323) (lf 1035930177802911802) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 516155) (lf 927840485056823348) (lf 516155) (lf 516155)) (node (lf 17248805073) (lf 7010429358823966933006) (lf 17248805073) (lf 17248805073)) (node (lf 3375405) (lf 8191183119025716002848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253509) (lf 3309929) (lf 1153030368069730352) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 126452763590758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 1035930175722405946) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 855766402505097236) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 94565516541957) (lf 1153043563551637572) (lf 9731956877)) (node (lf 97318457409704) (lf 837764096207568940) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644899552838074382) (lf 1135033558256894038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130791) (lf 828753600968065062) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 98963563118597) (lf 14698111123) (lf 14698111123)) (node (lf 136351858458776) (lf 927837186521940014) (lf 136351858458776) (lf 136351858458776)) (node (lf 2040025) (lf 675618018826502156) (lf 2040025) (lf 2040025)) (node (lf 9445881521099197104318) (lf 8191075029336124031002) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12148121765) (lf 112159112216652) (lf 12148121765) (lf 12148121765)) (node (lf 8523341871) (lf 9371927873127721943092) (lf 8523341871) (lf 8523341871)) (node (lf 15906414757) (lf 999881590178562062) (lf 15906414757) (lf 15906414757)) (node (lf 3408183) (lf 8191291205416773091360) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 1153030367264423972) (lf 286731)) (node (lf 7046766631) (lf 113258758062158) (lf 7046766631) (lf 7046766631)) (node (lf 1441185969646010400) (lf 112157702848566) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1908841) (lf 8560027918612425900046) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3424633) (lf 8560172056890246201400) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 1135043454465704056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698520779) (lf 927853679196356684) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 7231970434992514236436) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 927837185984806917) (lf 1153043564893814872) (lf 12013723795)) (node (lf 33538930286613) (lf 1116987273641639980) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434569) (lf 1144050653250650224) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153058410315186360) (lf 972878684648833080) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103364831641740) (lf 9060401206) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224227824150619963546) (lf 9298276001523035996206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868826) (lf 7969714092754625363980) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293449) (lf 1153024869035114522) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7674701309857208188966) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 119855827861590) (lf 15637881001) (lf 15637881001)) (node (lf 13758931139) (lf 1117012562409111606) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 7674674275065304383502) (lf 909421) (lf 909421))) (node (node (lf 11611021453) (lf 3473791) (lf 7969849227131725791292) (lf 11611021453)) (node (lf 105015240155279) (lf 783720900679024684) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140365) (lf 1117004865827897420) (lf 51132727140365) (lf 51132727140365)) (node (lf 974947) (lf 891797398681600026) (lf 974947) (lf 974947))) (node (node (lf 1482901) (lf 1135002772669693998) (lf 1482901) (lf 1482901)) (node (lf 846777897163571364) (lf 810743594062610478) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586627) (lf 846761398985261082) (lf 6107586627) (lf 6107586627)) (node (lf 14020088513050675347548) (lf 972881983183716414) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 270361) (lf 139646432886789) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 8486340042399976734772) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 7231979437793722482700) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359007) (lf 8560036935707285307424) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3244381) (lf 7010609521500759752752) (lf 1630343)) (node (lf 11745452171) (lf 119855693824090) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 918836586081779770) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 1153030365788028942) (lf 1958091) (lf 1958091))) (node (node (lf 927837190347636870) (lf 810742499986800684) (lf 8191291221909447508030) (lf 927837190347636870)) (node (lf 3288719401) (lf 918828887084285996) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027648652) (lf 1035941171509903438) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 972865490509299744) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 927840488345157684) (lf 10805780629) (lf 10805780629)) (node (lf 8120639543) (lf 7527109347266800336942) (lf 8120639543) (lf 8120639543)) (node (lf 52232775721031) (lf 1130531062167699512) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358953199) (lf 999917874599149656) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773132748219717271556) (lf 102263641997370) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8523341879) (lf 9298086853637220974644) (lf 8523341879) (lf 8523341879)) (node (lf 14564335777) (lf 693636815516811278) (lf 14564335777) (lf 14564335777)) (node (lf 3359023) (lf 7674692299359418548256) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384593) (lf 3539307) (lf 999895880608481328) (lf 1384593)) (node (lf 95119232770189) (lf 1135033558256893957) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 1144016568389910586) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 140747555897364) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 1116987273641295879) (lf 8191291226307494019142) (lf 10805715085)) (node (lf 97318323159184) (lf 7600977387255553949740) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945487) (lf 1135043453861691478) (lf 122609573945487) (lf 122609573945487)) (node (lf 66527500640313) (lf 1044926383082242086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 981886983751221386) (lf 1116991672560844852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 9298086850338686091310) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 7674512144379207122956) (lf 16711884953) (lf 16711884953)) (node (lf 17249050873) (lf 1153011674895384602) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724216359) (lf 981896878013235276) (lf 30239724216359) (lf 30239724216359)) (node (lf 17047216314) (lf 1116991671688364084) (lf 17047216314) (lf 17047216314)) (node (lf 15839297700) (lf 6493947546356924235790) (lf 15839297700) (lf 15839297700)) (node (lf 3522871) (lf 1153040262600785952) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 6789194543922755797030) (lf 1204357)) (node (lf 3825606697) (lf 113258624057422) (lf 3825606697) (lf 3825606697)) (node (lf 1597507) (lf 981897974504865846) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 7674593210272011567118) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3219847) (lf 7969930289725995352120) (lf 13624369291)) (node (lf 34637904994343) (lf 1144050653854679160) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 9298086866831360507980) (lf 13893197963) (lf 13893197963)) (node (lf 62129722499121) (lf 7674728321559367811092) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 95666572017710) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 981879284283686956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12396716465226540220488) (lf 792711606386950158) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1024123) (lf 140749837615160) (lf 1024123) (lf 1024123))) (node (node (lf 4228128783) (lf 126450682740741) (lf 4228128783) (lf 4228128783)) (node (lf 4094124085) (lf 927840484519755828) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605901) (lf 1153011673955860492) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260685) (lf 1153025968546758682) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3539287) (lf 8191291208715307974694) (lf 565253)) (node (lf 3020251171) (lf 136347495612421) (lf 3020251171) (lf 3020251171)) (node (lf 1646789) (lf 1117019159478976566) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 1153022669206519822) (lf 892971) (lf 892971))) (node (node (lf 7527046280383705464964) (lf 102263641554949) (lf 8191246184813662093372) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 810742494550982700) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 9372062994310682837068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 679987) (lf 999883789738688538) (lf 679987) (lf 679987))) (node (node (lf 10134634630) (lf 98964972421172) (lf 10134634630) (lf 10134634630)) (node (lf 846777897163456660) (lf 810743596210094126) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728659) (lf 846773493613166640) (lf 1728659) (lf 1728659)) (node (lf 114852565098911132447113276) (lf 140750240268350) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1335331) (lf 918836587625283642) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 9371783757939645825076) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 8191246158425383026700) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 7674638256163890004000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335877) (lf 3514795) (lf 855780692398161968) (lf 335877)) (node (lf 33538393350181) (lf 1117012563415990362) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 927843783591706682) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 999877188910809102) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 918828887084204037) (lf 140750239793214) (lf 3288473615)) (node (lf 7583703085) (lf 1116987273641377836) (lf 7583703085) (lf 7583703085)) (node (lf 44535523106831) (lf 9298276019115222040654) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147447) (lf 140748227002400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 98965106901044) (lf 14563942553) (lf 14563942553)) (node (lf 8120639541) (lf 8486340039101441851438) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856315822150) (lf 999902478013808700) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 141304358887615) (lf 127553416003676) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517145063587) (lf 1135009369605242938) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148527) (lf 98963563397172) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060287901856) (lf 828744804338171918) (lf 122060287901856) (lf 122060287901856)) (node (lf 3522863) (lf 8191210140623480274976) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646761) (lf 3441009) (lf 7010609525898806263864) (lf 1646761)) (node (lf 103915728511117) (lf 1144040758250029158) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 9298140900131284402234) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 7010483405318030360596) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 1135001673158066220) (lf 1153040265150922822) (lf 14027071633)) (node (lf 3959873587) (lf 918828889500385324) (lf 3959873587) (lf 3959873587)) (node (lf 122609439694991) (lf 1117012562409291866) (lf 122609439694991) (lf 122609439694991)) (node (lf 13872496543862660726840) (lf 882802294054748208) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094669) (lf 1135006071070359604) (lf 10403094669) (lf 10403094669)) (node (lf 94905178115550791936065562) (lf 1116988373153267758) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 828744804203954188) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293443) (lf 6936768489915630878746) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 112159112429644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228358201) (lf 9372062981116543303732) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 8191048001141289992206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 1153049058693939232) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1153018272770555942) (lf 1335431)) (node (lf 11879653543) (lf 1135020364117164037) (lf 11879653543) (lf 11879653543)) (node (lf 13624729795) (lf 1144027563506122806) (lf 13624729795) (lf 13624729795)) (node (lf 13282196226605859799080) (lf 7305703364793423233038) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 1153035866164822072) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 6641611587432091074604) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 1117004865827684428) (lf 1679437) (lf 1679437)) (node (lf 111225344864161882050265136) (lf 1153040261795479572) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1243022085866012676) (lf 1035923580733145134) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93091568025198314593222676) (lf 1035922479812231212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858316945) (lf 140754333843470) (lf 114912858316945) (lf 114912858316945)) (node (lf 2072827) (lf 936852086653059132) (lf 2072827) (lf 2072827))) (node (node (lf 6375563279) (lf 7516635143) (lf 6375563279) (lf 6375563279)) (node (lf 68723570860085) (lf 98963563135028) (lf 68723570860085) (lf 68723570860085)) (node (lf 191323345494092) (lf 1153018271025725452) (lf 191323345494092) (lf 191323345494092)) (node (lf 3244303) (lf 1153040262198132762) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3342681) (lf 1153043561538371622) (lf 1613957)) (node (lf 3959775267) (lf 138547391594582) (lf 3959775267) (lf 3959775267)) (node (lf 56630151028807) (lf 139646433361974) (lf 56630151028807) (lf 56630151028807)) (node (lf 811083) (lf 8191210130727875624974) (lf 811083) (lf 811083))) (node (node (lf 5301985295) (lf 126452897726469) (lf 1153035866433257532) (lf 5301985295)) (node (lf 8781505959783715651750) (lf 810742496698466348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 113257214558286) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 747685509140365344) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 837768490630152199) (lf 5972893717) (lf 5972893717)) (node (lf 11437512784544570728498) (lf 9297969756748374245422) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564352149) (lf 140749300326448) (lf 14564352149) (lf 14564352149)) (node (lf 140754468946108) (lf 999907978994499654) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 12013838499) (lf 102263641784378) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 918833287546896436) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139652943790286) (lf 1153040261258608652) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162407) (lf 7010591498306157215776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3457383) (lf 8560172052492199690288) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1135026961925505114) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416069) (lf 9150512904345811009594) (lf 5436416069) (lf 5436416069)) (node (lf 7584194637) (lf 720658413683736596) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 981879282806915077) (lf 8191246189211708604484) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 7600896322462261133356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644900102929465414) (lf 1117012562409111638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798679) (lf 90170020560932) (lf 7986798679) (lf 7986798679))) (node (node (lf 3959644179) (lf 981883683873701940) (lf 3959644179) (lf 3959644179)) (node (lf 136901614280873) (lf 9371783754641110941742) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882073) (lf 999913473130086480) (lf 66526426882073) (lf 66526426882073)) (node (lf 140203773386943) (lf 140753058840680) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12148056227) (lf 1144016568994218042) (lf 12148056227) (lf 12148056227)) (node (lf 69823216705583) (lf 8486484157588052852788) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 891795199121473550) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 1153029267484344352) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3539313) (lf 8560136028093227171896) (lf 1812045835)) (node (lf 130304812884133) (lf 136348502524016) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 1153009475469443092) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 810743599498428462) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 12550840499) (lf 927836087010312236) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297862) (lf 9372063002007264231514) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956299961) (lf 96767090327600) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12684894357) (lf 1144013270325116980) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9150566940944269787182) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 936831195261042700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 6936804518712649908250) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 1117004865827602439) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325409) (lf 102260353220662) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 6493974567954688507918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 1153018272636338212) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc5fa8597178249cc7bd9279226219cc93e4f7ba4861c944b983b124fe3dec1f486930ed21afc5d0924d07253dee9218b3d05ce0f4482c837f1ef549fe126838305ce3dea898cbef24e61dac5fa924324f244c4123927d958e0b9c1d39052a263490c93c8b3d07a21c944b9927d0eae19642458491179a033c05f9130a4fb1c947eb8f95071617440b8927b8d8a151293cc725049a0fa4349838b0d7e1da2939c2c905a60b5c59e8ac7049a0ec4934c67324d10ece927872517ee49c45fa8bef24e60b5c56383b322a549ce38d867924ce22ac3bd8843114e1e144399243076a49cc32d866f0d422f0425092778b0a49d62968bd8a4e71c943a052718e4e1dc2935c247076249a605a828aa49f490c9348bf5249e1dec3d8926b17de19748e18b3d24e20f040d25271a48643541e58ba0a3871c6c9218725049a0fa434987690d7e0e2c5ec83950a5a470a937c8a9108149b639286750cee19f45f58b3d0dd20fa43b4526ba4d21dc2903c71b0b0215fc31d9206a49f1c6c421889b249d49a638d92430e4a1dac5fb8bef0cf2499c455877b108616042418bc10cde47da933d24323be1d2a932c47f090a46bc3488bcca4c71c643a55261876a497e392873ea4bb1a143a551678e4a459a92dc41124b3226c44e8802a4af04c47aa52558dba1d22929c717114e22ac3c2877b1132210c9275251879a2e82927c5810afe18d4355872ea49b492c1e68f32a497043409b524797420f3c86c42eb8a6a14dc01742e785d601bc173524397b2491c9248be3092a490a924c5a717b1491e5ec92470b4e2f8a923c5a1248b05b43928590a48716c45e652418e6a0e9c8f28ac6a47f05b45f1523d85921a8291dc891115948e624b8493005d48de38c872f246b1f5c919c7190db219fc3a352318bbe17e2917c48b23f548b63eb8734a4570fa43b15229844608742f55227844608748f752258f0a21a432252238c8a0a7c435889d0fa121263c08848a44315a403c521f876a2fd290ec6630b2e486e2d4871924321cbc44c87851082229c8af52198b52121434287190d4e1aac3a291750af9485e44e8842a42b126c909c499005d4846248848d005d45d68ba8842a41f0c1c017520d8cc2229c3c2887324170b5c34e5209a3b622b2903c6b10e8948168ea8744a4071b6c2d78744a403228440dc87b103547fe44d889d10e9400610d8215200147f68938872a3f719cc8d751f98e4a47de1da8740a3eb22ac3bd8843114e1e1444c85970e5e1aac2be51f38cf247c638c8746a3df192c2f551ed85ae1a828f5c16d1782165c5f151e98cd217aa8f3c24d0585479633691aea3c702d414447d7a37e229a3c1c7830fad478634a8bcca3bf0f3c5d051dd8bee1f4c8edc89110b90d9e1b38644a3b3217c43d8832a3af03c417651d58dba2e828e9c74d237a0a7a8e8c0b50519473e17b8370a39b02fc0d551cb829a04c23a2c7190e89471638c91c4a39321044548816a38f05641b651c590ba1df44568744a38715fc39a91c1908246fe45488988fab21ec3ea51bd8faa21ec4574133819e0334011806d026546ee3bf88af0e9546e602681fd0d1e46528dbc8710f19113620d844c8217013410f82ab03f9042608581090d8d46d617f838a9fdb093c32c4fe99fd23fb42338fe29fd311a42328fe8a36700ec0a880788c03180432c4fdd874245027edcfdb1fba117c7f444f389e6107c2254fdb88ce118c7ed51b188d611b426351af8e4a091c32c51a5848646928d3c04d234d46b6026822100f146ae1f5869307dd46a61218673091e19628d3c201005a113a8d2c68f0581468e027847100f146867fb919f8d323faa8cec27705dd466e39086e90d8d46660b881750669465e44b87b8a32701348c95195843a01340dd8200a327080400c8078a323013410f8202a31f17642ea81b3036a46362928078a3171c5c8c4858106e62104356878511321cda8c4c7170fe61fec3c28781113221242bf85810d5618d439b51878d6e160a8c2c7190dba0f943a6518391321e143f9888106e2190435c46318c6218dc35c83712303221444887f6a2ff159c2ec517d8a66453e39185b7229d45ee34a8508a2f322a43f951778e320bdc36e8379228a1d1a8bac77b1155447688e8594a2e70d1c207517185fe0cd28b7c39b218d45b6338916b8e3e1d028b4c71f077a1d028b3c38f0c9a1d028b2c5330b1d458e391848f0b2545860978188a2bf1c6434284850e8a1ac42be515d84720dd28adc8b3082245663c18808a2af11d4386515582c60de28a9c6710e81454639a863706e1453e24a858ca29b079c8a5c4390bdd4526366866507521cc28a3c719228d450638c91410f0a226489e87f50ef622ac8a3c7490e961a9c3178730a27b0dcc356913ca28b22ac8a1c89d0fe9450638c87f3114e0dcc3598748a27f0bd41b8513d86ea18dc398513b88ee18b289cc7191082210c3c2877b113222ac397862f0e8944de123838ea26b1c6434382350e8e19144558367913a21aa1b2c36700e60d92899c6c90cc61cc2898cde7026a01b4039814902960bb47048e3308123892897c6cb06ae1bd2896c71b02c60dd2895c2cb0d0e0f4c206874722532004893c8a9114d449633283a70e69448e2c986c5072144862998592a23f164c88ec5390a7600ba88dc41f08a54466036807305dd445e11e82391561) (ReplayFast.packedGroup 6 0x2f641ea92648e571e145e0886b0e56192c44d8bf524861c948fa912117c521ae44d8bf52486057443592069a7b1b6433f874490d7226c5fa91eb0f0b19ac395474181d60322395c719223e0e548f08d3d24a62f8c92187250e822cf4126886b0afa1ac4355889b17ea25cc4b7873311321e14453915f0e561d245e68675078219641c98493092e0c14907525391362fd43a08b3d049a1c6439292670e56229c3c2889924bd34f669e8be311362fd43a08b3d049a1c94933872b114e1e14929865d17dd499e33a86850cb212545e652539a7a2f8c39288730a66164c24a848f179a2f0434283b1158e2fbc16b9152a47f11142fa4d3d91362fd438c859717820ec456386651a7a499c453878510e610e42f4860f17de49cc34e5207a47e47de9299206a23f447c8f0c15d0e822cf4126871924861c940b68be310d649da8e1c3050a8646ee216802ea23f226c5fa8741167a09343a187190af2490c392897312de0e3c1c883c1060a0c1c5d09255240a2f8c8fa8bc12422196434a85be91371c9433491f690d711fc24291e10cb11dfe88c874b84560db23a0c71924861a1c1e9911f0e820e5434387190f9221ac44d83b507622fd456382350cca0b2c8e182650e62026c354864508fe12a45e0866b087213323a0c77f247e1c943a0928917e91d063a0877f02ba0f4c34392430e32494c3a547418e8246ec945cbf5242b165c3358bc0a37719a43a0511f8ef622ac3a547418e4a447c3a08bf4a23f490c1e985971782447c34387190e96229c3c287c710e62fbc2cb8bc1237610e426751bb8cba026c05a8ac7046a0b3434e924d04c5447e3438719252a46ec412477f8efe4a2c5fa477fa23e48545f183d30d0e0a443a187190af2490c392859717821d2c45388af0f0a1dfc4008825252a4a5c94981ad251a0e9c1658410a5271d0c0c4866b25254a5e39387430ee14a56285851d179a121405f84e2a52717742a085bf2523122c263528f88ee01e288fd21517c60f4c34382910e861c6492187250e96229c3c2887325162fd48fa8bc1223e4a36563824707e60e3a88fc66524362f34245911ea5171c94944c6690e81497e39a86631782491e2479120a42b25cc4b792058e4a1df41c89123060a0c1c90a4d65876a359288fc66b087217a4263860f0a161a6c5f74d658e4a19bc3a04781a36e016a3bec7250cae0944129911e8e571c6493345798efa193c323925f17ea3fc45f183b3248625cc8888597178215e45fb86930d222cf45e69247017e02ac72c84cb0a4e03322bcd2430efa19d49028ff117c6490c1d991110f023e8c2bb8d650efa194492f8bf50e361c94455877b110615e486383910e560bc48ea86b88af322ac3bd886b1fe22f8c92183b322221e047d1857924be2fd42cb8bc11aca1df433a864f0c8e1c6c1d88ac70cca191411a8b3d08721a3c26385ef0bd21494943c2290c591e0692183b30efa05a4923878117ed4a0e1ea90d8a48f25cc3498691167a2f3406780bf1cb11e0692183b302ca05743be8675240a22c43c087b3174225cc1f28f5d034a04c40d685690bb11df67f88be30e360ecc921928317ee491c1e08ba106ca495485488b10f021ecc3be815d06fe431c20281a48efb490c7f88be3076644447d1857724863fc45f1871b25062fdc92383c117424954456877d10620ecc36e925f17ea44442cb8bc112e625bc33584390bde17a4114918f0ab615545ec5247a4860ecc941924717ed4a162968554a5070ecc92187250ec24a0459e89730dd22fac5d081f31eba40fc09b802904094a0639283e90ecd49fe3c287c6a4fb1afc1c552758cf21d1292fc3b524bd21b64368644a4bf0ecc92f4ff182da3fc2936c44521f5499638b86db0e91484e39286c5060a0c1c9098594a45b1c94916858ea4af1c940b685910b1e195c916c6c507250ece1d98be302da0ecc7f88be2a2cb1dec44d51538a1a1a827f8c72522c90ece1d987251fe20ec48a98770a3eb1c6c241866323e93fc638d9243158e3fc45e084830cce495c8fc922ca4af19a45638ff11782199c241871b248648b65fa8597245a0e5439a88990f0a2104927d2750af948b692183a721853fc61d98ff10cde1dc28e1c665074e48b49334ff18e4a47dc1d987709a7b1c9433a86850d0e2f3459e848b10d3093432c43b38766057438d924312e625bc3b58bef17ea49b432e8f7b167a0b4c7f885970af22f048e18ac705ce0e9c11a8d3d0c8a21a43c287c710e6098434e866b249b072490fc60f0bd5470e3928247076219cc1c783910eae0c1418392110cb13fc61d9815d24861c944b991c3048e0ec41c88307249e3fc40d99256a3872fbc0ae8f7b167a0b4c92182e720dd3dee392824d07d21a4c3b486bf07250ece38d924307660e5490f8bf70ed62fbc5fa865d1ef6470c39a88990f0a21042c08bef167a0b4c921906f05ce09e49324f7b97de165c5e092731ef548ee21c84c6a43f1d0c1d99271243d44c691d883087670ecc38d92430e4a44c45fb924d17ea1d045f7866f0cf22f04933848311561dec4219276a49b0ecc9389131835a490c3b5927917ea44c49268247249e165c5e080b523a20a2c0c7822505da149c2eb8541099d493e861840506ca428a926d24324f21dac5fa913106ca19cc5e0859721861014851513197de2cf4169927c8767490c92783b30ed6)) (q (ReplayFast.packedGroup 6 0x48a477847b98f72183c98cc5670e294c4e372870e8f732d1c0f5860f133a18543dc823103c60b2c56a4d2d9bd634b4992530f818e009c2274d6181c203947e146158c5a358403c86151f5304d478147b9986a407c2f9930f20cd185609a82030c2a340c61d931317111856777813504064c645a38ef103e330d430a821901a217cc14c81f11e2e1bbc98d87b902823b5a3dcc99f1336016c3c488970f723ea298dc0e91c9e395422885c526113ea64cd82cb08120d5c0e58ad5173e079c7d45319826a0d3c78b530f889e106c2f44eef826a080c316930f1a0630ec7778b88a61f080c316930f168e42ac82082991cb603a42048ff6a61f18b49874d618406358498c806d2202492c0a481370056008c22780c726364c767dd8f7d0322389a98dd31b23424c5c34c90f31ca617cc14c8b84a63304d4880d31d1ebd3586101931f263201b4880931b1ac23d7c9258149026e3fdc01180c7262d35863088699168a358414c8e53264b031c991c0912643024c32c531f826a3c0c880931f0c220b4c5a2531f826a3d7a880d30f263a04d40a6930d0d32427c3779100a63b3c0c34c8f4ca637410434c9038a6334c340a68f02a62f396c0c88fa4a62b07cc3089040a62707cc7784eef83e63bba988c611261f0d3c855530da0ea41b4377904ca6174c2c16982d715654c2e5c582cb16494c262838505083e113a983c44f08421b1a982cfd32102102482a5303831e062404480b6a60319fc2fb52ff81da13a497ec09301914bee024804d05814be62da85b319854bde38d87191a014bd634186d90e99455e8ab85e8a553009c24b92a8a5e7091c1d8817305154bc6237847508454ab62b692aca5df1afc386870f02b20d8a976c5330d8d432e71f90cf09ae432a93fc5df0d061b840f985f6a37f1c5c8df47f3a4fe1fca398c7170e614bae3729120a5d30f5491a52e78fc21f2e43d87caa5cb4014749831121014b8e01d803f25c3159c2a552df8fd2227a894d129081d4b761a3908aa04707cc81152db807600e40c352d9847a4782399c7170e6544fe11e913ea5af0dfc0c352078a5a16942bf51bf8e6246fc903482590f6209296ac5a50e894b4e4529159081948d638b92350e614b4617a8316a59f1b142a452cd807600f4965c2ff075a0cd2964c2390732478295ec2cb25794b1e17983470679202640486b91016221a962c7d50ff146068c086b8a3bb1a0c37081f323ba0a8a3e7c8a90f9d4aae955805aa5870aa41578392a583016c95580a4a57f45e440052bd846a0a7a95dc5330a914ae62b3870c90bb21744488822a56f159c2a352b58e421c9415783f0a56719fc2fa478b91121e2c02d52b18876140a946c05b251a072a957c14b00f14ab62b78078a533055494c4883913a220c35c478d8f1a016a3d2c8970f494aae3c98788a553113c284529f87924a7a953c3c318894a9617a82f717454a8e19f88ad0fd322443f448859122221435c47dd913a1f7241dc88910751e6e44a879aa5430f241e78c08a3b31b7c2a991d90be94a7e1e28b90a53b20a43c9c8970f254a6e0ab929981ea01e294ac0f700f14a4e02d81cd251b465c3c4528b914e1f82944c6c10a891e363c6811b10e21ea293ec45b24ef158c8dbc05b236e20f2939c4650286158c28d883b111220aa933d1290819497e0ac8078a4a708e41d08374a49f05142aa484186ea21042c252438422072a915c7230d2212543b486bd0b1944de1d89136a42b0c1c1829210a2431c84349922a90831ff4405884a8ef71c84374868b0ec51d1e38e83db24a91cee37183428e571c8c39d45798e3e1cea1d9c3b30e8e2ecc2bc926117e915e63bd8be3242a44841ca877b17c61c6c3a38bb30e562fdc2bc865b0e6a22644548841248612148ef52438ef62f8c38d87471766490c9275121a4a60e9c89052538e8e2ecc3958bf70c8e192432683b324820fa459e8bef05a61dec5f190c520aa165c17386731781490693e8762a47b21142ac8831912220c23bdc7470ef62eca907c5330b191d1e3a3866917e9477e2dd8bcc904f215c41351d590161ff28afc7eb114f21ec42f4747a242192c32488a7115222643a38bf722be19ac5e0859717c614cc2dc858c8e8f0f8445388a9113208e41d0871d0cb61cc435386ad06e21ff44058bef116619e43a348a787421fcc45351cf8e3a0f6c8e748a7847247845d047f585ee2e821d9cbef23aa229c45488990fea2f8c1d98bf70e562ecc335866917822fd42cb915ea3ab0ecc5fb91df0cf21c648ea8746a40f229c3f9915d8e321d1c35983709fbb142c91e47f58a660ecc5fb872b17661c6432586490b1a164c2d0815d0b6e2f645e686db0d0a0f843a288ab113a1fd47ee8bf50ce22b1c1cc915c9fbb192c324858d0b42164c0ae83b317ee1cac5d983e11fba44821d9c3b317c616e41d98be30a66192c324858ca3d745e444c511f85920afa1d9c3b31766447c3b58bf522be226445487f310820e6c8c351e18e3a0f0c8e751878e3a0f1c0b1886b06e6190c8c3515f8e3a196c39a83a1224319b4563511f8ed64a2a435c3c722590ece3c2877b17ea2f8c90a864b0f0a2fd438b877b17c6490c32d864707662f342428bd90a5a49048e0857c876716ec1d947858e562fdc3b592608ef71cac5fb85b90af11cae39588430ef622ac3c2472b8e561e1644d8bf52486) (q (ReplayFast.packedGroup 6 0x4aa63378578a4e714b42cb8891890615f2272c3e7112222bc4128683017e13942228c24904707c45a38c350dca208c60c925d8d2216ec3b04823984a1b7c2858683017e1114272882323b64aa42fa5243890a15f28c8c5ad0b6a490a42fc10d0261128621c85e883e307c442f84a1226b48fc61e485f984a26842d085b30b62169c61f8c19185a1a44984849501d6217a250c1f124ba4bdc61d84a1226a4b048c8526b874230128c8cc3525ee2d1c4d0919124d616ec2288c19264e02fc0758e4ea4d749ac6125191a32230d481f85f30bd2490487d5135984a30d488a913524d711149595135a1fa16ec22844a5847a0de2250c6c9232230d461286df026a2d1c2ef8c3f07ce49ac7af85f324e649042f4866d0cd6196c56a8c0f246e44d425084a521c54bde116862ca5eb16cc2d88c3f18324bb637292c38d221d82960c66d05cd4ace2dd8c18a553183c98952999062154a940c0eb019949ce5a38c3f07ce0fcc866526b87ce4ca292ec1f11342267492e8079045a4c6292ec0f524ab159c2ee45018c9e1402929c5b10b4e490e30a8c18a21f42a4377910ea483106c22741f1934207c491fc6690af1481e1da8c04a3bb1dcc3bc51d987e643628e1c3072385474e01892c090831c7442051d18e32474a8a8c71722a146760249324a2ef006c954511d8bbe4762319c723223918c63198630a27b1c5c89e512b8e3244aa8aac5df23b944fe0719272a24b1b7c91f51238e424902454c7252245227638e9154912f0f6c8bb48958bbe4c02448c71925e9223e39192ec91131c9496148878e3a44fa440c5df256521ee115929890f31c6490348718e3a494a437c035248521b638b91248267012c09948678ce64742432c71924a92166078919c86eb1c741ba45f58bbe17d20e8c03503a1073601a81cc839f00d40e741cb806a072a213c037084d10a601b8428814300c405040a38062028a04ec0310139027e018809e814b00c4052411d80660472060c043018107de02281f683eb01140fa412180660482215c0370855074e01a81d283f301140fc411f8066047a08dc033023511260238448888f011c22347498e321d222fbc5df0bed1f2644e87c89033227440c478f91521e3a42bc8a910b11f9645487e48f5f22a43d7480f90e2203a3ddc8710f751e5e4388796901b21c4432477591121dd2405c88910191f0644487c08f4f22243d347ef90161fba3f1c80b0fc51f3640587cc8f6b202c3da410390ae040a41ac8571069207642b881c8f67215c3d9485590f621b2429c87b10f12136448888e8fbf22443ef47ff8ffe214a409c7ff102520fe3ff883e905b1ffc41648158ffe20523e1c85510cd1efe42a87c28f7b21543de47a1912e21323b9c8950ee51e4644a87be8d73221c35c478f91021ae2322c86f0c89040e3d0810280b71e4402d47898f1e016a3c3c78900b51de63c3805a80271de400947778eee004a3bac77500251ff63fe880b11661d32925c5ad07c2058c1b986b70e320dd432186b30c7a1d34923c8ab108722744218584a4571c6492e43718e3a0dc21bcc71d06f10dce38e837286ef1c741bb472f8e2e1cba39bc7170e6d1cd638b8734a2671c5c899474d8e321d322c0c71b0b01161638d85848afb1c6c2be457f8e3615fa2c1c71b0b05483e02492fca397012c8e5474180921d02901c67324d544de3929136a37316f491551b58d264a028a4c21d23711136027844ca237012c925500f8d0a480a7d4c725236913ce02784f283fb01340fe41ff809a07fa100c04d040108160268204889f013c2274453809e114a225c04f0895114602784509ddf013c88d47658e421d923b1c7210ec51d9e39087668ec31c843b047698e421da2101c04d0405164639185908b1f1c8c2c743938e4a0e4a2cac7230b291636391858c8b271c8c2c94d418e46483a39fc71f0e7d032e02480ca819f01240674137809604da09ac04b0269033602480cc818f012406340c98092032205bc039016d04c6025813083d300f40f4438b8e4a0e2a1c6c72507190e3e392838e87231c941c84d2d8e2e452239ec71f0e79192602492fe8bf31c5c97b42978e46491a0f8c135186a30945a382970c8e192c69685f90c1e4c4c61d864908a23064993844500de419c10181f1206919262dd8c3b168e04d498484ff089e009c01680c7040a3bc40f88f028bf334b432485f9264e192c323885e8bf301bc2fc862d20e919263248647168e309461a86e526261d842dd845118324c9c05f844520ce393c073866d0bc636e456a8259201d217e2dd9309261e13fa2fcc06f1ddd095e12d82571b2d0a5e09a85f9052e217a30ad17d18590a5e5a38c25186a1a442288c19264e16c4222806f20ce43ec101875f206a0a5c86645f98bf21854696c13510bf2d1c61f83e70f730fcc79b46158e421b943b085bb168e309461a8451183202fc2228e4f2646033a2fcc5f9133a04d430a806f1ebe088c7d48ef1168e04d414c8d2c8bf330f43dc931b0bf2407c6a08203040a070491386588bf3183c2fc806f040640a41fe9313265117e63078c35184a1b7c5a386830bbe1c5c9939313187e0f9c2d992f5115e21ec42f85f908764ca41028025018e140c24a848b185a47d4607532987e640ca993cb47184a30d42288c19019a02fc98fc4451c9d1dce3b98012a6371ee44ce81350c2a) (ReplayFast.packedGroup 6 0x30fc2db8c2d184a1b6c06186e70c4e159c388934726e5498661e926126f321244589372a6ef05c42a2537387aa1d229b0d1310aa94d4e307843b0c0944d63109360864744d41918c1926a630fc34285a126d230ec3688745115645949b95375817e390a9b9cc3b26de303c9b8d34b22654dbe247866b08724cdc2e084c6a6c3181430586470d1e48a49b081fca6db156c3785369818618849b4536b8a66150a9b4c0c30dce4ae29b3c7d70e614d960df81e8a6c306ec2f553538b720c8a99dc41b089546ee097830123761522977c731221f47ac1b94323818616fc34586e90e4230b41918c3b247e30f47f6c5a1184a4c2460789a1133a19ac25084390c4618942f7910f0a8614d429b844b0c1a06ec01792111fda07f2887c9a1133a17042b484cf016201e2191c0c30b7e1ba43138322a1cf06d42ee46278ada189c38643238d161ba4310870f0c0a181c110844b0842106c8cd85ed06464bba272c22303f910d60a88362818710d48be8c1909ca306488780c3186a309422290fb08de4d9221acc2d26c2030c9b38c190a4230b48878c352212309499d8c3b226a11549848c0f0a2e10d441590e7101610aa99dd2ed187e34f44559353242e4cea9b3cc2d186a16ac9b38c3b184a4ce489a5367985a16ac88780c3186a15b4612844521f64d9623685d4a6c7485c2be53618b4e30929afc4271026016a887d10f22694d761da83eea21f16840618c25221e30ec9ae8c190a4216dc6169309181e122c21a866b098d4d7661d85a1186a159499c8c2d0a6610dc2a15339888a1a0436f85df26722184892510f984a16840618c350ada443c61f8d3d26ba14842db85dd185a47d4607848b0866152c0be84c8a6bb30d4612910f018615b403a8135183216fc22285330a8611ac7a1535ba24a1bc49acc8571115455e3149156a6af19ac21a85e8a6ab220c455530f8cd217a297ac08f018d49b608281308187030c929d253184939368b2888c8c2b089c1b540c38c2a030c9874615818630d497a8c2524da393461f8d3d1156485c9aa8c3d24c218529aacc351a7a49b430a93538ace47d460793518a3a175297ac0c325ea30929a7c10d25fb052c0984e4d984a030c61a92ed265a30642288b47088a02fc72681331e7d030e0618345186a168497e8c3b0da64d3c61f8d3d115a22ac4269165247e30f436486f32636303c8fa9133269630b29a7cc35187630949a285a10b7216ec6168c1908a2111487e913526734c2499c52fd8b42030c61a8c25221e30fc69e88ab22ca4d1c61685b718321144222934f187a4aa42bc8c0f0c8e193432d867125f94d3e61f83d52696433485d83ef269b0ec41d68ad51a5a2e7a9a3c8ab242e30fc61285a10ae216fc99d88b322b216841a289a1133a47d42b38c0f0a3a17740d6887b07aa103c1d3839b268d443e2d085b90b7630b48878c18a6970e541d283a707362e7c56a8c0502da0bfc9a4c24707214d1e56a920318094d16117862ca6870eb41c8534190da2b543398733072a0e6c1d28c05173e02d412381e705194bf656a8c3f0b42309436f867f07aa1d3445788a7104a1c642ef8c19088a120491884e710aa1cfc0f580b9017e08e45a38c0505820ebc88c91c584560d8a887c6e50d02177c36f844510c2449430792b890c314b443088350ab143de107878aa12b09341c547fd87c21ff492546bb811e033a061d09525fa1aec061807321ee30ec3169115221e05347ae50f781861aec2b78f5d0292176284ac6bb24da139460c47b98c9e163235dc0c300e630d484a86bb0c5a44d42d085bb187e34f42db8c2d23ea303c28e8569263617740a48f5e8d7742542db8c2d0b4230d42dd8c3f1a7a030c2b7923f0e2230f435d91f524d6303c5a3851d07ce17740a487b8a12b030c0398c351832471461d862d184a1144222909521fa1bbc87b814d1e854cfe8e08736a38b30d4061856f0e2a1c443728c3f0cfe183c61286df0b42177c60c91c522494ce698d8c0ea66f14cc97fc4390a8507c61da83ea818707c406192ff187e04d461285b31eb949ae34a88ab228647d4607848b0cd61964126926b2496301297fc693265a1d8461286bd261e169c2d88c2d25fe3062987d26d261e4cfa061cc35018616dc99b40c38b4207c461a8c2d267230fc61285bf018644d461d9309267f303c99ec51d2477122c2a9c66b2475030e29685a11a7a22ac90b85530876030c99dcc3d24c34cec0b1926118094cee296858509064aa460740c38d2a16844d0899d0ace47d438a8c0f0a3a122c28180c30c5601e299ccc350b764cde60c8451026a309499ac4451e854cce0478740a663023c064532f8a3a122c27f532d8d264cae3728760a653088c15f45538dbe22bc45688a7106222042a9860f0ab61c52993c48f0b194c9624a8d40a4db306461a8c2508a249b2991c6930ecd49ae121824d24d62b5298fc6630e5d4c6e30784a18cd612820f8c1f109ca306497ed2fd2627464461f52fd8b424b0c35e8c250b4e4bfc61644e58b6230920f8c1f109ca4bf428e8c0f261f30ec612917d185a44d4984c6c92603198c2cb927323821cba97fc4950b194bf60f88b47186a306405f92c1184a114498f52c181da03328ecc825108d208e337873c89cb07c42858b47186a26844ce8823187e0f9c2728c190a4601e48ec85c10c561c52959c67115a9)))) (q (q (ReplayFast.packedGroup 6 0x457e37081f324fe457c19e534185fe0e32989c3d9190d4ace129838ea4d7183c3035253890a120c649523784720e848f05219909a1bd28c4c0bf0d120a82891c1931e5d443617b873aa1ab1b345f050c383d61832858c2f3176141be32b828aa0771b8c9424d57890a02fc34484e2986b0bdc1b94c19a3120dca5a3c14d026921ee3f186b88f830884101459b8ca20e2a0fcc693049a448a061c0c303f2166c3b593128b3707e42cd80c30f8214cc6a0858f0c9612540ae916b183205b41de8c0515aa0f1c9cf91d5116648ac3b58c3e8f8307e42cd80c3133a30b443d8c3f07aa1dbc61d86d10e9222ac8a187c122d619bc3388ad5271e30d45a38c050732492a61acc3b173e0d941ab92b320f92d1e17f83350662089c1b593b100da4c0a43dc1f90ed6030a3e0c395271907e692981f885ab04bc2a241f98186166c61e81f90e4614cc2c7932726960574607866302da30141e39141187e1db461d86c922664bbc44c82f105ea45e45cf939f15aa1b1c1db8753216107e661e859b018630b40fc8597181e0b5461f83d5270e22ac8a187c1180a0e6c92547c18186166c61e8c2d03f2165c60782d5187e0f549c388ab22ca4d3439280c30b3630f461681f90b2e303c16a8c3f07aa1dc42b39387115645943e08d5721620fcc8a388af114e4df4250926b186a183c60c867f224a30923e0c9a1133a0e941d38b9f15aa04bc17f8331016a480c2a5818f086621ea16ac76d18761b2416a8c0502c60e6c1e387c10c6e18d4420852d18491f061e3839b02c61cc497788990d6e45e4937886b0a2f190c2c242d598761b2416a8395075a0ec45cf836515aa0d5c9a3889f114a21348ac851726ba1b3c98d86f28a2f421c1f48b4706470b2c20642d5a4f22d1c16a8ad505ce0e9c165905285ab02d43399203048e219c11282ed0a4e06d4267818f0a82175a0fccc2d018630f40fc8c0f23ea0b543b68c3f07aa4e1a16acc3b261230920fcc0c30b3630f4616849f2186159c3b6910d187e0f5486a921907e60fbc60c829109161a5428e850526e60c8c8fd9103055e0adc91b8ad508ca145c837903b10560b543e081f8a18730ec3649341113245e493793ad025e4ebc861839b074e301456a82ff016a480c1238867031e089419893b182aa0daa9d7c395075a461c60253ad98762e7c1b2835721454eae2168542a7530bfc19853a78b6a0f54915534987624d229d2c27f0cb14e5e0a48130a6bb0f041e887690d262d1a7f6c1e7133f19b42f7459b8186266c4cf8fed0ae2170c2e585c70b6e16e460c8c25187e403c36d88ad116621348ac93a518764e5c39383d50a6615149ae859b025e213c5cf83650d960d5c95986f50de610342ae855f043235843c5535d9fda14cc06185c3272e15142dc8c3f07aa4e9461d812f173e0d941ab92b320f64d74842539781863fb49d28c3b184a16e461f85b71832403c45591650b8630f43648533134226742a293970e620e540978b9f073e3014902c16d24094e5e3319396a74b30942dc8c3f0b6e306480788ab22ca170c3b78c3d269614cc2a2936f181e198c39886cd025e2e7a9d1c48f26f54e860b69162a2d319c48b4539f873208e41ba539d8d2a19629cdc84d0fed4e661bf83eea72f4cdc6075395848e0e2a9c9c2ff0d8d4e461e392eea6f30e44903c24d07e547e633980b5099d3fb661685a10186170c2e58fed187e47e49bc8c0f0906165c61e876f18761b441ea87491156485c9c785450a5616140ae8163240e06229c7cc3b0da20f543a488ab228604bc0958125173e0d9409883572566492c6029389876a3c12959c39507464acc8b55379818630b47f68c3f0b8e170c2d093890916309436d937924e230f4337916b07aa0e543a488ab22864e369259206a6f31dbc61e83d524ca4dec4558ad522ca34b45cf9339825e10e42a551f9818630b47f68c3f0b424ce461d86d123f2303c2418c250a5a4de42be51f9818630b47f68c3f267230ec36885a1184a14b489c8c3d23f24de443c538b909222c43a451398da21b2489c5389818630b47f685bea673171c2d0876f187a0f5499c8c0f23ea4e1e9328c24a6730f542d092191832122c612926511564594436937b15a9486690c922b0fae4d027f6c5a10e421db43b585bb0ea21d5461d8c3d184a306499c8fed186949b6095926ca70b22ac8b2872ea3f319bc0b191f918094e0e1da9166a6e7196c3328ad5087202d426653718122033a9b4c2471f514a0e128919184a60baa191c6cd173e128421c8705025e152a061c0c30646189c61f919106464a0c616936924c230f29b4d283185a030c1918627187e4da461d86d122fa14cc60c93270d0a303c3a288ab22ca4dc2941c3230186189c61f9373187a1cfc1da83ef25054dce06183230c4e30fc9b48c3b0da21b249c18c1926e630929c1c0c30646189c61f89a1133a1a1490e8745181e22b4455883122ca4e0c0da81b307aa4d1c86c8ad507de0fcc90182e100f215948c753838bb2156c9428c24a703055403c51358dce44d29bfc48f1a814df631084a0a4c33504325872a8c4f1ba4345876086470c8c2d085bb0b6e30fc6168c250db6189c930937398761b6c9848c0f0a3a122c9bd8ad526e61b244559165268d4dee33980b509954d1e33283a70e6144e689c857d0c6a18ec39787d70e89189e2d083230b76) (q (ReplayFast.packedGroup 6 0x20f4a8e8130aa2f070c18455158cda17a28d3c0451c32011c7279515040200a48d38130aa2b011c727807700e6113c01581309b9b011470c80471c9e3734a8b814b029a469c71b8e550bfe1bbc72d4dcd8616001c0289517025a54746e695151071545ea8d80451c32011c7278d1f2a2d54760288055029a158c72a551b825e011c727846f08d601d42a395198a6e04c2a8bc13100565234301844eaa2b1e9408e51a780ea01cc8d35513837607a2a88c30504a20e2a272c60d09ca1812a87c5ef045217a2a86c66b085e17baa85c6730519542607492f4a4271b1490946338cae09441298632aa0f14b42c25219879e21941a792191159541636e91f0a937526c445533fa4e6165c99f5503a6ce1d12861d0c3068144962ef9124aa031b142c4877d072553fe8e08582a9fb1cbc8e09242a9f74d1c8ff920aa9f31cbc72686f0a9ef00a40fe47b7842a1eda9adc67b0bbe18449ad54f5829604d2a79ce4d0de953c642b8898a9df2284429869aa9db01b409852138b2a126c90952b1a562156296ac6db25a953ae8b28730a9d319b414554e78fae48aaa72c1631d75538e456884d0de151161228249288953868ea88b323e11f661e791f085bf086406e809d05be1e4c3ec54dfa6b217d2a6ed1f10c7a0dc2a6dc6f329b3213443b54d785ae0982968c35725a1482e330920a895312a413254d5a83247c2a69c5bb0c4d53461ab82f511062234379487ba86e0bcc43d54cf8b721d82a66c2f30f1d532e2a1854b0d7a0ca438854c98cf20f24a1e54c78c421c4aa62c445201e16bc45794c3904a137aa60c16327f552fe35686a70d561fa4418833f0aaa0d142ad8710a97b0d3c1e192c9257f4afc20654bb85ae1032a5cc23906e152de30782c90d3952d63b58578a9670b5c82d54b1837607f2a57c22f06d54646362881323220e428a6c673229952b61f281a4a95710e433585ef065a1522a54c32d0a95529e0f3866d050d50aea1588aca94b1b243668b3c90ff1f3443f54a38606048c19854a18cd6131c26685e901e618ac3148078a93f14cc16a549d8d7a1c4aa4dd1270e895266366839f0e61525e8fe8744a92b05b414b5493887215229aec66d26b9218e93f81f310c61fbc1a141cb8622072aa48c14b0e06523e098948d8222043c363547f89161a549e344cfa8fe1de2264c4cf0c961322a45c30106c5204e18282510721204622b84190236204c21347bd8f7a2042a44c025016e521e0ee94858cda17aaa41c0e3105614642689440a903036c018813b02421ea43cb8781000a027a1b4c14b04420da23e2c8150f8951fe3c881f50522031a283c15501d24a3a280c5010a0d4a4e34587688f6f01140dc929303ee1e443db81cca7f301cc9fc547d85ae0272a3dc2ed045608b438a547984560bb2a3bd0bf0806427aa3ac795013d51ce2388450a8e31af42a2546f8c8e193c26553c78ce64f1a409c8130f5951b609f9448a8d745e4400840ea22b1a6488a5293806a184c9495469955602a414454678e1618b2a32c10d2395518e22e878aa8c301dc176545fa2e64964a2ec65d0d9a0e94398545ba81e3d4aa2cc853100d515e3258657050d515625d84c30cb1514e29e86c6a85f039ca17545182261b1aa27c11d001a0272a26c70b06d1512e3ca809ca89303fc08d544789d6112a3d5c7bd0f551e763c9879ca88b0c0c017544380fa0302a20c08701ce03228aed12722f24572a1fc8031002450c893915ca87b1c7435788550ff222bc8ae46af8d5e1ad4a1dd1f1287345141b8540ba472502aa1bc2f3068e0c5a947c03f251d50d65da8399159150ce1d19431872e2baaa17c087016d50b6245937aa857213437954298b4a44e2a13c62f23e1509636b86d51851508e3598370a843035c06a8fb69bff038c06c8dfea56b03ac15792b52339187e3c487c30c3d507ea0f8b2907362ba2a0fc3a707323222a0ec6d924664824440541b847a0a82920c46b2481506642688aca82f06e40e55207874e0e6c1d28ab8871b0e44903838ca82b199439a54138dc60f340d4941189ae1562a07c1490269503607480cca8171a3432c54098fbe0c62a03c64d07214fce1e693f2a80b09347d45403842a1e02a00c3e9049a448435f8392a7ff1b2439953fd871a0e3c35f86510ec54fee17a839706e54fe603682eca7ef09341c953f58da21d229f9c6e327d907e61f481f89833058c60c53f187aa4f8a9f7c6630e694fb61a393eb85e60cfa9f4c3d127cf08d48c453e5848e0ec41c553e39162228c93187490c5e1a9c39753e182c60f1c9ef4c1987360f1c60c53df873644f29eec3eb0ec5474634391d0a7b70f9443253d985e622129ebc64306f10f9e1f38748a7a30f9c9e853d58d661d329e9c39f110d4f463439262a79f1b4c44253cd87ba08f444e53cb84860a2a9e4c24305854f1e1218658a78b036c052534b8cc64d2a95cc6e525714f0e34983e90ed14f060f38334a6f30eb417f937926813ea61d68fa8a6830eb49a053bf825e0cc29ded1650e6d45ce1d29172a777089417653b9890a1a2427353b7869e1bd23c1c1f30e7519163c18644a76b04d47ae53b38dca1d929d7c6e10dae340a8aac0bf22a94eb6373860ca71f1a148c2538d83ce0cda858c2f721614e1e37186d719d14cfe331933ea6e71b843718ce4a6bb079c2f5534d83e60a7a9a5c66515ed) (ReplayFast.packedGroup 6 0x17aab0cd50f0c5a17a2b0bd5fd00ee11dcb0ac1e90bd5584e36986770c2217dc9ac86f2ac231984132560f888a2184918560d86ae2e8ab05d2292c1317ac89d85eeac0f19b413985eb0bde11dc97b5605a9b21bc2b01c36b0665580616395ff81d60bbaafec5ef2a1e07a2afdc8a7246157e61ea85b324c957de1e79504abeb0f542d68748abe70f542d69262a6c74b5429685a526c622aaaf8d22510e557be19e829f2bdb1f543f554b78d1e0afca5b8606abd7183c34e55e99c6e53d46f54147a9ea04d40a383308c8b1a2416582350c89579e2d38f5cabcb0bdc0b1852d2bc7460461a55e18dba449c8bc91f10c7a4782a13c6d10d92200c4009165224e509c39855998cfa5662aefd5dd02ce163c2c8853b093600baaeec53909321632adfc6d72b7d576e017804f09c95766016842109c9575e0ed81c6abab0bfc9a4518d8a4e4632ae6d5cd0e61191624286452311574e1238286aba350ac68f44fb8cf20e8c16b84faab9f0d1c1e19076ab9b47ac8f055cb87361cc444c917907921b748f0863d26cd092644c863d049157262d6816324c61d2431e863b0d622102238c471089550b628e942ca9b71cc43eb93daa973536c34e5367a6ce47c29e9d49923d64f4a1cec2f5073a52e2a09c3490dae1bca8e1c5b12825194e36291c2812f194c04b53858cba4e12ae0c65d2b81551e22b9546a4331b4490c535b8dbe4d6a430c5ab10c14c1e0279306a9c31b74a704123876e048aacec65d2b39566632e9598a2bb0e648ae55838da2560aac9c5b32b2552b62d994aca98b1a14a6248638dc2218a357c6390d5d1ff62d687fc89cb1a2c27255058cf25412ab9c4692ae54a56025929484d304f413445fd844617f2aa2c46b2a89046e09d811a8a0f08bc28341cb8426072aa33c22f28cd4ae63b692b8ab7703c4add55c788f64bdaae2c3bb22d55136117944ca82f0824a0b51258d024492a21c0d32885508606c94209bff03946ff534b8cba4d2a9c7c5b5271d225636c889491031b64440485984562162ad9c0e72b6552c63b792a8843b0874a58405580860152949c6e925254cee235933aa29306ec8a4444d88d61132a70c3db29c2473a272c6e909c9025e08a809702dd54361cb82d32a194b4e1d282d325a651729c2d3852a09567e181959eab87484490a8165072157069b39504ab7f0d3c37952d18d964b42a86c3c5257e221a6abc5ab1aad0ef61de873c849345e41b8412383ce219ca868249048a00bc1818123066950ee31786372875497e115925eab7b1a3c30455bb844a09d417755b991061f9c19e55b788ca03943bc55b58cde45aa236c46d09d61142ad9c08728821a5406342b9849e0ae499055b181da13bc99855af8d2a140aad6c22b27f20daaab9c1452ae556ae01b880b0f16002c21355a981d64bd2ad3c6510cae1422ad2c2b50cb1568e3238651050d1e260798788ab43025c04a8658ab3f0c0401744b58cc6120c2cb84b4a52b052494a53938e4a4e4aa5ec3992979567616b93472b3747fc350559985a61a72666c6bd0e2133166668cc50b56338a666c5b10b4e3332162c7210d26196215ec2c50ca20af2150c67d0541565e334916aab2b22ac8a18c34ab2752b43da959191664612ac5c5b32b15563e0ee81c6ab1b03a4998558ba7b652b4ac4c7b31161561e05f8e52ab0b1974a4c55838d92540aac0c2490131225e11e8896aaff191c3b4557d80e604d2aa1c7932ac51e2626080b68c3b1e2430e54518896550c2274115822a5142abdc4af2af301f4abc514b8cd6452aabcc0d3013d09be1378658aaef06e40fa557588de01e2ab9c6ef0ac513b623684ed089555c615b92f4830b04340c2428f81da13b40644285850a1934147556f82ae54ea2fec5fd0c5951360ac944ca88f11b4a23556d82b20daaaa7c1592a9d55ae238844eaad354540f45567895e027aab2c0df095e558e03f809eaac308bc03c555f8a66164aaaec22106c5556e3258508aab301dc1b5555788de112aaaac4ab084d554e299858eaaa31a443b3554f845e0db2a31c04728c5553600b801d00f1552e0df8308aa93005400d8078aa8f011c20c935eaa8b106c920844b2a871a34303544982765122aa0c08b011a1962a89c21d2a251e36019878caa7f00cc09f84650f1954f613c82e6aa7700e40778078aa7313a42788658aa6f1a443b455278a02122c27f946f0d2a549a443c397078a221a8b6c6c90e6145761e4823922b913ee36e83cf068e499c8f843b9877245b227ac4f509f61962a9ac2a905661962408c0ff102109a607f83110239097e12f863704d154ce27b920eaa6313e4225552f841206e40e7552d89f24cc2a95c46b09f24ceaa94c0e72a4f021c0635525807a00e4146552380fe0272946c1b925195486a908786a89f1e2c3c387950f4a513aa90c7a50241547e037806d06d9547603a807706d9546e41f8562a92345e43ed47c389de51023c4c7c30f1146de455914306e5469e3c887789cab08bc1b14dcd909647541b9416b87821da20b3c16b02ce00ba68fc6790da247c202ac0551bd520368db856086d3191c32682c280ab347c02380451c9e38648d385ff0c06015438694910e1d015668f80451c32011c72791a70c06523402a91cb1ca901566e680451c320da471b8d1f008e393c8d38603291a17fc72d85f100aa014c377861d101a))) (q (ReplayFast.packedGroup 6 0x572e17b83db2b955d1612182c0912f1a1c44b53e7859a4f9aba1c0ab0922132a217c66b242210bc01754e9848e53a2263c611110110be21784c6ae8302fc9dc53eb86924faab79d43b26cd16562de84950b2a5bcab9fc10f026d49ae935833cab8319e4ae0566f8d161ba4b3756d3826e446cb69573d8cba1cbab9dc03f00721332a04d409113d5c7eb8f8d1e913b0f6c17b858d0b2616840ae889d0e915ce611c94e0ae6f07cc3fb87e906794d4e240869b26a6137ab9ac22305795ccea468136abf757ec41954b7849652da9c2c6792709459e1da9166acbb1c7411c91818902597244ed14506f118fe321863f23022272b98c15d25dd5a061ec82f702c65a02b97c6110be95cb63689274ae5745d496a57298cf24b52b93c2f506395246a48831cae4b0f841ce57238b661552b90c65705855c7e455914307394896344848124494a6694c88ac851719441454423885e108ab8ec6850b6a1d12b0dc189031e02240b7561783d2585cb0d571b87ba4f4ab8cc0e901915c5e1e49140ae2b45743e3571383920c5a895c3570da244aa192c3250d8d5c461e383572ded4d3611a82cb2699459e0b691672c761d6439f570f8cae164ab86c6d12e015c2e01e803b06695c263428481287949661ab92be86474964191570187a65c02b83c3930d7e1da2b82c8a3263d4fa616593e8a447177c34181f324455c0e42696a28d731c6435c55cba876572ab74c66123d94e2e38e91432dd121e62d2938b10f15c0634391f08a7314e42c954dd8cf219749b3512b874644aa357c7f70d5d1ae632086b9110a4754357c8ad29b9190632086aeadff4f1c1df56fd84860efab7dc665074e4d9a050c07d01a60282172c21f05c95be6390869310d15bde16b92bea8c301c4a3056f58e421a4c8d456f38b7a4b0ab78c35725a55bbe1da873caddb1fdc1b956eb82da1df2b74d6c711055b9e1e394c0ad3b0f1c1b8453b878e0dd229cc5390a765a7432c56e585fe0eb484a4323874e0c8ab71c24324d121062428163078e16ac42056e1876e091c8d7886703b6570a84ac3e92129533636b94cc8c0b1a2c302563385a658cab02c6770c221b4cb0256df8cd217bab6ec2d32db954361ab950cadbb19f435056db807e00f42f756d981d246729dbc6d7276d5b5e1a78b92adab594c1e687591e0d5b4e29d9162ada3090c9e4961d288206ec14456cf8bbe1a042428854a79f177c9e747e38fc62292191c3cb06455b361f993e4a30747ac1ce463187361c5c1e182f70dc618c48c18730ad8b19cc05a96c4ad9714742eb56c9ab3e1b1ab63c6410d6a0dc2b62c2c905115b0e23396c2a96f07eca5b56c381be4a7404f54118dc650440d5534385fe4d0ab60c4670f155afe371833ead7b183c21285e8ad77119c28c56b9868e52eab5bc6bf0e255ad61738ef4ad6747ac9a356b189022152b57c34706315ab6026804f0c195a6e32b8288a8370b4c33e969b2836064420856458cee591259dcb3b05962b12b55cb1705962df294ed29d0a315aa61d892048bef19dc30886d30bed5a9e12581c6ad4b0eb490254bba68e4964a5d51a7867e0d0417c8045234e07dab51c6110da61bcab50c50d157952ee1d394ba8f7f19ec34e47778f7e1ddab4fc4950b6e1642b4ec24f049600bab4dc3c5047a0dd2b4cd2c9273656fab4bc3c318694b9e2ef868110a94b4611c839704c24b9c9685605ac0a482ab4ad5450c155a4e34a84950b6e577c1258658ad1719ecb4556918d2a125432c568f872e4b42b46c66f2b893f4620184091fa15a2e286869aa57f0e6495f839cad13088415e55cf872e573ab43c7d510a60a7c34e926b83d649aa0f0c0b52c9e0782b42c23d05a64afc1b855d78602575ab41c68b0dd2181ab40c71d108a212c44291d50c820de2718d0a3033e38c2430c44510c24492b3fc0a90315593e1db81b30252593aa92c6e92cf90786339865128de542ca9281e1231959f62dd9536abaf0914aeb567b8c96195c14656438916590ab3cc163090a2102a5ec2d7297959dea20818aa8d751ac61a5675849607ec0e35673807a00e4142567182de041c0c7566f83d6181a251c4a30d4159b628e848b099559ae015816eacd304540b75667878e0f445ae53d98dae4f62b32c3cb0821598e24084b8acc303c405b565f82ee0a32b2ec66710a9596e11582e4865705dc1958284acb3101cb2a441d883a1272b2bc4052cab3c940cc8dd8aca73b0cb28cf130332375ab27c0b5031d4da61d59368ac9b12142c251538cf6454ab25c1991ba959261a781f32c25591e037806d06d5414e2029052ac8b184434e560dac1a2fd41a38c40ac1b0d3cb0656438a3a1412b20d04925fa3c02b1fc3e92c7b09341c752138c66484c1c8563b8b1e164436286570721414e82981951eed165635e8594898b12f42628658a7ef0fa49fb55b98bbe1b840f995b88f3b1e74a215639a0ee41142038fbeac6f191c32784c6ac6b08ac1b556338cfa1a72b18c6210dce181ab17c18f01e24c0ab10c05b105a14625c6cb8d2c422c9a30ec4670c39589eb138bf7068e310a88fc1eb223d58b611295fea9bf537c379562b857e0af434a9330ac5308b41774b8d85ae0b2c5c6562786ae0d3c5d2562581f20bba916d22d0cae1642b11ccff19b2168c678562185a62ad2b0fccd519f6168c676561d857e1d04163561b8c5a) (q (ReplayFast.packedGroup 6 0x17440d981b500f210cc2a547af98fa1b2463d89c713921eba4e2c6c918f6271c4e491650f5f51749a397b089bb31ec39380bb0e8619e43b895f30ace22ac8fa9165189a517499c8bae817748fc63f80bb18e24ed42dc8c8118ce45f462d900f2f8222ac8b289c7139213741d283a72f611376398916d0d9a31f45d7843d8ace527a05dcc67017632049da923f18fe15c42d095f90b7e47d499e8c4c81774ed42d08c670a5a1ebc0ae85bb18b612142c2884b0f6a211441887e92f7e21cc91f8c7f138a2d5c1488c030dc60f34942855903560694a088143087a02ec26e97c118f61a8416d8409234d2d5e9da87af02ba319c29685a10b76316c242858510961ed45ab83d123991ebe91f8c7f276a5e9c44f88991062449c3d797c30b92319c29695f9190216ec62d8c67035a300ca0791c31e995f0e9da97a7113249bc2d0923f18fe5f0c626927318cd5f0ebd3889f109a48fc63f97c3025e061cbe2855b0ace31f436493b718055f162ee84c10a955f0e91f8c7f175e5f0c57297c5075206249368f28af8b48fc1df57c3938e272433980b5030e04acbdec4390992543c8c657a7a47e31fcbd397c5189a5f0c8b083b715ca1994bde57c58cc6165c98f87350d9a0e548b08baeaf4f48fc63f93b5138e27242e485c52f8a31342cb97a710da0e94bd857c5a6722ebc6968ae52dd702d4b7557c3975e1b346968ae5016a062c1ca87312f83197463d57bf8b4249bc89397bf0b0a14b463357bf8c76121462d85bb18ce4b5464057bd872a45b463e856729514ed6bde93b50ad23d74a0785d8aac311ecab057bdaf7a316c2d88c66af7b45f463385a718e15eee1f790d8af7347f4bd957b786ae1b2c37957b58ede48fabd9c2d7221d5ec65d7904515c95ebe44f884d26d95eb62d19300af57169498057a98da21d12bd3c9c7139221b43998ae50d9a41145d747d98dba1f62bd2d41925a95e8e41284e6a51b0824946524d8d961f7c4269437249a504abd0c40121155e7e07882eeadd710e426448a9add622a2ae1d7970b09219e33982470762219c05a843903ba570c266579d825e0cd2bcdc3452ebd5e5e0ae9342af27169c980575f875a04bc9d4539d849a4e72b89c1c904bd5c164249704a48714b42d19242a953452c21c94a8ad6704642a456998b464cfaa22c15d030d41161db812f1fda5e449e08431288918c682286c90e4e0dbc31883ed0e8e1bac1e1834f07364e2c401840d171a1dc484590b328f30edc1b25045869e0f0c1b7863107da1d1c375969928f245a41738b8d208a413c1dd8364ad330e541a783c306de18c41f687470dd651e48b4979ea8f32e443b88d1121160b4cb23947920b55a4e3079412a7170e6cbcb4b07ad664b2247cc48310a918c647c979b11f21b243a383c3069e0e6cbcc855b160e527c9c594bb162618c458e538b99da33ec318c52d0c612c1e1cd834f07861b243a382f70dae090c9c5865d160e1cc29c5ca8915165e42583d74b113d23e6baf979d0e8e23e4365979317e523e6baf979d2f425e7c1ca871f069e1bac1b296990cd248fc3a394bd11f623e458983c306de4e2c2968b1d2d264dbc5838afd07de16c428690830b8e421a9c5c3c305ee1b5c9c587e7067d5a663a382f7164e2fccb4c92c90c1e1fdc8f487df2e255d7ebce86eb06de45a43b883c32ebd5e76bce97a107765e7abd0c7471a2252f4596579f8e8e5e7ca5e95971a215e7eacb8b2caf3b1d1c121916915362a74bc8579b8dd61c9c3b88365069e0dbc1e183ef21155e6636493b7111a5e5e8a1916523c25e5631b8730af2752f456555c987c25722b48c7232d215d1e36d9746822304448e545078092141aa33c47d28cd5e363b5978c91530ed40b6976f1151133e02284ceaf2319b41db812f1fda079c14693c1086202a4acf575f87de5d7abc7cb79170e11145b7573785ee5cdc96c578d8af25e2e2dc86470c96533c35e858ca3bb1204286867b09c6137c05d80bd23b90ef633883bc8c0b1ba430257898fa20a92bc3c50b09955e162dc9326af071d848d58764aef301d4bbc578187761cfabbfc76b247d5df633496daaef301b4294574da286454e11e8370a21f197c8a9489d8736443c3994747913a5de43a3974d22d619c42d6834f2efa0f6cbbc8d1f0dae0bdc58b92c92e961fdabbec89d2ef21d1c2d0974d2ef73504bb7c64b22d55d4e234880c913b5d4cbbc83db0dae47c468f889d2ea60f6cbbc8d1f2ede33e244ec6850c7a2274669576faede5de645687e907b65dde17b974f8dae5d3abbac397062d5d4e1cd9752a71b04bc9c653d7a286485c9eb575f8dd65d7abb9c6790d355dc63429180a3531c8c34791a8a6db128421c860f26da150a40ac0450685112640a8448ad7b1a6cb5e84b6a44315242a2843724414f5e9eb8584ad63198cb58576f8b5a1d1a9b7d36f26fd5db68be8bceaed7193c26657698e3a1a1c11e8854a8271b2ca0957678e3a08e43308854aecb144c28a880caec72134357576188ea1522559cab3076e2cfabafc365069e422abaec4690f15572692591452b915d6e2d98ce0a3bb10f48ee5759a3aa22cc3fd88490a5a16943a697578c761612baac65705815d4e36b86c92b955d463089124ae9f0d3c19f489d8a66125444e574d87b60bdc1a783950dae1abcba5c7e9067d5d2634285a90e995d1e34285af0e99) (ReplayFast.packedGroup 6 0x58c68782f723f616842dd8ce9270e3344296848527ae45ba8fdc3c7164633dc0b18d0f246234341cd8c350ff6475442488a523f6165c657933d19d2334429685a72c9948c617b83c7164633dc0b1876b0c4e4ebc67492a90a5a169c65793d7090645be3d887e70b0a069419f884b080a475461a429f8d060a7a867c687237d38a62cb931e9b630eb48b04b23a19e34346d88d0f1c5216dc668868519d21b6c53f8a7b1152320c1f097cd115e45bc5f7839d22d22c8a8b7c71907725a345918caf04720e643209770a19f36c46878e290b6e33443428ce90db6168453f8a7b0a66433c64183e12f9a22bc455916507364504320815d22c6164c65786570cc65974a4c8b232f222fba867c5331b62343c71485b719a21a1467486db14fe29ecbac970f2d522fbc59186cd2df538a6aa9816d190648c46868db11a1e433c714916f246234346d88d0f02da320c1f0815d219e0e548a052319c524982867c5b319d138a6aa9815d1b6205b46418ce91a1e0f842d986db0e9222ac8a18771273e4fec59183b917dd36c62dc95dd24624accaa9815d0a665e34686848f195e198c24a8cd10c9e16e453f8a7b1b623f543b496c907822fbc1d286cd0e6222648bc93fb219e320c5c4837f017e30ec1b283471c513f56668875319d2446c2d88fd51e654ace918849519a2193c2dc94cf0c4e1af46748d031dde163c222911b248716c479f52318b7235028fdc7352fda1cca886c3d92219433e61d83c107d2539c64150578b72577a6d8c08f01921d04a2086bb19a236c47eac3cd187536c66578d0d01da03a405c815d1b6216c46744db19b620fa461d8c83073630d43fd87b3035536c67ea8fd71b62433c82c9647095e10248424fd58cc61d442dc97e919ee21242cb88a31faa415c20387349f6b121492191d909cd3eb606392f525653dc61f18eab0522058c641913716460b2cb5a410f8522446c09a8137281e5f7c039806d0046043c0fe80c70726091c59182e923f63dc40c88fb505323eb27b8cf7105323de28fdc2cb1c3938fe0c88e3e8fa71a0c24591fb0a3a2c8c27f92bd08761f4c8ed9230afe307cc36f86ad0686218c8be87e70c1e33dc90b84a12b9632babf7c6910a115fb63668bef0cca198c591914d195d5d661e78c3a90cb219461d43798b4a14b4bac93d706f222ac31e874cafd709349e197e902ba0e4c61d830705fe0f3409b8bef06ca0d1c78357e98b4216e4b3e8ce919ee3344bf3c52d2c995f96919920911295b26391849b2d915f8e24a85bd1a81162635e85890ec15cde3709736873b0e748a29746a87308e41d083c9237f46fcbf186ad28715f8e8f886a7237d54161ed9504afc3197439852c58c1a181c20f8470853f0f5c96c81f3258a0a7abefc30504a20e4abeec34706455f6e19a8331044e4ec2becd6570eb23ca2911c2350596488abebc4310a915d5e893926f0a5a1694bab92d4a43f1ce490f869cafab1b64a81502387c6408abe9c3cd22e55f461e592d2af9f55b416a57cd87c216d43a656038d6e1ac4355839b04930f24a1d96f304921cc28bad175274d516601e803b06651dd6034803d0076019cb01411da8b21042028c7a70eea014408e57cb8da61b5c61c528d808a4a32322c3d10c895e661cd9798aeef0f1cbbb57c98a5a058c2c251e38ce6478abe3d7c70b0918ce1c48632abd302fcaf457c790961ed40d557c385ba1e1a172c0eb055a0b92be0ce4d22d95efe33c86d11142227c44c8853109a449c34e86f307fa347aa08c85328213f9e7f385cd0b9e3fd27f3d1090ba23f9abd8cc3d0e8e3212bd7c15d26f15e9e342868716a15c3e0b6970f2685483633c920caf0b1f5c931576f846a0d9aa11d2630e9218f4a1156e18dba1d329e8c8af27a14f5638c8685090221543fc88af27aa0dc2afdd5fb0ab159a633c926290c31b7c430561ba8c203e607c8528ab97169c93954f98dba572a191c323268d53c61cd9132a9cf0e6c61a54278ce6509aa15c84b1092475445193e0a84f0784b70541188061a729dac34f284e103a8e6c6d30cba1844a7c51c38cba17dca78872ea2531a142d4874499030e64ae44c7f8da250acb964b718cf619f45b84c7d9142214cacc4c7b8ace1c42638c69109fd319e33c85b30db61d1262dc4ff189b11bc2274c0385a6443a5d7c4950b7a16325abd5531a8205e4bb74ae58a164e8a4e4d5a12cd1271e1ea912927e9271607a82ee8f5f023c0b7416b8256152a05dc0bb18f605ac63f876b0ede320463e83d51a3e22cc8ac916915ca0b5c33495972b8a0e545d78357081913762da922a82d705ac638917d18b631ec05d84dd18fa159c3b6949f19022ebc1ea85b529ce517226ecc7b02d631c48be8c5b0cf614cc39380bb138e272437586c90ee216e4bc2858d189a192c32b850d2b3a2b9426e9791175d13761d2945d113e4934601416b82d6169c633416b81761374640876d18fa05ac626930918cd05ae05d84dd19021db463e89c5111a1ebc43a88030d9231ec32e816b175e4c6ca098c0282d7226493788a10f9602ec3b68c7d0ae231ec4e389c9025e319c29686d52f5e1b1435e853716ae0e541db8ae505ae05ac8e6809b030e470c0ae850b0b0a18ec35051cd84be07248a551c3830e13240ae853d2f7e175a0b5c395035a172c2e98181082251bc0b54b57825e0cd4198961b044e))))) (q (q (q (ReplayFast.packedGroup 6 0x395e0bf85449ca70bd41cf831682370ed405d400d801a046a6ccc0f52cb5343e32e921a9a1b19948b64d03a0d6404412c8dbc99a319b431085ea99070b2c16b892297130e6c39a432986520d8a53dc6e50eda533a4e1c52d285126de33186c90c2253bc98f41ef936e07bc02e804f0092018c53d94b10ede26fc5c489c313752e263b78b8894f726dc0f7804f009229ec4dd85010b9a2e262bc8a7f8c8e556a53dc9b700c626fc0f7805d009e01242688a7b2552270e93085291386168c61d4a7b936e26fc4e98a7f0ab61dac4ef900f115a2134acb912f077625024dbcc830092013c0f789b7171226ec4ed855b137e33444e185a30ace274c53d8cf7a206395c26b90f899a307bc9bf89b69907012402781ef136e2e244dd8c830b6226fa641c5cd03de012c7ae4b898a3a14024dbc1ef009e01240258b8913be26dc4dd85010b9a3d744dd917d138616944df49b7939e26dc02e806309a214a428681ef0096320c7a44b8993b6273c4db805d00c6156c53e80bb171233444dd85290a1a33dc3b689d30d924d6c4df4cf7809e0124674ce5309b643ca668ca7d0176273c4db81ef009e01242ad8501092a17344e192ed0b2e274c657c6c923992e2653e80bb139e26dc0f7805d009e0134024806100c62e244dd8501092a17344e1859722212e26268850d0a5243bc81b91090be61db45c44c838b5e26fa61dd10921f6135c72c4bef888a16c487d4b898c5a441a24ac4952fdd2c8e24094c494ff1b4436989df14fa02ea3a6c6852f5107be2d0855b0b82170c0f789bb0e9a270c2dc89df137e159c4e98a7f0d0a1b6c3648745115a2134378860f009e012c9b789b716464cd405d4b23809e013402495bd139e242428695868e9b07bc4dd874d0b8616842b389d30ab626fc53d8a7fa47e276a53dc52d0b2e26dc53d89df14fa02ec22286812636447253ec68b0dd25ab253dc6c90daa1a1496a8a79915a213498d86f083df1d342e185c50b82007400d85b7138605bc2b381ef01760124030806313a6273c3168611262e3fda0f7c04f00921a3428181ef0c9626dc2bc859713b51d362e185c50b82168402780490ab629e44dd85b70b7626fc4e189df0a5a1d3405d868d2d5a140c373864b13a615e489c89da94f31704027804900963cf47a384d71bc91d3636f85a1003a006c02585b70b7605bc4ef8ed10cfe29e43a688ad10625c8a53cc1931d692196364865d0cf21b444328a7907ee0fe4a5c4a7990ca1b2432e86790da2347cae89411115d219632e86c92f7e45b208ec2d3023a5b723f1c7e306391f4e332976e890f36646d1822103f90ebe50c8a17005d0bee1d782fb02da121cb4f87738b6616d465f448799da16c48be8cd4875f0becbf183ae889305b4b4f43af875e112424385b12f1a33aa319c2f90ec1121e1d7816d089216c406183e90b422dd45198a35242618cc02d876d090d18ce364834f06460ec458644878dca1d8432792448893030c1f485a116d6286450b863302da459c909934319a60ec45e58b010d9a5f721d7c2fb0b42495a17dcc690b6245f462e42f98c9e3502152d53523390a8e2a78f5c853b013caba41478cae1934b9d410f8e7657b4152405b98762c8c67b81470b5a1d0c1f286dd00b633449c78485115a22ac3f49217021e320c674852d0b0a05749bc93ed17dd043e0a386dd07ca2c8c67b816305ee0de4674405b99d2051c36e83e5164633dc2d6805b1712043c0ae8163190609349a18bef05e60d1c19f87e9115a2192087cb2319ee14b40a383e50b5a043c0d597c70f6a18ecac8410f964633dc296814707ca16b405c810f0b0a2124458886483df122c28e8502821f016c5c48695164633dc29681470dba16b423f863b0906461465788ad0a3a20c4958405b964633dc29684d1028e1b741f285ad14fa29e434383e7115a22ac4588831242e1ecc942855908b60a740f981ef021e564c2c281ab01aa050c243844900b5043e0a382910e860fcc5918cf702c6320c0ae814707ca043c7b8429d828e1b745918cf70b5a0f9c45687e907ca1d0c53e8a79221a0d0c64182f317de5ebc1f286dd0b5a0f9c45687e906860bec17c852d10620d049278559250a116c45887b31156485c34395930b0a06ac06a8643090e12248e88773042e1de20a3cd0f164633dc8b78c8319d2169c61d9387028e0f345c483e9053a16ec7bd911b1e650a765918cf70b4e0a741f4824d19a20a8c35f87511faa0e4a151cb2319ee169c61d83e90d260f3429697eb108a1fa4418855908761114681860d03d64b1cb728bee853b0fa45918cf70a5a46d4a00877b0b7605746818cd1090a111491e8584828f343c8b78c8318760f445918cf719d2169c2968a7d14f24e1c0a38bef06ca0bcc1a3833f0fd61f9c3f687d5242e1ecc41a92850ab2116c21d83af0fa606a40d781b10ac620f43c081ef059e0a8c31e829c8fa72c8c67b8ce90b4e064405f8cd10b763c4ca078fc6875f2c8c67b85a70a5a16140d5847f090a02e466886910b7614220a3c29114fe29ec17f81471a06466c29b853525064d0c1d6812f02d20cd40ef95da828f4e1c1e88ce9164633dc0f986832c1e33440a397f12efe34320a3c1f30be20bfc674938707a20a445918cf70b4e1a442dd87d3195e0ebc0a38eed232a1f0419743af872a0ebc99f8d0ca2df30ec1e38b2319ee) (ReplayFast.packedGroup 6 0x138c259825906260c5441093bd11e90a56032806b00ce127c29480150eea032c01e80bf1c1907fe286865f00ca01ac033849f0a52005c01d803d007e1c5c36681ff0e621cbc14a84b120160c4c74b4295807600e401e8d6f06263652149c039007e391c2588d6a83ff143432f8689090201940358067093e14a447e80150eea032c00c80691142226441288530d421a6c307829509c2347421d92250c0a0a4c0ff8e16852b143432f8775003201a414a8299244a07f469949318d9a5cf2033c06711fb129c544977d15361dd4498801728ba2284429965b2b31019e4a288fd00ce24dc3ba82d3124d251600b86cb11fa019cbbe8775003201a41698357125a517444f884d2d46247c0fe89012d265a0a47ec06705921dd401c803d128a320c474828511fa005cbbe8a830eea248c01c803d27a6196c3318289028e27da4a2c77512460f2c4ce48fd8762273208ec1971d81019ebbe88fd15061dd4496806500d20bb4348801700ce00ec01c8015007a00fc06383d10b7624dcb21836d151e28141ab865f20923fec74090471b36386c18984ad0332047247ec8fd126f1b943b6925c91fb005c1d286cd0e2e1dd4032806905da019c1b688fd00b6248c1ab8d3522fa267452783cb081a28cc402852d27b123f600b83a50d9a1dd4a2e889f114a21348ac88fd124e0d5cb51840d123e0f04a9248fd802e268c1e892d2802f25a43ba88fd05a6019403482ed094e25fc00a80c7002e24dc4a680bf1c4e1d6471285b112a524de00a877500ca031c253897f0d2216ecb21894512b624dc961495b92a65df44bb84a712fe1db44b7917d12b6169c98440178eea23f41e8806512d20b4c03482ed00ce005c0988ef4926f25a43ba88fd094e25fc00c806900d61ba437281ff12c625bc3169315126d097682a8d9f04ba3ffa4fec77519060b4c464429f847a0a7a4f3c775047a08e44644915a1ba391c72484d51c89129ebbe89151506279c1698915094e264c47a44a793fa245454189e70d0e1c643ba8065007200fc0348255046a198417490611b3e34fc51590fb10ea2814253836694731dd4032806905d928ae01e803f2db617b432d95ea93fb1d0c971877093cf1dd448a977d12590f7e1cd83df219d245601e914b007e245497194190cf200f44fe86c92c9a279a48ac9152832197433c803b007e564451592bb14725f841ca85490d8a5c2ca2e895a94731b249718a549457564401d803f1456165c71487350d921b341ca8a3912a64adcb854919828a203248ad2e31132449ca0c86790eea564448c92bb122a5c3451c49199132449c3ba89192e1a2952a0cca330eea248c34394192576564452752b78d8a4ada867c23d219d506601e92dba29627da933c3a526cd3206429977294b70f3c16b92672bed28fe933926293db19e434e49b18cf2482a4c9c03d007e267a4c6c679241647f4afb4775a5c626c496d89ed2cb61dd436489930b2e38a44e1889f109a56fc4c64993a5b61dd4364960f13264d1a3bad5912c1e5df44d88a5b0eea32044eb477593625df4ac88a5b147e1694b2d92db0da226a43ba83cf12ee1d24a0c94129327596cac889b125b61b4401d803f113e213437886f30ab60d142a386c528b2264ab07d77d25b626c401e803f0bda17bc307866d11d2219447a52db93da26c401d803f14725df4547854900b614cc33c8a552577120c2cb936293db00f44f6914b13f927b64d8803d007e43ecbbe85ed140a183c4fb86c90cf2279e368803b007e152c2a4855b13ce14cc37897a513d943ee01e914a9e7b0d2417983168eeb0bfc3ba4a95879e29861a7840c94171b2418983111e7926c601e92db1362452c50549b1aefa4b6c01d803f13624aec53049b1ac1e4b6c9718a9515361b24b2d8e29113e213487d86d7136143ee01d803f0de21bcc2ad83450a8e1b1487d560fa5b64b8c54a8a9b0d92596cac88a611c52227c426960eacb700f401f964d8c1e17b2b07d2db25c62a54a0989b0aa070b24a8155ed8cb65b6aac8c03b007e4aeaabac65d0e69556e0cf8ed2934756444b7834713454b6e01f80390076152c349955b25b61d842e880172aea00540c392bb02dd56461a78357126d561e01d803f259e516296dc017007600fc2a585c52aea00542dc816f25b555d601d803f0a96556c89085c32785556e01d803f2ab31af42a45543a97e2112a81c6730511264e4c9895b06922952a73c357214950a62e6854aa823393437c538784860bba9adc3e105ea0e7cb79529d809a012432b864f058d1eae2d985b5141d09a6abc84d72539072e0e587ab04d14c7e1ea83c716bd43860c38189050602da86fc53f0d8d437686e90e109ae437a86ec4db09b243721bcc6dd05ee0de298bc2af018d00363c987a500194af622c8780a56711743c0516f81d645ba958d5430f0d0036006809ea4c303fc3c652458eb259f4a20523d810e023c0c651b3845e46ca918c7970139484e5d48bcf07422af28ffc67f2a0505260a4885ea3f732a40b18c52a3a301fc06e809ca39b0b041f5516f855e4bd28b3c4af014944e61e78b40a23b19e433f8b1ea20f012402682c6a2071a748ff97e0a1f751644bf50f980ea556281bc07500ee0d8a808c1590ace0daa194c15106513fde0ac870906d53f561159624969b0f345a64f71872e32327a3c3a507362eda79ed7c10de5)) (q (ReplayFast.packedGroup 6 0x3a0600a95de9cb70054aed4e59802a4812729c0152529048e00a81229c930054acf4e47802a497a0b3c01502cd391600a95009c2f00549414e0d802a46426e4c0152941366e00a940a9b2b00548dd4d6f802a4c0a69fc01525591df600a877c8ca700543294d3b802a48e269cc01524210bae00a82ea9a6b00548d64d33802a468a68ec015231d00be00a802e80f3005403c4d0d90c22bca666ca5f1486288c4308a72990736b412c90049353504c4d4888a98fb1af4360973296e30eac17f8725025e258cbaf91710a8a1b1c38182272ad92a6ebc297e0951f37ac0cb8ed680a300cc028497f808e25fa3c1c3e30f05003606d800c9513168c7da47d38e2e1f4a541c0352519115e0238456895314342544a718e4a4e72533c6cd1ca529863a8924494ab193c9624a4f8b4e40ea51cc6c923850f5e1eb97369217066c485431585fe0c5204cc497013128ce1d38d0c8b7b03ac98b4209841255da24ac5bd092928ae33c8b70944316c48ee4a1787ba506a502c71d2bc927f601296d093ef1b6cb9149e78812414a322c71b0c89275e17a9774939b1c5cb5849b58cc2535a4d4c6cb29990cae1db832a83c30edc0f049a38da257424cec3cf2bc1264e01b95468033005423e822d2535004625695ab0f2a027c0028011003125fe07192bc92ef25dc7ec8ff50346382a4bbc97721b2065c72c497783360664721496f9fa60ffc8404969a2ca450c17a94990c6e0dc24b1c0152baa0eac097816922e2076c175495b8cda10e48a581c903ba0c74b5980ad802a10e429b82eb242202b426642498db60922419c52d0ab24ee4412883292a706446f2494d8c8e192c281494593b62a443a389ac925b065c7664927a3d245a40f449238cd2571248fc14302821bd2488cf3f09ae3d22485c049009624160cb8de69203147499785012b6651ba47ec015016201e48d981b32f8923d608694ed25e9072e0dc81ca80cb0054027844b24720192413c82710f923a612d91d091a70054ab0445788ba0a6a214c0312561106620c84570851232620c955490d30d5c090485d80e201bc31647c98daa19ec222861109bf17d442e84de8eeb005435e870d199a08bc9c0472f8a664ddcaa94129825206cc0c3469fae62554a259c67b10a620942869352867b21343f486d70692504c19e860f2cdd12a6240867b09bd129e00a86c3242a21a2243c23907325a7218ac3ab065d0c4e1748fd907fa3f2a174c4092f410a6e01a9402852b0c0c19a4099849e031404c4293a4de45e48c34069802a01e492f822d0e1d019e7e18e0109ae3f02032c44b28a2113c2fd8504807f107cab5403d802a012c957403b802a04bc19894a30d8a46ea00cc037095a117c9af40178c8e19441464015807600543ba803d007e019448289010bda3fb400b80191192249c49192c90c421fe448f88530cee28aa00bc01700ce00ec3ba8065120a0e6c00a803d007e17bc7f6865b0032279c14d916c80cf00ec3ba8065120a0f0c4804065802a00fc03280671fda0062033c3c5002e0e6c11e80152bda0a6c39886ad22a645e44008295081901963ba806500d20bb4149803b002a019c469429b802a2264452917922b20dc420682f1068a516214ac3452b0d0a4e14a83c505250a5601e803f0bda183c87d82350596005c1d3866500761c5c4e689b50cfa28aca7d88750d5245943e487d309521cd2149c017074e0a4c14a8b0713390a5601e803f0bda183c00b86ad0d92454c02d87f90c42229c4ce927f14cd0a4e01e803f0bda183c1658017074e19f451594fb10ea1ab4ba64067876e59ca01dd2cd002900e6450873480331dd464189fd11d1005e00a803b007a4b2cbbe89d7147200e401e8017072a0e6414288f4802f005cbbe89d7135201a43ba801903fa24b42538a9b053e29c4b4180670c422a3a033d77d13ae26a400b8775125a08f48f0917910020f5c5304017aefa1dd449682d315050056b2d8015007a4b6c0338015002e5df401e8147229628120a3cc7d28b9019e3ba806500d20bb400a8067002e5df401c803d125a248c488890b0d9a19eca7d88c90ce6051c14441ff9cb6436c14d9040802b019c3ba80151222285c33e977d1442198c00b803d007e517416988a110a6593434e4015802a1dd4491867b002e5df449686cd0a1a264cace88c8802b00540ff406b89b6418a00ac667046a0a4c24088fd002e5df43ba80150a1a2a0c38b83a91a5a228445292e722b2299c949862707821db402d83571906103200ac0650eea01a44c982e900d6019c24f8529002a032c00b803906260a5412c84871ad50c4e333823500ca1dd4034899305d21a24240806b00ce127c29480172efa00ec01e8d3b1d063ff469c831506260d9c8c0887511421a843988a82852701943ba806913260ba4344848100d6019c24f8529002e00ec01e803f0b421a7c149848703fe08d41658d3b20ba3a0c7fe8d390626460445084b283ff264cbbe88e903fe23d234fc8fd002e5df42868a8311d21b341d485b914665a6452744b3807a01940358067093e14a47fe801700763a0c18a8d391a765df401f84b309620d9c43a87371506593434f44878eea00ec01c8019007a35bc6ca8d9d06220a64243429380ca1dd4034899305d21a24240806b00ce127c29480150196005cbbe803b007200f401f8e471ad638346e482931c42) (q (ReplayFast.packedGroup 6 0x239a25bc567293e1f8c1ca839b074a12da3f1c76d0ace527c8be873712a2252c4be893526de16cc9c78445128622bc41284a88e6f197401a86cd28ba227c3ef943725d226ba196c567065a0b544ac83a50d9a00d4526945d113e1f7ca1b8990865b1c5c08d85df006a14ac51486df065a256436683a510f62642196c8bd006200d4019832d1ffa27ac46f8663074e1cdc4e0823904ce1f1c8bc92c913211cde09785372ebe0eb497e8e648e5f1cbc8bf473387360f248f888ab2286459439986ad22a112e6aee9040896f22d472c893c886b0f14b42432d825e00c401b80330872452c2a48d6d03be02ac17542638246098c476866502360cb45298a370b4e10d43f189fa886b4cf42508a1b0c1e2182196c12304c623b41d38665023645f42998a1b065a1b64974971d0d5a1b34455896d22865c3c24389d0865b45f450d812304c623b41d38727023600d40198a930b7228dcaee9553088a16c4229816d216e403474c832d077d098e46181230236098c549843514a616e47e095dd13a20e6c51b917d1436114c0188035088a16c485b900d04fa36da21ac123086a27ec33980b5118610e481d80752c3110d64618031006e198c2cb84830972206c4508ffd12da1b341d2873684c71b641318a53118610d41cd83a513a22dc44b64435886a286ca1689fb0073198c2cb80390f9910d64619129243a22ac4fd8ffd10ce25b44e883c912d1098e33f86d911863f044e8839b079247c4455914322ca25a489e896d02ba4d74b4f860f143627c451b412384c65ed48b488ed02465dfc54941238cd245acae28395076a25b409189d084c72a342b38a8d023600c401a84b7126e2a648be8a59086a23cc51e85a50a5a2a0416b86611a7a22bc45587cb242e097c1318399074608cc32189d52b8625d2462c6bd05a910d651e84b7126e2a6408d8a8122fa296433f88c50bbe169429692d5115e22ac4299217267a19b450184830cbe16140ae8ffd143e183c2f581dd03c62924495976913aa0ec49a48e0d2d6e10d42a24a4982ba231434a8a1302c62752509d349142646ba50fc15d118a58cc495869502c627541d89349235e204c509c3071a7527361e79232896f287c4e68a3d134e128495c8a031532284c457881b096e2a02509c3cf2e8d12de01880370902197c28684b6939b183c54089cd134d27c68929209201d273650f811b079a265c49589cd153250742228a3c939b1db49968a3d0b72218452c4997879a0b4c8aa47e18b664d843f049618b72247617c8a7a91c75d54ad748bf888a490a3f1d27323921f323f0c5b323091f3601880370906165c25c42cd806a00cc1cf9726824708e417a8031006a00ccb9283c90ff21fdc3e587df04ce0c74353943a8237048c5379597024629bc08d83bb12c1046e0918a6f02361b2cbda8a6a82370e540918a6f006a00cc166831d05ea046a166c395024629bc01a87e10f9645a41da88e3017608e44da8a648247048c4718665059a284c0188035117e228444c87cb224e273452487cd04ce1f8c11c82350d4e1b3405d891d22522584b728a748f9b048c3e647e3939a292445f88a10f96048c4718665059a284c018803504ce08e411a80bb123a265c3f196e5243629d24cbc8bf006a227c3ef803312c20c741798996939b22fc44f87df11421f2c09188e30cca00c401a8533208e099c11c80bb2e1e25844cb86cd286d22fe09188e30cca34b44b088bf1492527c82387310d92159c53548bf8246238c6968961025e199445f80bb07421cd439885970d9227c4535843925c122fe09188e31a5a258443687e3875a04bc09188e3006e00cc2cb89f1074e10e47474123917e048c05d87e3074a2dc44b047e38fc627c409180bb117e219a3f1c8bf0fc6048c05d89cd12c21b341668a130cc61cc4450881b20a6165c86749cd848e00c401a83ab26ba079ca538d93045a475a091c2cd14261f8c48e8689073608f41e28fed12c2048c35486ad06e21fe48a689cd13e1048e1cd87e3123a3fb44b083c5047a0b345098689117e4174b63900b11422734091500b917e402a82ec39b1fda258445f91d5114a402e39886630247048c4f84fed873600d401986cd110e0bd4a4847e3806a00cc80580bb07363fb44b086cd05ea1f8c82e4fed848622fc7f6500b917e418c4b083ab05fe425453a900b219f3f04524500b859a284c1d588bf243a402c4f85063806a1b341d2905d113e1f7ca1b8996a0bb0e9436697e114c9415e2dc937ea0a700c401b96628073206c01c42cd94ca4cf44f882cd22fa292240fd31b13d91f361d388e2859b414c05d865d006200d401b8597090612e440b881f103649bc3e688a120ba38a41ca86ab0d9a160c4b0815d05fe57541c888e30466093413182cd1239414e532865d20ae414c8ea88a520b9415e45f839f074225847fe88e2a0a7299432e8031006a414c48e905711c608e413387cb1142417639a8597267a27c282bca650cba00c401b905713e2165c2418735240212e282bd47f0e42492c53a5053a5b2265a823c8bf07520e844b08fb5017541161d2839b174d005600a9056a0830054b64429d802a0a7281dc0152f79402e00a9426915300544544867802a219a7fec01520893fee00a92209fdb0054bc8442f802a10ba29cc0150a713f0600a96a89f6b0054b524e97802a58ba741c0152319) (ReplayFast.packedGroup 6 0xb5c47688ef0f01369e6d385cf0ba23a726d3ce790b9a39fa6a7cfeb1fa2411c7e482d705b610048448f15025e3a2c09d830b02421ea43cb80e11a9e0edc88d8f8923a206446d38e3501ce021ca1780c72b660adc15a9027098a5154022908f213a117c93050479fd61024820ced5203b31f45a382d49b9706446e54fd19fd63f447e4840720fd3f467f58fd0a01704bc43d900aa01b36148e88eb8a01755bc16a4fed8ba20b527f5c12f1fd6503c7364feb9fd60b7416b830b027a100c09087a90f2e503c793818102ea3614a918eb89fd7503c78a4faf8f2a1e9c08f4fab9d321e52408c4ab10213e9e13a96609f3b3e747d382190416409a7d3cf9d202e083c8254f9d841a086c10b901c9e3740a4105904c9df3083c10d8faa9dd33ebc1068fc8853b515405b414d829a0a7274cc21b2d813a3e6ec81831b8939de824909b0d32429a3f0c6db0fc10d4e1a9833e9ccb177c30889a89c9f10c40174e198d920e941ab941122d937066e0819d032637426e0cec70322376a524cdb7149206546f34db9856a4dc26dbcea5149237426dacdd509ae3be26c9c13d0f1935b60bf873e895b35b42568dc1095636d2256c4ad095e43926b6d0e31b7a12c48824c839876136426a8e4e84bb117c008425784ba095c6414c81a8ee41aa5c4c403217d1fce11c839925921fcc4da4b71869e296a5b4c42d005d043e0f985b1088a043a58ac1f31dd12a6621885ec952716ecaa8451782c649bc8bc851722592a361f5877a86f3058c1bc48d38bb217540aa80f711a515fe29685a70afd2a26121873b8cda1962087c0bf0d121cec08787eb0c865e8a543c22504e60bba0dec1bd03d12a06362854294eb023c04a82c294df00cca27454788964cec29a854694d752349cb424985ea0e5c36682488eeb1dd42a24a65a98a1a644f84a598d1e58c2529d24f081e050c2aa49af8b5626ba524c1912ab5287e0128a1e948b04f40a08e5e947b0bd417b8ba48e571cac325955e946f2e5417b8ba6945303ac03c4a2589161a342814a1f80460c2250dc04d044601e2504c6790d0e2aba501c60f190127ee33e867b0cee2da2290c5230a4201e24fac64b0c8e0124027850893d73df47ce86991f4927862228a8893bb1934323910693a32bbc57a912515e1272e7df8fa7062239da4e0c02b005a0c224dccb1515560f5c56949af82c63ada4cdcc0b05e62eda4c8c2b50c921962394c6350d561ca42be49898d9a0e7ca7c49858932126c017497da2363cda4b4c6dd27d9259e7a6940f1fd5252ea078f369257033c066802500de07f23e0c2910be207cc3e08e19019e0334011806d02623bc2487d4f51ebd23f67ae94f5215123e69eb87e686e30bd41cb837091e7126482048b5916a0b52473d4c3108d237eaca9504918f01b41b14883879a0bcc38d852d11061f9c9f648bda25e4e6c9fd454d8daa476c42693cf0bea153437844a38cf208e416b83c90732457425b943d10e6128a45dc3cf0dba0e6c17b899d287622e644c8b88916f08a411783328ccf199c8f648b5875a383243ec0a9031921eebb0854480a30f248f8914527f5002e122958e801308ac1138284800f002c0048007000a0144a254857806203743c0481d8cbe214c2518854902f037cab147cd873e25a21bac2392ece1fe41ba47c585ae0b2c5b147778232151239bce472d111cbe35b8372896f08e433c82d72e2a5842217c4831c52165ca7f43ab847a0e6c33e82d30cba5a1c3fc88a122a60b3635697e084c7550405b4209808a1ddc10441238756575412382ff278219b40f3965e82371c6c47c4039898202ac21740018246098c00082cc8007165c9f74001823600040014037879e030a001c03913ea159c21c84a10cd6543c2a58629118204ac03c80b12075000608d80390ace00043e3889928ba00dc01a8003116a250c46684390cd6452c223c1dd015a150a001c003076e52a446b4037872a0e9c1cd8003116a250c46688671279000e16a812f0d8a152c9e0843911ad000608d91270072000495c84a1141257dc4c2400190ae159c01c860f0c5618a400080030eda016425b927f006e111c4f2403780b224dc3b68567006e44944f0890f08724bac2a589b924da0ca41cd8f1a896f016449b876d0c5218ac3078567096e44944c444b7930a111e0188037087236d445d88fc8003449c33b95f7000101662b3876d00af1b94388400394124cf452291251449000642b91270006000402c80570db244a496a9701112a220422387c503e900d6018803505ae097a01cc0390cee198c3e688170b2e206c450973d090649bc355857d0b5a168440e887d096e29143b6893725724cb430796330d36143448744b78cc61f3440b926f2b9500e601c83a7074a23044b38ffd11cd0cb62398528859b098c2b3812302360cb48be8533293e4dac226854524da12dc39785a10b720b3433b865d0e6e254452286cd074a5f5239bc737266a252a39bc3a50e6d0b362b3949f059a259a3f1c22706c50b3625b872f0b72168436687e3059a1f6c8938d3d150d1cbe2b3872e8fc71f8c1d286cd116e231ca4a92e90cc622e23f1c567096e14cc2a2917d00621f8c4ee8a45144a396422281831b711f8e33f86d9074a1b3401a83d523e222b43ef9437133512de2b3949f0eda12dc54388c112ce1b6433f83d50d9a4d6cb7d89cb1f82)))) (q (q (ReplayFast.packedGroup 6 0x35c29b85dd0bae001c07b8085026239b418584eb0f521eec76a82d7080206dc8189417200d06de3ac83ee810b04bc00380d70bae177416a86c5066a0eec0bd80f70a6e527c185804d1a6a029c07382eb036e04c429284eb0f521eec76a860305ae13440e88dcb1c1e02147b6460385ae10042df81d10eb2401a292cd831cf903de1b0814b0ee229843ac8a6f1da9035e06b85cf0c06035c16a812f28e2152c07b800702aa14dc098818106420c9c18585d30b9239bc53f87a90f2e0b742398d352a8a14dc0988d870a4a01242f5864d038e0bac03d947c94ff048409f8f528a4b12841968a7f0bd513ae090813f1ea10b665248eb883a7010c6ef40d78a4a001c3018327076e04bc18585230a3a035c2e6815905b239bc76b813b02420b5c16d87a90f76074c77142d9a69e04c40c38023016d035e292917d000e180c19383ad025e0c2c16a853725fa035c0c382d91b7e13ac6a781210f521eec76a82191ae23af412c81d289d703846e342d98a6e1eba06bc0070a4a148c16a853725fa180c193812f0a3a13441db8395061605ec05b942f00f6362c6e58d4f02421ea43dd8ed5043213ac06b82d903a637f2275cda909d636da6e5c0e10276048416b82d305b61e8c3d4879b0f7603040e98dd29b17362c73f8e710b8e29226c5ce8f032239726c1cdcb1ce5149600385251b16360c29280070c060c9c1d6812f0616527c16a854b0a6e4cec19680d101da03cc0c38dbf1b8e353c09087a91daa36a66a78033043236a26e3c13b02420b5c16d87a902de1e5c3dd807b03a602746b94dbf9cbe36ec2e38e6e9b7739ac0cc8dc49b0714940038d831b1711e42b396470a51360e0a58d7daa320b52292c007025e0c2c24f85251b06061c9a78d8b0b9a368c7378ed701c204ec6be812105ae1ea46e187972789368e99d844b084310842a44d8b800e14940978d83030e4d3c24f8603075a0eec185949f28e20b542a585470d8214dc25f8d8b05ba00cc6d182191afa353c09087a91b530ba47654d7d843200cc09d812105ae1ea43cb82e9278a35f26d1ced50276048416b87a90f2e4f146c24d8b8a4e397c6d18e6f1b161dc26d1c5250a4e0d7c1b08d91aa9205ba6c5d3311b7e35242008dc69b07149429380070c060c84193812f015613042a585490b9a05642e086bd1a6a360c02480cb2d4e0baa6c1c3ad12ee5e0c1f74d6183323d6a6a9ce49005e06ec19a407d80fa06646c14d4f827e3b3a6a4c1971ccd2e260cb8f3494df370475581971bf1180e09780070c06174c0aa85cf28e20b5438686c50c2b185419a48cb85ae0b4c465483d81ee05542e7812f05aa152c3628473066a089c9ae8613aa921e22301c0070c0612c40ac812f0312217c76b84071e51180e2e684b1825e063c0c4808905aa152c36293c10f110c961fc8fbc85d3011c9594007907a353c34c82e92132427c6a480071fda1af45358f0c800f04bc6a78699107a3a246a4909f04320b241858fc31ac204ec09087a30f521e443cb87bb05ae0b4c20390791712368c00393c5013a29bc258800f08d21174309908d10de07dc84b90910a7a400c81292410c060c925c4c3bb025e05ec7c18191032a38bc73b8a610b861dc4a38871285d304bc41e82e90ba6173c6a9947114d63c5a174c83d1a9e0864097830b1b22061c6dd8b891f963a346d4813b02421e8c3d487910f2e0b5c16982e9000e0274537800f00fa184c0fb8e37205203b4ab84b89907a353c6c88dbb025e061c5c483b707760864baf830b0b9a171ca4f947105aa152c38986c10d8a1dc419985e705ae362c73a8e791f8a001609f8469024229bc3d48005246139e6003813b14de11a430c90a1161e169c58c4e759cea10046df8e869b17362c2008da11b7f1d5c4e44dbb81c203746c54d9197120edc0bd8d8f1f963e2c0c88e37285e1474a204d8f876e0eec09785cd28e20b5436086c51d160cca5c4c12f1cf2063a42bc699059236f485f88e913d520f642b883d027a0c2c09087a90f2e353c34c82c91b2236fc6dd8dbd01ba2e240ba8d8f13d52e2634c8b889b7704f418581210f5a20fcab987a90f2e1a647f685d10d8a36ec9df80dd02ea363c7cd4dbf9a9e20f442b8d910d3206049df86c51fda2e226c8c13d061604843d6883f2ae61ea43cb85d30b9e0b5436293bf030205d46df8f9f01ba363e16b952290af20f409e830b02421eb43ff883f0812353c34c812f2ae6215c7f1919f1fca15a42e18fe71b1e36440c3869910be3b326c8c3b702f63d942ba8599093e50bc0cf8e049b1f1a642018fce90af20f409e830b02421eb441f8d4f2ae61ea43cb84090d3204bc73d885705aa363c36280dd0666077c16b809d00f601f417580491c0d215e09e81210f521e5c10c85cd1b22037416b809d00f6001403e88571c1611741478fe09cf70c2c09087ad0ffe08640978e7907760edc0bd8e7b0d821b1435e83331d163fcc7f78f690b8214f407f8fe71fbe15d42318599093e50bc02a8e0b01ae1e32745c0f30b9a152c38984c10bce1dc4196869104c539ee09782d50a9217342e084c11fea3da4a17819f1c1539e609793bf03121b14044854926ba1e226d3c303025e152425f95a11b2920f62048d4f0d3204bc6d3947105aa1c4c36293bf076e39e416e883c9cf3369c73d8e9f0ba63a6a41ec219028a11a43779573107a) (q (ReplayFast.packedGroup 6 0x56846be81868bfb04bc2a485e10bfa061c53780872e6917f60478a750bfa0af2003c005025e001c19940a58bca02941994d7d84c65504094c05d1c91029609480a5227504a634781289aa72bac3188ad8963b560c3648afd163a4cfc5894d0395f214345814a6f8d7e1b0c31684310d1e25fcaa08e48935f0964a17432185920c824bfc68f2d5923a6002812f000e0cda42bcb8d05ae0b4c4328ab0885f0fb41894321a60a101c2018fca814b018405241298d7e5ab4052c4311c9100f6002803d045e3fdc0978005007a1c1c42b83bb0ee20c8419383ad076e08bc052949f05aa152ca38852b08ee44ec8a585e111d24c2c2178129030e06d40a6442f82ba0b5c1698ab1154a2aac364842e91d31a2c53e812f0e4259d44e482eb0252061c464c1b52a91215e052812f0e0a115400247a78e421a2cad08e5a8e0b17440c7403d807a0edc1dd82c9000a044438285c3014a04bc2e881870f4e4c2c2ad975f05ae0b4c5588aa32f322a823d3c12f07761dc4390975f0d261e9c36286bd0a660ccc2f189c88f4f0eec3b88693025e1c84baf80070a920ccc35f83010bc227247408d410cae4bea301c6c505a90a561279321058103de09780f6814b00140528707045e0a541dd87711fee13ae390812f076e08bc2a5913b0d1652a42f0964704c50a5600280a50592079e097845528ce0a5400381e703be1af42e685d122c20224175805d2d5a35bc3278552852b04bc19a829522961afc36283010a923fb42188189011200bc02e96ad2b4635ba22ac12f05aa152c12dc6c50bca0cd2052c005014a003c1dd83b702f6044423e87050ee2170c2b4825b0452001c316814d0a6a14dc0ef8a7d014e00ba12dd75f025e0ccc36283030602152412d805d014e393a12dc303026204bc362854906021afcaa987210a1600141648a1b029a018412c942f016e009c04585e100ca098c280869305ae0b4ca348aa7135e2a8a12cc3030d8a02ac6ca414d8c5a29f403c4111825e001407bc2d50a961b1407b40a5800a04bc01e83bb014a0ccc45b80070d8203dc2a5847d0e0a1dc4316868b03be178c53e954105d503de2f28332814b00f40c08005014a1b1416a83030ad204c406bcf0d08123b32052c12f010a1b1419985e5285102162e682d4807b0014007c12f277e0cdc3628007825e17942a44005859204bc185800701ae021400289eb001e00f434c8e9d1b7a03fc06e811f0f521e5c42b9523064e340a01ec30b1b863a8c06e80ff023e1ea43cb952311d2096480a83272191003e06b8005007a1a647a6812f001e0604003804b014a13ac1138111201500f60028f5f01ee0c2c09780d7000a3a8c04282c913d603fc08f87a9101e003c0778181000e012c12d9113007a13ac113956f029a11d487e88c921d100f622a803d044e13ae14a91ca84b7035c002910a81ef00147af8007014a003a002c0f704b6003c003808501ae04bc185818d064e3fb430185d10d3208647348d7f1dba037412c800481ef003c2e8800f000e03dc12d8007001e0554077812f0a96060416a86c5066a089c23582190d32021406b8e691d623d1479c8033027e11a4a3680470f4a5f0a12dc25b001e001c042812f061606341938fed0c06174473684eb0f521e5c8068d8504b23b82301c1552a31096e00785d1000e003c042825b0c0603dc077818102aa04bc16a854b0d8a0cd411387a6921f116487a47a788d6039475c8f5101fe3d04023890e88d7013c23580788c0703dc0978e6c84b7035c003800f1e9603de2e880a582aa35f2042c007001e055406b812f02ea05cc04280a50d32217c7a640a58616370c75180dd2216444c86484af04b602943ca87a7023e3d7c07e8130810b003c2e880f7010a1a64007800702aa04d40b9817501ae0b7410c830b0c0600167a280051afd180e6bf825b1e3d03de0428699001e001c0aa813501ae04bc7344085801e174400380d7001e03dc0428155026a05cc0ba830b09d61ea43cb8602921f0b6ca9f460381ca3c9c6c2825b0c0503de0aa81351e9502160aa812f026a39b2007c0d7001e001c487869929ea3d32007c12f001e061c06b901d010a03dc8208085a03a003c04280070e12056406b812f03120eec1db832706421dc42b285c30e4225fc34c84011e5a1d4ca2985ec92ff1c8416c80e7010e50bc69a80c912025a0c9838525a4825562007c08501ae001c292800f10df3b5407bc6991d99003e00380d7010a03dc292812f12fe1a64070830b031e0c9c537813b02420b5c3d487970f7635fc76e809d001e21ba537c6991cd125fe07080f7010a035c003812f061614947a58e6d0276048416b87a90f2e180e6c291671ead14960ac885e81ef001c06b80f70c061a642928ecc8c074d3c76a41b7844e0cd207bc17b01ae06dc34c80f70a4b4d3c00341b782f6001c9a784071e4d021606b8007025e175c2ee80850d32180c9a78525031e0eb40db460385aa14dc2ee85d71b624bf40dbcecd080206dc796452582f64d3c76680f7880e3c7a042c12f01ae17742eb8007010a063c0c383ad269e3b5420081b71e69021606b82d50a6e14d4097854b28e2001c1858085064e458404480f72a8a4d3c76a8525006613ac09d87a905b6101c85e897f217114962038e9083a3077c17540f7809a354a042c12f0a9610dc16a86c5025e0cd40bd83ad0776) (ReplayFast.packedGroup 6 0x3e09c800f025e152c00285dd08ae061cb12841990be3c0a09cc00f01ee0014097830b223204e48368e8520ea3c0c234812102961eb4986951a80e317743c480872639003e16a8537025e152ca4f80f7000a056c1dd83ad0ee2003c0388419030e1ebc097800501ee152c16a853702b60eec3b8800f00e210640c383ad0d8a1b04a38949f02621dc41b583330bce2724290c757023910660bd84570bae1d64098841888af11cc3094071875a04bc16a85370d8251c4a4f82e72c4a0bbc07586930bae01c407887590b76061c2a389c902de1814326802504020b1a22ac12108ae1ea2007c0f702b60eec3b883ad05aa14dc097949f000a446422a8187001e0d140a5816f011e1484760964b2c8114863ac811d9baa047477a4455a2320eec3b882d50a6e00140bd800f068a052c22a942f09d636dc75381952c8113ae3ac81d088ab44643b8812f0a96001426085d70eb2106653081d19b823a9a0adc2d50d8a04bc0c78189066a02240e8812f00ba12846b740f7800e03dc1db84550e164e3207bc007000a03dc383822f06c21c2c0ad89c5025e0b5429b81310dd60c2c8368e8514fe04fc3d6883f036a158c699845b20cd079e3718a0482b7001c07b80050e0e0d8438582d50a6e04c42ee8fd51e0503de003856701ed029ea97901e807b06cc0da8078801f04bc80e815a800f001c1db84550222003a003c03d045e4ec4275803d03ce0c9c0978521014e001c17380050616178c29e8fbb1d0a3ffc09d81210f521eec40790612a5e106480f85ff20cd178e1d6812f0a42152c2f094a91b1513ae097803d09d6148611794672276152a275c03d045e3fdc0f383bb0ee21a2c1d680a70a661af4360803d025e152c27581870bc22722283c6a50c5e1a8a0f3c00705ce00f40978005031e06240f3934f1e05029e01e822f2f9d00f6003812f000a0c2c00783bb05ce00f436086c50d7a14d429b88b7066617942a5847d0c5a178c0ef80a7000a1744212ca6b1e05029e2128771209a3a14830813d02421ea4407841920ce013c2fd80a6884b29f434580a790ae00ba01ec425025e15242f28333060600f40398131000e029a212c12f0a9217941998303007a01cc098806106021b0c16a8007001e0b9c1dd83952ebe183c00287711fda170c00a84250bc210c421c8e490a0e061cad086750d221d5c25a8ef48a0f0eec3b886c305ce0e540bd8d7d285e19d434887570a0e12d6b33842f096a11da283d0591ef2067c70e44b587960f14603447796da2ddc5bf8861170910be32e86c922051096baf83eb2525093e8268fbb07fe416a01ec12f0a921794199830106060b54003800f0ad200f41818131014f0b9c052c0051e0500f6097854910f610c42f0862d07761dc47f6814d1cb61e9c0538186800f04bc003847d007a1b1445b862d014a55b419940a58d7a25fc09786c5116e11f42f181df11d20bac0ab88c8807b001c088812f0a92001c00280a50036008c01e8fed0032472c781403d825e15242f28333014a5d7c003847d007a088c11685fd23561b0c09785490bc20a5201ec5e5025e0ccc36180a5000e11f431685e10d1e29bc1274007825e0b542a586c508ee179445b862d066617849d88d94800b0014003842f0e1600f41db825b825e0b5436293c0807b096c0038005085e1c2c01e812f0a9611dc21288cb036a1dd2258c2d705a62aaa212c007085e001438582d506c204bc12d854b0a0e11dc362949f045e00f430785e50c420cd41d682c9036a1dd48c982bd07de24dc16b88dd11c2239443088da84b7354c362812f0a42001c002842f0e1604bc2a584b11aa61b04a4f870106c208bc1a2803d2f02096c1ca83ad1b7e4c2c6c288cb084a183c2ee850b1b523a0c33a868b0cba1a6c43b887523b6206416b89d1096a26e45714dbf84b60eb40038005085e1c2c097854b0962354c360949f0e020d84117803d0d2617746d4c4770bc2184c4e4818684b7001c002842f0e1604bc2a5825b1aa514861db93c089630014003842f0e1604bc6a9854b08ee14dca4f8361045e00f42ec85dd09620edc1d68613030e16fc290801b02dd184e07986129aa7001c002842f0e160b52217c42f000a001c11793b1025e152c00280070bc21154a5483ad076e08bc89d8d53007a362a6cac6c52cea23a26c5c12f0a9614cc35e86c10bba591c196868d1392098c0c34d5385aa10be002800702230564a5740078222159c00386c5277e0edc002812f116e1af4088847d0c5a10bc0ab81b500f225fc465442f825e001c3628333000a22dc088847d03be178c31693bf076e1b04baf803d11d2232c1758d53030e10bcaa04d53ab4210be345842e91d31af4360868f12fe0bac42bd541049f56840c340078222159c474803d2f020edc127930b025e001c2a480050bca0ccc35f81112ebe183c2e2978310ad2c7616b82d31561093e4748007030205d409780050a92029404c824f0bca0ccc35f811102ae0edc23e975f007a5e0430782c9036a17142e78a1b2aa65e0c1f782bf0cea51bc1ca8d8b05ae354c32e8865198a2c726c5c2d716562c645948af925762c3a6c2c69127b9360e3bd87630c8e586253ac2d705a62a9a003c00714e935fe1698aa494eb00f4baf83eb0625001e088856711d20014088847d0592001c36183b72ebe04bc2a480a5004e17f48d594ab0bc2))) (q (ReplayFast.packedGroup 6 0x3d0c12c8ee2814b119c22c90fc80fb037c4b3407b801e04bc06989c500f601f4729847308f2152a03ec5d3014901ee00780d3138a01ec002812f061601f40c682d9029235d4730813f0f521e5c6ea82e91df50b66097807b00fa063400780d3138a001438281491e0501f600780d3138a01ec0978005061605d40d981b500fa0b54a3886c114d6398409f87a90f2e35d41af8def1c42388c25782d886bf0d7c77d413f824204fc77e435f8f521e5c174d57b1dfd034e00780d301f604bc00285d30b9e0b54a3886c1084903ee09780fb036d034e03d800f025e001406981390d7e1b1417f82d50e0a1714bc183ef05d2416c83981a31c4d0ba6112822b066d034e03d800f01ee04bc002830b07760eb40ba80d305aa51c436086c5036e29ac6ba82e906be27ac74280ff023e1ea43cb841886bf06dc2e5877103ca17ac19986470c9a08848e6876885d30d7c38940d3801e05d403d80f7025e001418585d10b8a034c17444199c4e41acabd907081a70c2c17382250456087c0db82910d861afc3628a6b0a9255147378d8701a603fc08f87a30f3637aca21819f18750ba64f58e8520d6389c6cf907101fe3ebcabd40d39ede3e2c7cc8fa501a6096216cd579102e388212cc13d08a9034e06980df1be901ee007818101ee01ec41e93bf01f7173c301407b80ca003c07780f7025e06cc07d807b0a9503ee00781b3138a03bc002807d8ba2159403c804b1e0501ee21b8071aa92128405b4065801e05cc0c080f7000a04bc18581390d8a079419b822104563fb44f58e8501fe047c3d487bb00e1003e07b807b025e019403e8187011e056c0079465000a3c0c2b3812f031e061ca3283bb0b861dc407d87531d823bd40cd8f0083af075c06d80e31b39075e6c480df1f6d03ee39080fa82b701840978225036e2a64724407d80ca04bc0c3807d021a01ec039813080fb003c002807d0b9a075c2e0815a83af003c03d806500fa1734097818700de018403b80f705ce087c0db86c30d7e1b1418183010a921704aa282590a52075c158897684b334ec8bd41d78d8a369a03ec12f00ca01ec07b800500fa39bc1858f03011608ac2a3408b811609640eb407d80f6003c00285c300fa08ac14d407d801e170c09784eb001e170c002807d05370a6c760407d80ca003c2e180f706160b9c148807d01163b3412cc0df01b235a20ebcd8d01a63812045c0db01c603546b5406580ca55f403d4065825e01ec032808b285e021c20c817b00de018412c81d7066608840e3864d0caa1944125919c84b30bac2a4811716d1019680e8065000a3c0c032807b083205ec00780050b8604a2032c07b00e604bc0db8303026201ec032841902f6021676b8ebb032237aa032c0f700f601cc20c812f036e1afc18181310d8a0214112806f00ee018412c80b7004e0c0410f817b040e003c18585c300ca16346db82d901c603546f042d9827604843d487bb00660b641748a491ed654bc7b9458d825e12e65248e5c883301bc030812f027209646b74327808600cc6b88ed51da23b0cabd813d1f550a6e6ea81991e01029e77983ff1de901ee097807b031e0eb40c3800f01ee00142b28569014e0124a32807901d63c0c2b28569009201e4075812f030e51942b3818f0776170c3b88ec10e4204bc0c7818701f61d4c77a8ff707fe3bca07dc08f00920eb408a816f0a6612e42c640a78ad2159420c829b01f601e40258f030aca15a407d80790096029c18585c30a423b04025890b07d63bd214dc56906160b9c17780d10a4251947378547064e3b5c02a813b02423d7c3d487971e9a119c14d8d971c2255ec80945479dae0154019813b02423c5c7af87a904361e042338f4c8a430a442e18ff710be13ac03ec07d1ba235c4b298ed1027a04843d487972af63b3203ec03302760484b2987a30f521e6c03e8de11ace37946f484af0436119ca40407d8086358403e8199043603047a4850f0f0113ae6dd8e5e88af050473144198b9a1704b12815b9f76389c0cc907280f7003c808800f0aca15a41b0979f01ee001403d817b263a170c0ad43618092039c03c415b826a04a65248ea680f704bc0c4808900f5029ea108dff1c41022e02489ae80f704bc9df86c50a92128421881291add003e07b8005001e04bca38871306be0d840ad83ad05aa14dc09886eb293e4ae403d808b030e1ebc09883ef0239022e2a5817b01160124073942f086601e2045c3ef03a101ee1d682d50a6e527c097830b05ce589417780eb10b20a442eb80d1030e16fc0b783ef09a201ec04580a71fd2353c09087a30f5a1e6c41f80c10ac6381a053c13b02421e8c3d4879b0f2e03046b38de12ace3792045c12f1cbe04bc6a48dc480e3029c7ff400f825e0b54362800f036e04e4039854b000a022c0388419030d01c60bd807081170b54362800f02720eb41dd8537025e527c07b80050ee2022c0c387af025e001407b800f05aa1b1409c83bb0ee2022c0c381b7075a01cc29b86c10a96527c098816f012a115c11084eb0eae4732275c12f000a0b54362800f036e01cc29b81310239115e3b881b70666179c29095a0811704bc2a5808b14c2021c3c485d681170b54362813902f604bc0db83ad00e601bc29b94710a9604c427585d70f1213046c7808b065a0884a9b8691239906de112822b066504e609781b7277d) (q (ReplayFast.packedGroup 6 0x61c1ca876b252600141df82550cda581c2f582890c1e21743288657012a090c6a084ff01960c2416981d108ee0c3c193c3572ca50c3e5599799165d0c2677a89fb09690aa679a86991e5909ee01f8721000a1d4c13d853f0a82049436385ef133e192c2158d4103160e1c181427b8ed615942b487530eae0f0401f85670e42156c0028705030e05741bf8115077e267ca298005077e19b42f5860f05e20e548a58309048a0a241649607083e0b8c13d840d2c1a0aa433e83ab028e10bc5d942a98cba0744a5292ee84f7201c401885322860dcc0e896332b32197c62941d196ba2d6c598865d1c31039e16b82d3153e2ab45588aa30da622f2032c06504f5035eb308fa7133d01ee014816e807f170c2b3800506ca00fc03d80d701cd04a616b8ac881cf05ec12c817b02ee02d424f80052ca63b447628e5f061e047c09087ad0ffe167c903927905ce11d203dc07b007e035e99e944080f700146db876b0252074412c403f807e01ec2e685690aca0d8410380e708ae05dc0bd9559288254dc8b780d700860aa4204832685533bfc1548ef688af039c2e684571d6206547a440d781ae3bea22bc07b285e039ca208457007e1c8425589e7039512ae0c1828304e2010c27a81c30812398c7548f091e16204478840e788ae039c0bd84aa81cf115c03d803f01ce060c255cec11d86100c76240e78aca15a41b080e7010e4384a87445780f650bc2b2856906c20b84a94407b8aca115c0bd825900f5124ea8a951280f7115c0bd807b2ca63b1423ac4031d8111ce7d98fb1240e583222fc1991b9d115e03d81291b6d115631682292dbd09f66f0892d1e5903ee34885050a02124c227407b800a09f407d807a8897136c84840fb84ee096203dc0f10ace001401f827d0ad20b6413b85cd2b7601ec766844b23ae08b407d444b80f60b64170814d01f509f6b3080890ed6074412c8db68253112c094427b9b823a9201fc439007d06fe19c8ebe81ef21bc760403f88ea14f42a08567000a00fc2e180f7037e4a4c13e84552b7609ec97b85ea88ab0d9422b427d8b8606fc2b385410a7a11d401f80f7015202bc2b4817b04fa0a0c138955300ca0124ad9845514361c843b486590d7e10740e381171a75070e75381951e0106fe2b385410a7a11d401f85c301ee02bc2b48721000a1d4c36381c3031204541c3845f061206fca4481c50bc20a1a22fd5bb04f6107c2f541c3815e095423a827702f609f422a8a1b2a9e070c20481cb9e26065475441c39d4e3bcc7308ed903963b9207bc76b000a0d940e180f71d2e115e0538409080258e207bd42f000a05ec0e89653081203da0e1c0050e421d4c21586c7031235bc0898387011201bc02e936502de45f400a8d410386192c52a960888971024b2940438276115a01fc4750a7a15042b38005008615a42e685c3089602bc22f85e52a9e053401f8ec307fa3b1a01fc0af08ea15a450d82c90a7a150439087570ea61b1c01f818928ae0e1c08a8309038a1cea01fc2550b9a1c8414182710cb2189401f8ecd01ca3b0c72f8ebd1d963afc522831108b22a0a22fc0430b9a21ba22ac27d050617aa225c76b05921c84002942f10de112c42e86e90d16466c949842b03120e1c08a830903860714160930b240e3b12225d42f016e02246db442b8ed60efc212c7210ea60d7e1bd86c680f7081c0a6807a808711d42a08567000a15a43b58ec101e256ec021835f083f08b40a6435f81e20d7a20cc7ff0b3d0d7e6b7827b0bd500461af8d7500223bda1afc45f08ce417a193c4071e090aceadd8541031e0acc0c3430d883e112a181ca1f02dd010e02181d085d3011c0228eea8553117c07184ab2b56117c255948281f7142c7ed8ed101f60aa216cc04d043e01e2154cebd1d7e3b240dc84ab039e1ef4215421586223af2021c72102f609dc173942f077e1a4c15493f7098a4b3a006c00d08ce3b841888f14801b00340218f15042a3b6a021c21304363b82006c033001a0c447888dd71aee55ec02192aa8567089413981e905ce0efca89824b0d260dfc163400d806635cc6e98edf095e010c0068786855b142c04583271ba10966b2b965081f73af4761830d1d8901ee103807b01f5074613b82e72f3e0efc349821f049a0fa416341b7951e3cda09fc0332a41047e09e813b1d8503ee77c8ee881ef07443ac812881a70124514407daa9202da03dc04d00f101c634989c880cb370475581971b9d001607b935d0009003e7dd9055080a4132002c065001e01ec024812f000a01c416a854b28e21b0423985d3007a29ac07d8f0280e301942e7800e80cb034c097854b00fa003c03d80e9009206cc0328071086e01e2038c12f05aa1b04a388a6b0d8a0014185813902ea35d4730813f0f521e5c0db8ea72ac63bec2578efe80cb034c097854b001e01ec07480f7285e0194219807081a7003c03d80e90092055c069856500f1034e03e807b0092003c002812f00ca17442e28d9f01a648f40c681391c920c0c17f95dd02dd034e097800501ee01f4742800f061605d44f580ff023e1ea43cb80d2836f037c77d415ba35656941f540d3a0d65594838407d801e01ec07481ad01ee04bc18582e705de0ab41598065044a06dc11586bf0d8a056c30382d50a92503c062844d0ba2361c03e80d31cdd0296052910b08ba43ca069cf5f1e2e) (ReplayFast.packedGroup 6 0x5e0c1df8b4706ca1af4121887b25f600f40da8331056e483c13682308a7f503400680070c4e10942b385cf000a156ca0783318bfa180c7818f4d190612bc34c8697192e2ee470c8c9486231854198430381da14a2135c00d000e176a09ec26b0a2a144c85290131d4240f409e831084d72ee4a738c948403320c53a41c38cba566cbf04113895a095c18141078276050474640d789b6394204bca491d7502262b7856d0bfd010e0e18ec0800f16ec0038043020e003404486bb0b721ebc0bc81f8811316e4044875d0e090226021853f0a82159c003800d0e421b1c2b28d83070e044a021c201008616eca2040438ace010c10080890df21ba405a80050b76170425a4089801a001c2b3804308fa080404487210e9e598497b826b0ef61a2c374873b0b16025c06b838728a51d3e2b3800d000e171410080890e9e02dc0bd9647001d1d3e2b3804308fa17140038201001a05ec0578569029a08bc007470b9c920cd21d5c365001d010e006800704021c142b4817b0b8217142b39465000a44043a5804284035dfc003870b04021d7c3ae85b90b8a063c39080050e820efa100c00d0ef617140c785bb0b721c2c0038005077e1c1499893330d761ebc1d5806f0d260afc01482008e8319b44e4470b8b8a16ec2b3800728ca00340c7837f075a1c1499893332a3e0c4c781430988fa18b416380610446071c18447058b8a00340039465036d0c0e57a8aef1a1a2bc2089c113000a0c0a087c3e3021d1c0693680648df311f43168229229507060e081fc8def04f478b46a38d460622361c0e513251b0634c90da8d4b15040c184c88d47061c05a83be8c27191cbb546019c26135c80d43399e6e3bc419c8f1689273b346f081911d61001e00385c50b76159c0c4818b000a124a20fc0f1083d124e9368493001a51049368365008501a607891d700c201a22ffc06900c20bb22c6c2af2501010e78b8ed7080a5f62007c321001d001e00385ff0ace003439085410a7e1594097858d25ee5dfc3748043133e13ca2c6c5ff000e04bc2a0800d247e5454279c2e728020efa069c6011dad001e006923f0b7617fc2b3800d01a611f42a0853f000e184c279806f04520334a00899f077d13ce2dd87210c5a1dec345919b0b1a36e41bd84f30ceb1cec1df4613801a17142ff926d0109034e2ff812f0a7e150400685c10b8a49b439080d30eba1b1c1bd9515077d180e6cf8dc30d3236f2300cebb03263cda2c6c77b0dd2466c306837b056e53dca8b44f78c023a12152c4f70549034e069858c8c033a8c34c8e9c8bff17142dd800d168e061ca20808488ab064472140d393d6034c22a81930d32434a2fed10520e21a6488945fb9d923ab40c88ddc85430b4c15045e59e063b5c2048f168bc73ad44a98ed08b1b46847dd445588aa3cd22a3c4af1af114866b08de889eb022405b44eb8d9a567225ad14b0aa6544c52a406b80d638821aec7f106b912ae724833089275104032447785560bb223ad67507d511ceaee82a888af19b4b0c445583263ae2215c64b20dd0a2e323828a86130bac184442588de1142136c26d27490c461888a8287fb0d1c60d43fb898a55621d5c24326e10c3639096830c0a0c3430043818dee1a9c37c436186c20ff42048fd686c341641ff8fb8864b08b4aff430fad422aea006c5d100190c26beb802e84ff55346c84129a86204a213bc693058109be16b82d3153d07461d28aba823f0a0413740f78c965a6a073d0491eea067c70d400d968e0032053c18704ee062204ad133157501ee32e94ef00231b34bf0400d800a159c006801102b2089c1b640118b860042021c22504e64d94363403f804a01ea008c00d007e159c2ad8005014e09fc94982c7092600443b592930bd25454323864d0ed21afc02182bf012a039cb834043844a58041734011800a029c006856704fe4a4c1638493007e173438295590ed21a4c1848f9d023e075c07b804303a2004477d430984e60b9a163c47d250d0ab6987847d08a909fe006803f000a09fc29f81250ea61c8436382ad03160e1caa542ad8e421d4c36384252a9509fe3ab80a7001a00fc2b38721000a15943b58705030e0dfc1df827f2b4258640ee854914fa0baa053c541007e00342f28005031e0ab4053803f0a82061c0c7853d001a1c840028753084a514c08a954a855b1c845438273044a03aca8981e905ce4d94125869328a61d4c16341d783ae0ab2006c5c30019074e02381d281a73a9c0c98ef4801b00142b383650019029e2e680a6812703ac06982e1018e03340138093089e31c20ebc0e103ad0ab60eb80e501ba3632154c0272cd509eeb419517233503ee280846f01f5003601f85670ab6001413d92930aca1dac00685410bda17bc4cf92f70c5a191c32682230ed20afc35f80950726039e0bc838a812b0efc0c5815d077e0254073840107fa0c92073c3bf08e60ffc1fd9042812b0efcb1c80e72c1a481c827400d84f600342f795592afd003601f81870e0a15942e6827b2526452c2b387210ab614f42189241012a0ec492b816902ca0e0c1c086c70e9e00342f0862d2c16196403081c71a761272006c5cd0ad217ac32584ff001a029e08f81d1014e3b020e8c40110dd047e1548ef4801b173417387412c3a022c275821f0a420034b2983ff055a3b32006c11f0116272c0068f2c812b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3138567012e01f406e84a101f103760348541001a001c3138097084a173c097817f1ada49b411184c9095a098c14a4097801a001c03480dd24da510409e8177012d04f606e811382fa01a206ec06924da15042b3800d000e037426485cf0a4e04bc1b2811326620aca089c4c90c264aa4390818b012e033432491b52dfd037600680070ace01a4089812f24da04f423c80dd0a52547c05b8096827b003400385db022701a42a08567001a001c31385cf02fe05c4aa9813d0c1e0b1c1428112827b003403481710ace173c4f580072aa615940bf8d6d025e49b42a0862708ae5864323864d0ec21afc1c880ff9ebe3d34256869923f6481c82a40f188fa586206ec4790605035e06b90ec816f05e4007408998c20e5c5e74069968e01a203ec47d25ed01a606e808901e20034003862700d203fc10092c280d301a406e808901e201f400680070c4e04f434885db08f2571c05b82752909047e12c8ed6816f50bc8bb80b681ff0374044807d001a001c07f85db01cb12ec26180b505ce4c8c15382c4812706646f54069801a001c06e86e5265a02249fc946100d1022606e8007001a022404992c3040e024c003800d25861afc3489551011203742b3807d06621c840728649061250bc08f8283066a0eaa072c007001a037403e829b01ca0034003807d012d024e0448479001a001c06e856700fa0cc43138425288214a414d849f0df213040948ed70432038404942018402081e260955884031494a9340ff801a001c06e807d0662022423c85288127024c072c17b2cb23b5a049c4b9149236dc2fd813b13263aba044c26b00fb0374003800d0e4201f405a808905ce46d49918693054e0fecbc1408981ba055c2e781730302003400380890126510400680070c4e519c4f58345001a001c6f5819f11f9022603e80dd0b9e05cc00680070c4e159c37c80e50c4e4b0c292890080fb03740778007001a01f4044822b05da4cb49d84093a5864bb435f831106c9022600680070c4e01f4a3385cf220101f62e7800d000e080403e86270126554203ec00d000e03741008627084a088c0ab80ef030205cc04495bb066e173c39f8565083e0294131948500fa081c07f826d1e9903fe0e98e6f09e603fc75d426d81b2145471c8c97074a2ee2131cc8319d230ea044c6e5265a0222100c00d000e189c10092c30a4a0374003800d04024b0c35f86bd02e6045c2e7862701f650bcaa8815b056e0ad434892fb09fe002c69d420181ba0604077815702e6173c2b384e9288200340038627084a1c84072847d058e286c100869304ee1934121826284030804ad1826c81cb0374a20800d000e189c21284f71e9a27ac07f8f0301ca1a6410b90aa89d30374a20800d000e189c21291b510260814274847d0c5a0b1c0308e0d0a921784ae9820089d327ac27b8f9d01fe039601981d3014a1bdc7a680e50a2a1e32239c1dd0bdd0396641962101b20394713433181e6176a187c67129690ace14d965308123b5a06ec567001a001c31380dd0df212820adc6910b9e03ec07480c7004e125c62d41298a423b5206ec12901ba159c00680070c4e056c96195510d221afc04995c705b2063c0c3837f08e63134284864b0af2556400282b30bd50b668b782af256a0faca9e9406812703ec15782e728c24fe404942238b1a4c8c940415b8252037409ec00d000e03e62ed856501f104a606e8129027a0374006800705b2088c39095510d224b0c29183092ab217840ad4309932246720add2c32ab213a4aa88721000a063c0c3837f247e056c1df85e72909088e09e847905b21a4400680070c4e45dc96186bd0d7e55442b380dd2ab24904ad3830f0c5a088c1848277022e05941f5430f8d22142432595a72aa2189c2f5919504ee0fac96b818e85b3159c09e847901ba0034294806f000a471c2f241d9848609da09ec00d000e03742ed4129a8ca061a06ec5cf001a001c31381d9031a0374094955122de03ea094c567000a037400680070c4e15940ec818d28ca1cfc2e78425031a56340ab874b036a0b640ae8f4d190604a48da93232f060f04367813d007a0b84187920724260e5c630430fa18a0cc46d6413d8ab607bc50e88bd129d04a67a68c8305ce0bb412a8225027a0cc46c340dd83b2159c0c69465000a003439f85650b9e001c313830f2586554434897e301f655640249509056e0d94920803d236a13fc10387af085603f417480dd058e095c7818f29240e04a206ec60309ee029427980dd01be41aa279cd931e2d0c3e00680070c4e10940ec85670b9e1cfc002818d28ca563427982c728ce0a14640825719060c3c58283a525c913ce30185fd06633d3464184af052b325c5dc83a51e510766006923f03b2159400680070c4e159c97b800502ea13cc139948483b3003491f80070ace05d400285cf001a189c39081d908fa18b442e82c704462d1c19892c30d2203ec35f86bd2ab2045c92085e109fe467414a865706110cc62e7800d000e189c390842506620324a06920f012246d4349867486630cc48da96fd04ed0cc619882019e0608047a64331876219b4144865104db0fac3b341d982ea173c00680070c4e09b4961869101f61afc35e955900922d1c08b887b248200f427f864b1a7607642f5426d8ace00142e7800d000e189c390855b084a14fc8da93230d26) (ReplayFast.packedGroup 6 0x375a312c46708ca243a30ac6250c2a3b3a559c6d129aa1bd254dc369153512f625e841c89bf1b4436e84de95630514779428386ae301a138c27105061962555cb1d00b52a7e5bd82d319e92a6e1218a9b051129be59783571691137e36c8c3681af2a7c06b43fd94de137c1fe4a9f89aa13647254a9ba792452415e40cb840a080c012806f019518960a186249533136426a8e1e951f0f3c36e92a30fb106fe0df8ec2925b0f244964a8786ae016a541c465101929fe1378b3a94eb2e641a78bd894df137c5e648c780de231a262c4c50a9529ae1a38357184d2986169966494930f0c1a3946a948b18a49ab4a3d8a9e3c82514c629086e54522f2c52d0bc9272e4e58cdc943f287c2d485a5197d287e66385af19b91fc629687f094371f1457b4a0585962c324fdc0ff16e927ae308834f07965924356915e93cf0d3c4f3499f933e2e6c1a78be292331b6c48c49e7879610324e8c6c90d9a2f624e5cb0917a613ec61049c98c1e52124dcc3cb0d064d324dbd7b9201d267e1ab899e935f159c2eb44478ace452c21c844692331b7448c42c38d1e0b0a4cfcbe3068e30ba4cdd31b2f6d26161a78bfa92ef4d64b51496fa9921a8404d847f2f0d087e10f822d2d05254e95092a6854308f41e282a08a5f0f0c29746f18d921bc20a5c14b291d24b61e9913892331b44613490b8da21b6c63548e98a3a176a297c6c90a5d23968a5936d03ba02b2464c74d0fae4ffa45bc33d0fed1a6e429910e8beb46c4228452f85ee14ba217c65d0d92184436997e1085e228444f88a710a621342fb85f50d365a8c378820b087e144448c480b8c42202c89a487f8d1e07ec306487ba01e3162056c673015914c689397288a5f4e2c3f3974e86ef05749fb42098c221b4c2ef871d0d960d5c17a97b710f6584c446852f0a62450c3ee8377062e090411f820890f71b2ca68433d85e60cf240cc66b103121be295885d8eee0c6242cc3472fa1215e22284a890ab1afc388483d9092228c9f74819887257f240bc60f027912ce32f84b28613111418448118c2210ba407c1eb01720af2405d33b2a291ffe37394c68fe3121492347bd868e0bcc1e595b88f5b0f248db92628f4f10e46e447a392de42ca3a5c6c50e951e6e32b97068f2f1afc38742b38566416a210cc4d248210823bac6f91d491d3e1068217203d1d2e70b83928e770f441e383cd16811c1672285928d2f1a5c766465b8cb63b3a154d3a9055212aa360c7051bcd0e163608e00822f204c1c28253022e00ba382c19d1e6506f6a8981bc8ceb19d476944ed854e0fc2147c28f004e13b237dc6fb032638fa37dcf95032e37da33ac6751d6e066c75546f983423b1a37bcf691c1606747ec46c19ec206747df46979d62064c796467583263cca32dd1231d6511ce33684728c9356240d24625828a3b0a30ac1411e1d17f635e8542806f00dc2fe46138d2a2a22301c6fb0d8d17fe29985448bfb4c4c06143a995ce0ea45d841bd837a0b0222ec45d21d50206041808110a917ee07984f48bdf07ac88645e78da2526c37945e58cf25cac2c2458b95ba313c5d384fb17f515be1e38c0a8aaf197433c94388a931994a1c453f890a491cba4453990921612279c4f327f5149602d8c870c6230fa290c6d107920bd4bb1912e82b305643a5429d81e60a72284cf431ebe17cc77844f79da23ad40c98f3089e71fdc3ef968e89d30f1c3e688032fa5137e1a78357172d130e6898c8d0c623112260c049009e140225dcd3b0a0912e61e88b4c89470f148a9449785ee0bd45cd42b1a41e54d2153c2a70562196215aced1056a3d5223cc19f1c0511de0d18dea88c73cdc75d819d1bd5117e7658eaf0322377a211c4231b6e117c75b429f85a60a7a049ced701263d7212ec0df04b9115e33c8a9a84d311641344429acaa3b120eac2c903a9109e06f9166843f087c23b442382ba29221bcc3db06f1107e38d96ce882f28f44cd43fb8b565d021d5c65f09450cde29a97d68663123421143138c5601fa188c65f2d790c2634084de8607036c214426981be09a216cc3cb24450b1633b89b6856b06646f242b38d82434a14ac3d1263d093e189824e842b085472f42859e7e3d6c2f98eec84eb4aa41df426dad3e483c2c8426baaa645f4ac64231a21244548394223ae4214e2103c04f005e0bac20d854884032bb43188ada83ab193c32b92fb1195056eb11815b0b521694660415b999216bc66f413da3e647f44f6411f8c4a4902089c87f0d3903fe16982d7155103ee17182e100f103e636d87452262155a078c38707dd03764c2955e8147125cac0407f83c6521203ed4970d4101a67688f55032a3ad2003c00d000e01f403480a302f204bc96192ed06ca01fc35f86912aa249b406e82d9023d039607692f481bb01fc034812f000e003403e92ed06ca02dc051c069000e003403f926d012f3b5c75d81951eb901fe03e80692fc61504003800d2aa24bb493681530c4e156c2e780fb02b6012407480c5056e46d4157817102fa1594097812502fe35b403c807f0c1e0b1c078865b050a1324256825715f62be470c8aba80ff0d944f5823100fe132407f407f8c0609540ea802f082e01fc26484ad014647ec3ca9045101642d48648463084d01f603e800d000e025c07c80e5000e003406e85da81f30034003809701f20376089807d801a)) (q (ReplayFast.packedGroup 6 0x298415095990d420d2c0a080d50c390b461cd823d23c245e440087f7109a1fa417b83c513ce1b24bcc95bf06a60b4416797528a7b001464e453582c63262269c61110c1105e6ad87591ac50b1644c97e0855b14b42d3851682b70bd4366839f28125612089c6650e6103e62b380f9247e1dac089889b0a49044e2b380f900b648fc3b585c30ab6565c1da83bb06ca044c162815b0a421b2c6c98c6882b72ec43188b9e8227554c99293990ee600dc061834f210d03e691f876b22d2159c2ad800501f2044c44d8ab915da2ba41ab86cb0cf22acc1e78acc822703e4002923f0ed6159c2ad811311362edc6458c6f07460d5c36586d50dea224c446888b10a61f740ad8c6322fa31e438d852d055a183c9058639082e1e3a156cbb723d209860e494371815056e16b86612f661efc98d8c548227226c0ad843b01f248fc2e1826126fe044c48082ad115e214c98d89b0855b5ca443d42618ace03e4485815b0cf20b5c002923f0ab609848be8113055a22bc45687cb10a620c442684d3174e2eb424193632b2e0e546be44d3a25e31d42d29284855b0f548f94261800a45a41308bab175226dc5d34261921613ec603843b0cf20b5c33083570d9644ac89794b92c0a224c445860f0176214c89391e90d425cb4a8984d52b7a2d420adc0f9000a48fc2e185cd0aca159c2ad815b26fe554c9928b5702da368c1308bab1b0631aa130c2611b06317c3ba85af21dd09865d48ba70b5e1434877415b8cf20014089815b04c2360c44d8bac84c32f8c27d8c2e82b71b6c96a85a50a5a4a62089c0050226226c5d5411389f6226c5ff40f9800a48fc3b591690ace156c3d68113079219e40ad83990cc20b5c11c84b707564574a64943f00621f1c4398083081a104413089b10d42084c06d8141013e1e543cc8e9928c620b4b5d84d3090a03e4516415b8cf2056c58c8ac7161e0e5c36d87fc82b718c42908ab682270dbc91f876b22d2159c100823905ae19841cc8567247e17342e1876b0f5a044c00285d1267a056c1568cf119fe32dc29684830a6a1fe43fd87cb10a6212413096110a0e072404d84af2dbe160c2a094448a6b4b2462142ad85ae36443188ba482b70b5c330860f23d207243f98c4325a22e92089c00522d22cac1cc866105ae08e40ad86bd0a6a14f4aab86692bfa0ab4b6f85e910fe07243078a2b022609820add169165608e4330871d000a565c352815b2e222f9c5ee8bc517a2120c28697b30b4619ec6af415b99fe33640ad848514e91a96352949294eb336433d8661196e29d4bd98d5f9abe57c2595c36f04011eb6002923f0ed6170c8b485670ab63504aa993252ef611fc0ae83950f5a36545658b2b1b1a2c4a6cac23905ae0e541e3853b22f22004b13840c9b1b0f1c6c647ad879219e432083750f5a237e2d985b515fd1eb61e488df0cf21eb417a8ab69b27169490c8c049b230d5c1e392be9b071b2c1ea86791b05363e27d8c069b1b1b5445e4d8bab922c626c4c88318d1361661d80c29b070d5c5594d7f936a072490f4d7d8cc21a8490f84af2e2534361d3934705ae496a662c8ad27b50886110962a8df334342d685b319b919d6372978288f319d423c86f8985b331461685ad198935e61d28b949aef0e941d38ac09aeb0f3450d4d738c1e5a2a6b8c5a70b56330a6b7c3ad275135b62d38c68818b0e6c1d28bb0814702a406280a294371b5c9f544b189625aaa3e2c7c51afe286a35ac8450dca52fa08dc23d279a1ad408d4a3d9e3a28f47924d6b97020b4c67c46df99a60b4c5b743098dbe0c22616c5b518590aee96082bb132113860cc84e09ad303940494d6781da4cc26b0c405151d354e0b1918a9a9f1974bb94d49888a0fea162c2c500b522e61cd88b889771a4425d4d33826e32be09a802300da0322571cae3072530fe61f8cae9a1b33ec2d38cec90d31adc4344ce9832e3c1a30bc52d2f8d0d6636983590c2e1bca657ccf30b4e3402616c5b3197528e688d81b6858b33ec616874718e5082e87c9344828b1b24b9e889f109a2284429865d195e28e416296452d4601141058515028933061e6974e92ef16b41b4469792ee1a5a641c6792f0a55d234bc6d30d2d22e614988b8828b05145414c818d1612ca158d28101d60ac262dc3cd03493136429968a987f16b4bad46978cee5cba094d65302521bbc7a78ecf0332378a2c6c4930b1a1a5a61dc34f00b529d665b850d19b11be633a86f91d551dd662f850d18a11bee631850d18a911e60cd8774833b11e40ce81a10336068c6f6419d88f21bec7b3819d1c1111e653a8c3b08f23d8a61dc195033237ca53ac6fb1fad1bde1e086f694d729ac53a421f80de087a2f2c5a50bc929261cb8a48888f19cc22345f59dde17d2382c70524591cde03b87368df3065437c4c378a6a4eaa60dc39b2e2d14861cb8520896f0e6425b44bd811a12f21b4c59723ea49d435384830d625c142be422386d2088a25ad23b09690d4e36b835291071b8c441473780c21cda419c5a3106521a636f95fa827704ec4344b858cd640ea0f3c3d903cd029e0c380a7004659825bfc39712f52dee36f91fe96db481ca19943491c71a54471420184022caa5b4cc430786322a5a6c21b041a084c7fc4b3b85d615123a7c74f1e351bde37b8197032637ea58ecec303263aa2571d37100c9243e7548ec30322) (q (ReplayFast.packedGroup 6 0x2f02438c03f17ea1dac5fb8a2b00b51fd68b48bf4807f0e6c01f477f86ea2f8c2cb89b7178100fe01f872706de0dd45f183b32b92058c5fb872100b60f1c32e88b90b2e2f044db8ac7077e0b5c4388f8d1eee45e43ab87590ea61dfc95a91191002523c12c84108a73121429c403f86de0dd401f805b06ea2f8c32e88b90b2e2f044db881886eb25cc4548bf5145a3a045308bc10cc6279c5fb805b22fa3504aa9800d179a11fc0ae816d0cf62ecc1cd83c70fea1aa42ff837502f205dc56381dd2cf51fd61e3839b0fea4bba4f3c74313cd29869bf8a2d8b72279e3b888a992e622a45d9805b2f1a2fdc4f38bc114570eac51549e78e861dc44f38a2ba2d22b1a50bc56902d527a62d689b493cf1d0c1d9897300b61dc44b789e5176622a45f149e5936e2b1c1d9876b00b62fdc4b78d65176525be33c866105ae08e48ae8399096e21cc4b749b7a2d22fd4a168bcd090a25cc4338bb300b616ac29cc39b02c6145c1e3889927be5f843fd86ab0a7126d69ed8ba0932f3e2c0ca90a893270f1c9fd4217842e086c34e491f9752443c5d344559fb211547cb4099aa820262488c2cb016d242e257889091fb0d3c47e449d8da212722aec6790792157490549018ab65e6247cc4830bc921fe0258dea90f70bb405b47af808a43da3a7c1510fc510ae0a1975c82770a2c2158a8881fb2f4c2d98be6816f02dca078f02816f3eec78181ad168e03f48398199032a066c7138f7d20b6043497e80b7021a4bf40d6800f06fe17fc3d741058f021ea409d927681fb04dc5a3802301fa04140868f7d0322064c713905b10f621fc27784f920d6419c02394f5026a3a14836806d018e0adc3a7953e90ff04347be8191195e389a43dc0d101c60324277906a8897112c719909b09ae424a225c44b1c5a1354717444b89b2112a437c9111bcd09a684d8da51c6609a48494843a4da063a41acf17080a3ca2219c433099120b6183816526911fce0ba92788fdb001402d47d183e60b2c11a95ee853f169c14f47ad82da03723c7c6930ec5151e78f85471e451bb60f9903e8aab0cfc37685548b2b1a442ca8589175d1dd60028ac68e5f462424288430fa11cae2dd86b9800e1762357c39b2fc2228444c88a50faa45e48ac8a1686b7247c1ad840e8d4b4bf4b5b45fb87e644da2c5c4e3104a4f422c1c5110a1e49da2aec3ab0b1514f630788648a2f45e40b183c70e5e145a298c66105ae14863e588531afd12761e485208607197cb4541a985ae2b3c1e682d3154a14c457e82d10a7a2bcc0d4830315ba0fa44be94008607169c29686e3079a0bdc0b193d70f621f9c62d8409067d06a616882d70a7a2bcc2d3852d159e0f342c18af903522b7417b82b982c623e466041a985ae14c457e853d0b062be4567834f05a22bcc2d3852d0dc60f341698aa50d261c8446c82dd05b60b2412683e923ce0afc05c942f03d60d043f587ed114e1ecc41a85f7035206ac527855915ea06bc2ae843b13261ba430283031b5e1784218967d2df20ae424e458385ae14c43b68afc8a7b0b5c567853115fa14f456e85830bf61db457c45fb8a5e1dac57d458385ae14f456e853115fa001c56782dd05b61a9457c852f15f61cac168911b0b0605cc2fd85dc8d4b0b5c1698aa50a622bf431cc69314f5160e46c8af91ea6361c2ae855f23a514f616b82d3154a14c457e816d0b723dea29ac2f50cf20d1c547453185a20b5c2988aef201e22ac8b285348a630b5c8be853515e614c444c4535873a001457d945d15750ee61f9838e873b226c29a839d07aa0b4436d853d0772160c2d987488b072bdc45591432592303a29ec535000a0e761ea82d10db60e745df91f3115e214c2c1839d05a20f545df86db23e622cc8ac88ab228622bc42987cb128e14f42c5c6790cc20e6411c84b705ae4e7c4da840d0d421044109846702820c0a2c1c9b10a7b45a455d439d87aa0b44bda86db22d20e74290c5210ab614f21cec6db15f25c941ce91d5192a22cc3a485a10b4a4c94653453d85ea0e5c35787df0d960d5c43786b88a6b10bc5d3853518a2313c1ab959722d22fec1ca8a5b15b914d63b791692f02162a217c005189d0b462178ca305a20a7c650853512462eea29ac29f194214d43b78c9f193a10bc6518d1f115a21343ef86d10d960d5cbdb860f23d2226c0e489d7189114d629a829f1136328229ac29f194214d464e8c49053e32841cb842f194619e41de8af12e72303229ad781177510be14f977f19410a7e29e842f193e327432e858318922eec17a839f0d9a0f146518727053e0f1c34992ef14f614d2217cc9d0d4a323c33d858318922eec1cf83c5194627a44f2842f2b0a326c31c889e8d4b32742c18c4917760f146518937193e561444f87e92eee30322c1cc9d078a328c0028bbb0b06327c3b692eb181a21645b04583800a2eeca2e889f109a160c1e28ca306ae5a8c64d8639981a18be1e6833c8b070f1465186c9193e1b943b6893725724484647860f0c4232745b08c0d132e326a251c6c90da253721e2c3c5193910d636682f3074a0d1c21a87310c5e2a3a21ac3e50dba227c3f493ec878b3034afb88ab22ca0014a2e8bba85a30f3c606429f853e3282166d14322ca0b34251429f98920e6c5b0823d13d2279460682f723c21fe48bc87d510a620041688c9d05a619f432e8435053e) (ReplayFast.packedGroup 6 0x5a2c30788250a1a19ec3748605096610ec270413b8b724dfcaa9917d0a661c8c1228bb5190a31846298c090dae04ec307861101761ba408a827a848b16e46a0864f2aa605749bf917d0a661db404492a52c1a0a84374929307820dcc3fc87f710a61fa4171824509e630746088c3d039219ec32f850d0cce5a2c4e48ad885c72fc45e78bc31746197cb4586d724d50a8695282a117e22f3c5e18ba317da197cb4b8611189a1fe2150d7cb054230746088c3d1872184409d42a18d960f0cb4b88bd0fee156c3ef885c848b0bd494983c1116e0dca09dc65f2f6e5364b454089a2fa0ecc276813b0b16001c12285b9011217642ea81b5065a4daa044c3b3011213b41cb8bdb0b6209145e184810b1614345bf813b002a00a42dc876d17ea1f246a08bed0dd211d49494245876613b45bf8b6d072a091417182a08b170e5c5f84527a7e63022276c3b322fa31844ed8b6d072a04ec1228c8518a6143424084ed0eda322429386e918da02ec2d887c88a4f0ecc09d85b922fa276c1ca8b6d048a13b46a0864f190a1db46448c6118a6120428680150ed200a46308c6d0b621f2405d847594aa06eca8b847489db31846298481190a14342dc978b0c4e001c63680bb0bb217542d887c9036a322429486e522ad0ece1d9813b87de04ea1d9c3a5073613b482283b316621a4c5d597e3175225042d880150b7229ec0148bb306ca2e4c09b834f1e2513b61cd83a512822db41ca824487670e941cd8bab2fc62ea41d980bf0b62129e601882709c5091625382450029129eb7a84a689c719ec240850d09c5129e05a93a30a4e49a49dd950a858716d434280bf0b1504ee15083a5073604ec8be8ba882770a841d2839b1e8e04ec5988b6d09a24e9c45783b310a6197416996dd15ca247a09dc39b074a2db41ca824322fa04ec5d48685274e0ecc457865d10a6129c1618baa894f4e8c7ee96e285870e6c1d28ba9208a247c2868b2305920b0c05d42a1894e0a841cb83c709ca5db45b68243072a134434285b502760eccb3488af10a62f6c2768bc3274646a4b71850b17da0b24a6286350d4113b6286910f16460b241618bec8543129c27684e5167e0a845e7969f02ba225c5d142a189da2cfc27284a7253e02fc5ed83b32e8e46f415044ed872e129e6468bb522fa129c63042e387e21c8c247867309da5b8a09dc723288204ec1719333241e557a2c0cf471ee113967a38bf8894f30249c788ad0fd24fcc63644498e020622212c97b073625021d9c0c517e10dd621294730e1900fe01f825917ea0ecc2bc425986ea2f8c12c8bb312da25c41cd83c708922fdcb01864109ca306c43884a702ba057c41288530b6e2f645e695f90db622b4459883122b2294c14b8bc10cc64f5411f805b0a1a5dcc88784a90432110451044e58b662f62253c37517c609645d98c1b02ba554a224c37517c600fc2dc85952bba189c5ec8453179a2fbc5f5437586ea2f042cb866304b222e45d9437584b22ecc1cd81632492145c44c93e10ff6212499e8bd92fce2f3216cc39b2b9109661d9803f2dde2fd416c83b1158e09645fb837517c611245ec8bcd2bf222bc429949517825ecc02d4375876600fcb778bf504b22fdc16c83b1158e27a42d688af23ea214c5e084a10c1e26c402d42d992e639645f183b3007e5bbc5fa825917ee16b44da91f51782219c56383a7218e4cf42df4259807e25cc38b825917c63f042dc816d158e164431391b50cca11fc5d08beb05b22cf212cc03f06ea07e459e8ba104b2204c5ec85a70dc6129c2dd8bcd017e20cc21d844509ca2faa253cba1167a00fc3138beb040a1bb212cc15d17b2446c01f8375174214b42d381f9167a0f8c4b98365094e2b1c4338bc10906572cbe3884b017202fc3da8bcd034a16ec12c44a7874e08d41658f250e5e477a1bac3b1158e00fc1ba9401167a0b2c20bc2e7016d0dd61ca803f076605ec1bf877b17b22fac09f8bc124a259b45e685f5088a433209fd5cb0b2e20f201fc973027e2b1c01f8bb310ce2f041ba84170fe90dd609f8ac722d22fd45fb805b0cba04fc563837517c626dc0068bc106ca492409f8ac7007e2ecc1d8877f048e129c9a4838f24f61d649368f54894f04fc563803f17660ec45d0837517c6120c416877f12e605740b48581109621243da88a30e6a129c3ac90a3080a316a253d3952a22393c540413f827e016a20bc37517c616b48fa89b4827f04fc20b8255094e1dac5fa83a705ae21b444c926f0ca60b9c8284653807e2ecc1ba8be32c7e2f640ae857e894f04fc1d9916b0ee104fe01f8bb3076a1dc420b800d072a2fd416b84a7035a494409f8417072a00fc5d983b517ea505444c926f06ea2f8c5e095cb17b1129ea0a88a522b249442084417a4a2198416b87850ed62fd41d3837517c6165c5e08807001a10440d6813f86ee04fc5e643778b765b2a09fc76b17ea0e9c01f8bb306ea2f8c1d98973090a16ac09f887510e6485c8b287cf2fc24f9c3558b3d0b0a1a4c2538376827f0dd45f185ab0cf60b5c3b58bf5074e19844038411036206b42068141001a00fc5d9896d12e20ecc4b982170f7e1a84233850b0b0604fc2eb9743082e1d643298645215e3a5459e817927ed201e403885309424cf430787bf17991e163b8803f0f0a2eca438c7f9115e508a01fc03f17ea0dd45f1887113ca)))) (q (q (ReplayFast.packedGroup 6 0x253c47184da83ab168469e88ab22ca517402780490c1e075430085b7129a001400f806112be17ac1b481e9285a25220eac5a11a7a22ac8b281d50a051806a2e8005129d140ea2e800512ad07563078d3d11564594a2e88af104a11142548005094225220a3c14d03de16840ea876d0ede2a2c54e8005148e2604a2e86cd114220940a3860f094228349808a630b6e215c5134147a8ba228442988a70cba19dc027804d0092051c8928933144e1a7416488e283ab07bc0a685f103aa140c3c28a9c8a0717c43b585bb0b722a44542861119990756030814d0be207bc031862d0b96012402592710eb216ec2dc81d5143a016c13e850d094228020eac0610be2018c316801d0036007c01086c903aa0ebc5288a352f5a12844fc41d58c2201240258ed5171237a20a6c14d03de16840ea876d0ede140c3008a6914e628c463388ab000a4594a2e89648c03013c02687bf0dce1834305868d0c1e2864511891307a656648fe96688a07013c0268a2714ee1a349d641d5829a07bc2d0804f00921c0453e81d5144e2a5c2db8a2514c6291c506930913662a7444d863113bd07560f7804f009a1cbc0ea8a1d1522016c34686790c0218220eac04f003a006c00f802100921b440ea83af150a16dc4a68a512b8a57d44b589a12b2e140c45641d58b42013c024972d115a07545128a230cde5a344a7898b2b2e140e1ca924c83ab1684b9688af10a6007c03081d51446278c32f85030c1e248c4934503809a01244f689b12c660b2446d91a5122507562d0804f009a012434686090a06183c0ea839d140d0756b9688ad109a22bc429865f13da1f3c8b481d48f9f26b4a09800512f51cbe53e92708e03285453685bb0e0249c453947018dd61e1234dd1692c2d1a6627d803e8c03016c3079169113623c44e98583a2ba21cc4d844dbab32517447f428580be013c024804b00c20c2c1ab836d1e1a3c2c26b8dd6829b07bc0a6876d0ede1684027804d050a29a437386210c150a16027804d000a0a1426d897b1302259480787bf0dce22bc47f860b10a6160a26dc04f009a136ca2e88a11132214c893900f14ee1efc37389330c16160e307959889b7017402780490096018453987bf05da24bc1698698850b291c5218a3112ae0e943df86cd08ae0f4c48b414d80be01740258061029a28d426d80050ee20db48b482ef1476255c14288dc89b729f4518414d83de053426d8a8b201e22ac8a1805b1516017c02580610ee245a449188eb12d60db4b9283a306ae4e244e744db83de053426d8a97201e22bc42981ef0b861a6c002858322d21dc22c1c8c300be0174027804d00820124025806111e20db417782d713622ac477d8601041e160a34dc04f0092012c7a28de309ae3cea34ccdb51df5136e0f7814d0b86017c02e8061000a136c299877106da45a42a282ef2b2e13640bc900f2abe458c45781d50d360e7226dc6d50b421a64531900f115a2134002895f00be017402580610ee20db48b482ef09b51a6600286d500be0174024804b00c214b43b8836d22d20bbc26c900f115a20c42ac86990e6a3bec26b8dd48d33403c456884d0daa012c26dc3572f6e3c3434c8ef289b3012c4c088fb050b0d5c16b8ef2829b168402f805d00c2018c53e876b0b7205345398a6d14964c2425089f283df017c02780490096018428081ef14fa1db4380828514d229b4002800d0ff628c41b6896514960d5c2d18f12850b0124027850103de1c0402f805d00c2018c3b6814d009e0134024804b050a136426d84d51bc11366027804900963ce426c8dde8e03017c02e806100c61db40a68a7d0096285450c8a1d0c2200144a7836d06ae3c520f7c72f03de1c043e787f5148e16a490e83c5100e175c4d7855b14761b243688a790e99201e5238685035a57cc4599159131e5f4c4ab800514691fd639781ef0f9e013c024804b0b4621ba380c049009e012c3e78a9d0b5221ba0f7c72f03de2a7452f95530ff605b42b3894483df1cbc3e781ef14c628bc024804f009616bc43741ef8e5e1f3caa9816d0ff607bc3fa8899224e201c52385b10e01201e1f084dc8feb554c0b687fb03de159c9bf87f5141a53c454b47f5aaa61fec02780490a021eac3fa47fb8a66554c9bb85d68feb05740b68c1b03dd1f3e024804f0a02289c51187cf1422554c3d5815d02da306c4dd47cf8092013c2808a271432283c33c9729257622ac4f1800522ca253c69696eb11b51efe373897e8f0b19a43bfc01f00c245a449196168e6b233c16b896a8e5f1dbc3b580f90e5d138627090648e5f012402785010bae1cbc3d58a270b62291a397c1ad0092013c2808701144e2874acb83950776271c1ab894e8e03013c024804b10dd1bb689393f488bf013c024804b08bd199e02e806105220b4c43d46538d0a1522320cb570bfd18160b8947081af035c67b45f58b6a16ac680458b8da2538c68f41cb83963b0a270ce2509ae41a2253c0bf094d11fe1738b8d016d11d61a78347007d0cf65028b74843f087c17642f9a57e2e8a171caab082d0a86a2e833d113d09ee2dc85910b1e193c35e94ce827716e417c85b9027629eca6786bd06ca163cb068245a2363c5a09dc5b901121db48be955326fe35040ae847f0c9e04ec66b8cb51912016c01f8c4107865a5c52487f90fee1fa41228d090dc24fb2122c65f10a6) (q (ReplayFast.packedGroup 6 0x1240028a691342273c475866504724b243fc91d50faa22944dc8a33124a016c34982bd126e29ec06c841f14a107fe13b814703fe0014542427783fe00144e7839b03e10536212814d072e276a0ffc14700be007400d806106c607fc09d8a5f135a276c5bf897b02de058c1a38f7e83ff051c0a681f180963ca20a6c3a50849051e1de805d00c20bbc0a3804f009a01242dd95512b4e1cfc13b81f0828f004c02e8063255214a2090c9f50a51040e08180130a162a2c0028981009e01340258667074a24cc09087bf14ee19dc03d860f0a1104864c0805f0096018454b836d06ae3c5a081c459151501061f781b68027004c020814d00ba013c026804900c20a14081812105de10fc05b88cb11c6051a090c01300820a14081814d0cce117c506893303fe298c0028597130244141d2945d0a1a431444c8a27076245e409089df078253020ffc1ff0885117e0098041029a0a14081845f000a2524a2e8899224e57dc4c3445f80260104142845f0206053426384c103fe04842d083c106d259a4033c8ab22ca517403344c780260104142814d0206051e0028147129e10d44c5445f829a040c333890d000a23fca2e8899224e117c9d3891288bf13040ff85a106d2246a081c45f029a199c024887f009e013422c83bd125e281c32f84c70592469447182bd14e6288c1e092330a1a22bc879885302065a2a263c679098e288c8878873224e1f644d644c78cf207fc52f8a432be622b43f4800509b5117e0a6805d00c20bbc05b82d7247e23da22cc43f077a2a72221c147144d10fe02e806105de23ec14cc2d7016d0a160098041029a007c002843923f220620ffc5b7098105360a6923f1509053654581471432130451a95f90a0622aa090c04f00924a74ad740418026051c53e8121142a010403080630c5a013c026804b0a1101060208121029a051c06cc9bb003a006c02591ab14f605bca728a10808304840a680d914fa013c00e801b03fe010437293b30f1e16e44848921122e244c0b7891b088a058c7c84041824229f400e801b003e0084025806100c618b402083af142a28743088f348083018453e80630c5a013c024804b00820a6479585f305090a6653e801d0036012c49080bb264616e40b78a4b02c63aaa142ce4109ae43420ffc14d14fa036409081ff0532013c00e801b0092012c05f8e3b1c7a135414290ca853304844c542858b7205bc23141ff809a012c14c414d81b229f4026804b03fe05341858121050a0a6614c8b1514290a66024804b017e376a142c04f0096248448b8913088a3caa0a6c1ff14fa0fa41428a69124a07cc00e801b003e00840a68121075d0a161f4866703fe29f41428937028e244a142c92100be0184031862d12520dac98841ff934207fc1f48667120507fe4d080d914fa0184031830b12060a143b186e50c5a07fa142c30b120629f44cc804f00921a444c580bf008238ec222828481b30a6406c83cb1341036614c83c114fa018403180d90c5a0f2c0ffca7d009a01244d281ff133103661e080490dca1d8c34883e301b2262a1c0c8cb016d0a661e082990616245c1e0829906160e0449486e5124a04844898a7d124201240258007087e218448d816d08c510fe307870c87030f0414c830b124a04844898a7d1242013c025806100c61bac308862d122e11147a0430ba53a2774b7c429985320f1c1e8890883ff18440ff429987821c8402e804d0092018415e929d13ba1a4c9c38658850b263c0f98a308083013c0268049008107be26b8f2a83db165c6a941d594e624bc0f989ac829b012443f804f009a40d426b9038828f0124027887f00963d3426b8f42824316ec260410389ae17cc81c40d9817e21fa05ec06100be0dac024804b134a11d4b6a4067800a257a020ce15205a135c817401383de05340a381d501b2016c22f80d903de05340a381d5009e0124009894d150a571414c401381b228641428013069e2682009c14d03de16840a38d3d115a213418580d91182075445788a711621b642e584591102225489286f3070210fc22186ab0d5a019c0a1856110721e9409081430ac220fc2f8805f008201840d8880d03da004c1b5804900c2018c3168e348027064405e81030025019e02f804f009201841b5806688b305340f7814703aa017c030836b009e01340258ee70be63c2a142c45f03de05340a381d50532288c142897a81b3117c0f7814d028e07542d08d3d115a213436c80d908b2184400284c713e25edc4a744c7af6e255a22cca9112460a662f8801f00c219a434d40d9829a17c40f7814703aa117c0278049129a03643bf8a9081b307bc2688061029a17c40a381d500c618b422f85a11a7a22bc42988a7098e17dc30882992c8a141c32f8459009619fc06c851910521e842cf8f568533013c02680490592238c33f8299125e45a4465467f8092012c6f4445f83de05340a3929703ab168469e88ab0b96007400d801f00421dbc0ea8a850a060ebc33f8a51146a111422f815d02da306c4e7467f9a7a22b441886d9146a14b4304c4450ab1140e90b85a10b6e294451a9273247627e20eac1d50b4234f445687e9000a290c26dc97b27e626b20eac65d0b4234f44559165115e214c33f81d50d3a140cb45800505925174026804909b61cd44a497450c9e4dea281c2c928ba013c0268049000a) (ReplayFast.packedGroup 6 0x5a7c4a4859712bd012605e83c9009601248ea88b323e61b6c5214049800a25ec05e86790792004c285805d009a0124031888706e224bc11986372ee61a8430782c905821a542508528809721cc4ce89ac803f007405e801f0096001402788f712f613ec4d6404f800a02f433c80130a16013c633895709d62372027c8af1156214c8b296e928ba233a025c01f017a007400d8743150a273c4758a352bf222ac8b28d2d26f225aa00fc01d003e159c00d801300be013c025806100a2019c54289cf12d628d49a483b1074a1afc51e83630b8e31ea033c1030ace007400d80bd00ce276c4bd8a4326921b6c17891f3135a22b41a3974a82070f5405e40678cba006c05e80130a16017c03080411282255c9a486db0d7e47cc1b188af14061c4a020c65d017a19e4009850b009e013436683a503864d9c03d923505a61b6c3078a312b7a245a00fc0bd0e8600743b8801b00be0174030804100a20db400f9349226e1afc1e08067016e0bb44bf84df0206030c542843512d5040e05e80130a1619e48f988af10a61a84283865d0cbe4c6c503406780364d2436283b100260b2419094e90b9e05f42a2401f80c2017c1b680bd0e861dc44a089d306ae007a028d5d5000a273a020c0bd0e8600743b8801b008200149bc89ce8083017403082ef016e017c1b68735003e11d41ab89a4803f012c78b401d924645a4bda889b003602f400f8051003a01044c1401d803a24ec468971f134901464d0801d139d010605e80130a1619e4afb88af10a65ba444d88d4803b0dbc3a3805b0d32007200fc0bd07820f3c1e493831305007646a874711e1006e05e8041003600743b7801f0da21b6c51d401f8026010400d801d0206018402f876f00ce0db400f85d3009602f40249653024204a42d980508253013c02495a700c2017c1b6804b2ca602f41ea87431e661d2445591430252257c0b6969107e1048605e83d50026017403185290f561d244559143024204a60ae835727f6295c0b689d282434dfc4af410380ba018c4fa866f0a51019e009805d00c65a3409095c480a300743b7815d017a28ec51a8a2f0da219e40b687ab137e27d402895c512ad007e00d8041003a1dbc00985d302ba02f402f8061003e14744fa839d2b8a120c1b685ad017a019c2f2816f150e25aa033c04b009228ec1938956803f15c400d805f00ba0184031801f076a09fa00fc06300260174ada8528803b004c07c805d00c617640ba873d1046048200dc1030036290c00e80bd003e28d450780050b52255c1d286cd00430f5422b401f803a057405e8a2f02da1eac0ea401d817a004c28e8a430252165c1e2401b8206057405e801303e205b400d851d003a297c54288f9140d007605e801d14a2019cafc401d817a165cbab89f9113251740028948803707c40b6804102ba02f43a1801d0036007c0108c2d03b207fc5089757113218041d741ff817a403c45788ab10a645940ff80bd0d0a004c2858635090a12044f78a5128ba5b7435082d712be246c16488e1075a093493441ff817a403c45592170026142c02f804900960184a8394c50586292c48d87bf132a0dac52b958b069e59420ecc743185a297c51183d503b107c60f88041017a1eac3a183d507de012c79941f1a2fa017c02e806100c609fa0ecc7f12e8d051e90b95068083051c0b680130b92171c05e87430092012c02041d5937e306c5214147802617242e3805f00ba0124025806100c609fc0db837f0096004c2e385c91e52170402f805d00c23b5c20284071e063c5c177825b2389003e1b5800e8207040c009804b0b8e3d62081c04900960ad405e80130ba6040c88885ad0f5604a68be8a2e8207012c2d98f5481b31b6c43c40bd8026012402580d90b8e174c05e8129056902f605e80d90026171c08180bd00262a2c28e8a270cf603642e3850b000a26040a394b1153a0e9498d807a828f291c2d1814682df012c7894147952e2604025805f00c20db41ab8f12825302f406c805f00ba0184506812914c6165c54e876f124645a454b8a8b06da0bbc26c412980260174031917d0a51040e9bf8a62817b036400985c700ba013c0248063017a12549bf8528817b036405e80130b8e174c00e801b0092012c0b78422817b29f406c801300c2018c3b685c70ba61734316810300c2017c1b58049009604a405e410381b201843b6805f06d65d7a06cc05d009a01840818a7d028e03640ec82ed03aa0eb40ff81f1150a29a44d0892511d607cc1d382cb203107fe06c81d5075a017403081d905da004c02f80632406575429485bb126e27d41b592f3001d07c602e806105da0e020eac0d903b2051c53e806100be0d8c02e82ed009a07540f88a69134225ac49286e107960e941a382f30d0607cc3e89021076223aa0f8c3810cce0ec447f83a503e107560268a85135a25ec1a3892f03aa0b4c80b41d987d20c2a06cc14700be007400d804b00c207fc06c836303b204ec4d689db12f6297c1a3816f02c63aa20ecc14703fe0e5406c8a7d03b229a44d089cf12d6177c366834707ae24943498a35110614bc5288a7b00b507660a381ff01b20efc333806100be0d8c13981d911fe240c48483eb07864b720ecc04d00920762139c00704f209cc53e806100ae582206cc3b700ba018417780d9150a0a6447b40d980ba01841778a7d009a))) (q (ReplayFast.packedGroup 6 0x16f420480b6821749b4860845b1fa6011c06a94f501b73a4c06d90c0820b095426340db9fa600cc840840920aa050c0829081041a084c81590050376042c3d140d581c6036c06a90bf1b5a1f0c71c441b88ca106ca2390be8837116c23090bb083642d20c2c47b0a3e01220b5c66b0872543c250848b099a4a44079847b0c5a01242b5816a821b0ffc69440879a4e503c69880871a6e1024a7a8d42810f503c69880871a3204dc08681911a5d021e0c28d15281e34c4a7a8d43010e16f42c04185a4da503c09b809b0309018e11680628b030ffc6aa457d805654c22bcceab033e376a0cbc3850326065c6f840a18f3a0282087c10f0b6211144344561841e0d022afc6772971149e348922e8a330e94bdb8e4d226513962c084e48a2b058c9c845098b4e5f22283c0f90c81140eb9984ed968e49b4a3844eb8a6e0c1c3634375a06e0dd2132c5ad01f9092e32f86f32972224c446863d0f96214c90b82651216141a0a2c24b0ed61db40a244d98542227cb8180ba86eb231c72a852902aa1772125c301126e0c0412580bb0667188495c424b89b2198c1ba83330d260c04372876307824cac2d08bff18ae3194370859718f64ae41a2860f09d6092ca7e889f0d6e5d2a275c5970cc61aac448884710a65a2c63444d9a47e0ccc63643758c720c02199c6930602177c19986e50be20dd4390973326690cce5fe8a7b18b20ccc5d488830d9a5dfc6304333800a3172180d23f0289092e714830118c905161998259049613642758c6518d2051471480050176227c5d5862f17fd13ae12584eb04b31b3436487ed04b113ae26c979318e63004002843f1759051663289bd18d2165c0a244d998d65e4c63a4333849631dc6448c6d0666318426c8c8489bf3224604834f18da2ed41b286cb1106349426dd26d168e31f42a244d9849631dc2d184830d2600142868bb50f9202ec37484b30fd6149a199cc6d191216ec60485a7069e32140028bb506ca1b2c6a6888284970c04349978d14f6092c09d43018c721364125d49f025e16e400a8d4104960c040ef864b038e0ccc914956c89b318e4bf184d918be2ea426d8bfc89b318e426c8c6b17fe2eac26dc727076644cc44f87e91ae913662d897e30b720054aa98d412236136405d8eef088a3cfa26cc6e903f707ec52a43f18d9253cc9a3430f8aca0122186c0b1009104065ac8005166204045af830d16aa2d64187876b07e10c3e5ac810116be0c345aa8b3109b20c3c1f8cb5d07e22d4c36a83a528ba04fc44f8b4f09af21344cd44d58b2e4292186c3f102022d7cbc68b5d09da16e45988b530daa45f46a0937f16a2192c32b8b4f2266227c42697b70c1e2d6421280bb061a10dc2f4410187e22cc45a9810116aa45f45a885af0e9a22b43f493f31681040626a8b5d09ae2d64080867109b3131c55144d789aa2d74080857889ab2d4c2d283f116620d5c3659301169e4cf4bd3931b0bcd04065a985a507e21d0c59883570d961b54375890716b21dc433c972918fe22bc456860f0c36186442987df109a44bc8f4855f03921284acb8b4f072a197c18f831702021e3428a82dd0d41131e16b841689830e9422b43f196b6131c14a83f109ae131c5af84d5052a2d745a885b5098248aa26ac4c716be2d4c26a8b5d2bf21306455916516b2517426044d5898e2d7c5a985b307e20a5426a85b7098e2d7c5a985b307e20a545aa933d169e135c5ae91f52bf1135e3b7857916b219c455182e7296513563b790d8898f131c49b8b50898f4ae4307876d12c22d545a98861151a02ea260c005166112ee14d9653080610a2255d67103151256358857c88bf0aac1434459869e57a2223c16305ea0e7c6e69506888719e42c141e58c5607942f542cd87360b3221fc3a527e64b7c89944258cba1b24ba8844510b6476c34b916510ee5f842019644883f1b34331926687af19dc1cd8810878b119423490f0877b194432680ed23390ebe2b48048873b10c4017438185a602da1b6c27b0bb205c42ff401380262392193c01310cd0c8600987ac8617004c25d42ef80262cea175c013088d0b0e00987a6822f004c08b42c180261d2a154c0130e090a6600982a881f7004c07d40dd80260372111c01304450a1600984aa84ff004c385403d802600f213cc01311a509de00988b48073004c01c42738026284a056c0130159096e009896283ff004c4ad403b802600ea00cc013003107c600991b2802b004c00a41e1802623ca0ecc013170907560098fb48387004c7fd41bf80263f020b7c0131d05059e0098ffc829b004c0f0412980263a02090c0131cb1040e0098e46817b004ca9d407d8026059a03cc0131c2d019e0098e0c80c7004c94740618026366a02fc0131a7d0176009877c80a3004c69d404f802634e2026c01305d5012e0098d1c805f004c0174049802601e2020c1bf1d8d007e32f8d72803b53bc8b6401b8cf201f2009c01f003a02f40208a85002625ac1248a34802700740208a85017a007c00d801300ba018c51a804900b61b2402589f90a525eacb4f8a508097010400f801d150a02f4009851d1432194c8a688ea809304bc05e8567293e152c4d08a511176165c21c89f8808302f400e801f07920dbc00d80130a1619e4002814d009219748df84a307be190c020803f11fe1efc4ab89650db65314399894f0a3a) (q (ReplayFast.packedGroup 6 0x2df2036cb7520463392011c76d001a0934349806d2526060493c93c3022e008c111822c84a33c3c789854f1e1508b60bc9470844749e41ca93c30d9e1dac3b6855b000e05e402d95590446030c365912f111a222c8b287dd0fca0f140e493f319d6044ca428b0c84472fc436486f5111a45948998439177d06060a492f7265218b20a4c47d08f6175a036c0ab022e16ec998806d10be4ccc0068ec31de61004783411f885a132208bc0ab001a4fdcb9f80d7963a3c1a055c0230eda0d92034c4b1261604fc07f4043825e45c201ccce91bad008e17f800d0046466c03c8fa880470034011876d26d23ea4326838304a204bc0b28d6f031e591c10584f5007217a2011d341001b1d641f4811f004600346d8876d06ca010c93681872a5201a46f88f8703323d82034c0691c02065471940698322067c7e340438eda0d940e5400d8046047c1f48759001a0ec40c581892a5249b4211400d868a5d7c3b68d85001a1db43b5960d0046047c1f487590bae12f44cf84db05ce01a421180430b2e4b0428e87c48047047c1f487570eb21dac3b687210ba606d4055940d2a525b6413680c70c961934013802309fe4d0c9cb83650292045c4cf960d14d61c841f496d9018e008c9cb85a707d20b9c12c979301ae3c020a4c3e9076253a4a30821f089d045e1738ef3261612c4788859701af19ac3e240ab8ba2047c1f487590ed61db405580d7022e09dc073c2e706ca039c98587c50a72165caa984b0822f06d41f483b1017a0bb411682252909035e05581b50ba2174c08f83e90eb21dac3b681172baa06fc41683b12c1a4e5c40980bd0616518410f845101ae0b4427e8a3c822f174408f8759022e554c08f876d04ee267a08bc76d1b0a02ac0d683c104d2174408f82768157174408f8757281e05240c0817d0156204c2a5842d009a045c11142b585fe5f6a14dc2e701ce12c407f85a71e2505260d981d8823f0fa43ab875907821db40b6816907120dfc1c3829b035a174c0b885d102e606cc0da950902925f6c15a811f1b0a267c134964309920ff42b5933b10dd09a63b6876b2c1a096453584751a1a5e4c567411f85ce1db43b581d906ca3c44390854b023e0d9499d841d087e112c13486590b2e17846698d711ced047e2828501248211ac08f92272d050ad61bf829b07d206d40b987570afa0bb4112967b23c90a6e39087590ea60fa41bf83870b061d5c0b483890b0213e4173816d0ed60ad414d84b109764c2c2cb87c489770fa42c087210eb21d5c0b4838906fe13e43b68753070e160c25d84f1025e51540c744bb85ce0d9425d4583aa5203940c790df0bad13e627c9465053a175a2c0c38706fe05b41f4832702461d4c3ac876b0eda1c842c0946521be063ca9485788b031dac3b685d701ca136c2bcc42906ca0ad4b29899f2c1a165c27e44bdad3e163c9608c7d084509c625e82708a7338c47c244558dce182a15fc3e507c22fea15ec0bf18b906160c2855281331a5404c428183261052131c6c70e0655b2110c6f708a907e61ca81f8840f2e4405f8cda834315e40d181a11b9d055615e95b3057d03be0378220817b091c2be839129d257540be80bd06ca159c93d40bd817a568ca2b857d1026091c1c8830729d202a4aea86bf02fa58ec077859f0ec249ec2e7820709fe5104616826307fa42a2077c57d048e0e44a74817d0b06159c42a40bda9d203bc2be8813048e0e4418380a9050217042cf85812baa055435f963b0b7a173c28080bd0c9e1d8429c40bd8b7a53a42be8813048e0e4418380a902fa16dc01786c525e2078c05e4539985a14e22e0d719018e0144538443f933e14042258c91197633246658c17087e2f222ded4e90afa091c1c8817d24f516de0ab927a8b3f091c2be839129d205f42c1c5d124f505560aa87e28b0353a4123857d0722204c18380a902fa081a2bec17329d115ae1fe85ab133d14e60298539016d0a7e275829f195514e620190a88a3f0e943b8805286d700241b5426985a228f427e844b04d2169c64844fd88ea35e4b0640d7933e0ff42cb80d689f3052442144eb8b660b420a1c14324f90fb65b6829507da3c62132c26519c645a437c80051395099661f8ce30df213ac16883d504ca1b7461042658cf2107c002826489e30eb417f975f027255b49d885d689d74cf4616416ba6fa05aa161c48f058615ac99b411b8a12211c42591d50235131e1df8b6d00a5131630684710c0d11be15382e688c30bdc43141ed8cc6120c0f64437a0022d3484442658e86099219ec5ab0a7103fe07f833c88375e3409d437d86de254a08bc37d022d083627e820c837701dc0dd43c58d963cf204cd5a101310ece39383b2877b01bc39b42a588b60f12147c6550779097639284ea84130e5c1044071a24201c2111d2890989045e1c4811684271c8c111420d81d60a9200cc8550d7e006438741bb886e55a42f6410b8ada18a438a40db8346376206ac4390aa619aca87816e80ab13c44c883bd2a71014e7948053218e503c7e9819522363e3a029d40f29ea042c85d8fd301aa42040a081bb2182106c02a84f92a560a3ca20926d216a42fc6d680db00a6097202ac10b217606ec860841b1fa6035402a926d01b506ee08590bb28ca3e3c2378fd30322472c2be8e3882173f4c08594651f1e53d484081910326472c71c90b30046) (ReplayFast.packedGroup 6 0x460cbf0403b8076021c1cd86c92fc222648bc81170b4216e428b8ad3090e001424b4117822e08e4043839b0d925f8444c9179030e21ac29d815d2aa600145cd4117810e061c06bc005156d021e1cd86c92fc2227c3f4977680771c7401d8ad905ee0f0c1a786d7000a035c1b28b6d077e04ec564907b20fa021c58d86cb0aea15ccaf140d795b20f0c17b85a10b722c4458d852d057100eea5e82d7078e0014b0682f880271db43b5800d002600ec06b8c89180e2ba41e68005007e11d436694ba81af1db43b5800d002600ec06b8c09079a0014006876b18121b5c1a7876d002600ec57582d706ca2db41df813b176a058483d840d1a8a021c63b86cb05e615cc40440d78d9200141b28b6d077e5f8444f884d01ae0d3cb5180bb079a18bca5d8ab881af2e4c26d83571e0900ee02d8c85180a2b9c1a786c9064628cc080889f028a2134627931b2b7d004e006876b0eda004c6448c07079a016c0028259007e11d4a2e8859074a227c45281010fbe45640a28243286e103462881c92d89004e006876b0eda1c8401d8c0901861b2432e81170d2605141218bfb20ae50b49e38bfd092219ec002811f00262e4c1e0835728ba587445081eb10a6584c05d86e9296e4a4c027811501ad004e3648005016a2e4c1d2835728ba227c45287df109a456420682c901ee072418b86b30025045e39d81012de200145c9403b801a045c1e6803b0b72415c17d8c4f028a136c0cb403b8ed6003408b8c850d920d3c639803b029a313cbc98c68829b1db40068c73079a1c84a168c5d0b56047c0a68bb1031a35346c4418d801a1d646a38d8882c341f43ac9076829b19cc09783b7029a568414c411f816a0d941db964f06d500ee3b6800d022e1dac6428c73039a165c62780b500760d9409783b7031900ee006811718e61dac64281cd0b2e313ca168c5d0b560d3c05a83cd04aa1c8406b90870eae0fac9e38491023e2ec41db803a823f165c6278717079a1b5c1a783a502c2047a06bc7210b86172c3ac875501ca49b406b4161a10e3e1c6d28d4d07d605842bb829105be26a20e6c76d001a0d3c08b876b190a31cc3648717079a1b5c0e68205018a0d9485893ff210a352c44f8759110a15ec8514205801a1c8409783b70a0631a40c485a70b963d520e6c00d1f261d646b68fa0822f0014006876b022e1b243658bb4822f003408b841b20ae45f41d997e1079a2284102885317522e9c6018202822f00343b5876d022e0f340e68205175a2e9cbc98baa840b0d3c26c945c840705140804117801a1dac3b6942d022e073626f8c76822f0734446916528ba5f841ca8ba90cba19cc36b834f0cf6045c05a82c905a64f2c08041cd8dae004a0cec2f707b206720e0c7cd0fce286a0cec52d0c7e14242969680832f0fac7994187a8ba22648bc83c706e208fc1cb86cd0cba0bd49778487114a456444f87df06ae5a3c206840f06320844a2481818f521eec0e6411b8906046a08fc357081a135c4024117a63652e2086d31b10c103960c480c7030d033621384af08321e62063c18304e2152a055d6770891023e12c97e080db0e6c1e382ad0a5a210444c9794804f121422285a311ce541a00ec65d0039008e59f8b79170e5e3c36583570daa1844a6f400d8eda1dac006802300da023c063811701ca11e43aa87510b76170c2d0865b226e019405c871b004e4fdcb1e82f105fe0e546c2960d07fa29ac242867b0a5a0964bf088a1113e20942738551110a0434690402780ca2b8c06782e712560bfc01384c51b0a0ff423a80ab05a6033208bc5b9245903969a0899e819b0f4477a40c7818e1db43b5800d004616842e185c70b7616e4bcd815d1b0a58341fe899f090a29aca83884911460334a2e803e819b267c242815d14d6541c42488a32c1a1b2498480cd2fc203941ca816902ca152ca88842d005d03960b2816902ee05e4a88811f005d0336b0682d12a0e13f48e097e0818f023c0368023001a1db406680e524ae361400380c7278608b493c40c79b0a001c2eb8d670ad63ccc08b927b27ca0b9c063411782f20fdc21440e58eda008c0668d85001a023c036876b237259f400385d706ee148ca38817924f23eb42bc40cdaf36008a047d11b011d031e2b58360811f00343b697df011e16ec3a8875518fa5cfc09b813527260e4c9fb802b00ea01cc3268247038213143169614811f49b4006808f07261b145a38544811f3dec036800d168e175c147819c80db503c00685cb0ba2174c011876d011e01b2055c0c316962d245a284251685023e0ba817128e249ec2cd876880db48b4036808f268215ac01cc6c11d6d008e00680392682008c01c876d01230eb40b882b48073008ca0780230eda0d9400685cb0ba2174c01c8f7b245a01b489b829a811f1a443cd850480db3dec07480cd018e1a440489706807300e43f99508807305c4949816502ea544493c8205061601b401c8251089632f48118c1480db00e4128844b16cd00e6226854a8047008c055800d00da00e488d8ec28073446c01c406d804602ac0068385032e3e040c88e2a804702ac006802300da16ec09986bb01ad01b6011800d00da023c2eb8b4708f1023e14792c10d225c1a036c0ab0046003447a808f25261aec06395a901ca46e403785d70406001c061806d1de6045c78985a7153d045e8118f130b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x7f623a8a6e83f7027426341f58bae06b4324926283cf05a49a4401385ce004a0a6ccfb000a2f9a072d15b0e91011e023855880ab015415d40e38f5e1e7a06fc3cd07aa15ba04fd28901c9020633082d70dba0f3c09e86792bee22bc42996e908ce22cc8ac88ad0fd21f2c27d83a72b82020401a8a5b08221ab411d8237069a0d2c07188150f0e1e4c8cb809f0299020616b86610cf21c644c68a5b2bee1b741e7834d115e22b49b387cb10a61fa435486ad006a5844b74881501be207404081cf9d3251d20e6d2770fc1070e17a83e106e503e636980f8832f1c6c0ce41959b0a3c5a0c3c3651f1501be03b806f0a51027604e923e83030b9c25880b682770404066c2e7070102763b7800d013a226c066852481f318442af40cda2d2226c09d809d001a03e40028195176e2bb41ab86cb07460b5c33480cd18f20604a3885450a9614ac63784390daa169c62a824b0c1e18442f58187017506060ca889b001a02740668c7922d22bb409d8005176e565c33481190256060c0ec8c5518de120c16b83a30d960d5c36a852d0b4e092c30785eb03920c7c3ed87df24de20142c282810819033604e8195001a226c8b48aed2b2e0b5c07c917d0bfe141c06686fb025604940bf81790b8e06020cac195001a02743b7889b22d208020cac3c7027600343188005013a0b5c92c8ba48277226c09d9596830304c40a0c58d1df504ee3b7805b013a00346458b6922d20eec100803f2c4e5bda04ec76f0276016c0a0809d2b2e0ed41dd818082830274acb91690ede04ec1da8ae8813b565c1ca91690ede04ec02d8679032a070c0cb813b22d21dbc0a08aab00b6565c0ca87390e3e08cc3219691160602742478659161e1a3c5328b20813b04ec3b7805b2b2e06548b481411556065c39c82332d222c0c120864305b60b741e483950cf22be468185b5274e21c4459881b104a214c8ac84a906060c44476809d12461e5401f9463039706bc1aa840e832f04ec8b4876f00b6565c0ca83951b1505063b7813b00b6565c0ca839522d219e40a081970387538456b41978cf218dc0e1887326361a720a0c76f0276016cacb81950e720e548b481970466445c0a081c3933a2b5a0a0caf90cbe23bc47683c90cf220044398411081a1a743508141042e038c681861d2d221b643fe8b18832f1dbc09d805b2b2e06548b48af90cbe0f241ca94c92e12120c581917d163106561e48739072a19e411c915d075625bc298943f0f8e21cc4ff87f90ab9063636d85af003506066c7803e82c316cc2d682648277565c1dd9169027605840068631093a2ada0b0c13b03020ed40b04187aa265a520c0c3b50e720e5409d8187030257dc92688ac830f45a45664181a2d22ae20b0d16915cd04ee44d813b02c2301436886692b2e0e544918bb1249a22b49ed82fb2bea31ca0b0c16116e20e54acb416187aa0b5c09d8d1f116645643349597072a10341ab889b2b8a2e4a09dc3c90472058433c82d71a3e22bc09d959682c3003431880c2829b073c12f413b8cc20e542904117825605ba066c0f90bfe0a5c0bc95b4818f17d466585ad19b501ae2708a9900d501ce0068770805704d409b8073005600a40fe84c4811b16e435c40178d264eec00b4087809a070c0958125005e013421885432a1e0c3a011d7b11a2100767ae819b1dad004e07f80b6801b1db43b5800d0026007402d80c305ee0d3c2978ceb19821f9c8a18487164a136c0b3836517e204ec69283970d96079c67c401d8ed60034009803b022e1c740028023010e2e8c49a89390d920e6c32e916d078e1abc450889f1132229459788a7109a45640468b9d0cee1b4c30883d70bee0d6400e835b0de20b74adb8a830f22153417e81f4811b0014374808d173616e46a0917d03f60052046c3c707360ab45cc4087800e0e5c365835705ea021c32e916d113e1f7c5338319039204640ff94850bfe183c50586d518420b442cb88b8810f0bd41ab86cb2a1a0e5c0038721134e04ec5a583c718621a4c121816304124fec2798c390fee45e40e487df10020c642068119059249ecb3a866d15120bbc04682888047001408b80130ed6021c0a6950d018e1a44349868b0045031e3b58013022e1db4006803b010e001409d814d018e1b5c1a78365000e1c84066875309b606040d6816083030e5c1e182f7081e5d2c40241618e82072a066d5cf0ed213b4a38817902fe11e2063c013029a0e5c3b58005001a045c043813b069e0f0c3b683650076095400387210b42171c3ac85bb0eaa05848419085018e03346d0414d8ed600140068013022e021c09d834f07861db41b2803b0e422f940b1814d0eb21d443aa87411f0105363b5800d0026045c043813b17ca1db41a783650e422f6c2d385031e25008e5b7867b0045045e3b6876b001a004c01d81170cba0e6c12a800504b200fc17a81810a2a05320c0c2f507365f8444c9179114a456444f87df078611d4a1b91e1186a45cc18c840d047e512416d8180829b0e6c61783c70b721a7a08bcc410786001401f813b072e33f40b18c350fee1fa49f98cee8077004c006876b0eda00eca0f811718822ca41e192c905ae45e4400840d000a583208bc0130eda1dac006803b283e045c1e182f70cba047c00282590eea0d941df847525de13a40ca8160823f0964583411795ae0f1c0028259007e) (ReplayFast.packedGroup 6 0x1b94374800d0026149c16883b3084e2dcc5bb8b750e56184428c934901222cda1d9c6e5085e0ecc27cc3df184e016c1c88859007d0ece37483b308920dac4f5834c87671ba437283b314d60d3c10080c287671b9437480130a4e0b4433186c90766308c61282d301f10ece374800d07a21afc37283c100260ecc672872b25a64d240488bd4876727ac1d983a502462f5a065c7c12052032c71b43d1801a10bc35f84bf07a212b427c8aa926ea2bfa27cc00d0dca4da4277c36514d6422a25fc00d15250f461e883cd168512b627c86bb072510be21782550dca004a217c6e50d7e42549fb83ad06ca29ac88d800d1e2d10961d383a5157d0ece35f83b107664e52009c07300250ece3a980528723048c58742bf87662eb202ac0ed00aa13bc25f832c853f013c266429b90a61f2c16b86430c76121424496112dd25b0c905428181be0fbc7e6427f97f6097613f825d085e2e9c3668c4f0482315412e82bf2b8109fe12e827f189d043e0f98683021d09061208c5105a209740068c4f0502497414d8c470d16109405d4281848231444c2828085370974627800d04823144168925d0ec6533c62383c11896134c05d8005174e0a845fd4281989e001c006824118a2097436482d10dd202ec2128697188e1cac2dd940f0546516a120c00d0482313a13fc0052089090600389370dca08c638892b9000a0dd20e3c71300fa1c320acc12f04fd05360a682fb19f6517444f87e918664fcc671414f85e65aba07dc281074a04bc5df40e78ace05f4097817f02e215042e784c90ba217140a784fd2aa613fc1b280fb27fa039c05e934904821afc3b040e78ba205c4a00800706ca49b42e2955302b21afc0734159a4ba3614a06829a81cf17440b8940127fa1c942e290df07221d6c32696d91b0a039a07dc565007a171407d81590b9e13242e88231045212b412b81c68463173c26485d10b8a12b414f82311b0a42a20acc5d10b9e17140ac84c9095a0a7c26f90a881f702f407d85fa89ff173c26485d10b8a13fc2e784c90ba2001c2569045050113fe26c8161095a3e8c822849889fb174402941d1824202220e3c1d1038d0a7e14f84bc882f121c20b44f9849a4dc227ad17d2a664cc4aaf44f382ee1e242a544ed860e0bdc19144e7828a313a13fc1df04fd01a603487c486570eb4b1d41db8252522c0ed9457066a0cac2c844e580ca05ec78c407d80fa1c24a4f409d8b0e0782011c09d0045039e04e80e6818f02740634069813a01a2270c09d0a3d137e04e84fc840f027410344d9813a1392044c09d0111135e04e8d6a898f027436f44c3813a5ec2260c09d25f112f604e8c3e89770274261437d813a0df2258c09d16d9127604e86a2893302748fd4497813a5832247c09d2849121e04e930a88f302742fc446f813a25d2235c09d12f101ce04e807288bb027452e4451813a26aa227c09d134d113604e8c08889702746184449813a30a221fc09d170110b604e8b868853027459f4427813a2de220ec09d1481106e04e8c60883302746614401813a2f3a1fbc09d16510fb604e8cb487c3027466b43df813a33ba1ebc09d19110f4e04e8c6c879302745da43c5813a27621e1c09d13a90efe04e8cfc8777027467043b5813a2fc21c4c09d18390e1604e8c44870702746844381813a31021bfc09d171d0dde04e8d1286e702745c8436b813a339a1b0c09d19e50d6604e8c8c86ab0274685434d813a33aa191c09d18790c8604e8cd2863f02745c54319813a336a18bc09d19710c3e04e8d10861702745964307813a321217ec09d19950bee04e8d0085f3027467c42df813a341216ec09d077d0aee04e8ba2856b02745fc42a9813a2f6a14cc09d17c90a4e04e8ac8851f02745f64289813a325a140c09d196109c604e8b6484db02746544269813a3042132c09d1785097604e8c52838f027457d41c5813a2c6a08ac09d162103de04e8b0481e30274575407d813a01f438480f1077e14cc2ff8179030605443a78593238a03da084c7e32aba071a078c6ff111e0974182832081df0174bef82a90726126424d8307005d01f600681150e0e01f48f7955e80fb1c2439186ff111e1c1c2ff81090d4a054409081771382027403e81c5291603c48e2800901de0fb208ac1210e461bfc13281152a961bfc4474265aaa61d3c2e5818884bf119c234845c84b302743cf883b0ac61bac039425190fa0132125c09d283d090632786470e4211bc07a8016847724648f94237801a534a116d2c1281a17720d3c847109620943da8d57034e142c0d685dc844756c4ac685dc81af02745688ad915aa00ec0028ab7074a517444c9127040a2b6c36d867901ae1d12102c005001a001c0fd8053280208b489041f98d0a107a06bc5b315a10236568809d15b22b5404688ab22ca035a046c08d15b6319c56a408d813a07e4566800d15b20e6c56a957500a622641498ad304f605d404641f9801a2b540fc9401040907e604e815d04222b4c0068ad915a215fc42488a3007607e4aba4211801a05b413d40d79262035a104c00503f500ee5508205013a08445668ad900762b6c1048ad315a21b6cb8088ab22ca51740ea8ab68413027456c8005156e08242d28ad08423027456c865d07be00ec56d42098d9a0f4c260420595aa03345504201813a0a441698073016e0b9ca3092f726b9)) (q (ReplayFast.packedGroup 6 0x336066827b19bd033605d8c6b07be0e6c02982dd13a200fc05d8c6b05ea0f7c1cd8c190a2e165c3ed81ff05a102ee0078cf107be02ec1d68391074e032e039805281770f7c01f8435184d010e1f48016805700343954017801a1c84281801701860f3479b4017801a005c3c79323097e1c8428181fd0d26001c015822301a603a49078005151207ea015c00d0416171406640178056005c006877b097e010c06580c28057005c01584bf001a1dec00b81330176333c5b58c5d07ba435c2cb8c932636118406140bb897e00343bd80170266121405d810116ea50ac28440bb897e00343bd801702661a2405f8189017631a40878597021a09fa0c4c3dd02c6390c35d8f9682670c841a6831f05be0c1c2428d4923b21422087c10101760af462e89e118d1005e007800d000e12fc11680cd0ec6082c07c8175036a05cc10480170515033600680f90c0a082a021c00d0b721d943b386bd0f7100ee29696788027189412f82a521fd003e015800700de025c006912124ba0844390800f00260c9c01d961b21ce51ea01dc06f001a00ac390809704224974890800f00260ec402983a5064e02dc16983f9000a2cbc59a8b39166e2ccc2d195cb2a864c02009c10500760b9c0c080cd016e27ec002826f2e661b346958882801f00ac0378097001a4484082925d0422003c01d801305ce060417180cd079a02dc55384d3000a2ab4150826e801f00ac0038097001a448492e83270762010c00785dc808700ac1d880070b7a025c00681b500560ec4123800722420bb4112804302e605f493d9348808719b4146402b805601bc04b800d2242497410880c30196043c6728b75197e177c34181f307c6121405f8133161a20b419383b1026e0b442cb812300860e947914133846a1f4cbc4410f8422025c006925d224200ac06180cb26e601bc2d3852d021e2dac5c18861088a183c2ac882f242e1284ae58b62821f084404b800d24ba448401580c3019614b40878097001a497466780c300de1c5c890813302462f2c36687bc8267003417389111601043e00680c30422025c92e91210056032c03780bf021e0624ae58cad064e0b9c58f86650c8a0b2c69181331a2d06260878847108a1f543f493e927e62c7c0918be8819733745be8cc7021e33d2021cbe9021e2f5a015c043001a1a2c06180972242497401580cb06660d92065c00d00b230ec78b4043801a1a2c04b912124ba0eb49c995d9098a0874021406f812e0034890841700de025c006912124ba032c0c486bb22360e1c0ae8211064e069c190838905fa0a242d3852d0906161442287e927e6001420041a78b62069c18f843f04e219ec29684850a1a16140138847190210b20d3c5b10782003492e80bf034e0be49298616834f02fc1e0800d24ba001c0d384d704da0804286961b1bc1069e05f85b1001a14b424281a70b0901be04b800d224249740c486bb00de08441a683bb0832001c10f83270461087e213834d05a602fc17381151a2e19843224189812e003489081892692105a100c7211baa31f43634189819601bc04b800d05fe0dec2b3811d90aa1c3446390371caa07c40d981888197025c006912124ba1dec3b182210ca2001c11680cb07265cfc23140cb801a025c92e91210ef608840038765045a1d8c3288fa900de446c0b4816501961774236820127ca0b9c243811c84031b1418288550e1a00bc19883748197025c00687630ca23ea43b2864f0c8e49742e4817502e6132c1c5885506ea1c32037c097001a448492e806f0ef61d8c1108651000e3ea41168365092e091407c406f812e0034890925d019608042ee8417064e0ec4007d77900de586c0074201812e0034890925d281a080402d80c30642116418f4201801a025c065824f0ec2172492e9121036a503c0d68211082e0c9c100821f016e131c16982710a1a259a100c41707820c5405b84d7098e0dac10084d305a610b21b5c42707be0dac2244315882e56b41768225062a0dfe24b8f16849f025c006912124ba1d7c20b8327076202f4b0d85d4844308841a640cb8782025c006912124ba08442ad800700b6030c190834d063e0be424780bf04420d3c52788330d1620dc21d87ef2185025e00681fd0eba0fa406585d9168e176c6b480968197032ca07800d0dca1af40488171032a001c2a2419586ca0652065c21103fa503c1f4875d001a032c35f8f5d0b4e4d240c0422181860c7c190810f05bd08061c0838306fe043c1f041fd897e003435f81fd0d264fdc110824f0402479a127d58d2666093a110c1fd0dca5b941b2420b947208820fec1fd0d7e4f9417341fd801a082c127940f0d7e12fc25686e507664f94127940f016e3c5c23a81fd0596035a1d9c09108c5082e35f84bf095a1b941b294f5041602449a0420b801a06da100c00d22361afc84a84bf266605d40db40f98442503c23140cb8dca10bc00680cb07d203e45878c2726d20f3427740f98dca10bc00680cb07d21afc37493e515a22c2c58683cd069e1844845820b21b5032e1d986e50dd210bc00683d10782004c07c84f90196112461296f104022e62065c34f06d632fc67280bf03e6032a1b5c34f13d60dac969812317a903e637286e9001a0f443ae8013084e2d0c5b98b7716ea1b241a780070cba03e4b5185d90592223405e9165072a45b21d9c6bf0d9e) (q (ReplayFast.packedGroup 6 0x1b40068015009601a2050c06d001a005402580a1008601a61738069016d028600680590ace4ae413c85a100da005c1e0802d0096082457381ed15ed01b6006806d0123122c2dd82370a3a02844748c7101ce1082036c00d005a012c03680c100a6003404840c1a572183c5808b0d10c24df458f406d818200b4580805b0d922c34036800f15cd0306006804b0182081417140c18cba005c1e0802d009645b444c80c115fe0ab40078ade81830034016804b067a003c102813a814316ec9a84097869e035a048c00f000a09d2046c16d26f101e602593b4805b01e400ac21101661a4c10880150b72003453d810d005a189c2ca815d2236162406b8453264e0234047caf90a5e0972046c0d70096198c0a2969723aa22948b6808f160622fc590407980f200340fd809722420602025c0c5009602341d38d7700f3001458b404b80960e9c0468079074a2b2c0028b2680c7025c92e404b811a012c39283950142057403185a9090a024489488ab242e541c2c2852b084a0bfcbaf813904c60b52048c4850b521ac48ba858480c702341d380630dba035a031c0c12bea023403183a5074e22ac8b28091007e1b24714933d1575024602580a102d20234031839505fe0244097975f0272063cab684f300e61772060c08d074a0e9c55e8005160102863a1806300960e940509379007d02861d3808d01ae1d0c02593790d920f3c04680c5074a0e9c562938510ca4c6c0d3408d80c6012c1d28717064e023406080a1007e0d9436486d101c6165c5ca84df079e03ec9a482f100e62efc6a88f8b23e615dc9aa40fb80960c9c05080c101c6165c03184df06ca446c0398f1681c7023403183a5014200fc06089c306ca01cc53590a481b3183c03fc66d024620b403f40c1811a1d0c025882d00c603141d28395014200fc5cd86c901822f2434287d9115a2134adf860f0cda002c03fc5e900fe06ec218803d005e05a4b3f40c1811a03141d280a100c600fc3a1804b072a2e6c41682470e4a19b4005805100c2184c5f08bdf13d62ce2005c66d048e0c14a8881dd0016117cb6640a18246012a046c06300e6012c03c8327024603140a68063074a2f14b13836509a901e6007804a80cf001412d8b1680c7012c00780c500960e9c0318067000a159c0918277011a2c5c5938b0d02ba0f3c06c406780c6031402583a5074e019c1938ac115962b14687816b1579019e03180c500960e941ca806700f22ef45e283d50b5a4f8c42491f702ba204c2fd8bbf1a1e2ee4336869504e501e61d28079018a012c0a680630e4a2f74bc995cb0d4e1ab442287e9062628a401e8503174a3b4420283cd067d01e6331804b018a0e9403c80a10b5a47d2050c3a52bea1b6c36e8b9880cf03141d283a715822aec565848307aa16b49f891f50e92212424a4063874e06240258063064e0e942b38ac50e5a0e5403388131031019e1d283a700960c9c56580d70dba031456086792be622c43d988ad10621fa42d683d5186e23341ca815d02d205940179511084a0fcc527852d2b16059c2f282910ab206ac29f8405080e06c4244845b01820d04071813c80c70624062804b074a0e9c0d3806701fa2f145de80fb0cf20e5409595f311621ecc45688310b5a0f542b3882d24da2e5436e806302ba05a40bb810f2d9a0b441488a4f0a5a562c0b385e50ab206ac29f81b10912116c05080c104b2361a087c305073a2a02031c567105a204c9a486bf023a2a041ce80a9031606d42cf91c500c65ada07ec3a5018a06241d381a700961cb42cb80798ace05345cd86dd07aa2f8433c86eb00f205749a482f1151e0d1420188172d6d01e65cd8bd301fa05341ea8be10cf207f4ac586b71ac1019e0c4872d0dd6031402583a5072a159c2a2927b0a5601e4033838b02ba0f040fa85a103fa165c5e2894712862e541688bbf0dba4f6cac58679115a101420381b10fd220c409e8561021d07f60a68b9b12ba25645f08bd30dba4f6cac58679115a101420381b1035e1f843f4801b027a11942b0927683eb1cb406283a503fa165c5e28b9505a213ac0fa8bbe83fb05345cd8be117a603f40fac6dd2b1619e40fa84070a16006a0d3cac10b2e2aea0c4c1890ace4ce20c4c0c500960e9c0918005162e165c57b4167835e0692062c04b072a0482025c04b02ce03141d3839b15cd04060a280b2818b0014025c101031203141cd83a5057e012c4bb827e82030e6c1d282bf009609fc062814512ee1362025c0c5096202241ca8673016a04047a38721002e00340d396e3054e0b840038491009612ac01e85c90865069e080818981663d1a080c39b074a06241ca84b102025b8c16480c50cba0e6c1d281a7057d040625880c50cba0e6c1d282bf020224b416981a7a85a2ea42d4922b115e214c40f4189879e2e4a059c3eb002d01260598048826710e423980ad0a85047e3e688ab073e508c8f59146821f16b436e9593149e14b40a18558819b34b401f40bb87be02ec63580cd19e2032c2ab805a8197033467880bb18d60f7c065803f1312309a065cb0f021e0edc065410f817631ac1cd83de819b309c066815d017631ac1ef839b2d2e4754452808f817631ac1ef839b011e016a086c00d04f5033600680bb18d60f7c1cd8053019a0edc587811f184d033606685a1007e02ec63583df184e0d94535899709d1) (ReplayFast.packedGroup 6 0x2fc462860c817f0d342d986e307ce22c43d983e50ca21a3405f832081c716cc37183e7115a1fa445788a70d0e0f940f9927f0f060d0435b86ef0fc103861a682f906f20c1c12687250a5a0f942d986e301c60ed417f975f26860eb409781392f3a05740b4853f01c20c840d686950246063c14e80e700e655b42ee40e7825e159c0ef82ee81c71b8c9f987e9115a57d2070c5b3295a564c3d8863b028d01be37181eb00dd02fe05f9797035501be1a7834080470dbc011805b069a0c3c0b182f901860c849c788ad0fd2159c29982d527e60ed2031c0c3069a005c1e0806f00c624dc18384ed00b645f417c852d0b4e0ae2037c01701860d3419085b100de1b943ae88fd00b501be190834d018601bc17c85b9299e189c349822080df16c400b83c1090a01bc296871b0dc60c1c2768163033a14249eb88450fce52fc660805a815f0bfc197407789820c642d88360801300242ea4063801a018a035d66927ea016a02fc20d056100f637c914f00d900260da80e101ce1744057805301c601ac02f85c50b9e055c01e944d00ee00242b6951c80ef022426c80b7052a436415985ad09ae0e6c639403d81ce06d407180af00d6017c2e285d10b9e055c07d829521b201dc01e8d35045e575c15981290df101de86c807708fa076c15986f881f7017c0ab80e7015e1594004c243036a00f469a81550011039e071806b07dd038e057805f0b8a02f407a80e1820615b487c40af8ace51e402f406b815e039c02f85c50ba201ac11582272b464cac3b086bf066a0d92057c05f0ba2171400783b70cea0d92036c77300d9017e02f822700d5017e2b383652762173c2e8805f078217141a2855b09e20014a0783ef0186016c3139783275e1afc35e81392332163c1ca80af060e0fc457340af815e5e6417c40af82c630d475b91d50b4e22945868a33069901ae2b2803c80bf055c03580f50456017cb1a406b80d6005c2e285d10b9e02bc86c80e102224ec415983bd04d61be2070cd5d0e06052c79b40af802e037ca0280ae80d7366400b85c50ba201ac05b90d908fe16cc07f406b9b32005c2e8806b01c205d40b9825681c3005c14a9341015f159c1b2406b80d6035a054c1e3010f02bc05480868197012c02940c582da03ba060ca17013b0c340ec409780965f8203cc6d52e02012c36489cd079e56fc9db834f152a01e41ad8469043203848d3409582ea554a047c5b906d9007600e8f3680db33b42d88cd480d70f2c1e78ab4802b01ac2b8804b00da0f5400a81b1012a023c8be80c1115a22ac459884d22ca456404e840d0da244cc9b78aef11ae236404b40c187aa1374afc8afe813b01ac8be806d012a0f54025936f018a1aac36680c1157a027457f40c5a6961cc2060c06b0d9a0304065843d157d030636686a70d5601b41ea808f009601ac04a914711664564206936f22fa030407d8abb0ace12049b5933b158a299489a8ac2818301ac025806d012a0f5404ed147115a20c4a4f855b13ed025e34286c915661bcc4649133043210ac4278598811f025c035806d07aa023c35e86cf22fa4dbc04e80cb15fe0b442b38685083e0b5455f409d809601b41ea806b002a025404786cf0e9222ac8b2936f22fa22b44188409013a2be407d8663293e1cc42ad86ab13ed027603683d500d60254367874926de45f445788530ace035c2ff8435025e2b1455e910f1575023e00a840900d601b404a8533011d02562d0932511bd023e047806b0e460254090816d01c5025603683d5012a2ba408f803e812b01ac03683d50096159c9b581c70872183c310934b223a498c45788ab10a645944f687310d9a2b12047c06b00da0f54025939303c2453c2c988df02ba450421e8ae8802b01ac299806d00d6453c46f809d012a0f5400a804b018203140ae9141011e2ba43768898818b164c2c781e101f90306036806b013a0754060409d80d6012c04e85670bfe05c40bc926d1d890276035853300d65a7c04a87230096164c2c7809d018a014c0fd80e386be03ba062c09500d602740368015009601f42e187ff1dde035c07e843501c5025603683d500d6005402586bd0d9e453c46f8749116645642078345018a458c2c9858f0c9602543738eef01ae10d407183ef01fa07940858fd90dfa0b52085c5cb021600f207ec2dd03f6172c14040e3a29e04840ea8abf15862af426d8567088a395c76540958e9222ac8b2804b01c6023c0ea80fb06ae025207dcb0315f207e401f40e3823e038c3ba805a81c7012c9a5916c811f023c8998ae8818b05740b6914115c2562c06b40c181ae0f5421a8079007d023e9b78adc80db01ac00a808e80d700b4035814d00962c24afc88ab22ca01b2050c3ad00a501ae016806b011f2c4c59380051596517444f87e927e6035a035c5ad07aa012c035808f15ee115c64180050d9a069a047c5ad06d204fc586406b887219ac035950f142e05ba035c49f0b5a0f54016804b0872452c250866b0aa648eca8784c92c6e56ec3079743091a16fca2080b108e2021c0ef81bd141257cc45788ad115622cc41288531062485c8b29159011e5f845868b01155e1b6c2968a53122a01ac6ab83fb059e1b0a047c6cd0e522b1453f869c80db2c5c0028011158101a645288b3228d00b603480a100da005c006802d01ae0fac04786630b2e22e418040698086)))) (q (q (ReplayFast.packedGroup 6 0x7ec0079119238a006442f8169010a4e640bd817902ea3f646d98107036e00740d8803101d60c94172962d2a5a56c421b90330672402405281b9099d021612a81fb020a0b5c05b80192232217c0ae800f238a032c02983a305760ad441a958b055100660fd9119238a00644449319223258a407a81350109006688c8797003204d41928084811b4834931408b801e01e6039820880eb0a8c7a94071800a0002037d7652ee50136177804d024a0e742a1406d80420d1402c405d85320d1c2254021804200f44cf8037806e001c000403d804200f453580170782125c02d800f00ba0ab4162800080d70034048405d80ba5b5c01f402180d60084000406bac4e16d42d683fd22fa267a010d627092e016c025802080cf0e540e8405d88ea0a0a02dc6c90d9a00fa02aca330199013e36696b8809335dc14c4043876202f201ec04b092d00de006808e804f1a04013402f82da0caa016c74302c1008e025916c8027003492e40038e4201c2000c003009e00040118013001e31a409f80490481004e027802f0002008c676813f005e004a001c003078e00b4000816300462f5c36682f5113a165c035402d809e000401185a7027e0ab444c808d088e18d4a4c40038002058c0278023078e000c0068053076e00b401b8239273e22e48ea8597114a45b4398805b0d5624dc2b38841299610e46494003809e00bc000857100061be428b8898805f030c00085ad0e86008c025843527b657248fa808d009204bc13f9379075a0cdc0b2816902b200ba001c0010046000c009403780de008a009c04919650006000805b0186008c00980370a5e31ca01bc013149a3374011800100b61b24061804b013a227c44c88a50fd22134893915900f2003c67d4013802600040ea807309b60652009c03d002600dc391850307de3cda01ec0430002030c0098533007a00dc02d85c300aa1d1c9ed88ad0fd2286ca4f8bb080ab030c011800100b6321c0e0949f17e5010e00080130a6600f401b80732f75004e000805b0186008c006801720ae0fac047890109cd000603380430e461bac061853300da25842b3917d0a0617fc9b5933b00ea03bc090805d2aa60fcc1bd888f0dce000472b81250256060c06e81090c2a01542e386030026022c44482b703ae0ba47ce92770c3e3d42045c615121e178c0e9849301160d2c93b878b1056146c2578d8080ab495402a808480eb010c0b6806680db010c299970f00cd01a614880b280cf019c37280750085019e1f7803700861bac033806922363cc48be806d1e66172c2e18f2f1d8e008c0368f330b8e3cb489f84af1af6510402584e480d30fbc01b80430dd65a7c03684db1e623ccc2e585c30b8e3b1c032865b1e5a510489f84af1af5019e4a58f370416446cb4f8d3280873374061804319f61be41f2806718e6013c05685ef01622f840338c730186010c67d83e50df2159c01180bf23aa01a205fc0c319f60f940119237186a2c5c0ae812f2bae0edc12882d48163030c0338c73008633ec4c48022815b1f9c3f49143115a473c31e96e080cf030c0218cfb0046019c21a8be080cf02b402186f919f6159c061802305aa019c025866529b502b605680c3008633ec1f286f919ba1b8c01186ad067e1fa44569264815b008c1a280ad2ebe4352056c04319f63374011804b2bf21f5c04e40438ace003402c8937068a331c0568c7300862df411695e8815b24dc66392b90c1e01641a280170782337406186e300460bdc19f87eb0fce229c8a19125246e33d44058b16813b008c398866300923292046c049177d01d600685b90c6501be024934a80d70124168404f8096008a024c049009e018e8a581dd015a524a027c049009e452c2508229087255642a585670ad20b1c0b784b480930124245914b094208a4095818480931284031804908fa04ca024d14b00c607742508229087202b42a1815300920762031d14b094208a402781e9004601bc02d86c90232183c0e4808d00ea159423d862303b205dc0c1809b02fa204c2ee814900c601ac3328113114222643e588a7224e099c11c8c690b420034058406b8046018c0358ae6811b452c2508229087218b404685fd02a60272046d14b094208a408b84b480df2914161806f143e023402c961e80df0bac011804b09420b0c9be860f00de2c5c58f8b0110c22c32037c04f09420b0c9be860f00de2f5c5f08be910c22f2a037c0230cca008c3668a4526fa1284307806f10b622ac0468059016233b469e8ce48163008c0588cd516f6333a058d125201e341a046c4a103e2054405881d880df1b34a75406b80462b1458f8b01161a1b3417a831d25164492031c3a9073e0e84562404fa296077c2508229087219ac03194930a9614dc23e804f0aa6133407983ae80c7452c0ef8127025a013c06a40238646008c187800d00c5008e1a686e30e8616cc1f2808d063e0f9c455914300d60c1c2768379094a0be48be802280d701bc046806b0e86159c09783ad26f20fcca88816905dd0236070806f087a01aa037c34d076a4fcc2d987e9198901ae1f2834d0b66016c03783b514361fa4456806a80df01bc02d84c30e860234070406f80b60d342d986e3063e0f9c45687e900de1adc660406f869a016c18f80e305be130c1f285b30dc60f9c45687e914360ed4418806f0d0e1f842ac855b0876) (q (ReplayFast.packedGroup 6 0xfb43f3804300ad0046038801100522f14000945d113e1fa4008802918264fcc16840118002003c13f80210102134401b8017001a0fac065852f00220034007800500b10206007827f00420bdc1e3804b006e003416886e30a5e004437289370cea32442d08163032e52fcb76406587b23cb2021c3452d7d00a6014800080831684004402987aa022c02185a12cd222ac8b288af10a6001432e8029008201941d8866d00fe0c4c30789ed0592574ca7481dd010d019604580650d9a2aec0408b9480cb024404540418082022a021c005011613acb3488af115622cc429916522b201042b3808b0052012c02d850b0bae06b420882c9008606a202dc6792dd2353c04e80148083016c04b402980e209fc045808f1312024c5de8747007e250c4a383db0dba01943a1800122fa19e4a82865d177222bc45688530fd20cfc1a18345042e07ac00485330ace1514014817f0b96032a014d17d0ace14cc2a1933b09b600a406883ef00823cbc0a18f2a805345f42b385330a864cec26d800909ea0cb41f780291bb5024e13f82d90115023e038827f172a022c12482d0811709a416885b3079e022cb7088ad0fd24fcc0388264811716cc3a1863b0d0a0a248be826d06f209fc9ed88ad11561fa490b93f32a0e5ebc13240498096027c024408582d2094c1dc407d80960ad41d1830a80eb012c06b83a3057500f61c2844b089223e4134403980ea3d0a017c05b0e6100a605c81ef04f9009600480e909e900260008037001200f48be8129005201cc01281bf005e04849cb8f5d00ee006400a4025807a0024039917d02520094b8c8029036600e4098807c807300dc1f74009923a00f40948029272e04a40458121007a0214044917d004a5c64aee808f00120a140b883ef0071023e0458121007a45f409480252e32174c1f7807c810b022c090803d22fa04a4012971907de0212045c095007901f67ae84771e6d01ae00686b8807b00f48be8129004a032407680558bb6175c2b38072807b00f4049803d084605b40478054807b49b40948029239617fa015c3d5079a0e12004c07d0011008e2d9844880430084000800f001a008c029844d072e01aa011c021011602a4000800f089a00f4225402181160004007800d0cba032c05480110d92008c452800722b202c40d6802b0bba01c41b2802101563c5a058c001001a032c02580170782103c686806d076e0052054c001000e02a2056c191081d022e00080050002003400789370116005c1f580cb00b307ec001c007001a1b9495c805906ea08bc00140aba23649b409a849d2ef102a6006810d0b7205d42ec408b92c20004007844d089624dc1c484850892142442591d52dce01ae00282ba807b058c002806b001a00f41b2824480d7003401e81868077169c0b1852d0daa0bdc0cb83d927ae1f9c41785548023003c0088c75002e0f04006808b0176004c06583b7007e1f343f393f3185d004604580130022003c05d804b001a032c1db805b007e5f8444f87e927e6301a008c0bb002e0f04006808b0026012c02982ad076e2264008803e804f0034104401380260efc00783d7002e0f0401383f7047202ec12585a7007601ac1f0402780c6004e1f683bf004e004c1c14027877e009c1f0800d005616ec05d940f2bcd009e00783d7077e058c1f6850d004e02ea009c483001e0f5c374868b00260f842d584b3108e142405d409f87460712037c163028a1262032c27f05ea28da02ac05500dd017e07780ab00ca0b74067805f13f9015602a8ddb03323b1a01cc1a100710246025845680df02447994061824600041d8800f00de1384037809f07020bcc03086dd037e0efc33c85ad0e8a22b43f4849707ca5afc05d409f80c206fc03786cb0042027404f89a307ca112a030c00f037e11e403782fb06ee01841aa83851cca14b41b04061801e01bc1bb800f064e0c5c41683b1048e1c941c2809d2826224c4298303063219b40058060813b183c03f406f81520c9c132803f037e027403740a9876201cc065406f801e0ad4235846f05320aec2d68679230a22b43f488af10a61b441f284830cbe029435b852d06a601fc307809f0b160d44037407f8762521c03f409d813a197c00786ab0d4e1b243658299056a120c15d80a58cf219b41d882470b5a0f948c288ab242e16140ae881300fe183c09e82c9050e02a4a74409d864e027436486cb04c9027604e8327015a02941ab886504c902b60078327076202b45de84e104d902b604e809f014b183c41680a52a2a521c0f3839c814b027419383b1060a0294136826504d20d2406c809e814b0c1404e83b10a7a01fa04fc6790b5a179a04ec00f064e0ec45e284e1062d02464828ed2803b51040bb806480071a4cb7a80070ce60074001832906c606cc04f4063816a19cc031914b087204940ee829e811f00341f740859e32036c79240558336068c6e8401d8dca001c388401984aa0b5c05b911903f6003c08291c5003a0f0402a801902f205d442f83d5079a3c5c0db8ba507fe58b410a4055803a0e54010825505ae02dc88c91c503f6003c1ea83cd070a01544529159082a064c78b885f1f15007612a82d7016e44648e281fb001e04141ca801d0042422c20682af2732201440188011c6e3e2c3f49165224e067c02a9669056a0e1450d8376803b095408282d7016e) (ReplayFast.packedGroup 6 0x560508018801b005c2688003002a003402582d70cba0f5433c800522fa00b422b808d147e1a9c366821b01ca006c4aa895117a606bc0d8846712ee588200bc0030e86005c2df801505ae19740018017005a0f5402584570d4e006c28580e5035a015200bc003002a003400383d50082012c33c926308ae22bc366885303aa2f1c9b7800faf660042006c04b05ae0f54251865d0cf257e42d986db115e22b422b808d147e006c07287cb10621aac366821b249e119c0d88035008e49dc3c087e106b9001e0018679000e00342a48014801b000c33c83d5001a45f42609263116645644559143115e214c3e58007001e005cb9c84510ab9005e06b8535000a0a4a003c007001f00142584007801e0f0c1e280070cc20b5c006857100060f5433c917d09820f4c20d808d147e1b6c0c6850f0a22086c072850d035e00443c088510b3a000c1ea874307de5b4c798400f800a001c001804b07aa128c33082d7001a19e400485a1011a28fc22b821b0d561a9c366801b01ca24fc49e8bab1726119c0d781b1039900360018005041212c4039800d001e014a009c02d08ad003600695c9002a0712007c3d5000e003c4bb8bad009e3002007c065079100361ea867905ae19842a4844322ba12dc1d583990472200443980312b925324208840d2dd2117404181af0362073a001c0050005001e00a80f08007009401083cd001e004c17b80070cba012c00186cd28ba5c6c3e6834728be013cae6889f0fce200c0ad81af03620054119863d047e1f7c206803306764fb44eb82c905b6011437081c90f6e07dc8f1807b0f2200442898778800700840068017019607ec1f5852f007e24dc0014007804a003c0034013804a003c013400780260034003813303f5009e080801100c6009a012c00f09b200ac0128bb70d9a5174450889f10a61f7c01c8c6300ae5ecc18180150c1e0984a42405780d6004201cd17d029a00e409f8c6e804b015c015865d004a053445c833d0b2e2f4401cd33d0021009600784d90012009401c80730ace171c2ff817702f249b42a3936f002100e601283c7001e0fbc4be4025801e00dc1f78039004a03e202bc3c70056197400784d90d9a0bd4977815d02c605340048533006e032c01c80438b8a395a01cc3ef09b6034a01bd55f0936193c325800922fa1c8c03985670b9617fc1f78503024a017c06e402b801e136415a8359002600dc14b814d00565b9a01bc00f00260d6415a84d902ba264c015c04322f220043fb87df06b20f1c009807306ee0824a8683572d1e02d41b9840d0392090ca81400f8056003c01b81bf029a0c9c008804b0b2e0ec439285031e4500de015804b001e005416b801900e600dc01c945d009e22844298057029a014c025800f027e30aa02bc00f22fa525460f910f002100e601c802b0096005400c80730ace003c16b872500ae04848be8533292a3fc472b8bd10a0600442e3850d0281015e007802b002a012c00c8073029a015c5ee40398056005401b804b003201cc007815d02da053401c8bdd0096015e09f80538086004201cc04b001e517402788a1113249bc01c40378056012c00c80730ace003c1e084b9079a09345d2945d1142226493780c5029a00dc0ae8039985604fc2d3829b2a0d00de1c9838f058249ec72b926d25fe00dc27b402b801e0ad41c282f3068e00ac02981bf22fa019ca4a816d06160c641b0803b09b6004407782d72d7e0fcc3f587e90072209440282ab09c6102c0c88ea680a7003c0298327061601f402180730031014e007814d0e4a00442418053076201842b384bd0cda01fc005860f0c42013402b80990109014e007830b05ae01f415a8385068e00ac20688050fd24fcc1b040198032014a035c063008601e2034c401071213ec07b406589f6113202bc31906c20d542868308808729148a584a1087208a406040378b2e0042014c0090b4200dc06f83ef190636ac25790ac8027004c014867d06e619dc1aa863d06b20e141b086e3000a0ad425d838506fa0dc43fb87e9258e07ac52c402980260fbc0144039904a214c254843b088a0d5400f95bc8053004c1b0838506b20f6417b803b00520bec0b1852d27ae1f9c01c40298022004c014835900ae1fac0214057870a0f64004801122fa0c64286805700760d8441284a909c6111405c83550d1e0194936911b026e029c1094065802245f418c850d00120f6403280598b8e3cda02bc5c9281e3cb2021c01306b200e61c283d906c21b8c9f6803880530d641fa80288077168400484bc8073001415a402986c21c7432f8373047a0f74014917d02360bea014c65f063201dc10384810a1a138c41083671ab24b0468d4013816601a40088021040600dc00983bb005216842dd803705fa004417b80170782001403682992d7e0e5c3f587e70fd220948a1880509c602b49fd4029806e0eec3498007001a01ac3138761281e1af401c92410a85004e008803700d2080c010806f002616842d3806b035a292401d4013806e01bc0088483001a005c1e08069040600840098029109647549fd803b800a0aa2014c037001a005c1e080110906004c00385850a561aac00282a9072e145c3ed8777029d004e371803b032e004c35a85088023004401483170002003c01b827f0932005c1e0826d001a008417b82d1000e14b401d85a727ae))) (q (ReplayFast.packedGroup 5 0x15140bc803701a500360018015002e1d0c1f7800d0022001c9d183d500125b4c02c400d802a001400b808900061d0c1f7800d116645644559143115a1fa44578853104a0f5432f800f22fa006415d844f08a211241c4844d0396443c254970903860b6c220823f02be288200cc019055210041e484a7221e138c88684290592203a00cd3f30a6a0f4a00bc015037e001a00ac003001a22ac8a188ad0fd2001400a80170032006c15d83790791006e9f996e70899006615496e707a5005e0018743002e001400688ad0fd20054063800707aa0c9c0088019055225a4224401980c2003445688310fd222bc42986db0a5a202c00c8389003e01fa00cd3f3080218241474017800600344559143115a1fa400280070e86005400b82bb2dce11341d8882d064e00f40ae88130bf6014434a91e4802f000c002800d115a1fa400a80070dba005c15483790a5a0f2419380110cbe120c0524017800600344559143115a1fa43ef800727e65b9c1a382f307a6018419380110cbe120c2b380170a561aac2a2811906360724003824700c20ec400187430cda002c18980870519005e36e80a4802b0f5422589690531003e3a1803a801b0f54afb80232cd1001e0028003000e035cafb88ad0fd2003414993f30229001e001867907aa1d0c006803b24c622bc42988b322b21f2c046860f002a1bac00d82d7000e005c1ca83ad147e00d42088345293a00648be93a1001e01a200cc003004206c40d7867907aa023410d9263115e214cb748467115a20c402e92770032112429689f6803313ec00c402188a213ec2354017800a000c3a1800d00760b5c33c83d5002e0d1451f83a3000e048493188ad10621fa4046860f002a01d402482a90dba14b42ac8341087617cc0f58455051d005e0018743000e048400d867907aa003401d9263115e214cb74850b002e175c2df84d105ae0054046860f08ce22cc8ac87cb2d6e0e340ae911b0c2a008451f80350822086c0d8800500ba009414d96210bca1072012c743093e23e401e84fb0551008600283a30036005c00380030cf20f543a1800d0076498c45788532dd2142c2eb8015011a183cb5b838d223618540ae81210b7e134423388b10f6622b43f4846b08de01d402482a90dba23e4a5681b1080a0d041079620802f001c001867907aa1d0c006803b24c622cc8ac88b10f660234307801500360b5c0d68413068a5adc1c6815d0349005600d82d7001a001c00183d50cf201cc05b801522320e54b1a823b115e22cc42991592dd2005c28585dc80370b5c006856700e602dc88c8b472c6a00141bf4019949e0aa200bc1ad138a104c11280af092d) (q (ReplayFast.packedGroup 3 0x1d0c1f78b970902129c0078b2e8027001400380630006003402583d50026000c006801112ee00243668b9a80130034025865d000e000c1ea86790e8610d4afb86dd07de22bc455881b104a214c8a19165001200140178063002225dc2b38bad059a44f4a708b3902ba08cc3218015179216d400740158d2a028c02681dd290e33443078bdf027a447cbf2400f8cda143488784e306220b2405c809b15350026002800700c60034001865d2bee22ac8b2804b005e45f43a183ef002214cc00780cb006e159c004911b0a8a171c2e5801d0051003e2998003001a57dc455916500961974017874307de136c00485670086) (ReplayFast.packedGroup 2 0x10006003400280070e86012c1d88327002201841ea86790012498c457885309b6016c336800b0626142c04385468013000c0028007037e00b2002c00700c6004c020801322fa000c33c83d524c622bc42988251036003402584570d9a00140088009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38573 : (runProg 6 (evenMask 217) (s38573,get4 s38573 0) p38573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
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
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h32 h64 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38573 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7513,(R u1 Z6 1)⟩,⟨(R Z967 u91 91),Z4504,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1614 32),(R Z5423 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2658,Z6935,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z181 1),Z3833,(R Z7696 u64 64),(R u1 Z181 1)⟩,⟨Z1121,(R Z4713 u120 120),Z1121,Z1121⟩,⟨(R u53 Z1874 53),Z5580,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z7107,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4194 u91 91),(R Z7836 u64 64),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R Z5144 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2025,Z5837,Z2025,Z2025⟩,⟨Z3087,(R Z7235 u11 11),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z692 78),Z4312,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1479,Z5290,Z1479,Z1479⟩,⟨Z2319,(R Z6759 u11 11),Z2319,Z2319⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,Z7578,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4546,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1700 65),(R (R Z5473 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2694 114),Z6976,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z251,Z3877,Z7724,Z251⟩,⟨Z1153,(R Z5058 u91 91),Z1153,Z1153⟩,⟨Z1926,(R Z5678 u107 107),Z1926,Z1926⟩,⟨(R Z2883 u64 64),(R (R Z7169 u64 64) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4236,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1315,Z5184,Z1315,Z1315⟩,⟨(R u112 Z2061 112),(R Z6173 u11 11),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7252 u11 11),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4356 u91 91) u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1509,(R Z5324 u91 91),Z1509,Z1509⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,⟨Z3408,(R Z7392 u110 110),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7632 u64 64),Z88⟩,⟨(R u53 Z1043 53),(R Z4615 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1776,(R Z5506 u91 91),Z1776,Z1776⟩,⟨(R u53 Z2732 53),Z7007,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z304,(R Z3958 u120 120),(R Z7762 u64 64),Z304⟩,⟨Z1178,Z5080,Z1178,Z1178⟩,⟨Z1963,(R Z5722 u107 107),Z1963,Z1963⟩,⟨(R u121 Z2940 121),(R Z7190 u11 11),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4260,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1366 u11 11),(R Z5208 u91 91),(R Z1366 u11 11),(R Z1366 u11 11)⟩,⟨(R u106 Z2177 106),(R Z6492 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7276 u11 11),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4389,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z5360,Z1553,Z1553⟩,⟨(R u112 Z2485 112),(R (R Z6880 u64 64) u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,Z7437,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3791,(R Z7666 u64 64),(R u68 Z162 68)⟩,⟨Z1098,Z4646,Z1098,Z1098⟩,⟨(R u4 Z1833 4),Z5540,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2757 53),(R Z7041 u11 11),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4160,Z7805,(R u4 Z351 4)⟩,⟨Z1209,(R Z5106 u107 107),Z1209,Z1209⟩,⟨Z2000,(R Z5794 u107 107),Z2000,Z2000⟩,⟨(R u57 Z3014 57),(R Z7213 u11 11),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4293,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1436,(R Z5249 u107 107),Z1436,Z1436⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6672 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3258,Z7296,Z3258,Z3258⟩⟩,⟨⟨Z901,Z4469,Z901,Z901⟩,⟨(R u15 Z1569 15),(R Z5393 u120 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u114 Z2598 114),(R Z6911 u11 11),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3568,(R Z7473 u64 64),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R Z7538 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),Z4509,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1623 32),(R Z5429 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2662 u113 113),Z6943,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u65 Z206 65),Z3854,Z7703,(R u65 Z206 65)⟩,⟨Z1125,(R Z4718 u120 120),Z1125,Z1125⟩,⟨(R u53 Z1891 53),Z5584,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2822 53),Z7122,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4200,(R Z7841 u64 64),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R Z5157 u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2029,Z5866,Z2029,Z2029⟩,⟨Z3097,(R Z7240 u11 11),Z3097,Z3097⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4325 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1487,(R Z5307 u120 120),Z1487,Z1487⟩,⟨Z2334,Z6781,Z2334,Z2334⟩,⟨Z3352,Z7351,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7587 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z4589 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1736 u42 42) u50 50),(R (R Z5479 u91 91) u107 107),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u114 Z2706 114),Z6982,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3881,(R Z7731 u64 64),(R u78 Z262 78)⟩,⟨Z1158,(R Z5064 u107 107),Z1158,Z1158⟩,⟨Z1933,Z5685,Z1933,Z1933⟩,⟨(R u57 Z2916 57),(R Z7177 u11 11),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4244,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1326,Z5190,Z1326,Z1326⟩,⟨(R Z2079 u120 120),(R Z6197 u11 11),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3175,(R (R Z7256 u11 11) u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u15 (R Z730 u11 11) 15),(R Z4362 u91 91),(R u15 (R Z730 u11 11) 15),(R u15 (R Z730 u11 11) 15)⟩,⟨Z1518,Z5329,Z1518,Z1518⟩,⟨Z2415,(R Z6838 u64 64),Z2415,Z2415⟩,⟨Z3417,(R Z7410 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,Z7640,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),Z4629,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1788,(R Z5523 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z7013,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4122,(R Z7768 u64 64),(R Z329 u79 79)⟩,⟨Z1182,Z5086,Z1182,Z1182⟩,⟨(R Z1972 u110 110),Z5729,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7194 u11 11),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4268,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,(R Z5219 u91 91),Z1398,Z1398⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6512,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3234 u64 64),(R Z7280 u11 11),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z864,Z4404,Z864,Z864⟩,⟨(R u32 Z1557 32),Z5365,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2489 112),Z6895,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3528,Z7442,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,Z7675,(R u68 Z166 68)⟩,⟨Z1102,(R Z4696 u120 120),Z1102,Z1102⟩,⟨(R u4 Z1838 4),(R (R Z5555 u107 107) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7047 u11 11),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4174 u120 120),(R Z7817 u64 64),(R u68 Z365 68)⟩,⟨(R Z1231 u120 120),Z5112,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2007,(R (R Z5811 u107 107) u120 120),Z2007,Z2007⟩,⟨(R u121 Z3036 121),(R Z7218 u11 11),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4298 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1444 u91 91),Z5263,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6716,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3263,(R Z7306 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z911,(R Z4479 u107 107),Z911,Z911⟩,⟨Z1594,(R Z5408 u120 120),Z1594,Z1594⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z6915 u11 11),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3575,Z7477,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R Z7556 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4524,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5452 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2671,(R Z6958 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z213 65),Z3861,Z7712,(R u65 Z213 65)⟩,⟨Z1129,Z4724,Z1129,Z1129⟩,⟨(R u117 Z1907 117),Z5655,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),Z7135,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4210,(R (R Z7850 u64 64) u110 110),(R u65 Z428 65)⟩,⟨Z1302,(R Z5163 u107 107),Z1302,Z1302⟩,⟨Z2040,(R Z5871 u120 120),Z2040,Z2040⟩,⟨(R Z3101 u122 122),(R (R Z7244 u11 11) u110 110),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4337 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1498,Z5312,Z1498,Z1498⟩,⟨(R Z2345 u110 110),(R Z6792 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3359,Z7363,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7603,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4604 u107 107),Z1018,Z1018⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5486 u91 91),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u53 Z2722 53),(R Z6988 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3885,Z7738,(R u78 Z269 78)⟩,⟨Z1164,Z5070,Z1164,Z1164⟩,⟨Z1942,(R Z5703 u120 120),Z1942,Z1942⟩,⟨(R u57 Z2921 57),(R Z7182 u11 11),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4250,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1337 u122 122),Z5194,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2102 57),Z6309,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3180 u64 64),(R (R Z7261 u11 11) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4366 u91 91),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u78 Z1534 78),(R Z5336 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u15 Z2419 15),Z6853,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3462,Z7423,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3746,(R Z7648 u110 110),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z4636 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u107 107),Z5529,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2745 117),(R Z7023 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,(R Z4132 u91 91),Z7785,Z334⟩,⟨(R u32 Z1190 32),(R (R Z5093 u91 91) u107 107),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1977,(R Z5747 u120 120),Z1977,Z1977⟩,⟨(R u57 Z3000 57),(R (R Z7198 u11 11) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4277 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1403,Z5224,Z1403,Z1403⟩,⟨Z2197,(R Z6529 u64 64),Z2197,Z2197⟩,⟨Z3243,(R Z7285 u11 11),Z3243,Z3243⟩⟩,⟨⟨(R Z889 u50 50),Z4409,(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5372,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 Z2499 112),(R Z6902 u11 11),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3538,Z7451,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,(R (R Z7684 u64 64) u110 110),(R u68 Z170 68)⟩,⟨Z1110,Z4702,Z1110,Z1110⟩,⟨(R u68 Z1854 68),Z5561,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z7053,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4180,Z7821,(R u68 Z372 68)⟩,⟨Z1235,(R Z5129 u107 107),Z1235,Z1235⟩,⟨Z2013,(R Z5815 u107 107),Z2013,Z2013⟩,⟨(R Z3073 u64 64),(R (R Z7226 u11 11) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4303,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1469,Z5267,Z1469,Z1469⟩,⟨Z2295,(R Z6749 u11 11),Z2295,Z2295⟩,⟨(R (R Z3312 u96 96) u120 120),Z7323,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z930,Z4493,Z930,Z930⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5413 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,Z6921,Z2613,Z2613⟩,⟨Z3585,(R Z7483 u110 110),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z7568,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4540 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R (R Z5460 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R Z6970 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z225,Z3873,(R Z7719 u110 110),Z225⟩,⟨Z1135,Z4729,Z1135,Z1135⟩,⟨(R u117 Z1914 117),(R Z5672 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7155,Z2878,Z2878⟩⟩,⟨⟨Z440,Z4222,Z440,Z440⟩,⟨Z1311,Z5169,Z1311,Z1311⟩,⟨(R Z2052 u48 48),Z6061,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7248 u11 11),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4352 u91 91),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1502 32),(R (R Z5318 u91 91) u107 107),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6812,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3380,(R Z7382 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3726,(R Z7622 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4610 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5501 u91 91),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u53 Z2726 53),(R Z7000 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z281,Z3926,Z7752,Z281⟩,⟨Z1174,Z5074,Z1174,Z1174⟩,⟨Z1949,Z5707,Z1949,Z1949⟩,⟨(R u57 Z2929 57),(R Z7186 u11 11),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,(R Z4255 u91 91),Z546,Z546⟩,⟨Z1346,Z5200,Z1346,Z1346⟩,⟨(R u121 Z2126 121),Z6469,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3199,(R Z7272 u11 11),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z814 1),Z4377,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,Z5352,Z1544,Z1544⟩,⟨(R u112 Z2430 112),(R Z6868 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,Z7431,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3784,Z7657,(R u4 Z151 4)⟩,⟨Z1088,Z4641,Z1088,Z1088⟩,⟨(R u4 Z1825 4),Z5534,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7035 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4143,(R Z7795 u64 64),(R u4 Z341 4)⟩,⟨Z1198,(R Z5100 u91 91),Z1198,Z1198⟩,⟨Z1986,Z5751,Z1986,Z1986⟩,⟨(R u57 Z3010 57),(R Z7203 u11 11),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4281,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1412 32),(R Z5231 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2215 u11 11),Z6577,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3247,(R (R (R Z7289 u11 11) u64 64) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u114 Z894 114),Z4415,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u15 Z1565 15),(R Z5387 u107 107),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6907 u11 11),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3546,(R Z7460 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,Z7691,(R u68 Z174 68)⟩,⟨Z1117,(R Z4709 u120 120),Z1117,Z1117⟩,⟨(R u68 Z1862 68),Z5565,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7076,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4186,(R Z7827 u110 110),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),Z5135,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2021,(R Z5833 u120 120),Z2021,Z2021⟩,⟨(R Z3078 u64 64),(R Z7231 u11 11),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4307,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1473,(R Z5283 u107 107),Z1473,Z1473⟩,⟨Z2304,(R Z6754 u11 11),Z2304,Z2304⟩,⟨Z3327,Z7334,Z3327,Z3327⟩⟩,⟨⟨Z942,(R Z4500 u120 120),Z942,Z942⟩,⟨(R u32 Z1608 32),Z5417,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,Z6930,Z2639,Z2639⟩,⟨Z3594,Z7499,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7516,(R u1 Z7 1)⟩,⟨(R Z968 u91 91),Z4505,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1617 32),(R Z5426 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2659,Z6937,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z182 1),Z3835,Z7699,(R u1 Z182 1)⟩,⟨Z1122,(R Z4714 u120 120),Z1122,Z1122⟩,⟨(R u53 Z1879 53),(R Z5581 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z7112,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z410 u11 11),(R Z4196 u91 91),(R Z7837 u110 110),(R Z410 u11 11)⟩,⟨(R u121 Z1271 121),Z5145,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,(R Z5863 u120 120),Z2026,Z2026⟩,⟨Z3088,(R (R Z7237 u11 11) u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z695 78),(R Z4316 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1481,(R Z5303 u120 120),Z1481,Z1481⟩,⟨Z2320,(R Z6761 u11 11),Z2320,Z2320⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,Z7579,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4548,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1706 u113 113),(R (R Z5476 u91 91) u107 107),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2695 114),(R Z6978 u110 110),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z253 u14 14),Z3878,(R Z7727 u110 110),(R Z253 u14 14)⟩,⟨Z1154,Z5059,Z1154,Z1154⟩,⟨Z1928,(R Z5679 u107 107),Z1928,Z1928⟩,⟨(R Z2884 u64 64),(R Z7172 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4238 u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,(R Z5187 u120 120),Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R Z6185 u11 11),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7253 u11 11) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4358 u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1511 32),(R Z5325 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2412,Z6833,Z2412,Z2412⟩,⟨Z3412,(R Z7396 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,Z7633,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4616 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1777,(R Z5507 u91 91),Z1777,Z1777⟩,⟨(R u53 Z2735 53),(R Z7008 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3962,(R Z7763 u110 110),Z317⟩,⟨Z1179,Z5083,Z1179,Z1179⟩,⟨Z1966,(R Z5723 u107 107),Z1966,Z1966⟩,⟨(R u121 Z2941 121),(R Z7191 u11 11),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4265,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1367 u11 11),(R (R Z5213 u91 91) u107 107),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6493,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3211,(R (R Z7277 u11 11) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),Z4392,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1554 32),Z5361,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2486 112),(R Z6883 u64 64),(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3505,Z7438,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3792,Z7667,(R u68 Z163 68)⟩,⟨Z1099,Z4648,Z1099,Z1099⟩,⟨(R u4 Z1834 4),Z5541,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z7042 u11 11),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4169,(R Z7807 u64 64),(R u4 Z352 4)⟩,⟨Z1211,Z5107,Z1211,Z1211⟩,⟨Z2001,(R Z5795 u107 107),Z2001,Z2001⟩,⟨(R u57 Z3015 57),(R (R Z7214 u11 11) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4294,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5254 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6677,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3259,Z7298,Z3259,Z3259⟩⟩,⟨⟨(R u114 Z903 114),Z4472,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u15 Z1570 15),Z5394,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u114 Z2599 114),(R Z6912 u11 11),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3570,Z7474,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z7540,(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z4510,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1627 32),(R Z5430 u91 91),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2663 u113 113),(R Z6945 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z207 65),Z3858,(R Z7704 u64 64),(R u65 Z207 65)⟩,⟨Z1126,(R Z4720 u120 120),Z1126,Z1126⟩,⟨(R u117 Z1900 117),Z5585,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2843 117),Z7126,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R Z7842 u64 64),(R u65 Z422 65)⟩,⟨Z1288,(R Z5160 u107 107),Z1288,Z1288⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨Z3098,(R Z7241 u11 11),Z3098,Z3098⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4328 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1495,(R Z5308 u120 120),Z1495,Z1495⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨Z3353,(R Z7352 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z4590 u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1738 u42 42) u50 50),(R (R Z5480 u91 91) u107 107),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u114 Z2707 114),Z6983,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3882,(R Z7732 u64 64),(R u78 Z263 78)⟩,⟨Z1160,Z5065,Z1160,Z1160⟩,⟨Z1935,Z5686,Z1935,Z1935⟩,⟨(R u57 Z2917 57),(R Z7179 u11 11),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4245,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1328,Z5191,Z1328,Z1328⟩,⟨Z2083,(R (R Z6229 u11 11) u64 64),Z2083,Z2083⟩,⟨Z3177,(R Z7258 u11 11),Z3177,Z3177⟩⟩,⟨⟨(R u15 (R Z731 u11 11) 15),(R Z4363 u91 91),(R u15 (R Z731 u11 11) 15),(R u15 (R Z731 u11 11) 15)⟩,⟨Z1531,(R Z5331 u107 107),Z1531,Z1531⟩,⟨(R u15 Z2416 15),Z6839,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3418,Z7412,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,Z7641,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z4632,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1813 u107 107),Z5524,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2740 117),(R Z7018 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z4124,Z7779,Z330⟩,⟨(R u32 Z1184 32),Z5087,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1974 u110 110),Z5730,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2950 57),(R Z7195 u11 11),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4269,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1399 32),(R Z5220 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6517 u110 110),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R Z3235 u64 64),(R Z7281 u11 11),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z885,(R Z4405 u120 120),Z885,Z885⟩,⟨(R u32 Z1558 32),(R Z5369 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 Z2490 112),Z6899,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3531,(R Z7443 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R Z7677 u64 64),(R u68 Z167 68)⟩,⟨Z1105,Z4697,Z1105,Z1105⟩,⟨(R u68 Z1848 68),(R Z5556 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7050 u11 11),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4176 u120 120),Z7818,(R u68 Z366 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5113,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2008,(R (R Z5812 u107 107) u120 120),Z2008,Z2008⟩,⟨Z3052,(R Z7220 u11 11),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z634 78),(R Z4300 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5264 u120 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2284 106),Z6725,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u112 Z3293 112),Z7313,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z917,Z4481,Z917,Z917⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5409,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R Z6916 u11 11) u64 64),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3577,(R Z7478 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R (R Z7563 u64 64) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4533,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5453 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2672,Z6959,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z214 65),Z3862,Z7715,(R u65 Z214 65)⟩,⟨Z1130,Z4725,Z1130,Z1130⟩,⟨(R u117 Z1909 117),(R Z5659 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),(R Z7136 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R (R Z7851 u64 64) u110 110),(R u65 Z430 65)⟩,⟨Z1305,(R Z5164 u107 107),Z1305,Z1305⟩,⟨Z2042,Z5872,Z2042,Z2042⟩,⟨(R Z3102 u122 122),(R Z7245 u11 11),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4338 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1499,(R Z5313 u91 91),Z1499,Z1499⟩,⟨(R Z2346 u110 110),Z6796,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3373,(R Z7366 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R Z7604 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z4606 u107 107) u120 120),Z1023,Z1023⟩,⟨(R u106 Z1749 106),(R Z5487 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2723 53),Z6989,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z270,Z3886,(R Z7740 u64 64),Z270⟩,⟨Z1165,Z5071,Z1165,Z1165⟩,⟨Z1943,(R Z5704 u120 120),Z1943,Z1943⟩,⟨(R u57 Z2922 57),(R Z7183 u11 11),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4252,(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1338 u122 122),Z5196,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6425,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3181 u64 64),(R Z7262 u11 11),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4368 u91 91),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1535,Z5337,Z1535,Z1535⟩,⟨(R u15 Z2420 15),(R Z6855 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3465,Z7424,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3749,Z7649,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),Z4637,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1817 u107 107),Z5530,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2749 117),(R Z7026 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4134,(R Z7786 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z5094 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1979,(R Z5748 u120 120),Z1979,Z1979⟩,⟨(R u57 Z3001 57),(R Z7199 u11 11),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4278 u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1404,(R Z5226 u107 107),Z1404,Z1404⟩,⟨Z2210,(R Z6532 u64 64),Z2210,Z2210⟩,⟨Z3244,(R (R Z7286 u11 11) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z890 u50 50),Z4412,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u32 Z1562 32),(R Z5382 u107 107),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2500 112),(R Z6903 u11 11),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3539,(R Z7452 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3826,(R Z7686 u64 64),(R u68 Z171 68)⟩,⟨Z1113,Z4704,Z1113,Z1113⟩,⟨(R u68 Z1857 68),(R Z5562 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z7066,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4181,(R Z7822 u64 64),(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),Z5130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2014,(R Z5816 u107 107),Z2014,Z2014⟩,⟨(R Z3074 u64 64),(R Z7227 u11 11),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4304,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1470,(R Z5280 u107 107),Z1470,Z1470⟩,⟨Z2296,(R Z6750 u11 11),Z2296,Z2296⟩,⟨Z3317,Z7325,Z3317,Z3317⟩⟩,⟨⟨Z935,Z4496,Z935,Z935⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5414 u120 120),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩,⟨Z3589,(R (R Z7485 u64 64) u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z7571,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4541,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),(R Z5461 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,Z6971,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3874,Z7720,Z228⟩,⟨Z1146,Z4730,Z1146,Z1146⟩,⟨(R u117 Z1917 117),(R Z5675 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),Z7158,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4224,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1312,Z5170,Z1312,Z1312⟩,⟨(R Z2056 u48 48),Z6065,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7249 u11 11),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4353 u91 91) u120 120),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u32 Z1504 32),(R Z5319 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6818,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3382,Z7383,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3727,(R Z7627 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4612 u107 107),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1765,(R (R Z5503 u91 91) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z7002,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z3938 u107 107),(R Z7753 u64 64),(R u15 Z290 15)⟩,⟨Z1175,Z5076,Z1175,Z1175⟩,⟨Z1954,(R Z5717 u107 107),Z1954,Z1954⟩,⟨(R u121 Z2935 121),(R (R Z7187 u11 11) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4256 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1362 u11 11),(R Z5204 u120 120),(R Z1362 u11 11),(R Z1362 u11 11)⟩,⟨(R u121 Z2128 121),Z6471,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7273 u11 11),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z840 65),Z4380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1545 78),(R Z5354 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2435 112),Z6869,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,(R Z7433 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3786,(R Z7659 u64 64),(R u4 Z158 4)⟩,⟨Z1090,Z4642,Z1090,Z1090⟩,⟨(R u4 Z1827 4),Z5537,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z7036 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z4148,(R Z7796 u64 64),(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R Z5101 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1995,Z5752,Z1995,Z1995⟩,⟨(R u57 Z3011 57),(R Z7204 u11 11),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4282,Z595,Z595⟩,⟨(R u32 Z1413 32),Z5232,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2242,Z6581,Z2242,Z2242⟩,⟨Z3255,(R Z7290 u11 11),Z3255,Z3255⟩⟩,⟨⟨Z895,Z4416,Z895,Z895⟩,⟨Z1566,(R Z5388 u107 107),Z1566,Z1566⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6908 u11 11),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3563,Z7462,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R Z7693 u110 110),Z175⟩,⟨Z1118,(R Z4710 u120 120),Z1118,Z1118⟩,⟨(R u68 Z1863 68),(R Z5577 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7077,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,Z4188,(R Z7831 u64 64),Z384⟩,⟨(R u57 Z1251 57),Z5136,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2022,(R Z5834 u120 120),Z2022,Z2022⟩,⟨Z3083,(R Z7232 u11 11),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z686 78),Z4308,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1474,Z5287,Z1474,Z1474⟩,⟨Z2308,(R Z6755 u11 11),Z2308,Z2308⟩,⟨Z3331,Z7340,Z3331,Z3331⟩⟩,⟨⟨Z956,Z4501,Z956,Z956⟩,⟨(R u32 Z1609 32),(R Z5419 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2645,(R Z6931 u64 64),Z2645,Z2645⟩,⟨Z3595,Z7501,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7530 u64 64),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),Z4506,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1618 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2660 u113 113),Z6940,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R Z7701 u110 110),(R u1 Z186 1)⟩,⟨Z1123,(R Z4716 u120 120),Z1123,Z1123⟩,⟨(R u53 Z1885 53),(R Z5582 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2820 53),(R Z7117 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4198,(R (R Z7839 u64 64) u110 110),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5146,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2027,(R Z5864 u120 120),Z2027,Z2027⟩,⟨Z3095,(R Z7238 u11 11),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z699 78),(R Z4321 u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1484,Z5304,Z1484,Z1484⟩,⟨Z2321,(R Z6762 u11 11),Z2321,Z2321⟩,⟨Z3341,(R Z7349 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7582,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4549,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1712,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1712,Z1712⟩,⟨(R u114 Z2696 114),Z6979,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R Z254 u14 14),Z3879,(R (R Z7729 u64 64) u110 110),(R Z254 u14 14)⟩,⟨Z1155,Z5061,Z1155,Z1155⟩,⟨Z1929,(R Z5683 u120 120),Z1929,Z1929⟩,⟨(R Z2885 u64 64),(R Z7173 u11 11),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4240 u120 120),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1319,(R Z5188 u120 120),Z1319,Z1319⟩,⟨(R u112 Z2067 112),(R Z6189 u11 11),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7254 u11 11),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 (R Z728 u11 11) 15),(R Z4360 u91 91),(R u15 (R Z728 u11 11) 15),(R u15 (R Z728 u11 11) 15)⟩,⟨(R u32 Z1513 32),(R Z5326 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2413,Z6836,Z2413,Z2413⟩,⟨Z3413,(R Z7397 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7634,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4617 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1782,(R Z5508 u91 91),Z1782,Z1782⟩,⟨(R u53 Z2736 53),Z7009,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z323,Z3966,(R (R Z7765 u64 64) u110 110),Z323⟩,⟨Z1180,(R Z5084 u120 120),Z1180,Z1180⟩,⟨Z1969,(R Z5724 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2944 121),(R Z7192 u11 11),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4266,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,(R Z5217 u91 91),Z1394,Z1394⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6495,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R Z3232 u64 64),(R Z7278 u11 11),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4401,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1555 32),Z5362,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2487 112),(R Z6884 u11 11),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,Z7439,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3797,Z7670,(R u68 Z164 68)⟩,⟨Z1100,(R Z4693 u120 120),Z1100,Z1100⟩,⟨(R u4 Z1836 4),(R Z5551 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z7043 u11 11),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4172,(R (R Z7814 u64 64) u110 110),(R u4 Z353 4)⟩,⟨(R Z1229 u96 96),Z5110,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2002,(R (R Z5807 u107 107) u120 120),Z2002,Z2002⟩,⟨(R u121 Z3026 121),(R Z7215 u11 11),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4296,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5256,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6705 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3260,Z7301,Z3260,Z3260⟩⟩,⟨⟨(R u114 Z905 114),(R Z4477 u107 107),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u15 Z1572 15),Z5395,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u114 Z2602 114),(R (R Z6913 u11 11) u110 110),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3572,(R Z7475 u110 110),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7549,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z4512,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5445 u91 91) u107 107),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2665 u113 113),Z6953,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z208 65),Z3859,Z7706,(R u65 Z208 65)⟩,⟨Z1127,Z4721,Z1127,Z1127⟩,⟨(R u117 Z1903 117),Z5586,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2844 117),(R Z7127 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4208,(R Z7843 u110 110),(R u65 Z424 65)⟩,⟨Z1299,(R (R Z5161 u107 107) u120 120),Z1299,Z1299⟩,⟨Z2033,(R Z5869 u120 120),Z2033,Z2033⟩,⟨(R Z3099 u122 122),(R Z7242 u11 11),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4334 u91 91) u107 107),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1496,(R Z5309 u120 120),Z1496,Z1496⟩,⟨(R Z2342 u110 110),Z6787,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3355,Z7353,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7598,(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4591 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1743 106),(R (R Z5484 u91 91) u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2717 u120 120),Z6985,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z264,Z3883,Z7735,Z264⟩,⟨Z1161,Z5068,Z1161,Z1161⟩,⟨Z1937,(R Z5698 u120 120),Z1937,Z1937⟩,⟨(R u57 Z2918 57),(R Z7180 u11 11),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4246,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1331,Z5192,Z1331,Z1331⟩,⟨(R u57 Z2095 57),(R (R Z6232 u11 11) u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3178,(R Z7259 u11 11),Z3178,Z3178⟩⟩,⟨⟨Z758,(R Z4364 u91 91),Z758,Z758⟩,⟨(R u78 Z1532 78),Z5332,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u15 Z2417 15),(R Z6847 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3420,Z7414,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3743,(R Z7642 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4633 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,Z5527,Z1814,Z1814⟩,⟨(R u117 Z2741 117),Z7019,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4125,(R Z7781 u64 64),(R Z332 u79 79)⟩,⟨Z1186,(R Z5088 u91 91),Z1186,Z1186⟩,⟨(R Z1975 u110 110),Z5731,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2953 57),(R Z7196 u11 11),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4270,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1400 32),(R Z5221 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2191,Z6521,Z2191,Z2191⟩,⟨Z3237,(R (R Z7282 u11 11) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z887 u50 50),(R Z4406 u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5370,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u112 Z2497 112),(R Z6900 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3534,Z7444,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R Z7681 u64 64),(R u68 Z168 68)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨(R u68 Z1851 68),(R Z5557 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7051 u11 11),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4177,(R Z7819 u110 110),(R u68 Z367 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5114,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2010,(R (R Z5813 u107 107) u120 120),Z2010,Z2010⟩,⟨Z3068,(R Z7224 u11 11),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z635 78),Z4301,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1446 u96 96),Z5265,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2285 112),Z6740,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 Z3296 112),Z7318,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z921,Z4482,Z921,Z921⟩,⟨(R (R Z1601 u91 91) u96 96),Z5410,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6917,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3578,Z7481,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7566 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z4536,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5455 u91 91) u107 107),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2674,Z6962,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R Z7717 u64 64),(R u65 Z218 65)⟩,⟨Z1132,Z4726,Z1132,Z1132⟩,⟨(R u117 Z1911 117),Z5660,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2848 117),Z7140,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4218 u107 107),(R Z7852 u64 64),(R u65 Z431 65)⟩,⟨Z1308,Z5167,Z1308,Z1308⟩,⟨Z2046,Z5989,Z2046,Z2046⟩,⟨(R Z3104 u122 122),(R Z7246 u11 11),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4340 u91 91),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1500,(R Z5315 u91 91),Z1500,Z1500⟩,⟨Z2347,Z6800,Z2347,Z2347⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3722,(R Z7617 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4608 u107 107) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u114 Z1750 114),(R (R Z5499 u91 91) u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u53 Z2724 53),Z6990,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3910,(R Z7747 u64 64),(R u78 Z274 78)⟩,⟨Z1169,Z5072,Z1169,Z1169⟩,⟨Z1945,Z5705,Z1945,Z1945⟩,⟨(R u57 Z2927 57),(R (R Z7184 u11 11) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4253 u91 91),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨(R Z1339 u122 122),Z5197,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6449,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3182 u64 64),(R Z7263 u11 11),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4374,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1536 78),Z5338,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2421 15),(R Z6862 u64 64),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3467,Z7425,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3756,(R Z7651 u64 64),(R u4 Z147 4)⟩,⟨Z1076,Z4638,Z1076,Z1076⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R Z7030 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4136,(R Z7791 u110 110),(R u4 Z339 4)⟩,⟨(R u32 Z1193 32),(R (R Z5098 u91 91) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1982,(R Z5749 u120 120),Z1982,Z1982⟩,⟨(R u57 Z3002 57),(R Z7200 u11 11),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4279 u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1406 32),Z5227,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2212 u11 11),Z6533,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3245,(R (R Z7287 u11 11) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z891,Z4413,Z891,Z891⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5385 u107 107),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6905 u11 11),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3540,(R Z7457 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3827,(R Z7687 u64 64),(R u68 Z172 68)⟩,⟨Z1114,Z4705,Z1114,Z1114⟩,⟨(R u68 Z1859 68),Z5563,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,Z7071,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),Z4182,Z7825,(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),Z5133,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,(R Z5828 u120 120),Z2016,Z2016⟩,⟨(R Z3075 u64 64),(R Z7229 u11 11),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4305,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1471,(R (R Z5281 u107 107) u120 120),Z1471,Z1471⟩,⟨Z2299,(R Z6752 u11 11),Z2299,Z2299⟩,⟨Z3321,Z7332,Z3321,Z3321⟩⟩,⟨⟨Z938,(R Z4497 u120 120),Z938,Z938⟩,⟨(R (R Z1605 u79 79) u91 91),Z5415,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2634,Z6926,Z2634,Z2634⟩,⟨Z3591,(R Z7487 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,Z7576,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4544,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),(R Z5462 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u50 50),Z6973,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R Z249 u14 14),Z3875,Z7721,(R Z249 u14 14)⟩,⟨Z1150,Z4732,Z1150,Z1150⟩,⟨Z1919,(R (R Z5676 u107 107) u120 120),Z1919,Z1919⟩,⟨(R Z2881 u64 64),(R Z7162 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4233,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1313,Z5171,Z1313,Z1313⟩,⟨(R u112 Z2058 112),Z6077,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7250 u11 11),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4354 u91 91) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1505,(R Z5322 u91 91),Z1505,Z1505⟩,⟨(R (R Z2372 u14 14) u48 48),Z6823,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3384,(R Z7387 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3729,(R (R Z7629 u64 64) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4613 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1770,(R (R Z5504 u91 91) u120 120),Z1770,Z1770⟩,⟨(R u53 Z2729 53),Z7003,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3942,Z7757,(R u15 Z296 15)⟩,⟨Z1176,Z5077,Z1176,Z1176⟩,⟨Z1957,(R Z5720 u107 107),Z1957,Z1957⟩,⟨(R u121 Z2937 121),(R Z7188 u11 11),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4257,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,Z5205,Z1363,Z1363⟩,⟨(R u106 Z2164 106),Z6481,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3206 u122 122),(R (R Z7274 u11 11) u110 110),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4385 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1546 78),Z5355,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2441,(R Z6873 u64 64),Z2441,Z2441⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,Z7661,(R u68 Z160 68)⟩,⟨Z1093,Z4643,Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R Z5538 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),(R Z7037 u11 11),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4156 u107 107),Z7797,(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),Z5103,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1996,(R (R Z5792 u107 107) u120 120),Z1996,Z1996⟩,⟨(R u57 Z3012 57),(R Z7209 u11 11),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,Z4283,Z599,Z599⟩,⟨Z1418,Z5233,Z1418,Z1418⟩,⟨Z2250,(R Z6600 u64 64),Z2250,Z2250⟩,⟨Z3256,(R (R Z7291 u11 11) u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u114 Z897 114),Z4417,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u15 Z1567 15),(R Z5389 u107 107),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6909 u11 11),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3564,Z7466,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3831,Z7694,(R u1 Z176 1)⟩,⟨Z1119,(R Z4711 u120 120),Z1119,Z1119⟩,⟨(R u68 Z1864 68),Z5578,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),Z7080,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4190,(R Z7832 u64 64),Z387⟩,⟨(R u57 Z1253 57),Z5137,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2023,Z5835,Z2023,Z2023⟩,⟨Z3084,(R Z7233 u11 11),Z3084,Z3084⟩⟩,⟨⟨(R u78 Z689 78),Z4309,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,(R Z5288 u120 120),Z1475,Z1475⟩,⟨Z2316,(R Z6757 u11 11),Z2316,Z2316⟩,⟨Z3333,(R Z7342 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z964 u91 91),Z4502,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1611 32),(R Z5420 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2646,Z6932,Z2646,Z2646⟩,⟨Z3596,Z7506,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,Z7537,(R u1 Z9 1)⟩,⟨Z970,Z4508,Z970,Z970⟩,⟨(R u32 Z1620 32),(R Z5428 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2661 u113 113),Z6941,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z202 65),Z3841,Z7702,(R u65 Z202 65)⟩,⟨Z1124,(R Z4717 u120 120),Z1124,Z1124⟩,⟨(R u53 Z1888 53),(R Z5583 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2821 53),Z7119,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4199,Z7840,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5147,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2028,(R Z5865 u120 120),Z2028,Z2028⟩,⟨Z3096,(R Z7239 u11 11),Z3096,Z3096⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4324 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1485,Z5305,Z1485,Z1485⟩,⟨Z2332,(R (R Z6763 u11 11) u64 64),Z2332,Z2332⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,Z7586,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4552,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1734 u42 42),(R (R Z5478 u91 91) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2700,(R Z6981 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u78 Z256 78),Z3880,Z7730,(R u78 Z256 78)⟩,⟨Z1157,Z5062,Z1157,Z1157⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨(R u57 Z2914 57),(R Z7176 u11 11),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4242,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1325,(R Z5189 u120 120),Z1325,Z1325⟩,⟨(R u112 Z2071 112),(R Z6193 u11 11),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3158,(R Z7255 u11 11),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z729 15),(R Z4361 u91 91),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1515 32),Z5328,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2414 15),Z6837,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3415,Z7402,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,Z7635,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4620 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1787,Z5521,Z1787,Z1787⟩,⟨(R u117 Z2737 117),Z7010,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3970,(R Z7767 u64 64),(R Z328 u79 79)⟩,⟨Z1181,Z5085,Z1181,Z1181⟩,⟨(R Z1971 u110 110),(R Z5728 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7193 u11 11),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u68 Z574 68),Z4267,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1395 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6497,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3233 u64 64),(R (R Z7279 u11 11) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z859 u113 113),Z4402,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5364 u107 107),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 Z2488 112),Z6892,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3527,Z7441,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R Z7672 u64 64),(R u68 Z165 68)⟩,⟨Z1101,(R Z4694 u120 120),Z1101,Z1101⟩,⟨(R u4 Z1837 4),(R Z5554 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R Z7044 u11 11),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4173 u120 120),(R Z7816 u64 64),(R u68 Z361 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5111 u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2003,(R Z5809 u107 107),Z2003,Z2003⟩,⟨(R u121 Z3027 121),(R Z7216 u11 11),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4297 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5259 u107 107),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6714 u11 11),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3261,Z7304,Z3261,Z3261⟩⟩,⟨⟨(R u114 Z908 114),(R Z4478 u107 107),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u15 Z1573 15),Z5396,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u114 Z2605 114),(R Z6914 u11 11),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3574,Z7476,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R Z7551 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R Z4520 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5450 u91 91) u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2666,Z6957,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3860,Z7710,(R u65 Z212 65)⟩,⟨Z1128,Z4722,Z1128,Z1128⟩,⟨(R u117 Z1905 117),(R Z5654 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z7129,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4209,(R Z7847 u64 64),(R u65 Z427 65)⟩,⟨Z1300,(R Z5162 u107 107),Z1300,Z1300⟩,⟨Z2036,(R Z5870 u120 120),Z2036,Z2036⟩,⟨(R Z3100 u122 122),(R Z7243 u11 11),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4336 u91 91) u107 107),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1497,Z5310,Z1497,Z1497⟩,⟨(R Z2344 u110 110),Z6788,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,Z7599,(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4592 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u114 Z1744 114),(R Z5485 u91 91),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u53 Z2721 53),Z6986,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3884,Z7736,(R u78 Z268 78)⟩,⟨Z1163,(R Z5069 u120 120),Z1163,Z1163⟩,⟨Z1939,(R Z5702 u120 120),Z1939,Z1939⟩,⟨(R u57 Z2920 57),(R Z7181 u11 11),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4248,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1336 u122 122),(R Z5193 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2100 57),Z6253,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3179 u64 64),(R Z7260 u11 11),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4365 u91 91),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1533,Z5335,Z1533,Z1533⟩,⟨Z2418,Z6848,Z2418,Z2418⟩,⟨Z3460,Z7421,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3745,Z7643,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4634 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1815 u107 107),(R Z5528 u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2744 117),(R Z7021 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4128,Z7784,(R Z333 u79 79)⟩,⟨(R u32 Z1187 32),(R Z5090 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1976 u110 110),(R Z5743 u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2999,(R Z7197 u11 11),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),Z4272,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1401 32),Z5223,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2194,Z6528,Z2194,Z2194⟩,⟨Z3242,(R Z7284 u11 11),Z3242,Z3242⟩⟩,⟨⟨(R Z888 u50 50),(R Z4408 u120 120),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u32 Z1560 32),Z5371,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2498 112),(R Z6901 u11 11),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3536,Z7447,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3809,(R Z7682 u110 110),(R u68 Z169 68)⟩,⟨Z1108,Z4701,Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R Z5558 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),(R (R Z7052 u11 11) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4179,Z7820,(R u68 Z371 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5127,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2012,(R Z5814 u107 107),Z2012,Z2012⟩,⟨Z3072,(R Z7225 u11 11),Z3072,Z3072⟩⟩,⟨⟨(R Z651 u79 79),Z4302,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨(R u112 Z2287 112),Z6742,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 Z3302 112),(R Z7319 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z922,Z4484,Z922,Z922⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5412 u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6920,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3579,(R Z7482 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7567,(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z4538 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1659,(R Z5456 u91 91),Z1659,Z1659⟩,⟨Z2675,Z6965,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7718,(R u65 Z219 65)⟩,⟨Z1134,Z4728,Z1134,Z1134⟩,⟨(R u117 Z1913 117),Z5661,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2875,Z7146,Z2875,Z2875⟩⟩,⟨⟨Z436,(R Z4220 u107 107),Z436,Z436⟩,⟨Z1310,(R Z5168 u120 120),Z1310,Z1310⟩,⟨(R Z2051 u48 48),Z6053,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7247 u11 11) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4349 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1501 32),(R Z5316 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2356,(R Z6805 u64 64),Z2356,Z2356⟩,⟨Z3376,(R Z7369 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3724,Z7620,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4609 u107 107),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5500 u91 91),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u53 Z2725 53),(R Z6991 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z277,Z3918,Z7751,Z277⟩,⟨Z1172,(R Z5073 u91 91),Z1172,Z1172⟩,⟨Z1947,Z5706,Z1947,Z1947⟩,⟨(R u57 Z2928 57),(R Z7185 u11 11),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R Z4254 u91 91),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R Z1340 u122 122),(R Z5199 u107 107),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6453,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3183,(R (R Z7264 u11 11) u64 64),Z3183,Z3183⟩⟩,⟨⟨Z811,Z4376,Z811,Z811⟩,⟨(R u78 Z1543 78),Z5339,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2429 112),Z6866,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,Z7428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3763,(R Z7656 u110 110),(R u4 Z150 4)⟩,⟨Z1087,Z4640,Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R Z5533 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z7031 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4141,(R (R Z7793 u64 64) u110 110),(R u4 Z340 4)⟩,⟨(R u32 Z1197 32),(R Z5099 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1984,Z5750,Z1984,Z1984⟩,⟨(R u57 Z3003 57),(R (R Z7201 u11 11) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4280 u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1407 32),Z5230,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2214 u11 11),Z6557,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3246,(R (R Z7288 u11 11) u110 110),Z3246,Z3246⟩⟩,⟨⟨Z892,Z4414,Z892,Z892⟩,⟨Z1564,(R (R Z5386 u107 107) u120 120),Z1564,Z1564⟩,⟨(R u112 (R Z2502 u110 110) 112),(R Z6906 u11 11),(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3543,Z7458,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3828,Z7688,(R u68 Z173 68)⟩,⟨Z1116,Z4708,Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z5564,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7073,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4184,(R Z7826 u64 64),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z5134 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2018,(R Z5832 u120 120),Z2018,Z2018⟩,⟨(R Z3077 u64 64),(R Z7230 u11 11),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4306,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1472,(R Z5282 u107 107),Z1472,Z1472⟩,⟨Z2302,(R Z6753 u11 11),Z2302,Z2302⟩,⟨Z3325,Z7333,Z3325,Z3325⟩⟩,⟨⟨Z940,(R Z4498 u120 120),Z940,Z940⟩,⟨(R u32 Z1607 32),Z5416,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z6929,Z2635,Z2635⟩,⟨Z3593,(R Z7488 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R Z7577 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4545,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1698 65),(R Z5463 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2692 u50 50),Z6975,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R Z250 u14 14),Z3876,(R Z7722 u64 64),(R Z250 u14 14)⟩,⟨Z1151,Z5057,Z1151,Z1151⟩,⟨Z1924,(R Z5677 u107 107),Z1924,Z1924⟩,⟨Z2882,(R Z7166 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4234,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1314,(R Z5183 u120 120),Z1314,Z1314⟩,⟨Z2060,(R Z6100 u64 64),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7251 u11 11),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4355 u91 91) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1507,(R (R Z5323 u91 91) u120 120),Z1507,Z1507⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6828 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3385,(R Z7391 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3732,(R Z7631 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4614 u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1771,(R (R Z5505 u91 91) u120 120),Z1771,Z1771⟩,⟨(R u53 Z2731 53),Z7006,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3954,(R Z7758 u64 64),(R u15 Z301 15)⟩,⟨Z1177,(R Z5079 u107 107),Z1177,Z1177⟩,⟨Z1962,(R (R Z5721 u107 107) u120 120),Z1962,Z1962⟩,⟨(R u121 Z2938 121),(R Z7189 u11 11),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4259,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1364 u11 11),Z5206,(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨(R u106 Z2166 106),(R Z6489 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7275 u11 11),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4388 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1548 u96 96),(R Z5359 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z6877 u64 64),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3498,Z7435,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,Z7665,(R u68 Z161 68)⟩,⟨Z1097,Z4644,Z1097,Z1097⟩,⟨(R u4 Z1831 4),Z5539,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2756 53),(R Z7038 u11 11),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4157,Z7800,(R u4 Z347 4)⟩,⟨Z1205,Z5104,Z1205,Z1205⟩,⟨Z1998,(R Z5793 u107 107),Z1998,Z1998⟩,⟨(R u57 Z3013 57),(R (R Z7211 u11 11) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4284,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1435,Z5234,Z1435,Z1435⟩,⟨Z2252,Z6661,Z2252,Z2252⟩,⟨Z3257,(R (R Z7292 u11 11) u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u114 Z899 114),Z4420,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1568,Z5392,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6910 u11 11),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R Z7467 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3832,Z7695,(R u1 Z180 1)⟩,⟨Z1120,(R Z4712 u120 120),Z1120,Z1120⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R Z7081 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4192,Z7835,(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5139 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2024,Z5836,Z2024,Z2024⟩,⟨Z3085,(R (R Z7234 u11 11) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z690 78),Z4310,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5289,Z1476,Z1476⟩,⟨Z2318,(R Z6758 u11 11),Z2318,Z2318⟩,⟨Z3335,Z7343,Z3335,Z3335⟩⟩,⟨⟨Z966,Z4503,Z966,Z966⟩,⟨(R u32 Z1612 32),(R (R Z5422 u91 91) u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,Z6934,Z2649,Z2649⟩,⟨Z3613,(R Z7511 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38573 ok38573)
