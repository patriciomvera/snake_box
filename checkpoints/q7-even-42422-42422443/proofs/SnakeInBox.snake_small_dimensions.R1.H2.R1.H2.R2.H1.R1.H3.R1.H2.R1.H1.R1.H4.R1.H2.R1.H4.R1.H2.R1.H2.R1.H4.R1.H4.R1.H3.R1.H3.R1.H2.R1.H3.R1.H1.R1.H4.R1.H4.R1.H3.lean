import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s34603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 8191327230915257237530) (lf 90117)) (node (lf 12550758539) (lf 1144039658604183652) (lf 12550758539) (lf 12550758539)) (node (lf 5436465169) (lf 1080966172667134010) (lf 5436465169) (lf 5436465169)) (node (lf 17114734831) (lf 1022439173821022268) (lf 17114734831) (lf 17114734831))) (node (node (lf 2885804043) (lf 139646903238663) (lf 7674638258362913259556) (lf 2885804043)) (node (lf 132503030849709) (lf 9371864818334892130348) (lf 132503030849709) (lf 132503030849709)) (node (lf 729175) (lf 1144052852273938510) (lf 729175) (lf 729175)) (node (lf 2072821) (lf 7231790286609372577804) (lf 2072821) (lf 2072821))) (node (node (lf 3556941843) (lf 125353386082356) (lf 8191291214212866113584) (lf 3556941843)) (node (lf 1564847) (lf 1144009971320078382) (lf 1564847) (lf 1564847)) (node (lf 6241853521) (lf 1022435872199081998) (lf 6241853521) (lf 6241853521)) (node (lf 141304359002353) (lf 7674584203072756809742) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 122058542629014) (lf 1026932874152804428) (lf 1153035867104346182) (lf 122058542629014)) (node (lf 14564270279) (lf 1144039658134208564) (lf 14564270279) (lf 14564270279)) (node (lf 16175145189) (lf 1022408385884373028) (lf 16175145189) (lf 16175145189)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335431) (lf 3408231) (lf 140748628738080) (lf 1335431)) (node (lf 103915728511141) (lf 1144052852273938437) (lf 103915728511141) (lf 103915728511141)) (node (lf 680003) (lf 9371972912422530613306) (lf 680003) (lf 680003)) (node (lf 132507192074449) (lf 1022431477776384068) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731940491) (lf 1026915282100977708) (lf 8117450188125295378468) (lf 9731940491)) (node (lf 33538661834773) (lf 8486529189186280128556) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610379350227) (lf 8855464095949909688410) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001689) (lf 6936714439023520940044) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972959257) (lf 9060335670) (lf 8117450201319434911804) (lf 5972959257)) (node (lf 1597507) (lf 8855473078959908634670) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 1130525562193559572) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 1153025967741452302) (lf 3383707) (lf 3383707))) (node (node (lf 55528894275619) (lf 117653516173319) (lf 1153042465382170712) (lf 55528894275619)) (node (lf 13758980235) (lf 112155421147190) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 140752723410980) (lf 1958125) (lf 1958125)) (node (lf 3408183) (lf 972859988789952534) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3441009) (lf 140750239547424) (lf 1351813)) (node (lf 61027123601455) (lf 94563234906156) (lf 61027123601455) (lf 61027123601455)) (node (lf 12544200349672228290580) (lf 9371909871923351961676) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 958563) (lf 990906273875329104) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 95666437537838) (lf 7010609516003201613862) (lf 2214731791)) (node (lf 94905178124558541550665754) (lf 1135002771930906670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 9372026979807314968678) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 7969840193544191967244) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 139646903238710) (lf 1153042463503122492) (lf 14698373275)) (node (lf 8412634141899923931268) (lf 963872580610506804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 140752723296278) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 675621310113693716) (lf 3326223) (lf 3326223))) (node (node (lf 30239724199971) (lf 139647037456462) (lf 30239724199971) (lf 30239724199971)) (node (lf 100344827939109294114897932) (lf 1026938369496236086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 140748629434406) (lf 7584194661) (lf 7584194661)) (node (lf 3293509) (lf 8117450180428713984022) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204817) (lf 3441021) (lf 140751984590880) (lf 204817)) (node (lf 8781505959783715651750) (lf 1144008871808253996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881991) (lf 1080981565829988430) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 140751984877656) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1080959577006932014) (lf 1153049059096592422) (lf 1204243)) (node (lf 16980091067) (lf 8412553062806469427246) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 1130511268005314572) (lf 8523604047) (lf 8523604047)) (node (lf 9335178535360133824700) (lf 1153049057351761932) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120956615032972) (lf 1035930175722176519) (lf 1153043563148984382) (lf 120956615032972)) (node (lf 8486466154191170060422) (lf 119852807864372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076843046387410583718) (lf 124807186710560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244321) (lf 7010510426915794632724) (lf 3244321) (lf 3244321))) (node (node (lf 7046832169) (lf 1135026961187028997) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 1144040757645852726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 140752723509296) (lf 15906676909) (lf 15906676909)) (node (lf 3490127) (lf 936833390257373210) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 286727) (lf 3375457) (lf 747687700647411744) (lf 286727)) (node (lf 33538124898317) (lf 1080990361923141639) (lf 33538124898317) (lf 33538124898317)) (node (lf 101553901283135817486237712) (lf 8486466146488078221370) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718383) (lf 140750105632828) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403029131) (lf 94566925893676) (lf 7010609514903689986084) (lf 10403029131)) (node (lf 11879686289) (lf 1135001672419491884) (lf 11879686289) (lf 11879686289)) (node (lf 729113) (lf 9298140915524447191126) (lf 729113) (lf 729113)) (node (lf 8523800679) (lf 1153002877862707212) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 131950321729588) (lf 8560262124484747264048) (lf 1237015)) (node (lf 17114325179) (lf 8855401021365870575662) (lf 17114325179) (lf 17114325179)) (node (lf 1585318752055656528) (lf 124804502126612) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 17249067249) (lf 8117315068041846112270) (lf 17249067249) (lf 17249067249))) (node (node (lf 158331889188880) (lf 1035940073407561804) (lf 1153042464174211142) (lf 158331889188880)) (node (lf 15638012101) (lf 1135039055815114804) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1022420480512458788) (lf 909421) (lf 909421)) (node (lf 3457327) (lf 1153035863748902932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3228009) (lf 990888681219162144) (lf 1597579)) (node (lf 6936768500368374268044) (lf 783720896786710572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 9298239979323086733370) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 1044959921273897028) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13758734477) (lf 1035922481355735084) (lf 8191291207615796346916) (lf 13758734477)) (node (lf 11363716799950764785684) (lf 8855473077860397006892) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122610245066907) (lf 9298194960918998990938) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248985305) (lf 8191093036038052151308) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270046982567772170) (lf 119852807667719) (lf 8191246184813662093372) (lf 1270046982567772170)) (node (lf 14161584323) (lf 9372026949020989390894) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 124804636344342) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 1153029266276384782) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 125353251864654) (lf 1153049062720471132) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1035940071326974006) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675)) (node (lf 3391803) (lf 8117306065240637866006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3391859) (lf 999906875724562464) (lf 188423)) (node (lf 91277957943850287122169894) (lf 1080958476085526572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 8855464088253328293964) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 1022439175163199568) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 837765192095219719) (lf 7231979452087373643814) (lf 3288473613)) (node (lf 9224227824150620029098) (lf 95662746550318) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369933) (lf 1022395190134030348) (lf 8389369933) (lf 8389369933)) (node (lf 2056411) (lf 1153025967607234572) (lf 2056411) (lf 2056411))) (node (node (lf 14698373275) (lf 918836587625283642) (lf 7674728344649111994430) (lf 14698373275)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022408385213284378) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 1153003977911222292) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120685952419553286) (lf 1035945571099918422) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301381) (lf 1144031961552699446) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 1130506872374657072) (lf 8389501029) (lf 8389501029)) (node (lf 3227975) (lf 8117504223624242528278) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1106053) (lf 3359103) (lf 1044957166320730144) (lf 1106053)) (node (lf 8781505959233624260750) (lf 8043618180232095678508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 1035947767908483150) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 140754334482524) (lf 2056403) (lf 2056403))) (node (node (lf 3422740499) (lf 1144009971790233646) (lf 8191201142220318539824) (lf 3422740499)) (node (lf 16980091053) (lf 9371783754641110941742) (lf 16980091053) (lf 16980091053)) (node (lf 69825364418639) (lf 1022439170599796748) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 1153002877996924942) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403111055) (lf 1080966174210916410) (lf 1153030369411907652) (lf 10403111055)) (node (lf 4899528773) (lf 981902372551442484) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498697) (lf 114355853721632) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178789) (lf 7010609506107596963860) (lf 3178789) (lf 3178789))) (node (node (lf 3959791659) (lf 1144034160575987717) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 918836583800078394) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 1022421581634715708) (lf 1957999) (lf 1957999)) (node (lf 3375445) (lf 8191102050933888303130) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 999889283538255904) (lf 286739)) (node (lf 33538124849165) (lf 1144040757645852677) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912656949392) (lf 8412697184591615311930) (lf 114912656949392) (lf 114912656949392)) (node (lf 62129856913457) (lf 1022425979815510078) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 8117414159328276348964) (lf 11476787339)) (node (lf 1080961229026328720) (lf 8486466138791496826924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52233044189211) (lf 9371972927815693402198) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798647) (lf 8191048000041778364428) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238889312262) (lf 139647037456436) (lf 1153043562209460272) (lf 10256777044238889312262)) (node (lf 1564849) (lf 8486484154289517969454) (lf 1564849) (lf 1564849)) (node (lf 1585318751787155488) (lf 1022424877485293588) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 2105585) (lf 8117360104038119899150) (lf 2105585) (lf 2105585))) (node (node (lf 11476967587) (lf 1080976069815566412) (lf 8191327260602071187536) (lf 11476967587)) (node (lf 1663051) (lf 102259816349750) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1130511269615927332) (lf 909411) (lf 909411)) (node (lf 3260721) (lf 1153042460818767892) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 936852081955274784) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 7895990184446622285868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973368901) (lf 981896874993238092) (lf 5973368901) (lf 5973368901)) (node (lf 141303419117745) (lf 1022435875957178438) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593089371192508422) (lf 1135001672419213317) (lf 8560280132286187012132) (lf 9961593089371192508422)) (node (lf 34638307581975) (lf 9372026947921477763116) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 9372081016405773746266) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17248887001) (lf 7674593209172499939340) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269907) (lf 126452763508790) (lf 8191291220809935880252) (lf 1269907)) (node (lf 8338874188302428700867) (lf 5234933812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 846759199962005526) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 8117504219226196017166) (lf 3195149) (lf 3195149))) (node (node (lf 94569074278532) (lf 131950321729614) (lf 94569074278532) (lf 94569074278532)) (node (lf 51132727140421) (lf 117653516173366) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 891803993939427366) (lf 1958059) (lf 1958059)) (node (lf 3522875) (lf 1153012774138593302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3539315) (lf 1044943972181000224) (lf 1237127)) (node (lf 97318524510351) (lf 918828887084285996) (lf 97318524510351) (lf 97318524510351)) (node (lf 65427317907527) (lf 9298194953222417596492) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 140752723771472) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 95666571952174) (lf 7674728331454972461094) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 1035923578652377134) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 124803965255692) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 8191291194421656813580) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845197) (lf 963872583764852794) (lf 1153030369009254462) (lf 12684845197)) (node (lf 98531217785703672605851654) (lf 963882476215304244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 1022431474957811738) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277079) (lf 972858889278324756) (lf 3277079) (lf 3277079))) (node (node (lf 126455045701766) (lf 1135024762902249558) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301325) (lf 1135026961187029046) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 936845486160740400) (lf 8389500973) (lf 8389500973)) (node (lf 3391821) (lf 1153040261929697302) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646725) (lf 3473791) (lf 7010510435711887654948) (lf 1646725)) (node (lf 62125695688745) (lf 9297996777246626889772) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 1080989262411497550) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 140754334580840) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 102263507337268) (lf 8191210149419573297200) (lf 14161191059)) (node (lf 34638576148527) (lf 8855355985369596788782) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587351) (lf 140754333827084) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 1153003977508569102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966546575) (lf 1144016568389681157) (lf 1153035866970128452) (lf 14966546575)) (node (lf 5436416069) (lf 1144031961552699444) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 124809065988128) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309861) (lf 1153024868632461332) (lf 3309861) (lf 3309861))) (node (node (lf 11745468587) (lf 1035953265466703877) (lf 11745468587) (lf 11745468587)) (node (lf 100948774286038799349235726) (lf 8486421110491804434490) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584210991) (lf 1022425979681292348) (lf 7584210991) (lf 7584210991)) (node (lf 3539285) (lf 1153024869035114522) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 936839987327189024) (lf 1335429)) (node (lf 90673421238057828838834188) (lf 1135039056553410672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823225868432) (lf 9371927876426256826426) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 111225344864161882050265136) (lf 1044959920871243838) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9887652990688889487364) (lf 981879285692973100) (lf 7674701308757696561188) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 8486484153190006341676) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 9298239994716249522262) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023639) (lf 936825693675978764) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 112159112134710) (lf 8560145037491505184828) (lf 2214797335)) (node (lf 2105533) (lf 8486529190285791756334) (lf 2105533) (lf 2105533)) (node (lf 811075) (lf 1022431474555158548) (lf 811075) (lf 811075)) (node (lf 3260675) (lf 8560136005003482988558) (lf 3260675) (lf 3260675))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 1153042464845299792) (lf 12013887651)) (node (lf 6107521091) (lf 1035930175722176566) (lf 6107521091) (lf 6107521091)) (node (lf 811051) (lf 936838890701586468) (lf 811051) (lf 811051)) (node (lf 3424565) (lf 8191048005539336503318) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3539307) (lf 140750105313312) (lf 303109)) (node (lf 26941189349391) (lf 9297942734051098345516) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241853461) (lf 1144026463994495052) (lf 6241853461) (lf 6241853461)) (node (lf 9445818464107209818288) (lf 140754334302278) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11745222795) (lf 1144008872278605868) (lf 7674638259462424887334) (lf 11745222795)) (node (lf 1531963) (lf 963865983540690990) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 9298240002412830916708) (lf 6241869901) (lf 6241869901)) (node (lf 1153056760913527000) (lf 8191147079233580695564) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12550627475) (lf 131948911968263) (lf 8191327249606954909756) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 131948911968308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229124) (lf 1022435872735952918) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 8191345238716696985614) (lf 3211535) (lf 3211535))) (node (node (lf 125355869642884) (lf 138547525812302) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 131948912164918) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056363) (lf 1022438072832983078) (lf 2056363) (lf 2056363)) (node (lf 3359043) (lf 1153024868766679062) (lf 3359043) (lf 3359043)))) (node (node (node (lf 139271) (lf 3219847) (lf 999913472794427424) (lf 139271)) (node (lf 96218744414351) (lf 1026915279751790636) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 9372081008709192351820) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1130525566756962392) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 1026916381478387758) (lf 1153035864956862502) (lf 11879456909)) (node (lf 68723570860077) (lf 7527109347266800336942) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087631) (lf 846753702403866636) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345131228) (lf 1153040261258608652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832279693) (lf 1026922976333217799) (lf 8191327250706466537534) (lf 14832279693)) (node (lf 127008023060679) (lf 1080976068271767604) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 124805575901216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195163) (lf 6936714443421567451156) (lf 3195163) (lf 3195163))) (node (node (lf 3288670247) (lf 1035947767908483077) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1135032458745249846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 1022438073504071728) (lf 16175177933) (lf 16175177933)) (node (lf 3359055) (lf 8560289131788860375062) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1006739467) (lf 8926117895) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 8043699245025388494892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 1135033558256894030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 7674485122781442850828) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 117656670355508) (lf 8191246178216592326704) (lf 12013756563)) (node (lf 1432179320012849198) (lf 981880382318821422) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 6376103969) (lf 1022421578547707918) (lf 6376103969) (lf 6376103969)) (node (lf 9445881521099733975230) (lf 936826793187606542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966841495) (lf 112159112151116) (lf 1153042464039993412) (lf 14966841495)) (node (lf 7047094345) (lf 1135026961187029044) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 138003608223776) (lf 15638257893) (lf 15638257893)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 11745452195) (lf 1080989262411497479) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 963872580610670650) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 1022435875286089788) (lf 8523735119) (lf 8523735119)) (node (lf 3490135) (lf 8191246166121964421146) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 1153040262198132762) (lf 155653)) (node (lf 6862972516324592599178) (lf 1144039658738401380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965261) (lf 1135009369000886330) (lf 7583965261) (lf 7583965261)) (node (lf 16175194287) (lf 1130525564877914172) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 783720902088310828) (lf 7969786163542802956324) (lf 2885902347)) (node (lf 11879702673) (lf 981879282807193644) (lf 11879702673) (lf 11879702673)) (node (lf 5973401673) (lf 8412697199984778100822) (lf 5973401673) (lf 5973401673)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 3556974613) (lf 126450682724357) (lf 1153035865627951152) (lf 3556974613)) (node (lf 17114325167) (lf 8043744282121173909550) (lf 17114325167) (lf 17114325167)) (node (lf 6241853473) (lf 140752723230734) (lf 6241853473) (lf 6241853473)) (node (lf 17249067261) (lf 8560027918612425900046) (lf 17249067261) (lf 17249067261))) (node (node (lf 122058542629006) (lf 1026932871938015239) (lf 8191327255104513048646) (lf 122058542629006)) (node (lf 15638012103) (lf 1080990361923141684) (lf 15638012103) (lf 15638012103)) (node (lf 15638241481) (lf 747687706351681572) (lf 15638241481) (lf 15638241481)) (node (lf 3522861) (lf 1153030366190682132) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3424615) (lf 846773490995822624) (lf 1597575)) (node (lf 97318390243469) (lf 1144052852743716988) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 1022435875822960708) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13758472331) (lf 1035922479140667397) (lf 1153029267752779812) (lf 13758472331)) (node (lf 33538661720085) (lf 8855464070661142249516) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610379350219) (lf 9298185953719744233562) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105591) (lf 7231862344203410636812) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 117656670355510) (lf 8191237177614407335996) (lf 1269787)) (node (lf 4765294659) (lf 9298194936729743179822) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 140752723279892) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 7305793436785970806798) (lf 3178761) (lf 3178761))) (node (node (lf 29140078370853) (lf 117656804573262) (lf 1153043564893814872) (lf 29140078370853)) (node (lf 14698504387) (lf 963882476215304246) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 140754334023716) (lf 1941731) (lf 1941731)) (node (lf 3424567) (lf 999881586956828694) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3457393) (lf 891820483057057824) (lf 1613957)) (node (lf 25841409253391) (lf 963864884029063212) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711205908) (lf 8855419052257054507084) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 958547) (lf 1022438075651555408) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 95661135872007) (lf 7231970444888118886438) (lf 3288473615)) (node (lf 94905178124558541550600218) (lf 1144009971319865390) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761933) (lf 9372081023002843512934) (lf 761933) (lf 761933)) (node (lf 1007675) (lf 8191201122429109239820) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 139646432886791) (lf 8560289152679581302844) (lf 12550627475)) (node (lf 1026930679425286276) (lf 981886979388424244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7674521155976508391444) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 981902375571374166) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510062301387) (lf 1035945568885194806) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389533805) (lf 140754334040102) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 8191237156723686408214) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 3473789) (lf 999920069864292384) (lf 335889)) (node (lf 8781442908838841073806) (lf 7527109346167288709164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 1135024762163740750) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 140754334449752) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 1080959577141149742) (lf 7010609521500759752752) (lf 1543675923)) (node (lf 12685107373) (lf 8486340039101441851438) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 1022425976460066828) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 7674512145478718750734) (lf 2089087) (lf 2089087))) (node (node (lf 120958896783508) (lf 1035930177937129530) (lf 1153049060707205182) (lf 120958896783508)) (node (lf 1035945575462789254) (lf 131948912164916) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076870067985174806694) (lf 124807320944672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277089) (lf 7674638249566820237332) (lf 3277089) (lf 3277089))) (node (node (lf 1400875) (lf 1135026961791287386) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1135039055815114806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 140749300523056) (lf 16980484301) (lf 16980484301)) (node (lf 3211601) (lf 1044919782924877850) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 792723697592205344) (lf 155659)) (node (lf 33538393350181) (lf 1135033558256893957) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579145) (lf 8855401027962940342330) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 140752723607612) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11476770955) (lf 94566925910060) (lf 7231970443788607258660) (lf 11476770955)) (node (lf 16174686381) (lf 1144008871808450604) (lf 16174686381) (lf 16174686381)) (node (lf 14564384969) (lf 9371927891819419615318) (lf 14564384969) (lf 14564384969)) (node (lf 8523800663) (lf 8191029985643268849676) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 138547391594548) (lf 1153040263674527792) (lf 10256632912558071889926)) (node (lf 1564861) (lf 9298122879135705120814) (lf 1564861) (lf 1564861)) (node (lf 12986931216839938277408) (lf 1022407285298987028) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 17249050865) (lf 8560036925811680657422) (lf 17249050865) (lf 17249050865))) (node (node (lf 2617548835) (lf 1035940073541779532) (lf 1153043563685855302) (lf 2617548835)) (node (lf 14564335817) (lf 1144046255204073524) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 1130506871569350692) (lf 893027) (lf 893027)) (node (lf 3178801) (lf 8191327227616722354196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3309929) (lf 999895880608120864) (lf 1335443)) (node (lf 8707709976289488486564) (lf 6862972516317008347180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 9372026955618059157562) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 140752723673156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046280383705464964) (lf 1080958477495304236) (lf 1153035864822644772) (lf 7527046280383705464964)) (node (lf 11363716796102272647188) (lf 9298194935630231552044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 9371981937213971415130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105589) (lf 1153011673955860492) (lf 2105589) (lf 2105589))) (node (node (lf 1270064574753816586) (lf 119855827861558) (lf 1153030368875036732) (lf 1270064574753816586)) (node (lf 13624729795) (lf 9372080992216517935150) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 1022407285433204758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 8117459183229922230286) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 125353386082382) (lf 1153049062854688862) (lf 88255274378863047984037892)) (node (lf 51132458688581) (lf 1080976068271767606) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958115) (lf 1022421580158320678) (lf 1958115) (lf 1958115)) (node (lf 3440955) (lf 8191093041535610290198) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3424627) (lf 1044942872669356064) (lf 319495)) (node (lf 91277957943850287122169870) (lf 1135001672419278892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65427317923927) (lf 9298185946023162839116) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 1130525566220091472) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 837765197262700590) (lf 8117423167627042734118) (lf 5435957261)) (node (lf 9224227824150620029082) (lf 963865983540707374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1022398488668962828) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056379) (lf 7674737324360576057356) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 102263507501114) (lf 1153029269497610302) (lf 10403094669)) (node (lf 47834058006599) (lf 1135009369000722484) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 846761398985261082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 1153006176934510612) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427555) (lf 1080981567373705302) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 1026940568519524406) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1022421580829409328) (lf 7315693645) (lf 7315693645)) (node (lf 3260743) (lf 8191291199919214952470) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3383707) (lf 140752387293216) (lf 1187975)) (node (lf 1450033) (lf 8412553061706957799468) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1080983764853276750) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 140752723886174) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1144009971319816199) (lf 8560136023695180660784) (lf 10134659219)) (node (lf 2072765) (lf 918829986730311726) (lf 2072765) (lf 2072765)) (node (lf 140202699612375) (lf 1044959917515800588) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 7305586271203111387150) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819062935) (lf 1135009369000722437) (lf 8117504248913009967172) (lf 12819062935)) (node (lf 5436416071) (lf 1035945568885194804) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 124808529051680) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 7231970434992514236436) (lf 3195173) (lf 3195173))) (node (node (lf 3959808043) (lf 1144034161046044762) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 7896125300132025040954) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 882808887701962812) (lf 7584211047) (lf 7584211047)) (node (lf 3424597) (lf 6936768489915630878746) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 1044925280483049504) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 1144040758115811430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1080978823225868432) (lf 8486484160886587736122) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129454063665) (lf 1022431477373730878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624270987) (lf 918828887084204039) (lf 8191201135623248773156) (lf 13624270987)) (node (lf 1466419) (lf 9298122878036193493036) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 8855473100950141190230) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986667575) (lf 1153006176397639692) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 102263507337270) (lf 7231979464182001549372) (lf 14429642899)) (node (lf 2105535) (lf 8855419035764380090414) (lf 2105535) (lf 2105535)) (node (lf 1859683) (lf 1130511268542185492) (lf 1859683) (lf 1859683)) (node (lf 3162371) (lf 8560081961807954444302) (lf 3162371) (lf 3162371))) (node (node (lf 12013838499) (lf 1135019265209892940) (lf 1153040265822011472) (lf 12013838499)) (node (lf 5302231115) (lf 963872580610506806) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1022425978070679588) (lf 909387) (lf 909387)) (node (lf 3309873) (lf 8560289130689348747284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3441003) (lf 972880879511109664) (lf 1089541)) (node (lf 8707709976289488437388) (lf 8043564137036567134252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241804357) (lf 1026932871938031692) (lf 6241804357) (lf 6241804357)) (node (lf 9445818464107210014928) (lf 1022438074980466758) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9961593105863934074886) (lf 1135001673023848492) (lf 1153042461892509732) (lf 9961593105863934074886)) (node (lf 65425170161703) (lf 9372080991117006307372) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956382669815962) (lf 8855473108646722584676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105577) (lf 1153012773467504652) (lf 2105577) (lf 2105577))) (node (node (lf 1269899) (lf 126452897726518) (lf 8560226102284798001212) (lf 1269899)) (node (lf 1613893) (lf 117653515976756) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1022424877619511318) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244301) (lf 1153035863346249742) (lf 3244301) (lf 3244301))) (node (node (lf 1026915284114751620) (lf 131948912164871) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 119852807864374) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 936839988602601510) (lf 1859787) (lf 1859787)) (node (lf 3309887) (lf 8191147084731138834454) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3252619) (lf 140750776483872) (lf 1368199)) (node (lf 97318524477583) (lf 94563234922540) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 9371981929517390020684) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 140754334384208) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 963865986829303854) (lf 1153030367398641702) (lf 9731956877)) (node (lf 1548349) (lf 1080959575597170734) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 1022407284762116108) (lf 138553297944780) (lf 138553297944780)) (node (lf 14020088513050675216444) (lf 1153035863212032012) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832328845) (lf 963872583899070522) (lf 8191291221909447508030) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 981896874993221684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288167) (lf 1022435873004388378) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293463) (lf 999880487445200916) (lf 3293463) (lf 3293463))) (node (node (lf 126455515504774) (lf 1144031962157006934) (lf 126455515504774) (lf 126455515504774)) (node (lf 130306155323533) (lf 1144034160575987766) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1022431476434206768) (lf 7315497005) (lf 7315497005)) (node (lf 3440973) (lf 8191345243114743496726) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646737) (lf 3506559) (lf 7231871364596804927524) (lf 1646737)) (node (lf 62125695688721) (lf 9371783753541599313964) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571270) (lf 1135032458745249870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 639588115048153100) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 112159112134708) (lf 1153025970023153712) (lf 10403111059)) (node (lf 69823216705591) (lf 9298077843139431333934) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790294) (lf 124804099473422) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304358756543) (lf 1153006176531857422) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966841499) (lf 1144016568860000314) (lf 8191327254005001420868) (lf 14966841499)) (node (lf 5973286981) (lf 1026940568519524404) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 138003205521440) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162407) (lf 7231979442191768993812) (lf 3162407) (lf 3162407))) (node (node (lf 11611234467) (lf 1035953267547095140) (lf 11611234467) (lf 11611234467)) (node (lf 100949364581849158054887438) (lf 8855355991966666555450) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 936852083230507068) (lf 8523735143) (lf 8523735143)) (node (lf 3408215) (lf 8191210137324945391642) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 972868784883023904) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 1144046255673950320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 8486529196882861523002) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 140752723623998) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887797105876965343236) (lf 981879285827190828) (lf 8191210142822503530532) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 8855419034664868462636) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357895706) (lf 9372026971011221946454) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17114783975) (lf 990868890009731084) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 5234933765) (lf 1153025970828460092) (lf 5972893719)) (node (lf 17248526513) (lf 8855464071760653877294) (lf 17248526513) (lf 17248526513)) (node (lf 811043) (lf 1022435872601735188) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 1153024868229808142) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 1144026463994478599) (lf 1153043564356943952) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 1080966172666970166) (lf 6107521035) (lf 6107521035)) (node (lf 1007691) (lf 1022435873675477028) (lf 1007691) (lf 1007691)) (node (lf 3473717) (lf 1153006177068728342) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3285391) (lf 972881979022753824) (lf 565253)) (node (lf 34637904994343) (lf 9371729710346070769708) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973254165) (lf 8043744298613848326220) (lf 5973254165) (lf 5973254165)) (node (lf 9445818464106941382832) (lf 972891875365814352) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 783705509597364358) (lf 1144008871808172039) (lf 7969786164642314584102) (lf 783705509597364358)) (node (lf 34638710399003) (lf 981880382318608430) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389369947) (lf 9372026978707803340900) (lf 8389369947) (lf 8389369947)) (node (lf 2056315) (lf 1153018271025725452) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 131950455947318) (lf 8560262131081817030716) (lf 14698111123)) (node (lf 125907840311491) (lf 138546787041332) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1022439171270885398) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 1153042460416114702) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 139646433083397) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 138546787237942) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1663147) (lf 1022439172344627238) (lf 1663147) (lf 1663147)) (node (lf 3178821) (lf 7674701301061115166742) (lf 3178821) (lf 3178821)))) (node (node (node (lf 204807) (lf 3375485) (lf 140751447654432) (lf 204807)) (node (lf 105015105872015) (lf 1035922479140749356) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110882003) (lf 981902372551442510) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 1044959922616074328) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 1035923578652311557) (lf 1153040263003439142) (lf 14026940557)) (node (lf 68723570810925) (lf 837765193437495342) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604059) (lf 1022420478901846028) (lf 8523604059) (lf 8523604059)) (node (lf 9445872513900345131196) (lf 8191345237617185357836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607381) (lf 1026922978682372154) (lf 1153040264614051902) (lf 14832607381)) (node (lf 127008023044291) (lf 1135019264605519924) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394310) (lf 124805710135328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083))) (node (node (lf 7046766631) (lf 1035947770123173978) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 1144039658134208566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 1022439173015715888) (lf 16175177901) (lf 16175177901)) (node (lf 3408207) (lf 1153043560464629782) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1812045835) (lf 117656804573189) (lf 1153012775078117412) (lf 1812045835)) (node (lf 11216124826914795094032) (lf 8412634126500250615852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 1144040757645852750) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958565) (lf 1152999579327774732) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 119855693643828) (lf 1153030368069730352) (lf 14161240211)) (node (lf 12819325103) (lf 1035923578652573742) (lf 12819325103) (lf 12819325103)) (node (lf 6376071249) (lf 1022424877082640398) (lf 6376071249) (lf 6376071249)) (node (lf 9445881521099197104318) (lf 972855590743441422) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14966841487) (lf 112159246368844) (lf 1153049061109858372) (lf 14966841487)) (node (lf 7047159881) (lf 1144034160575987764) (lf 7047159881) (lf 7047159881)) (node (lf 16175145191) (lf 127558583386144) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 8191237155624174780436) (lf 3309863) (lf 3309863))) (node (node (lf 12550791339) (lf 1080989263955099748) (lf 12550791339) (lf 12550791339)) (node (lf 5436465229) (lf 981886979388588090) (lf 5436465229) (lf 5436465229)) (node (lf 8523735087) (lf 990895278759051324) (lf 8523735087) (lf 8523735087)) (node (lf 3359067) (lf 1153030366593335322) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 1153042461221421082) (lf 90119)) (node (lf 1417261) (lf 1080990361923141637) (lf 1417261) (lf 1417261)) (node (lf 7583965257) (lf 1144016568389845050) (lf 7583965257) (lf 7583965257)) (node (lf 17114718439) (lf 1044938474623098940) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033385995) (lf 783720896249823239) (lf 8191147092427720228900) (lf 5033385995)) (node (lf 16174686383) (lf 1026915279751987244) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 8486484176279750525014) (lf 5973401625) (lf 5973401625)) (node (lf 16980549861) (lf 8117234002149041668108) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 126452763508788) (lf 8117540266714912718896) (lf 10182836929063844724740)) (node (lf 2089151) (lf 8412679163596036030510) (lf 2089151) (lf 2089151)) (node (lf 6241787937) (lf 140754333843470) (lf 6241787937) (lf 6241787937)) (node (lf 17249067249) (lf 1153011674090078222) (lf 17249067249) (lf 17249067249))) (node (node (lf 122058542596238) (lf 1026932874287022156) (lf 1153040265150922822) (lf 122058542596238)) (node (lf 14027399365) (lf 1135033558256894004) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 1022413883442593828) (lf 16175145161) (lf 16175145161)) (node (lf 3408175) (lf 8117504222524730900500) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3457383) (lf 936845484885409824) (lf 1204363)) (node (lf 103915728511117) (lf 1144052852273938439) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 9298194943326812946490) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856721) (lf 1022438074846249028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11611021453) (lf 1035922481221517356) (lf 7674737337554715590692) (lf 11611021453)) (node (lf 64324987297813) (lf 9298185928430976794668) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610379350171) (lf 9371972930014716657754) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023657) (lf 7674584201973245181964) (lf 2023657) (lf 2023657))) (node (node (lf 50031738707987) (lf 117656804573238) (lf 1153029269363392572) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 9371981913024715604014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 140754333892628) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7674728318260832927758) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 119855693643854) (lf 1153049062452035672) (lf 55528894308389)) (node (lf 14698504331) (lf 981896874993221686) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 1022413883576811558) (lf 2056429) (lf 2056429)) (node (lf 3473719) (lf 140747554947094) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3482023) (lf 936856480001851424) (lf 1105927)) (node (lf 34637770743823) (lf 981879282806980652) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308438262308438036) (lf 9298140910026889052236) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958515) (lf 1130524466708447312) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 95666571755566) (lf 8191201136722760400934) (lf 5435957263)) (node (lf 94905178115550791936065562) (lf 837765192095285294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1024093) (lf 9372081028500401651824) (lf 1024093) (lf 1024093)) (node (lf 2072827) (lf 1153024868095590412) (lf 2072827) (lf 2072827))) (node (node (lf 14698111123) (lf 139647037456438) (lf 1153043563014766652) (lf 14698111123)) (node (lf 1026932878448541828) (lf 1026922976333217844) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127239) (lf 124804904779802) (lf 65427989127239) (lf 65427989127239)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157))) (node (node (lf 88858040197222780681601030) (lf 1026938371845161046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 1080981565829988406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 846773493613166640) (lf 7584194637) (lf 7584194637)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3506557) (lf 1044956066809085984) (lf 598033)) (node (lf 8781505959783715651726) (lf 837764093925867564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610110881943) (lf 1144031961552699470) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 1022439175968505948) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1135002772535476270) (lf 7674692308155511570480) (lf 1812111379)) (node (lf 16980091067) (lf 8855274920576303972398) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 1022431474018287628) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826975227967) (lf 8191020979543525720078) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 120958896783500) (lf 1080966174076698682) (lf 7674737355146901635140) (lf 120958896783500)) (node (lf 1035945575395639430) (lf 138546787237940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 124807723647008) (lf 1908841) (lf 1908841)) (node (lf 3359011) (lf 7969786154746709934100) (lf 3359011) (lf 3359011))) (node (node (lf 3154485291) (lf 1135026961187028999) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1144046255204073526) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 140754334122032) (lf 16980484269) (lf 16980484269)) (node (lf 3244369) (lf 140747823382554) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3473761) (lf 936838887815544864) (lf 286731)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 9298122885732774887482) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 140754334220348) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 7674692301558441803812) (lf 13624254603)) (node (lf 132503030833297) (lf 8043744281021662281772) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564376776) (lf 8486529212276024311894) (lf 14564376776) (lf 14564376776)) (node (lf 8523800631) (lf 1153003977374351372) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 139646432870405) (lf 8191345257408394657840) (lf 10256777027746147745798)) (node (lf 12819341489) (lf 9371909855430677545006) (lf 12819341489) (lf 12819341489)) (node (lf 1585318752055656480) (lf 1022408384810631188) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 2105597) (lf 1153012773601722382) (lf 2105597) (lf 2105597))) (node (node (lf 87650737709102135901454371) (lf 1080976069681348684) (lf 1153049061244076102) (lf 87650737709102135901454371)) (node (lf 15638077641) (lf 1144052852273938484) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1022421580024102948) (lf 893003) (lf 893003)) (node (lf 3211569) (lf 1153040261795479572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3342697) (lf 140749299908640) (lf 1597587)) (node (lf 8707655931444491223180) (lf 7527055302971760164908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 9372080998813587701818) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314385) (lf 140754334285892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 1080958476085460999) (lf 8191327236412815376420) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 9371981911925203976236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029675162) (lf 9298239996915272777818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007273) (lf 6936723446222775697420) (lf 2007273) (lf 2007273))) (node (node (lf 1270064576834265106) (lf 125353251864630) (lf 7969930291925018607676) (lf 1270064576834265106)) (node (lf 14161600707) (lf 102258474139700) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 1022408384944848918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 1153030365788028942) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 126450682937349) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 1135019264605519926) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 1022424878693253158) (lf 2056431) (lf 2056431)) (node (lf 3473723) (lf 7674593214670058078230) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3473779) (lf 140750642249760) (lf 581639)) (node (lf 91277957943849737030778894) (lf 1144008871808237612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232775720983) (lf 9371972922318135263308) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1044959922079203408) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 918829990421299246) (lf 8191210143922015158310) (lf 3288604689)) (node (lf 9224227824150619963546) (lf 981880382318624814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 1022399588180606988) (lf 14832853197) (lf 14832853197)) (node (lf 2072701) (lf 8191246158425383026700) (lf 2072701) (lf 2072701))) (node (node (lf 12684845205) (lf 102259816349703) (lf 7674737351848366751806) (lf 12684845205)) (node (lf 56630687948871) (lf 1144016568389681204) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1022420479841370138) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 792714901499150356) (lf 3211543) (lf 3211543))) (node (node (lf 95668720124038) (lf 1135024762163740677) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 1035947767908483126) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1130507971886301232) (lf 7315693613) (lf 7315693613)) (node (lf 3342663) (lf 1153035863883120662) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 3408255) (lf 140753058463776) (lf 1646727)) (node (lf 26941189365801) (lf 8486340038001930223660) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 1135026961187029070) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 140754334498910) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 1153024870511509552) (lf 10403094675)) (node (lf 16980091053) (lf 7896125293534955274286) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 140746884407308) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902398014) (lf 7674521152677973508110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966546583) (lf 1135009369605242938) (lf 8191291225207982391364) (lf 14966546583)) (node (lf 5973286983) (lf 1080981565829988404) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 138002668584992) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227941) (lf 7969840197942238478356) (lf 3227941) (lf 3227941))) (node (node (lf 3959775267) (lf 1144034160575987719) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 8043699252721969889338) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 1022424880169648188) (lf 8523751535) (lf 8523751535)) (node (lf 3473749) (lf 8191147086930162090010) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 140748494503968) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 1144040758250029158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131955422757008) (lf 8855419042361449857082) (lf 131955422757008) (lf 131955422757008)) (node (lf 13577312605488510992464) (lf 1022435875420307518) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7453250302387237781643) (lf 94566926106668) (lf 1153024869706203172) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 9298194958719975735382) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089207) (lf 738667307118886924) (lf 2089207) (lf 2089207))) (node (node (lf 117657878806662) (lf 102258474139655) (lf 7674701321951836094524) (lf 117657878806662)) (node (lf 17248542897) (lf 9298140893534214635566) (lf 17248542897) (lf 17248542897)) (node (lf 827491) (lf 1022425976996937748) (lf 827491) (lf 827491)) (node (lf 3195139) (lf 1153018271159943182) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 8191345275000580702288) (lf 11476983971)) (node (lf 6107537483) (lf 981886979388424246) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 936838889090973732) (lf 909355) (lf 909355)) (node (lf 3326257) (lf 1153043560330412052) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106501) (lf 3457387) (lf 990895278289027104) (lf 106501)) (node (lf 1433647) (lf 8412499018511429255212) (lf 1433647) (lf 1433647)) (node (lf 5570600981) (lf 1080976068271784012) (lf 5570600981) (lf 5570600981)) (node (lf 9445818464107210014896) (lf 1044959921408114758) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 96216999387275) (lf 1135001672419213319) (lf 1153043561404153892) (lf 96216999387275)) (node (lf 11437512784544503578662) (lf 837765192095268910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 9298194966416557129828) (lf 1810525) (lf 1810525)) (node (lf 2105561) (lf 7674638245168773726220) (lf 2105561) (lf 2105561))) (node (node (lf 1532059) (lf 131948911968261) (lf 1153035866433257532) (lf 1532059)) (node (lf 6778560579) (lf 119852807667764) (lf 6778560579) (lf 6778560579)) (node (lf 134705812644005) (lf 1022425977131155478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 8191327224318187470862) (lf 3326221) (lf 3326221))) (node (node (lf 125355399856260) (lf 131950455947342) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140365) (lf 125351037091894) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 1022431475763118118) (lf 1859755) (lf 1859755)) (node (lf 3350935) (lf 1153018271696814102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3449251) (lf 972891874627551264) (lf 1630343)) (node (lf 105015240155279) (lf 963864884029079596) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151174) (lf 9298239989218691383372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1022438076188426328) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 981880385204600878) (lf 7969930279830390702118) (lf 11879456911)) (node (lf 33539064504365) (lf 1135002771930923054) (lf 33539064504365) (lf 33539064504365)) (node (lf 1826911) (lf 1022408384273760268) (lf 1826911) (lf 1826911)) (node (lf 14020088513050138345532) (lf 8117540246923703418892) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832607387) (lf 981886982408585274) (lf 1153035866567475262) (lf 14832607387)) (node (lf 98531217821735768226848774) (lf 1026932871938015284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 1044959918455324698) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326231) (lf 140747420729364) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583015338118) (lf 1026940570734198874) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1035953265466703926) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 936845487771353136) (lf 16175177957) (lf 16175177957)) (node (lf 3457357) (lf 8560280124589605617686) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109960827551876) (lf 3539327) (lf 7305658340891777351716) (lf 109960827551876)) (node (lf 62125695672361) (lf 918828887218683948) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 1144039658134208590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 6493893502061884063756) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 8926117940) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 69823216705583) (lf 9371864819434403758126) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376104025) (lf 1022413881966198798) (lf 6376104025) (lf 6376104025)) (node (lf 9445881521099734106334) (lf 747675606019473422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12819030159) (lf 1144016568389681159) (lf 1153040265016705092) (lf 12819030159)) (node (lf 7047028805) (lf 1035947767908483124) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960214593576) (lf 124809334456352) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211559) (lf 7674701299961603538964) (lf 3211559) (lf 3211559))) (node (node (lf 12550774955) (lf 1035953267681312868) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 9298077849736501100602) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1022431477239513148) (lf 7449927759) (lf 7449927759)) (node (lf 3424599) (lf 1153025968546758682) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 999890383049900064) (lf 1138823)) (node (lf 97318390292621) (lf 1144046255204073479) (lf 97318390292621) (lf 97318390292621)) (node (lf 712787) (lf 8855464078357723643962) (lf 712787) (lf 712787)) (node (lf 13577312605488242360368) (lf 140754334236734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81000834017446539126980612) (lf 1026915281966759980) (lf 1153025969217847332) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 9298140892434703007788) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 9372081014206750490710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783959) (lf 999876089398689804) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 8926117942) (lf 7674728343549600366652) (lf 2214797333)) (node (lf 2105521) (lf 9298185929530488422446) (lf 2105521) (lf 2105521)) (node (lf 1876195) (lf 1022438071625023508) (lf 1876195) (lf 1876195)) (node (lf 3482023) (lf 8117423154432903200782) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 1144026464598868044) (lf 1153049061915164752) (lf 1351717)) (node (lf 13758980291) (lf 1135009369000722486) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 1022438072698765348) (lf 614443) (lf 614443)) (node (lf 3506485) (lf 792716001010778134) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155205) (lf 3375473) (lf 990896377800671264) (lf 1155205)) (node (lf 26941189316623) (lf 94561624293420) (lf 26941189316623) (lf 26941189316623)) (node (lf 6241689621) (lf 8855401037858544992332) (lf 6241689621) (lf 6241689621)) (node (lf 9445818463007429755056) (lf 1022435876628267088) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 8117360117232259432486) (lf 1187857)) (node (lf 34638576050203) (lf 1026916379263402030) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 9372081021903331885156) (lf 6241869901) (lf 6241869901)) (node (lf 1024123) (lf 7010609501709550452748) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 138547391594550) (lf 1153040264479834172) (lf 12550627467)) (node (lf 125907840344261) (lf 139646432886836) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 1130525562327777302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 1153043559927758862) (lf 3260687) (lf 3260687))) (node (node (lf 30239724216359) (lf 139646903238734) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114947084) (lf 139646433083446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 1044959919260631078) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3195205) (lf 8191210135125922136086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 335879) (lf 3391869) (lf 990910671452045344) (lf 335879)) (node (lf 131403384938639) (lf 1080958476085542956) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 1026938369496236110) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 140751984681048) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 1035923580733145134) (lf 1153042462026727462) (lf 14027202705)) (node (lf 12685107373) (lf 7896044228741662457902) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 1022421578413490188) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 1153042460281896972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607373) (lf 1035930175722176517) (lf 8191345265104976052286) (lf 14832607373)) (node (lf 963880284776317062) (lf 1144026463994478644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394278) (lf 124806381305888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178785) (lf 8191093040436098662420) (lf 3178785) (lf 3178785))) (node (node (lf 3288670245) (lf 1080983766262743130) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1080990361923141686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1044959919931719728) (lf 16980484325) (lf 16980484325)) (node (lf 3440975) (lf 1153049058022850582) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2885787659) (lf 131950455947269) (lf 6936768495413189017636) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 8855355984270085161004) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1135039055815114830) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 666609712812425228) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 119855827861556) (lf 7969930285327948841008) (lf 7748434236364146507923)) (node (lf 1564859) (lf 1080959575597367342) (lf 1564859) (lf 1564859)) (node (lf 6376071201) (lf 936826794463068174) (lf 6376071201) (lf 6376071201)) (node (lf 9408965512754617893054) (lf 140747018076174) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 104463940632718) (lf 981896877879017548) (lf 8117504250012521594950) (lf 104463940632718)) (node (lf 13490512069) (lf 1080989262411497524) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 17181728800) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 1153029266679037972) (lf 3375405) (lf 3375405))) (node (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1026922976333381690) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 1022438074309378108) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 8191291202118238208026) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 1153049058291286042) (lf 155655)) (node (lf 26941055131661) (lf 1080990363332509798) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965201) (lf 8043744288718243676218) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 1044959920737026108) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 783720902222528556) (lf 1153018272636338212) (lf 9597722763)) (node (lf 132503030849681) (lf 1080958476085739564) (lf 132503030849681) (lf 132503030849681)) (node (lf 729161) (lf 8855419057754612645974) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543))) (node (node (lf 10000416900) (lf 126452897726516) (lf 8191327243009885143088) (lf 10000416900)) (node (lf 12819325103) (lf 8486466139891008454702) (lf 12819325103) (lf 12819325103)) (node (lf 5973352481) (lf 1022399588717477908) (lf 5973352481) (lf 5973352481)) (node (lf 2105599) (lf 7674593210272011567118) (lf 2105599) (lf 2105599))) (node (node (lf 999903581216882830) (lf 1035940071326973957) (lf 8191345269503022563398) (lf 999903581216882830)) (node (lf 14564270277) (lf 1144040757645852724) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110461640) (lf 846766896543399972) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440943) (lf 8191291198819703324692) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3211625) (lf 972874282441244704) (lf 1335435)) (node (lf 130304007577741) (lf 1144052852877934716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 9371981919621785370682) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 1022439174357893188) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758505101) (lf 1035922479140667399) (lf 8191246171619522560036) (lf 13758505101)) (node (lf 11363716799950764785700) (lf 9371972904725949218860) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122610245066955) (lf 8855473103149164445786) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023641) (lf 7969732107153134878732) (lf 2023641) (lf 2023641))) (node (node (lf 50031738707979) (lf 119855693643830) (lf 7674737350748855124028) (lf 50031738707979)) (node (lf 13356277955) (lf 9298239972726016966702) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 1022401787874983958) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227913) (lf 8191237152325639897102) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 119855827861582) (lf 1153043565162250332) (lf 55528894341157)) (node (lf 1679437) (lf 1026932871938015286) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 846767996055027750) (lf 1941707) (lf 1941707)) (node (lf 3359035) (lf 7674584207470803320854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3359091) (lf 990899676335603744) (lf 122887)) (node (lf 34637770711055) (lf 1026915279751774252) (lf 34637770711055) (lf 34637770711055)) (node (lf 12544308438262711091220) (lf 9371927886321861476428) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 974947) (lf 999913473130086480) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 837765197128482862) (lf 1153024869840420902) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 918829986595913774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 138001326563388) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 8191210129628363997196) (lf 2089211) (lf 2089211))) (node (node (lf 14698111115) (lf 918836587491065914) (lf 1153049060572987452) (lf 14698111115)) (node (lf 1026932878649892996) (lf 1035930175722176564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 65427989127207) (lf 1022407285701640218) (lf 65427989127207) (lf 65427989127207)) (node (lf 3277077) (lf 8191029990041315360788) (lf 3277077) (lf 3277077))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194757) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1135024762163740726) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1022420481317765168) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 1153030366324899862) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 140752253059104) (lf 79791760605869320014184452)) (node (lf 8781505959783715618958) (lf 7896044227642150830124) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415303) (lf 1026940568519524430) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 140752723869788) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1135002772669693998) (lf 7969840213335401267248) (lf 1812127763)) (node (lf 1548461) (lf 9297996778346138517550) (lf 1548461) (lf 1548461)) (node (lf 69825364451407) (lf 1022435872064864268) (lf 69825364451407) (lf 69825364451407)) (node (lf 69826975096895) (lf 8559955861018387841038) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 120958896734348) (lf 1080966172666970119) (lf 8191246189211708604484) (lf 120958896734348)) (node (lf 1646665) (lf 139646433083444) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 124807857881120) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457315) (lf 1153018271562596372) (lf 3457315) (lf 3457315))) (node (node (lf 3020251171) (lf 1135026961925505114) (lf 3020251171) (lf 3020251171)) (node (lf 44535523106831) (lf 1144052852273938486) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 855787289937690684) (lf 15906480301) (lf 15906480301)) (node (lf 3342673) (lf 8191093043734633545754) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 990882084149297184) (lf 548875)) (node (lf 33538393350157) (lf 1135033558995271782) (lf 33538393350157) (lf 33538393350157)) (node (lf 131955422757064) (lf 9371909862027747311674) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 1022424880303865918) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403045515) (lf 837764097751072812) (lf 7969840206738331500580) (lf 10403045515)) (node (lf 16174686353) (lf 8412679162496524402732) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 8855464093750886432854) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546404981246148614) (lf 139646903238708) (lf 1153042462697816112) (lf 84023517546404981246148614)) (node (lf 17248542909) (lf 8412697177994545545262) (lf 17248542909) (lf 17248542909)) (node (lf 1585318752055590944) (lf 846758100450377748) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 17249050865) (lf 7674638246268285353998) (lf 17249050865) (lf 17249050865))) (node (node (lf 11208532131) (lf 1080976068271767559) (lf 8117540284307098763344) (lf 11208532131)) (node (lf 15638143177) (lf 918836583665713206) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971)) (node (lf 3244337) (lf 8191345242015231868948) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3359083) (lf 855787287454646304) (lf 1597603)) (node (lf 8707709976289488486540) (lf 783720898397323308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981902380672499858) (lf 963882476215320652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 1022431477910601798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 1080958477629521964) (lf 1153040262869221412) (lf 9961448974183116652550)) (node (lf 11363716799950764670996) (lf 9298239971626505338924) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9224371956933029609626) (lf 9372026973210245202010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2007257) (lf 7010510422517748121612) (lf 2007257) (lf 2007257))) (node (node (lf 1270064576834265098) (lf 126450682740741) (lf 8117504244514963456060) (lf 1270064576834265098)) (node (lf 14161633475) (lf 112155286749236) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1022413882503069718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 7969930266636251168782) (lf 3178765) (lf 3178765))) (node (node (lf 125905692565667) (lf 126452897726542) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688525) (lf 1144026463994478646) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958091) (lf 1022425978204897318) (lf 1958091) (lf 1958091)) (node (lf 3506491) (lf 8191102048734865047574) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3506547) (lf 999907975236206624) (lf 1171591)) (node (lf 97318524510375) (lf 837764092583657516) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 8855473095452583051340) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 140751447810128) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 95666437734446) (lf 1153025969352065062) (lf 5436088337)) (node (lf 9224218816401005428890) (lf 1026916379263418414) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353243) (lf 1022401787203895308) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 1153030365653811212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14832328853) (lf 102263641718842) (lf 8191246185913173721150) (lf 14832328853)) (node (lf 98530627489893313900199942) (lf 112155421147188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1022424877887946778) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 936830091722489876) (lf 3227927) (lf 3227927))) (node (node (lf 1035923583015338118) (lf 1135024762163740679) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960662733) (lf 1080983764853276726) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 1022424879364341808) (lf 8389501005) (lf 8389501005)) (node (lf 3375437) (lf 8117540252421261557782) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 3441023) (lf 6936723459416915230756) (lf 1187973)) (node (lf 62125695688749) (lf 8855274919476792344620) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1144034160575987790) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 140753059471464) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 8925921332) (lf 8117423173124600873008) (lf 12013707411)) (node (lf 1564735) (lf 8412634127599762243630) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 140752723214348) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544365527102) (lf 8191029986742780477454) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819062927) (lf 1135009369739460666) (lf 8560226106682844512324) (lf 12819062927)) (node (lf 7047028807) (lf 1135024762163740724) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 118753900298272) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 8117414150532183326740) (lf 3260709) (lf 3260709))) (node (node (lf 3959775243) (lf 1144034161180262490) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 8412634134196832010298) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 891816086956720188) (lf 7584211023) (lf 7584211023)) (node (lf 3490133) (lf 1153018271965249562) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 792724797103849504) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 1135039056419192944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131955422724240) (lf 9298140900131284402234) (lf 131955422724240) (lf 131955422724240)) (node (lf 13577312605488510992432) (lf 1022438074443595838) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155085) (lf 963864887183458348) (lf 7231979450987862016036) (lf 1155085)) (node (lf 3959857203) (lf 8412697176895033917484) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 9371981935014948159574) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023655) (lf 792710503452639244) (lf 2023655) (lf 2023655))) (node (node (lf 1677910037) (lf 102263641554998) (lf 8191210156016643063868) (lf 1677910037)) (node (lf 1548465) (lf 9371927869829187059758) (lf 1548465) (lf 1548465)) (node (lf 843875) (lf 936830092997951508) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 7674692289463813898254) (lf 3227907) (lf 3227907))) (node (node (lf 12013854883) (lf 1144026463994478597) (lf 8560280156475442823248) (lf 12013854883)) (node (lf 6107553867) (lf 1026922976333217846) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083)) (node (lf 3375413) (lf 1153049057888632852) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3506539) (lf 999902477677985824) (lf 172037)) (node (lf 26941189349415) (lf 8855220876281263800364) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241853509) (lf 1135019264605536332) (lf 6241853509) (lf 6241853509)) (node (lf 8892402629997261095088) (lf 140752723689542) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11745239183) (lf 1135001673158066220) (lf 7010555472807673069606) (lf 11745239183)) (node (lf 93696104730988573316399126) (lf 95662746533934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761947) (lf 9371981942711529554020) (lf 761947) (lf 761947)) (node (lf 1908953) (lf 7969786150348663422988) (lf 1908953) (lf 1908953))) (node (node (lf 1794203) (lf 131950321729590) (lf 8117540273311982485564) (lf 1794203)) (node (lf 6778626117) (lf 125351036895284) (lf 6778626117) (lf 6778626117)) (node (lf 128108474179749) (lf 1022431474689376278) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 1153040261392826382) (lf 3162383) (lf 3162383))) (node (node (lf 1026915284114751620) (lf 138547391594574) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458639373) (lf 126450682937398) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 1022435873809694758) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 8191201127926667378710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 57349) (lf 3187075) (lf 990906273405468704) (lf 57349)) (node (lf 131403519221903) (lf 981879282806997036) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 1022439175700070488) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 981880385338818606) (lf 8191291208715307974694) (lf 14026940559)) (node (lf 68723570860085) (lf 1144009971319881774) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087639) (lf 1022413881831981068) (lf 6376087639) (lf 6376087639)) (node (lf 114852565098911132447113276) (lf 8191327223218675843084) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684796045) (lf 1026922978548154426) (lf 8117540274411494113342) (lf 12684796045)) (node (lf 118210990497987) (lf 1035940071326974004) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 140752723329050) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 6125057704176870785044) (lf 3162395) (lf 3162395))) (node (node (lf 2751782949) (lf 1026940570868416602) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1080989262411497526) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 1022435874480783408) (lf 16980517101) (lf 16980517101)) (node (lf 3490125) (lf 1153042460952985622) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1138699) (lf 8925921287) (lf 7674593222366639472676) (lf 1138699)) (node (lf 62125695672337) (lf 7896125292435443646508) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571222) (lf 1080990361923141710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024117) (lf 6936615359831718608908) (lf 1024117) (lf 1024117))) (node (node (lf 14161207443) (lf 9060335668) (lf 1153029268558086192) (lf 14161207443)) (node (lf 69823216672815) (lf 963865983540903982) (lf 69823216672815) (lf 69823216672815)) (node (lf 6376104017) (lf 846754801915494414) (lf 6376104017) (lf 6376104017)) (node (lf 9445881521099734106302) (lf 792711602964267022) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966513807) (lf 1144016568994218042) (lf 8191345268403510935620) (lf 14966513807)) (node (lf 5973352521) (lf 1080983764853276724) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 124809468690464) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 1153025968144105492) (lf 3227943) (lf 3227943))) (node (node (lf 11611234443) (lf 1080989263820882020) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 9371864826031473524794) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 972880880249536572) (lf 7449927727) (lf 7449927727)) (node (lf 3473751) (lf 7674737332057157451802) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1044926379994693664) (lf 1204359)) (node (lf 95119232770189) (lf 1144046255808168048) (lf 95119232770189) (lf 95119232770189)) (node (lf 745555) (lf 9298185936127558189114) (lf 745555) (lf 745555)) (node (lf 13577312604388730732592) (lf 1022425980218163268) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9887797121270329483268) (lf 1026915279751708679) (lf 7674728330355460833316) (lf 9887797121270329483268)) (node (lf 102266595197074) (lf 9371927868729675431980) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825607806998102042) (lf 8486529214475047567450) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 140746883858444) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 5234933767) (lf 7969876248729490063420) (lf 5972893717)) (node (lf 140750240579760) (lf 9371972905825460846638) (lf 140750240579760) (lf 140750240579760)) (node (lf 1892579) (lf 1022439171136667668) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 8560145012202737745934) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 117656670355534) (lf 8191345279398627213400) (lf 29140078338083)) (node (lf 14698520779) (lf 1144016568389681206) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522869) (lf 936831191234117654) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3408241) (lf 999903577189629984) (lf 1220741)) (node (lf 34637904994319) (lf 918828887084269612) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308438262711205956) (lf 9298122895628379537484) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974965) (lf 1130522267685158992) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 95666437521454) (lf 1153018272770555942) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 1080959575597154350) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369947) (lf 9298240003512342544486) (lf 8389369947) (lf 8389369947)) (node (lf 1040507) (lf 7674692288364302270476) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 138547525812278) (lf 8191345264005464424508) (lf 14698111115)) (node (lf 918844288368394372) (lf 918836583665713204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 1044959918186889238) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 1153049057485979662) (lf 3293455) (lf 3293455))) (node (node (lf 56628540153895) (lf 139646433083399) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939107644646129676) (lf 981902372551442486) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 140752723427366) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 1153025968278323222) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598023) (lf 3416479) (lf 999917870841004064) (lf 598023)) (node (lf 7010555477762724118670) (lf 1135001672419295276) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441748119) (lf 1035945568885194830) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 140752723837016) (lf 2056439) (lf 2056439))) (node (node (lf 936845489248256140) (lf 1035923580867362862) (lf 1153043561538371622) (lf 936845489248256140)) (node (lf 1548475) (lf 8043618181331607306286) (lf 1548475) (lf 1548475)) (node (lf 8523604055) (lf 1022424876948422668) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1153043559793541132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103364428988556) (lf 1035930177802911802) (lf 1153042463637340222) (lf 103364428988556)) (node (lf 1035937878814244998) (lf 117653516173364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 103360737280032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211553) (lf 1153011674492731412) (lf 3211553) (lf 3211553))) (node (node (lf 7046766629) (lf 1080983766396960858) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 1135033558256894006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 140749300326448) (lf 15906676941) (lf 15906676941)) (node (lf 3457359) (lf 792718200034033690) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812062219) (lf 131950321729543) (lf 7231916400593078714404) (lf 1812062219)) (node (lf 11879702701) (lf 9298077842039919706156) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1144046255204073550) (lf 1777753) (lf 1777753)) (node (lf 958517) (lf 6493920523659648335884) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 125353251864628) (lf 8117504237917893689392) (lf 1220629)) (node (lf 17114325179) (lf 1135002771931119662) (lf 17114325179) (lf 17114325179)) (node (lf 6376005665) (lf 1022431474152505358) (lf 6376005665) (lf 6376005665)) (node (lf 17249067261) (lf 6125057700878335901710) (lf 17249067261) (lf 17249067261))) (node (node (lf 122056126677134) (lf 981896878013235276) (lf 8191291226307494019142) (lf 122056126677134)) (node (lf 14027399367) (lf 1135032458745249844) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 17181925408) (lf 15638257865) (lf 15638257865)) (node (lf 3440941) (lf 7674737328758622568468) (lf 3440941) (lf 3440941))) (node (node (lf 12550758563) (lf 1135032459483644004) (lf 12550758563) (lf 12550758563)) (node (lf 7583965263) (lf 1035930175722340410) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 999902478013808700) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 1153035864151556122) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d495752bd9062217c3ed52bb8bb218ca95cc5ed0dd14ade41a859ea56b180437a52b38d3a1bd2938c6cb0ce20a6c14e927109651c6e38d885ca5630ff430d52538d820e542e792528e431c8442d86d0a55f1b2c0fd82fb05994ab60fd85bca54f1b0440792a724c94aa62f392a8a55707d417192a9815208ba953c7fb0dd21c8431f885b0d9d4a9643587faa4cb1b0424d84990b264992377c6bf0ddd4a8e405850ea54317e4377529f8c021bea8f7d1ef0fb14a7634686ec901f1af4434886d0e421c6c42d87fd25391c7e38f880ea53b126c24c858d0c861b3a94dc5ed0d1a1ba294cc48108ad4a362e8928d0dd14a5e36583090df911ee365814924c111d623d866308e94a562fd86bf0d1a0bdc37552938d7e1b3c948c785251f1afc34485f30dd5153e28b854ea51b1e1436a528b8a3e148c0e7482f8ff620bc944c4970c9a167a943c3bd24721f3c32692858e4220bc2cf52838dae4a062cf885b10d620ba401c71f100549fe2e784c124f149f62e8927b897e49e627386bf24ee1b3c42d87210ff621a48f6527789ce0e5c2fc86bf0c7e190c3748415092d49d642f87fca4e70e94938c3a3006149be1d0839d006149b63748415882a1ff2935c3ff0c3549a61ff8614a4cf492443752658c921ba2931c5210a4600c2930c42509da12ca92fc68b09d21ba292ec8630fab21143ea525b8c2e496642e885f107d495e8de883ca4ab107c25e8496a4a721b438d87fd10d21c8442d84c10d9e190c24b52518bda493e35f86eaa49b147434285dd0a75492e0cb81d48f5309bc30d4785a46621a2126c5170b3e20c438d8785104221b4126854f07da1bc238ec5170f521eb438d871d0f0a208441a824d0a9e0fac2cf47878f0e492642a8822a48f07941378248a38f471c2cf5245869a153a918c6f124620922921c59f100249064228834a47f0a6415f523d8b1e167430d823907e948ee20e84548dd31afc3745239892e0ef491bc7fb10d61f3a91ac7fb246721ac42d4789908a1e22918c789108a21c2917c1cd0c0e0742916c0eb020d48ae02981cd0c0e4862394c83b0e5148a6193835e895b21643af412f884a12b2096c12f001604b2913c0c70311489607880ef0ce5488e0028007025141461bf841288c7116c2318672a09700fc03a446f8aaa0e0c23750438a3e155c2de41b3831e06ca809c05520250b0e16c82c2a03f407c82883692095407e1b783752085404e195835ca013402480f81d7202540260ed81df201111be029846ea443014c03a446f83a200bc1b0446b88de11ac339521f86fe105a90ec055070601d290dd06d0c26416a3b5c8590ed5485e0299216a433014c0c781d0a42f074400c807483a7014c0e947c590ae1f1290ac6c70d2a4842909c72110b61b5a908c60906061bda907c6c50bba1a1436d520d871a01d2905d20b0dae216c39087a7108e0afc2cc8652a417162c2c78653057e482642588550f55481e0a4920585fa477a901c7d70b3e1c7c41b5201883a120422a41478d32122c2394145828a051c01851f9884a1b2425983a306bd47de43587a6a3e71afc14c868d058e476437551f1a3c214228f7c86b1011105638d886c881f103c0398414a3d30fec1c983bca36346c42595115a2263af41d99114a3bf1b2c8e8c1f505ba0b328e4c5150cfa17348e84c4f8b520b225eeccc123e632fc5ee885b0e421f643fd886923d213148e48c4f23be47bc65351df8d9213348ef51c9a3e247a435f91c92382329c09b8c770bf20fec37783f505de02b40c151c9872631da5eed1f3197e33045ee86bf0cee13143698b8305a60b5c61186cb026a0bf48e451f38d022f748f5c2ed0bca47fa8ddc097033a08c25eecaa9237632fc8f9872110121fa466091e923ee2f7465384cf026e1b148fc84ed192631dc90084b1073e47ac62752018d8a133c8fc841b094e120428483f907f6313c2f183d906662e0c33f843ea3f312bc256839f084a313c63b8c9323d70fec8f3c4810a11477e09b86bf23d647a4256842523cd2f7655491bb197e330426d91f923be1ff438d886d17b947fe362870d0db547f628e8538a3f71d3c429873aa3f32aa48dd8cbf23bb0bac8ee51f7a37632fc8fb84b7194d47de25a81370986313c17591e4a3eb1b241cf84b0a377330435f91f30e42216c8dd51f3998221a48f48cc117bb1afc5ee51f189aa47ac65384bb23df31dc8f6c6bf0bf20e5c3748649092d47ae26a86bf09da479e6498c770d16479a8f4c4e118ed479e2fc86e8a3cb1b142f1839f0dc2196c25851df8d7e133c65384db083e477a8f1c3870d7147868de8808a3bf12d426784d1194e313c1ca8496a3bb1a04362870d0db946ee26291baa3b719e42e882db0da1475635f91da85871afc8ea872110b60b0c3d4871b10da476e37686ef0c7e162436842c38582191416151d990da475e42f87a8a3ab1afc3d388690582192c37651d3852e0afa8e8c1a70a5d473e1fd850885870b0c2c786d0a39b0b7c16451cb8d7e1fec3fe87210e36216c43686cf0b121ba28e4c1f50599471e42f8830a38b0a6416251c3853607428e0c6c1083e12fc24b51bf864e0df43418342a37b21ac43451bb8ba219dc3674bdd97ba1a3437485f918ed46e638f8872a36f12c433882cea36b130c21f51b3896246c6215842d006146be1958364a35b13741c9834d07dd) (ReplayFast.packedGroup 6 0xa546c190731eae1534410885f109210d43295319838641ea98bc90b0086197c4fe81a711664c561459314a5db153497682bea62b010401e931385ce08ca987c7890f59482690486528ffb1ff40208da10ffa010c32f89fd1c564be62948e6ea427075c6de520ba61e019a83ac25104aa0b4277fc067261e027a689c337214533c630086f699c321ac3d382be849b07942e681a70499278e0d3906e915317fc2ae47fd8cae1ff451186950c0218d418886f68ffb1ff44db48358986479a3fdc7fb10d62024284482fa46e0ee23fec4e10ffa208e30182850c691ff62fc88e5104624f4346828b0ff9208e021865f13fa01a400c88b31046283434b85ff039a1572411c0690032150c0e7807100360d7c2e688e503ca005403780bb008224f412681a71215093634485f90d7e0bdc0e18eff20ea0fac126465f8a3a197a3fec03d008208cc169890b045a1afc0f181f512da0bd4378829710da475c15f46bb904621543ee465f8d06160429c46578cbe00f40208043115215ec2b286570d921b1c35d85b90b6e16b43658d1307f218bc116882f07c212d43fe883519e222e241ac5c90d9233c444a927911311ff628a89e3144625b450688b3136e07a434485f30b9a136c1cb87fd10be1f6c410886d07ea153437880ad048e06ec13188e4905f15ec28a86c90d8e1aec365882f0b9633844f18a2312da2834459839503d217cc2cf8835108a20044db84e724a933862b28ce099e300f40208cf09b47211440c4cf19bca368c1068cf0905f26644c48947132622444be85f303d2172433a82d912f2139c1cb84bf242620ba6c8c4bb1b21344e32f803d008622a42bd85650cae1b2436386bb0b6e16b4365863907ba4be414582851a25364626d928c9a2719d436486c70d761b2c67089991312251c448897d119a1a2416c84bf083e0bd490582991231338633a85c9007e00f402080430a2a1aec19b84c90a5633846898d91102e215443086d704220a8c44452f98a2a278c511896d141a264c34485f305160a142e58395116623940f482f50b3e20d442288710de2139c4db4e698be6152a393c8530e4e019a716d2f900cd370e40b885510c1197e4548dc30cbe16b471686389a87118423481848e97215c3a54669904a200232fc04f00aa1adc6a186690cbd38e642f88490ca519a67298e3907ce341232fc66900a2015432f84791346398c2278e389a8701446a14dc987ce113c4d14dc39152372473486b70c5e370c03a52f1a5e21d3a6e1ce631bca19a432f85b90b5a0144027805300aa350c6828dc304c638e423c823d089e234a3a2c8590e8939a645486b7081a39a2988ca4d05ae29ca734ce631cd235fa987ce710e4939a636484d31cd14c363c988070e7d4c2e071810ca613135c26c84db18c94c1e9838c8b99161374637530789be138462d5305896e130c6224731831212b62568730a6070bdc5734901973a24045f353018d121a445f352ff852e0a6459d47a390aa1e8a97ec67d1097215442586528e6f215c39b52f190a61d82644cc89196232042718c9ca5db20943d6528785e22f9a738c8590e61322664484e525d9322664484e918d938b66e492ea92c70bcc480c2f515a922a632b8dc90cce197c2d686350c660374454896300ea488402a855d1202283a454c8a912c701040218e711b4614a4716490785b20b5c44448a981ba197c36386670b5a1b2c03a9221004201542ae831705160c44943890112c6285448389331152069c16b82f3211124067388dc30a9238e232bcdc90cce16b432b89010b0218d431985390a760374021807500424a1e14581b0920324046e4c65f0b5a195c2c286331b170e2c35c4901a5e2362c98086cb1c1a0a3c4804d8ba5e216e42d686cb0c7218d42bd8d8b1c1a240406d822f1b924bf45a24dc985ae4bfa480c90100ea255c16b88fe9203256c16b89009b170fe436486c70d7616e43658cbd1946307c4fe89ff196a01d42f980db081a2dfc1178c7318962a940dc84db072e12e42e981e905aa362c943820d1b914c064fe89ff25d54bfe4808b7f11fe0b6403a92eb148e029411752fd85b629aa4eac9d713aa01d297dc4e509ce3172979c06703561dac39252f1a5e21adc731858525e60c5c6bf92fb1cd3140c73452fb8b5a18e40ad8e631a4a10ec716804307920d1a97cc72710a61f92978c5ad25e14bde02782688edb214c3b652f59402280c03a52f38b5a1604978c3170c694bbe06b8074a5db139c63152eb851e01d2974c60304c94b9e8e086770b1a1b3a972d289096216f4216842b03ee4b8e0f98030a3a304d48e852e1853a0a6c93752df8f621edc40252dd8d8e1a6c30286f6a5b71b0c179929c8feb21543fa52d98902468295ec5ef07fa167c95e83eea5af20443f052d581ba01d2969c7b70f614b4613f831e904b211441252418b3e49043d6523f8d860bcc91f486990d21e9c375c6bf0dd6192c15f52cfa3ee216a966c42309ae125a965c20f0c354b2642f880aa58f0b7c0a092ae8fb321ac3ec52458a2e4912962c2df255d4b0e34485f30dd14a262d9866d096149ce1a6854aa4cb203c93248318bae1c3c36d47fd8ffa20c494451b78d960bf416651b38d9646cc16791b705360a749394c4f8d961b7436f865d189d1d5e42b8756a5831d8c394c72900cd46ce36585bb03fe08048d952bf85be)) (q (ReplayFast.packedGroup 6 0x1b8636286e08dbf1b1436f46db8d8a1b6a36cc6c50db1430635e90c0849b0104126465f8baa197a424c5db10914a263649288a517014c94552158e0e48528dfc043237d4cce107820b1d551c4e3898012a65b0b7c5cd5329812616f2993c3610a420cb433953238ce603f498a4429884e10a40185319a07244d4283913ca62b16d42d9809524c54bb60b38163011202aa8dcc6bf0bf20fd437887e1a3721f82964c32b06bd4a4632c86610d71485e027805304c5470e34185810d7143262e681a70429430636086bf1961411e02a8474a01f148c2da81b504593e0628a851719693d861c983fb07e93b96790823d219d338627084df18c514e634191e30a7120668238529201d1e9e27084db18d9093601081b4839f3e1c77283e71f0101a632b8069039e0934411857b1ec243243d347218d7a1c823d3c65700d20934411857b1ec248540e780430cbe43042e887a712ae23fc49689f3140207a433c82f323851e9e03788230af601c490b8069050a180c7b08565242a0c0413081e30b764a4496487a711de0bcc40c47a78cea14542e886bd034e0a5c670852d26460bcc40b886b126221543d388470d12218416286530dae048c249841b096a12c449352c98cea14542e886bd1282243c50982950d22069c2969323102e21ac42a87a7108e21848e286530dae048c249841b096a12c44f552918cea14542e888f11226069c14a8d830a5947368de88129033174435e8675103207a4670890f120a470e2f9886899c307a40d3829719c24c8a40cc041103223c2860c65700d20934411857b1ec2485442481cf1112229444688b90cf2222c17992910086197c994889c9ec30a1430181fb05f609848e191cc9d5f0bd417889409353222c44182f111191ff628b85f70d224cb2219c8a51116220c44685170bee1a440e181eb25d9093632b81cf0866010c32f90c9049a4c943fe88bf11fe23c448785c90cea21460f5895e8ffb195c1269325039e10cc86480430cbe19e43fe85d110a223644ab8a0103ca257e17a90c090a3073c32b8433219209343fe9325034e21444af88c711d20bcc999495f92be26a2428c657039e10cc864824d0ffa230432b93251352214448949a9808220660d3909c8ffb010c32f87fd262a22723fec679264a10cc01e8069003201042e487fd039a22a440c8883118e23a446e828b045a0bcc2f981e310d12066219881912bf0bc417b89728ffb00f4020895f0ff92176964885c92bf4c942198819264e214617a8940849b073c32b843321921af4021865f00d200641778eaf039a22a412688bf11fe23c448285c903d60a6415f81c30d2217dc38e88f4849b01a400c8657039e10cc8648eaf039a22a417786bd0086197c42885d1049a23644ab89f303ca474c0e186910bee1c744d4424d839e195c21990c91d5e214414a82ef0d7a069c1268f61118d093632b81cf086643247578851034e145400c80150ba219e403481cd11520bbc35e806f007a006c020804300e207944af91d30f4e21ac409877d10b64c8c29782190dae16bc30084b5076e02ec1af83e1131225e4126899892bf069c45480412632257a3fec7fd11054cb60e1854ca64f00f402087fd1119432601e804105a641c448388f105b62232838c28b04653abe2198eaf20e223ba860c5fb10d31af4434507185de1af4021865f0cf2244c49688c1052e474c0d387a710d64cc27b0c1e9057e1e9c435932e9d5f00f402088510ffa2222428c2ef103310cc01e80410ffa19e435e80430cbe220c446889d23a61724390443380d200640e688a9008200f499380430cbe0bf499293350866206416d88bf121e241417b81c320e208447574819807e010444188b91112229417b81c320e20a8c7b0443380d200640e6803d0082010c99b932d0d1a10cc45f88ff120a17ec0f282f70a2a070c86490711d5e14a4106854d0f0f1e1c124443380d200640e6803d008210cc46c89f305ee070c83890c11d5e083418b90b6886717440d382950cf21a3415385150d7a1e6c3cf88450f6e206443388510a5e1b5c2198652a65b0104474890f1402284c0d3932ca66f220c45c88a505ee070c16f90c0a66b010401e9327125a23bc460888b0b92069c0f282db266a08544608069003207340209333047641ea99ac6bd0f061edc43391daa667010484e53318f2e0a9a997c6750b92145435e88130f2e216c29782ad087a1b5a996c1c305be41ba995c67526531724368c6bd0da122a628f88a8a64f0a2c0fa822ca64b1a5467853238a2a204c3be852d042a15941358634a6431e6c3c0c8450f014c7e1cb91c08da71af436951d383d6474a454c57b0d2e22a298ed317037609ac124531b834e425298bc57b0bfe18d2919c42309ca1262434c6d1246621a288cd31722311f7e42287dea62f14a4889531389ca1ba2390c7210f4d117622e86729eaf0a7c339481f8d8607ac17882be8ffb0a2c98941cf8ffa15ec50685650086197c4fe8515039e180c42488b30b9a0a1490a8a230d1217cc485867d034e14b4409881910d621143d3881f0f3615340dd8f57063e098416981fb054e4bfc4b64f5785f624f44b681e905aa48fa6c1c2a7103221143cd4849807a010414081f10459073e3fe857b00d2006447281cf262e242c3fe857b141a17dc2b280430cbe27f428a803f008219f449e86910386) (ReplayFast.packedGroup 6 0x16ec11742c185320b029e7c5910dd14d9e1719366a79b0c0c37e53cb8bc215029e4c677267e48d441453c7828246ca9d5c39f27554f160f4829705894f0e2f282ed0dc14f061cf84cd09614efe33b84810da621742864e2d9c5a10229dec86d0e361b3a9ddc5c90cea1b3a9dcc4d10dc14ede20f93a0a76b0d24239539b8d2e4e6a9d9c6770d1612049d3850ca76319cc9d7c329067d1bd634d86050de94eb617d935ea757179c05483dea75319fc42553a18cee472e25f8e692396125c43693a0a74f202c404871b237a4e9636785890dd14e8e8de84972743164c374539f8aca1ae29cec5650692156a9cdc579270d4e664018498a72f0bac36f53958f0a1b429c9c2df21294e46303855a85d31a042bc85dd241e14ec174938f832606c29c6c14105be46ca9c5c7ef10c94e2634b85790d7211fc22a8349270f156c2b085a1245e063c29d5385864e0d729c1c4c7267e0fec99bd33710c94e062e584810cf61074261937f866e10fc1dc87d50fd94df63fc8652816b07f405a8264a6f7416c82983e71df94de643286cea6ef49d424b53758cee4cfa9b9c5dd0d0a1b629b8d06120a6113c7d245398b0614e219ec5df067a47f29b7c8030ca54db619b935aa6d70b5c5cd53698d024cc29b3c1f5059d4d96132826703f207429b1c4550fea1ffa9b0c1db0e4d4d7e0fd82c8a6bb069c8f647938e4a1e4c13d52558b9649529adc4bd256e20a29acc86d24ea20a29abcfbf089e456a9aad2350dad4d4e2e886d6a6a313341ec4e69a4ea1c6c73451b5866e120420e867b23694d3e38a8738a69b1a5437a534b850601d29a4c4b9072a20e29a3c4b925cd1bee18186090df54d162959343887e4d063f7881aa67f131c99ec5cf0d9d214e1fd8852a677178c36d533989a2178c36f53378e3e14228f3c4c523cd4cc62f1930b89a21b62973c395092d4b9620f92cd872e125a95ec28900e94ade21f87eb0ffd09f6392879304f94a762e784c725254a3621284aaa4e70bac36d5255866e14aa923c5c90dad48f60f582c68fbb1f743fa8454a47307944165233a1b615248c25231864e0d828fcc803092d47ce389871890530e5441451ed8cfa4cc2219c9a908651c762fe871c9dff00d477f51d38d924b928e2c393257946c62fe923ca35b1afc91850758d8248e2838c6bd2519403e28e900e9b231af46c84e698d7a4b9a435c6c9236114e628e853890bf1a3c939485980aa47e242bc4e723d9215617991f290a717d48d6484f8d9641d2426c6c323a5211e024930a908b145c73448438bb641c241dc6bf246520e636092cc906f17c492348338d7e4a72414c6c124a914ae28a852a820b00dc082454b8a2e152a0d5c039035506b601c81ac835300e40d4433980760ce204ec0350139026601a8098813700d404d409f806a027a087c049021d0436024810c82230124088410b8092042a057c047015d02c602380b08167011c05941c78096071a0e2c04b0389072602581c8902b1b0c8e24351809a0d421a9c04d06a50d3e026834e86ab01341aa46ed8d7e1bb22a6c5170a991f4642f87d09023217c40a476790d61d9a192c86b06491cae435872a802720ec009477990761de23b7c83b0edd1e4641d87908e7b20ec39e47cb90761f2a38bc8530e2d1f2642988288f7f214c3df477790a61dda3a7c8530e9d1ede42987c88f3f1edc3cf47838f6e1e0a3fcc8110ff11fbe40887ee8faf20443eb482d908a4ada0c6c8450319205e42288428f3321543cc47eb90aa1faa3e1c855102d1ed63da87c290571ed441647e78f6a1f9a3e6c7b50f99201e403882a8f67201c3d94793900e1e4a3bdc8070ef51dc640387708e2b216438a47bd90b21ef23acc8590eb11c4e42b87128ee7215c3b94653909e194a3dcc84d0ca51d9e42386528b3f20e42cf4765906e167a396c8330b3d0c963dc8324831b1d9c0c6472b8eca0632033c72d00cd1c9639580668e471c9403347198e46019a009c71900251c5e38b80128e2b1c5400947b18f621edc99ac8750de14a8635f92a0857f1b0c15f42c78d860b1a160c6c305810b1636182c48d9f1af436746d78d7a1b5a36ac6bd0da91bc635f86f089371b0424d449f8d82127a24bc6c1092d12663608498893b1b0424e452d8a2a14b2297c5150a5d4b2602a92c8a64b1b1c9924cf18d8e33c2955c5e72555195e3628656a3a31b2c8e8529f8d8e4a7a418c6c510614ad636392b4a5671b1c959524b80a6492a917c053245d48b601f922ca4530154914525f8bf2497a930c6c924c104be364812ea4231b1c90841cd80a607320e8c05303a1075602981d486c301541b0436580aa0d921afc05506bd0d7602a835c86c701541b151af80aa46ba37cc6c70df11bde36386f68df71b1c37d46f58d8e1bd237ec6c70df912be36484ae85a31b2c16844b38d9212ca255c6c9095512c636484b0a3cb132c8f246dd8d8a1b720cdc52303350cc629083308177013c05d45638a3e158a08ac051022902ae01e80aa820f00fc083453b8a3a14ea29fc51d0a7d158628f85608abf147c2af455d8a3e15722adc51f0ab506c602081b0837301040dc41b5808206d20dbc041036d0d060218340867f010c19f434580860d121a1c04306850d1e021834685931b2c16442cb8d960b2a166c6cb05990b3e36582cea3b71af48ed453d8a3a14f22a0c51d0a81))) (q (q (ReplayFast.packedGroup 6 0xf41185553818e554603d8098aa9f37d42838df8aa9b077c0ed8d80aa970de41ba8e20aa93031c0678ce4a8d71d14a35554787aa0d12aa2ce4d0a0e396aaa1c087017536966d28ddd03b236f26d2c1e103b63692aa0ce491ae235dc27d8d6a9c93550471e84fd1c91550628384ff1cad54fe3a8810caa7b18bc2c3553b905a1eb41625539a91a1d72a9bd1f70f2d54d62948d64aa67046408655318cc219b428f852106be11e2a90ce431aea54846b84e439c86141c2828e549c87390c2818e3caa5f147429181b4a68b172c19b9344aa5b135c2118498aa5714742908342a01f01bc06d80dd201d54a64038724aa4f39c404c55259cbe39442838d7caa470f241c28340aa4314046b55517807e545aa42c0db2909547e06d8410aa3b16143194d8b8cc219641c68d8aaa370e0435c5519850218d2a8bc0ed0112498aa8ac7012569544e1c6862f2a23037420b550f85da543634286e0aa17137c60345598092156477855098b4216a41325507832e0a7aa82c5e123f9540e23481148ab30134796855908d23cdc2388f3d09fa3bf2682c327068515666828f37022a15640758ee9009a3cb48df843b1e513416357855980963c340268f2d1a0a340ca8184690702045401680f70ab20d82a81cefd2a063cda196c32d06c9540e0268f2d0a0e13f47998f3d06fe1dc4238802d022954060c781b0957b19e433a8abca9ff0a6c0ff82c8a9fb07342b14aeb88060ffc57554fb8bce08c2a6cc69529b153e606e831e9d873b0c849820d21d153de06c80dd07b946ce35186ab0ce505060a084cd236553d631586230b79061e028804f030d53ce0a49271029221ac16852718ce249c2435c5bb03fe080443554bf866e52fa9d0c41f09ce4e82a78c28b0c6953be346924ea9db0e7c25554eb805606d2a74c5ff0af618caa73c73d0eb5539634584232395538e9ca86e8a9c3108ca6e463da5d618ee31e85a10c75217e28b885ea9bf1a0441854dd8976536e36792352599536617f94d78e0e1bda3fdc7fb2599535614a86930ecd15ae0ef856aa9a713ac37e54d190c6205c30a527189660e9493854cf884a11ca989c68b262512a625491b2a99b0e4c1f7447b88f605242dd82d0a9974b4c43a924e8f1b032413c80991ce21e32a64d24f0b2a0afaa63c69f0ab553162bb85ff0c65530e41687b8a983368c40054bf8a560ee4a5ec7d71035478e1a3838923c552ee1c48346a9730d3492f84e910e21f7c1f754b789764b3440188650da952d62f685c508061852a59c1e9057d52c62b2826b0c2d52be0c781cca95b204441f54aba37a493aa54c5670a55529e33c82d70da1495e92b86e8a94b15248d454a38282528621293c0a93f495c30a549d898a526e33b86cea93312dc2628a9ca92f01a403a5495822a03de07b80f50ce51d063e68740a92707e40e5860704c10f8ea46871887b716842d783dc87af0f8c2d383da878f0f5c1e385bca9230a6c0ff82cea91f15240e3548d8e96042aa45c53107960d022a8c55106bd3f163e6875491d701340248fc49193181437e48c391d6232417988c2a913141c8d1456b809600e40c5856b038e1dcc3b487190ada06aaa43d0fb07da3c52919c0dd0831469691991a4a90b0f4420c548381b6105a008c10b002207129d5c4cd275552061c18362a8ff16842d783dea5e7184c8d5456b807215ac2b392f2a8fb159c19c525b8b86496aa3dc36f0e4d51e62d385bb045551de1e283d30b7951d608f80e3089e043aa39c8250f7151c60699452a8df03e4339546d832606d229ac535036951ae082800b013151a62ef94678d0614eaa32c44909191dc6238835c8e931dc43a4545f80f2517aa31ce710e7150ae082942b02195186193833ea8bf02c439c8e710135517603d809928b704ac3ab872e8dd746f48fb86eaa8b3493ca2bd1d9057d496e92d86cea7bb12ec26d93dca8ab19dc26286d2a8a7021c055545189b62c0a896d139225a13fc819544f8b12493aa26d2091099512e6e1852aa893192c15f544781ce042aa22c0c301824092a21c07f0161510606780c51ded3d6e01b803b00723d6aa1fc3771c9950f639288070ae950ee81491050a0e43faa1cc42908ed2116344928f24ce2112918c37d246150de0c581a8a86b088c0db54338cea4a4aa18c68d27e9478637791e10a1d50be20e8766a85b1074221542b8e8a1d32a14cb77034e2a6aa13c5fb0de150963cc82a8a7bf0a549ef542387f630f2a10c2ff05be507a9a9c67726a5507e16582cd0cca16c437b541d8b964fe2a0dc395077d50662e786d4a82f19242c98496a82b21cc43294138dde1bb42c4863f0d9d504660083fb17e54e7e23f939ea81b19fca0651ad8bf646b2a07c1a70cfa14b2a06c67b16f9502e32586f0a8130b5c426540783e208baa02c1f104c9500e063809ea8030b5c55f53ff834e0a9a9f2c5cf27c94ff62e485d115454fee20f8498a7f30cdc29753f796b20fec5b153f58d9e1e14376539b8d064e6a9f9c597092d4f8633c85d127c14fc638393ef8d2a1be29f6c08700614fae30493cca7d3174436753898d064e229f3c2950cf24f7a9f2c5d114f94f8e93387fca7c30b6c36b53df8a2e1a4442553dd901e1bb291cc5fd24714f6e2b2855ca7b302a42f381f104fe08ba9ebc58b0d9d4f563b3885aa7a7033c960d2c103114a6620e9298a7a3) (ReplayFast.packedGroup 6 0x1efc19c56738a2e59ca7abc02d005e3d5a3cec7ef0f395a2e0fe81f900615a261fe95dea6834d042975687888a506c07f9685812e057a307c3370cf614541ca84bd0b8a368c3ea882d24aa183c1dc5683904a217ab40c0b701bd59fea5e941a8ca710fc3f78652acfb145c2fa882cacf7109433956798bea4a12a0dc4bd283559de2ce82c4aceb0ccc1fc83d8a5bf4b7cb2c56738d1e212ab38c789102e092430b81bb27b559be302869b0ab959b60768106acd70e1c19f5659897a5962b34c3970939599e2d385bb04615996020803d04510ea61d4861aacc717142e08c4aacab12f4b2a566181b202aab2fc5d310594ac62f792b083f707ec166486b90d649c416750b7838642dab2ec2d10b6216ec37e866309651e8628b869103861e82b2dc8170c35595633d83372caa596620f83950939595e3b38812acab530429756538b4216bc1ec56518be2185ab27c5792c9b1a5c2ae52ed82ce0364976564b8d0615e49cd853b0a7e0df419385df067d592602a835b0061591e2d784b2ac8b159c661564387f20f5ab20c1cb0372066ab1fc41f093910be028804f03090cbe197842eac7b04d4166563b826a0b2ab1cc6c1083e38e2b1bc1b10a8158d60fd830705a14dde989842309ca4ddc4365633851658c62ed8638ac5f07ac14c81c30f4b0ad412487890f4958b684e82111d9152c6303826129621572b15c5650c2d58a605481648a5b172433a852cac4f0e7c05485e707c11e1e0e187870ff954ee361953aac4b0794864531da63a22a2b11c1f10bb616f2b10c1b529f5587e2d086550ded587609b84b2ac370b6c0f2826f23b64324433c78310cd4e569ca924eac33529c96794088ffb159c3fe561786020c7aa59c29705aa52caa4bc585292d4ef62e193bca3a7170c8e954b789b252da9dfc4c5277d4c9e02a9326a38b17148e25075872a41d2a65c68d2995542e26d950aa97317e4a5c44a9894212a29adc41f26b54db633d936caa1f0a64a8754ef8bda53baae2c0c52b890276064809cab0b0314ac2557f823655faa1bc1d7286d517e05f945ea91f076ca4742e98e1a0ba2734c4bf1cd10c9628c8324831b146c0c6472b8a361caa09fc5df027d522e1c6948aa8a7034ca29558b8712562a807c5a3201d15461c1855090bf17d442f54c58baa53123b8c37f0ee151160629444a8830344a2053e58b864f929fec5c327f94f6617393d8908f045c4234559808e1562682c37d1a09550e0699542ac2b0e1ca9548c98d362322b09c37f2591195e2d28656a457063c915522986fa48a20d9c0410365532e17994cb247d543e0f482f3057d4ef69de94eea5c749bc9708139059d474e9ca94ee827f1344a87413b815214741cf91d307c216f409d813f06764b8aa03c281280d584617686deac1f4b4c43386d2ac1b1a5495a560b873e133425752dfa5be0b12b04c5890b1e5162b03cbe318520bc459347a19c721e8415a55cf867e573c1a1560586fe0d8ab01c69f0ac158060e6802b022955c6024811b0e4d4ca606a80bb2ae24ca2affc1fd04ba4ca2afec537036957ee2569226abf339c4ae855f78602097aafac23d2ad957ce1e88410abe3008c1a155ef8b4216c411555ed8f221d8aaf5c69908f951be06d946eabd30e9cad355e7864e55baaf2c0d70821578e2e7839509820ee2678c69d19e14ad638292b4abc304f409c9262abbf0e4c1dc5259a4b2186a133c37f06bd002e005810a84bf099c2d8825eaa1b1774a8655dd90ea1bbaa54c5c12951576e21284eb095557662e194a6a30707ac42a4f359e6a46441f39182a51b13b494655d789de1be2aeac70919e1574e738959ea8df0f3405540fb81f651ba1dac3b52ba301e405f809aab9f177c29d559d87ca5672ae6c18b0389572e01d83710e51572600f8017071601d2ae3c38100e9571603f9584ab8700d4067808d82320232ae0c6a70d5e4892adfc3a72b3d56f61d3809aab77183420755b9805a56e2ad0c6a90d4203da119c07b0196482cad04229845216a411955b988d20d72adbcfc506a556d6876831321c556ce2aa81d0ab6315541c1835eab5f0e241a155ad86fe0d72ad5c1b12a0a06d2a9cd539031156a6acb8104ab4f0c9c1be833eab4b0f3420855a3870e1232ad0c0cb0766026aacfc07b013556761b5834eab3702fc1d983e928bd56662c085d50c69565e3a295958ebe0622992c7052649564e1c0835ca8f70134a3d559183260a7aac7c015003a01d2a35ce7128d5023602492c08117022c04685bcab1b0e2c232848cab1714dc1a05589848e02baac3c761031156161f380b0a8a70f4ca29558387161062ac0c32906894c16262930484a3094412b85bc85f30aec17c557f889e043210dc0db078a0234055409d841a0272109c2130b1e086aabec3830aaa4b22abdc02b020d55e61b1836500e600a405d557780e61232abac1d7031606b2ab9c417082217641f055718122094405d538586fa4e12ab7c38507920cfaab6c07f015d55ae672850719cd55a670a85071c25559e0479262aacb354c2838d508ff7107c3fd556380a203ccab0c13324c5557e0608cfeaabb184c6b5555b9a12047c6b851ff85da179432c91feaab318c42075557822e038c085554d902e2002aa5c2ed0bca1c3c36d5213aa9638a41b88e4c9b3f55349098d9ea86f0a8ca1b4d1b8242047468d55558082)) (q (ReplayFast.packedGroup 6 0x19eca0e454f8d12153ab1dc2fd2c75495633d9254acc7170cb31540f8b9a503a1f1c04b07c5360e2e6940f034e360abe2c5d90c695f0e5858b23069a2bfabe0c5cb2f515cc614c9731103d4b4617392d0a53f0c1494f57bf8d3e17fc31a86330ab60a3c1ac8410af7b0e2c20856118bca58422c5c41f097e4fcc36b858b0b1a212c3ff91c0ad971a6cb6541f3851607cabddc1e914995ee616a8ab2af6f0c1437b57b5860a4b72bd9c13727815ec626886deaf5f17bc64057ad8bba5b12bd5c3052de907ce95485b103e55ea619b97a48277599436484cd02755e9e43187d52f49480e1c99202af4b0fecaef57a389863162bd0c81724d15e7e4058508af3b4b3c40f52698bde49a2bcdc5eb0c295e661788ac2adb31a7418296d8af2f5b04640481f8532207abcac5ef18dd1ee6b2f87b8af2704dc0bf542b81c650aabc8c1eb057d4ac62e292b0884f11d41bf8426af1f133cb7c578d864e0d02a8cc5db0c065462bc5c4f302fd4d1e3269346af13100c2e2861aaf0f5d3cb2457858bda1852bc1c4c314fd5e0606392c0aeff171453f577d8bf249c2a66c3fb29995dee2708a82aef312ec2638a78aeef4e9c284577587f21422af6d5ed03115dce436871b29395a862e796a0aee316bc1f0576f8d8617ec0f5882c892b193424a976d8d8607a42e3882ca5b70a6436184b709b6107c96d576b87fe100c619576988062d3abb3c4e125415d7e06692c0a6b34d6437856e3aebe139cb71576589b64d1a8e7c4e1239d5d8e27083ff0a112d8e2fc8b62aec3175c3878822aebb07a4bae575f8bf2139c37844e98bf213a437857578bf65d5aba4c30103015d1e14c82f32c121b44ba39748aebb17b4a65575b8b4e16bc31a57598d3e181c2ae57578bf22bfa2afc5ff0abd5d562be869f0bfe0d642ad5617850a585a329c515066e194aba9c17f03020c04aa151838bf6460aba8c1330172060aba7c13102260602b83c42924de5c1c018574d81460e841ef42658b720992ba5c13702c55d26b049394a957107ca55574790b616548fb923eae8b07acb8054c78c0e531aba1c5ff0d3e15dc2ad5741803e041ab8bc5db0c6907ce2ec82e7051607cc31a5701857e4b3c36b56278bfe5c5aa55c4bf26274c4c2c5859129561b3a09dd701027507ce14584cd01524aa4b13884303e657f2b9fc799054d58a62669628a52f0b342d89296a8ff1684a3f573d8b861b3aa3fd47f07c20e1420b5421826a50829dcc5e327715cee14592aaae73083476e573780a2013c0be5425a84a21829c3d1fd2b4e4e1ab9ac7032e3d5cce0f494caae63070c3d587a305695cbe0f482d529951b7e17586dea73b0e4c30a939d07dd5cb605b9364ae570bac90753f390c2216c42592a527e55ca699e878524bd52c60fc94b0ae4f180c9b257178baa5c5ab92c38d08214ef62f693bca53f13bc94f5723899a5be2b90c1eb2e295c7e34e96d8a5b74b6cb76886f0b22212ab1ec2e52c79597e36181e924e14a361cf84cb251949c61c9965e88f70524276927108f5513e25a96f8a6271af471c884b10da2184a27483b90761054989571d8b9a1d92b8dc5ed2ddb1b04374886f2dda21b2a9bc29703d2069c16295370559516617a85fb03d651628f2c2eb026e4792b8cc84b0ffe125a36fc5d70e1e1b7aaedd1f71025534ea6985af2bb55c5e2bb8634ae2b17f41c99284ae27069c99757118c061b242ec968aad3f0e5cb4f570f85ce0a2c18f570d850a097a978d2f102215c2e2d8822eae131334a76544fa89e1b3ab83d6492e0b0cec19857038bb608bab3cc5172cf15c062d892a88a9f17cc2a7563b85be58ea4afc2d903d217444af56e785ea5b9ab7fd22d02bd5bf62669626ac1f0b5cb0753d5852e4f54a535235a46a5abab7dc5c110595bd6b7a94d2adf304dc09756f5826e5bd21d1c5bb07460e94aaa8030adeb16bcb7a56f78bae1c0436c412f89da04ba255c4ab02aa12cab7ac42509d612caa69c69d29a55bce2fd9394ade3219499e526da4da20a2b77c80310514b9627392e4addb212cb75d27527e5166636191d70b315ba627293b6adcf17ec92756e58bf652aea55885aadc7105496656e1897e1b3ab6fc08f0175583eb07884ca55b180c95656dda27a449421d8f70ac47180cb1156db870611d2213c47708ea109c1af56d989e21be2b6bc4eb256559762778309029259722ccc5991c714a5e34e84f1252d5b56277960b826e582ab45c39f099a4f04944842b085a5a2c2de56d3870a0d1ab68c50521f95b36b668a54ad9f5924a7e56cda79a28a2b60c4b72d815b2e302855aad930e1c1a356c7872617f4901d2032bbd4f3634e860909e24f32b62c04300821502b61c30923a15b0626c92e4a6db107c9b642a981fe0aa2b5fc5170bea0e5c41656bd830648b4a38815ead77132425f8c46ad7316cc33956b78cee1af4b39c41d2ce516662cc864f057d5ad6389872ea963072ca5856b38a520ce2b58c03d007e0582b57c4bf27f558fe25f963ead5b1a0cb1b56ab8cb612c2b54c3372bbd5a9e0a482ccad4b2a9c2b38aacad471a5c2ad5687866e5a1ab50c39310595a7e2fe882cad3b014c02a8562ad3716ec1164779ad2a23620e2c1c50ef21d42b34c41f2cd15a660e18836ad2f063c0ea56958bc214f2b49c59307795a462ef91fcad1f0394082568d806e00ec22247e58fca) (q (ReplayFast.packedGroup 6 0x48f21fbc54f0d760fda645d3091915447e96782c49edb4b3cbc8476d9eda10f488f41a98a2a480a004c1dd04f21e3c3b68727001206a295dc6012575591eb2386fcb03317fca7e57a98b96495426197a8a80f176ca0357218d865c82a25c5c928965cd2c0ad81507b1605e2e494dc87870f0c319581582ba0f72c01d80324a9604e4309374a9e3176ca7858118c6618d406e8410b01f216c952980dad8231fac05d0f70a52421ac04c4e109be2fe2c03c4e115b560162708bb2b007370c9ba580189c2136c5fd57ffa37a4a52aeac219019208529d1d2a527451056b6084152ba95ff66d19254aff717e42fd8adaaff31724a4e57a9a97a5ea2a16c48128595fde0a983d8902b07a440a574785b25d1abfac2f50ddd512637786ed0b2a5122bf9c1eb2d3d578e9dd88610fd6218c3ea841f066e578c9e4531fa63e12fc9aa5203866e172c2619202afe31a3437857eb883a5faabf7c41f066e12f422257ed8bb657bc31c5119a2324222bf5c481087d502e35f85f9072620b43d6887128160afa901c3fb24055fa61ca84bd083e172c19b86bf0a2a4794414936d10021ffc6d187d5105a1fac92a83bf077217cc22281df06f2032c08f92a8acff0cdcb3f941ca4131afc14c9209247d5f9e2b3925aafbf170426483372fbe4dd2bf2c5c1096e0cdc1ca8829080620ba96dc68d25b55ba634596e8afc717b437754dd883e5372bf0c3ff293a21748f357dfa4ba5a2291ad23529395f7626492551b861b5abcdc5672f355a0eb418800afb70394ad4c11d2b515f5e42d92a52d81578eaf184fb087d5a1e20f9686afab0c14aeb57758d1a5d1abb2c42309c65372b7bc5c329395b5642e86d28fcb107c430885b0fd64a9421f92cd23820dc420483990fc91b2e2ec86caabab17e427386e894db0e5c53655298bde17c4580551583d22152a0ac28b26f3160431d52b587f60e4c9c04c098c021a5460452a9aa5215ca8f2c82929825072613c38106c130962f6949f2571308e173828b2551306e1459702982712e492994150dda200c3249764981317542c095990a724b543194bff901e49949ee86ef100618fc2c4937897e30f9c7e64a6d8bf24dda384c4cf272d1be65ff87090df230245368c1326924a94404883494db1c2437c8c0914da13bc6138b99a4be21cc5a3c71f106b0fec26e883494db1c241fd86f9181213741d38a6d168e12d42408509101246f492f8c270dfe5834207919a968f1c2437c8c0907f613741d384810986467c8ca95772f792b8e26f868b25711c265368bf10e12309c38193688e131c245f88a6d15c612dc8f28c1295c71be46048481083a20243f48a6d0bc62b8c21f833309a22d1c60984d70a120fe41ec839110722ffc40183ff10e6308c92f8c270d025bda5a3ca6d09a2178c37c8c092daa0e7c61383d909be5dd2571c67f168d29b661284c50df230242408b99184e1be4604868b09be29b461192b910e61c7cbb18bfe94db30945cc8c270df2302434584df15c6142495a885b2776306c1fc87110b0218ec1458a6d0ba2527295acb990e12309a571c809274e46f433a86e9183617a42fd87112b320a145714b9997323092946c3ff0b86142442e86ce97331a5435e86f918120c1490a870727e2575437b8ae32bae135461185e918262ffc1ff85c30976108c1cb97c729b6200440186410fbe205c8d887648fc30c149924709a37a1be4604925f17fd1be637c8c2517fe1c2434c92b5184e13843f0847f2fae304c9468bf10986473c40491bd2a291f865ff86f9184a1a6495a8c2709c21c243f0842517311f865ff86f9184a1a6495a8c2709c21c243f08b99afaa304a3f0cbff0df2309495a8c2709c21c24276928d08e62fc45cc834907260fec34683ef0fc21ba2bebcbff0df2309434c92b5184e138438497d5ad82200c43995158dd21a345cc52b589e2545237ccbff256a2fc437c8c272faa5f6c42d92a5237a215cb918c12afab5f5425d97d6afb7131433b9455293a4eec9f482d30b86306c5368c230e220a2c95493b58b62566295ad3b5184e1be6278869d256a1be29dacbff24fe304c276842509c20fec1c985cf0e121a64a4e867710c64e0c3ef847f276a0fbab9ac4bb27755456a8a86f8adeb136c9db54d3852a19fc71c526d89b649b24b0c4db0dde39a4436495d871a161a37cc4f1060a2ffc9e68ae318461c244b0895d07fe1be45f8840f0b8a0e4cb9a8c25098e5bd460984d929a61f3c404883d2bc647a42878509256218541ba80c90242078496054d38fb21b0426c91531c8e0fd412292848df31be42e085c70b86306c536813f18491be6278869d0df21c0c6128bff293a216c95296c118261334a6957d98c861b3abeac4b5097604bc60947098e12308c2f685f1184e4f3457147098bd25f5457185fb184e13c438492b2afaf04dc60957d5a79a309c2fc8bfe849f065412781cc8e9f1a5437e40118e9e1ddc00857d380f202babe8d5c1020d5f3e1c38043009e035403a57cd8d5e117c33957cba2163d9c21d90f6a6df1b049a4842326dd1d6e009875b02514b862ec96350cde4b8436557c9a7c20b6c0d3973fae7e2182b49d6930c295bc640196f0af8f108c27192cc8a5b14b46e193baa55b482caa946cb8d964ab29fcc67b27f15ace1ba96b2abeb030cafa54e589b6539294fc709253d13a634584e8a83b) (ReplayFast.packedGroup 6 0x54f2131c6b30d6e147c29181d10b5616d428e85a30cb22574188830b242e098c36d952501ae0e34a4b858692bb147c29181d10b5616d428e826130be0a144ae462f8d662e1ca97985f071a5e84807862f1c35403e28e8b1f11d2403c6d0462f8a3a147c1c685870c5e1accc30c23b1bc15e8628f86b30a4607446df4b878d6616d42d18311061654bc1158b872a5e1acc35b851f0a46074428e97a12a4a36fc6d0838d03862c7c474900eaf4314745ed86b30b6a168c188830b2a5e2cf41158da1034e29825c3c51d0a3e32dc5c397a11559617e35986b72a49403e56188ed034e01d48078a3ab0bb1e0c10c497792225d0c4bb585b8a3a148c0db58599aba082c6b058578b56168c18b83190c694c46988985585b60b645a658538b56168c31b86b30c715f762e497dcb0a333446ae820d1ab1610e11e8d5ab07f1474c288c2d307e610ac28c51d23b60b6c42d8d8923ee069ca598c20b09f0f341a043618a3e14842348360b09b36042948dacb09757841675535aa6a3562c24d54f1ac1611e25c8cb0ac8b591465e5845b07e2accc21c2d51b1161061378b2ab07f32f40d38ab2b07b147428f983ca8af16cc2d19456b06b148c2909834b07b2e042b38b86b07717ac2f78c7ab0730a5c16b82a6b06f36846f0820d19dd60d60a29288ad4b147428f96a4b067184c6f042218a3a148c11081b6aabb35ecaae8d5cb057069c55857a1834e3682ba1c2970cfa07a40d390c926434c8415352ad9aca337c6a780c7023a4ab2ab3c0f32acd5ce61c78586abd70a5415a54ed8716105aa70c5a90b6218d29e1c0c7276b04740c452ef87164bba9bbd0b52222083476f53318b8649e2985d2c324ce153a95dd0151d3e0834816524da0ce466427f91a69e7b419c8d0850723313ce688190ab041a3b4a4adc6af08c5252601e804121665ce4887488f8a0a140c8c94839a84a1b5a410c58500e920468ca8f3907ce461a37fc04f00a25e4a295cf3309d70fb48c042e9a336462c1f38f3c8487090c035806d09d625bc17489772c1a14ac4b48955129e105c1ff84d90dfe466a174c06d091a13ac4b7824305d220844aa84cb1021208612184eb12de0ba441084db09a2090c35a91a6904312d440884b712a9204621294ec85d325242618949048611fc408895509b62084174894e9043473c4a7481184861f9602a80510fc913ae121805500a213ac4aa869d0fcb1094af5469d80da1232295c24300d6015403686052c1a1be44b4894f082e0ffc295895309ba0d348bf452b8d3a1094c1544eb89d613644a744eb929e12ec121805508fe0e5c174850907fe25a4b0689770bf24ddc93c89530b92256cba186f908fb1a24b7a42e9872e0154028880b101249d48de92cd1072215c20d895312ee1a7423e4243929e090c4b786770a55090e36282430d06147426a806d08fe123423187e510221424405880924ea46f4b60895509d625dc96182e90df120462ee8683004212d436c86b1278606c492647e580420fe41ff89690b021c2c926863b241e158e11081b08a57131426a847f27062524121852500aa014c036852b10b621948de871f0a1a142406783ff12d216042af848d0df21f94961895509d625da295c6cf27d2170c44789690e220a2c9da8c22848701ac0368243082e14ac4b7870b0a5625bc036806b0486104420b85d90d024c2a295c52b00d601b4121841712b6014c45485630df114ae4ad85c90cea1354295895329c213bc4aa452b89aa13aca6e89548487256c998896f0486014c45486f90ac61c1433a84d508fe4e0c4a492bb0bb21594295882110be254c275981712a914ae2e4867510221c6c29593bb066612d425d83d9073e25522b1c5c909aa25dc1f5d7732585090e4ad933112de172435e851509aa0154029804f12d217bc1ff983312ee5e8437c86970ac2158c2b286b10c0e49a4799918121b2232c41f83eb0486471abd0c5c92586159cbd08870b06725a41ff895b00da181437c85870ace1c1c8ce53318e1a256c34084d500da11fc24684ed12aa4db499889488d37159c37c46058c0a1a6cb4e58318af65a8ac17d349182a2b8c60c55b9870256e4a814eb1839a3ac2c16c4df09b6321ac15c05100aa11f2c14c9b5136200c2c13c4250d3212ca9a7d34f01616096b2785e10af252bca33565d826e4982b23c1492cba19943389646ab8f0154ae352d9898a4b620a0c2df02815f0626197c0a24319ec26186528cd30e5c41c866924893dbe8908f6f087644da9ffc67d27fd09262fb8248b0470b640f482f50c8b17ec32257fdaffa21c2c10c37f06c15ae614b86792e014916347924489671b24b5c84b2b03f1a243784709826e1c22b98c6912e616076a59981ba3b213a2384c4cf0e120bac2d396ab0db95ffe18092d0ae3b046496053a9883e4ea2b7dc5152df549ce3819272a8af028c1f052818a2a1724940932a8e43216c36a43c18e420b121ddc3c10b1a0eea434d7ff10b51916434971d0c8a515ab8ed24f0c7e21a2b1bc2f329dd53f62e186d0a9931a34a64530f8c8a0b1240fc5150d8607a4b8e424985e2207c0e1930f04910a6ea4882cb059a1974332829d0b5216c4100963729fa0c9c01841ff853607fc1684499893612642c986490de149162fa9244acf70bf48e85433811200c2901c5c928651ec6364967a8ca3194432482f50f62))))) (q (q (q (ReplayFast.packedGroup 6 0x1446994dbda8ea36f4087952f1b1e359408e946b042261926ded52f1b1e0a8cc3243779aca353c1bb8cdf021e39c408e9553264e51949568dec86ef38841bb952f1b1e387c6de81dd03be373c3178e289c3f0ddc70f86b71c52612ec3098549c3f036c01e8e2330960db4714921d1c3d38860258e20a64f03940878745020a0a8ca978d8e9b7b353c072810f0e8a359408e81052a5e363c1518ded1b7a4ab618b8dce9b7b359408e8d4f006e0334393873b1b7a33ecab6823d1c4361146d64dbd9aca00f407f866d0cde148c290804f010e00c407e81771c4e13f43b5ce2b0d6a388a1bbc0ff006e19b433785230a4238841bb98451b5a012c993876b1b9e07646b2811d30d2383cc2b823d19f6013cc3692ad007a021c6de8030a55b61b4c228dad0ed6373c0ec804b06ee00dc66f9465255961b63b58dcf308a36b401b804b264e07646b2811d1c420ddcc348e0f30ae08f40b78cfab0af3884c2b83770f2561a60ec804b04761e4cc2bd8691c55519628e8523040a08340db8d8e8ed73594a328cfb0ed6337c03c810f308a36b4993804b06ee38847388037023a615c6c795d103ae1c9c39d83fb01611dae18b85230a3a50d46c798451b5a043c3b587451bda0a8ca1b820530de0224c36586f8b66168cb3083d902a661b66a78d6530bf0394c2f5465821e1d14027952f1b1e359408e9465007a021c93180e130ce37b4c35c2a30209619e2d985a3044a05741ec9470a8cb61146d6810f0ed654bc6c78cdf28ca619618b8deca8cb0844a1b410fb08a00dc6d6804b30ce34cc08b986530aa1c8c0879327a64e3882087d8671a66038ca32810ea8eb031c6b254658e9a0e2c1bf8e232afe387a993c0cf1ac9043e6d698671a66045cc32803700961d34c2a87230cc219bc333851f0cb2043c7119531264e387cc359474821f36b4c338d33022e619401b804b0e9a6154391946501c6045c087986b8562383c188986b1b9d615628f852106ce615435b8e2906de0d7c70f585586ce198433786670a3e1964711836d2a6261521bbc3771c41484e05f97d286ef0ddc90986b71c4561a630986b31c51619e7158dad30d2373c0ec804b006e1acc714986130ce1c8cc35c0cd1ac961a618e8e2ab0cf04746b2586583b6618e71486b31c5561861b3984b06de0d8470f585f823a0412c2bd85b040a0262c2ad3271c3d60fe28f8523046a091c0ea8dacb07b19f433c8aa4abdb0334af6827899eb03040668cf4af7303340c456a5834e29cab22c5ab0b6a5786027805304d155a638886348f1b08343c65311aad2358a97bd31100a616ac2da830725ee4c4633795e09c0f00fc2918521011e03b40184de98b86172465d4ddd8532372e0f497009b7b05d407e4d55818234fe66080ae99f30304ab68cc18e6e25de3ae818892bb4c4461697b917191a6e6968d3f0a9234d2131d8450d360c4c6de826312ee0bc44ae8daa84c7098c337869b063216d418982c90a3a147c61086f90ace1c44615495d9b7a19bc34d83190b6a0c4c16485ab063a6114130851f12ee35546f489771b7a070c28f85ab0d360c742da9845062609843378319059225741318cf919821c34b2282d7307933e634d83130a3e16ac18e85b5308a09843378319059225dc6de8d551b9608f467c81c312ba168c32c883119860b645569543045d36f6131869b0a3a147c5ed8be10ace1c445f24d5585e225724bbc2630b561a6c18e85b5308a0c4c130871130cd257637c81c315d1098e337869b063216d418982c90b560c74c22826104c636f47038ddd1c3208ec5748ad711d20aec1588d552ac634fa34dc2631cde615cc2282630b5616d428e85a30a3e1a6c4ae89770c6a33045f281c32a5e3604115921692ef257434d98570b6a19bc28f826b06220b244bb8cc117ca30acb17c6910bee0bc4b174977b0ca19bcc2b85b506220b2413586590b461b6c13185ab0a3a18cc145828f00d20e2c97592f5144e22f4c2a897692bb1a6cb52866f30ae16d418882c904d619642d186db0a3a54bc4ae983f19762ca46158b8b04fe0b5cba18ab0b07f19642d198570db6619413185ab0c66208c1478069071623b403a56a58d3619642d198570db6611413185ab0b6a1474291863530d62ca4c2f81b5171630ac11582d7242e362234dc6590b46615c36d98450b5616d428e85230c1a06d4c1e869b30ce617cc30826104560bbcc1f96a4b0c319642d186db2c8a09fcc31469bb07a148c28e81b50cb2168cc2b86db2c8a16d4337851f30c20c44164986905ae1a6c6105869b0ae382ac31d3111c1561862da85a304565a94c3482db1b8d615e1318e6f308a618c185831704c6615cc338e1b9b7e618470d586bac8a3312c26c1c3309961a613796a4b0cf147428f8b251652159c58f586584c64a42c31c5ab0b6a0c5c1858260b0bf16ac2da866f275a0bec18b8260a87f617c6b34e5b9cb60dec1bc8e3c9cb750fc72d55238a3a1484a91585f9ab615246bd57ddafba39bac25c37506f6388ac22c51f0a460742c15c51f0a420d7a685c5291b3610ec68557dd9b7e152471b55e1abc258d2bd0c945142a070c47656458a3a147cb2257999cde38ac2948da0aa7b54d46bd54978cf65f7290bccbb30562e2a807c5b50cde612a5c3d7991699257628e8b2b171a30b413f98448c5f147428f895c84c7098c317495d871a) (ReplayFast.packedGroup 6 0x44c25993eb1b9e098c0068d1f1a1a089468a400d810e198405e80bb27d6098c33786590cda12cc0478529046a013c01e926301c21d8428e851f001a0a8c0d68e011b5237c4112d2fb0a92327a0d6c08f0a52021c3b08065017a057411280ab074e06b43e0877b087a36e4719818b291d06b60478339087a0c8c719400d80c2018c28e81050e861d1c3ab876f2aea06b46a48dbb001a4bec095475399ae18bc18e8e6e85f3023c01d851d0a3e062c2948715024e327a096c087017a04b405d41c586460d3a096c52319ae1474a1a8087009e00f493180e10cda19bc08480fd02b207143b08063046a095417c8753025a1dec6a48d470f66573217cc0e119ae1d840278061017a54cc08584491b9e0be41588e112afe4bbc70a42f981c236bcabf95c91b6d04b666b8255046a055c02787610a461474a1a80630ea61d343bd875905f21ecc6d58da9057612dc09647b38a461474a1a803d00c602f41588d8d031618bc0e380751c320dfc2a48e1085f31ecc3bd8ce505f23634ae68daa99cb36a4ae68d88838b335c3b0806100c602f46ce8db9031602ec11a82551c2e0ac40e2810a99af033406780bd0cda19bc67a8cd71ba6013c043803d24c633940848cff1bb2054c0ac80fc99ff033466b8cf5017a021c2d585b5017613e46ed817b308a0982672cd2f02ee376c27e84f91bae37641c595f28c5b07840ef862c8fcf0dac394410f86de1ca2047c10f2c2a043c6de808f1c4a077c0f0862d021e1f9ca918735863a5492316d52f1b09027e8fd9556811f043c28e8d051c1e1cd4673808f021e1f9ca918e491c7a033c72d8e310c5a0e9c04f8d532b86567c69c872f0e6e57140bb8d00813f043c3f395231cb61cd47078ce71c46353c31683a7011e38f4067851d0a46053c68d87231ce2027c10281b71b3608440aa954e8e6b043c3f39523011e54942838735019a0c746e94735811e043c3f395231cb6358c6a78e25024214742908d51006e1c8c7388345021e1f9ca91808f0a0e392409083a707aa339439a95d102e233fa6a8c08f0a0e043c3f395231cb6358c6a781210a3a1484aa383451aa2388c67283a723ff574c3914e2faa8609fca384e23807200d47114d4fb08a353a712c08f021e1f9ca9195449c1f043c3f3851d0a42551a6a8cd19029e35426b1ce0f021d1cd6047810f0fce548c063851f2aca1cd403d80350a3a1484a3d87331ac5388ea978cd29b93014471147e7821e1f9c6e44cd7819a031c66b4e1f8242046469c4dc99c86023a6a7c04d009636ba316ce25021d0d06067955e813b18b420b408f9afa0d04087851d0a4233ccad787e71af654bc6ac81df007235ac1bc808f2c2a35c418e8d5d01a20274ab8922d1a5102767038d450e66353c28e85212a8e0d1466883a700f602726b1d5bd0689023e6bd8d6b06f234247178cd101963724047811f2f9e35c2047d52f1ab21d846ad804b1af6077c01c80430a3a14843918e71011e351470f959e811f1d846ad804f0a4614840479567006234a407083e3056205bc6b14dc99ad638bc66880cb1a1235ec1bc952f1ab2077c01c804f008616ac2da85a32aba18dcc28822d115a3724ab38d29022e14742908e1f1dfd37264568cd11a123514aa887330e4e047c6e44e2f8a4214741a28d6b07aa353eb0a8d4f1ae93726b0a8d708683043c6e483409c570bcc1314e29822e50aa6e4c51f2452359c1f387e71ad50d06087851f068248a46b34c318262558239ad2291c5d0d06087873506811f9e1c2952a8e7f1dec39f43418a3a14846b583851b920d0466883a728bd1cd6087836b186235d46de83f91afa031428e8521068a0e9c1ea8cd100f2026c39a87e708120c74aae4dbd8a3a1484ad74d1185b21b5a618c349021e30c46a28d11096a0fe42d9851d0b4614841ef8341070e353e2808d709a2312d402185a30cb205443708d111372353a688c3f90a4614846be8d11028a12ec6de4d118a3e014c68889af0d6250fa6dec9a71a9f04c46de4c31896a16cc1fc80430cda168c2918521024601fc2588e29098e12ec61889a72e9a00c40708d4f2b0938a628084b50cda16cc09184b10a3a148c25b8c6718da47fc5418b61036e069cb0a8d9a9c4b147429083449c3f0e9c1a24e0f8a3e48a26f6ce6f306639426e4c51d0a420e14c274dad85ea098a6c7c05101e636f2688cd6b1ae2014402a8d111a5237246b34d65a8c602626a7d4e702550d861c083609a6757e43af4d118cc219b4028805508f133ee073810c8e635de453f410f9c3e043c688803f0b6619b42da85a30cb21cc402880eb02da05dc9318095014605640ab8e2509623592398cd3319f61cc46a74cfb9c3e043c688803f01da381c099817324c633ec70780532c8a36b4c1f82b111893596370930499bf013c9f649778232039ca9c476b8e9625da398cd650e623894281876a8e6304640878d1102b605646f68cdf018e363c39895529c4f18c49194e2381d6498a710c17708f1387e70f86b51c55387e7138e2309fa3592703c04f1c0d373e28f85213041363e102821130b6363a6dec5230a4200f4a19476184a64a2a1bbc07b01920262087c10f1b9e359408e97b90ec2618c0878dcf03c23594066811d1c4200dcc258726821f0ddc08787450a3a148c6de8cdf007a0224a1a81511b1e37b41518d65023a041407080e324c6)) (q (ReplayFast.packedGroup 6 0x9e474588eb06fe18ac312978d1f663f647e1820d0a52227a02bc0471dde23ac02b8fcb01ae414202bc2791d1623ac1c18fd90126263c02b855687070e0c19582791d16002404880471dde14c42998fc31f560ecc449820d1f6618de06a82908aaf09e474588eb131e0ecca308fc287070cac13c8e8b00963ebc47581b304b63eac7ec809313f2263c29480572f1a3f0a195c2791d1602440258faf11d6179c2ed85e104b63f64195837f00ae3f2c049898e865702442f085db0bce011c77788eb2f1a3f0c1958fcb01ae104a195c8eb00963ebc04885db0bc2096c7ec85e704f23a2c04983b3131d09e600480472a863bba12dc3830aaa161a02bc37f06fa3f2c1d98fc28013011c777804b1f5e096c7de82531f6608d402b8007000a016402d805f00ba0cac90c8fab0aae081431b8fb7045209e4004878b05461d5c7a3814b1f320aec094463785ce155e0258faf065648647d580471dde094c7d980910aae08341058e8b1f6e514c0ae8fcb1fa614147d145578656011c777804b1f5e096c04885a1114e155c3a788ba8aaf012c026930a8657012c7d780471dde094c7d980910b4e23ac69e8d3b0aaa3f6419596230bb217540d994711f563a2c106889f0a520fde7e183f186fa5e32195c8eb00963ebc2aa8fd9008e3bbc2a182531f6608d404885a90b42001402e8d3d1a760cac3098fcb01ae0dfc20994770bce177c74581b30f1a3eaa195c23500b2017c02e827b0f1e1f242b94091808e3bbc04880b7008e3bbc04880d71f96034c74580d51f66012c7d788eb039a074ca5781950aae15547d5822d1fb218dc1068093115902460238eef00963ebc4758d3d06560242049c69b0c263eca048c0bb004e0244049904303a90cae0238eef00963ebc4758d3d1a760964129825b04ba57fc7d98fbd0b7a0e44abe832b1fb21d0c1fb863707f20dfcb09835d039623241f888812f0d0fc647583f1123e21e417996490ea625321f8c047008a01341f885f90fbe21c4374868d10ee01d21fbc8eb06560e44022887f13661d241fb91af0396232449c8031143a0bcc4b3875382860a74b1a43f7808e012c0268359279a282450e85f507ed1d2643f832b25920d740e588c92c9224e450e82f30302050c4b3474391d61834309921f1f951a6e18e8fda85f308f413c42258b9652fa0d5c1ab22da0f9c8b341ab87da0fa48b24061801a34a40068061063a35f2030c1ab00c2052c00681570cda16cc0ac84b12a5e168c32c86e11aea16d41158d5930b25262030c1ab001a023c030815305f23422030c1ab001a018404783330cda19bc28e852301fa08946848cf301c603140618d6b1aba50d431798451ab254f46ad869b02ba358415181050e9255d234dc00d1a12023c17cc43d1ae909560478d7108763422112c03d0a46148466f41ab801a06ac0648d5d04aa08940318dcf001a023c199851d0a3e18bcc228d291ae235eca1f8d67089e3234a97953480c71984336806308f108960d582f904490d062d585a3104255a217cc38b0356032400680bd1aba105c3188d7c84ab06ac112c0cb001a35aa0d5c00d19a1018e1bf9530801b019404780c70182335c0069549199218bc3b08ceb19aa06b467183230a92018c66681ab199e039c11283531f8a54ca112c1ad19c611242278ce704430e2c24641ab811e06b467183231c0e05c46658ce908a6062eadb884680c7031c0068cd72a9218bc67580c119921d8466a81ad19c615240c5804f2ace018a0c5c08f0a3a147c020818b13e5018e00680c719ae0304664876119aa55243178ceb035a338c2a485b50cde147c667806319b60b3c37c82bb02ea33720c5c52919a5018e031803f1b9200340638cd7018233243b08cd52a9218bc67581ad19c61524047822119a614a418686610b5616d4337851d0a3e337416886f902ee02e437e8dad1631018e063800d19ae0304664876119aa55243178ceb035a338c2a4808f0cc216ac2da866f0a3a147c0af822119a614a40ba8cdd05a21be40bb86fd1c562f52006ccd7019e02f404783330a3a148ca1a800d0682619c6cb804f010e1d846fa8db500c614a4726818b044a06ac0bb86b71c910896291851d286a365c04783330b66168ca8b8d19286e0814bfb80aa8357033c0068cd7011e148c28e94351b2e018c2948e4d0682013c01e808724c602f4336866f01fa056403a838f1c85062e067800d011e148c66b851d286a365c1a087611b6a013c01e808724c60384199986700c21da43b78747035634dc0c583111c2506ae6fa803d0355018e067852319ae1474a1a800d1b2e0d043b08db5009e00f4043926301c2023c19998671bea01842da866f044a384c16480630ed21dbc3a3818b1a6e06ae6e4986b1a31062e03082b12919018e0c58063017a147432c95750356081416d82d501564ee460f42258622335a006c0c1001a335c18e8d02825b014403a400d801a013c01e80870262498a006c04f007a021c9318cd70ec218bc291851d286a016405e866f0a3e04b405d823504aa213c3a981ad044a00346c08d471b2636342a486f91b420aec18d8d88844b038404785b30cda19bc28f8d2701fa34ac6968d350d3605640c58323291e1be425882f90ee906b628f852104cd003604787530a52021c05e80bb19ae013c01e92630ec21984336866f0a3a147c32c8dc902ee) (ReplayFast.packedGroup 6 0x1c4403485d90bb6233444184c9066e26cc45f4743a52a21b438d93750e861d4e366871100d217644794743a52a21b438d937523b6155c36685e58e2201a22abc5d90bb622421fbc0430cbe22a44f9438385c65992160c295112509e695c80918f0a5cf2019c38301221b341fb80330582136c4ee855704f2134a2abc033012213141c189dd10921c44142894911310b060198091098a0e0c33b86cd00de00fc02180710582134c2f284110aae3e148cc916b0e2210ec9c1898c8bcb0b040488383134a4f244bc4557806602441c1867707f625f4c0b8742858300cc04883830cee0e9c3a185c904f22774a6e89b084f302443668711058100ce04884c507ee0e0c2e196f710b64a948de8557253609e42f2803307fe23c2019c3f70706155c1fb80910b865bdc43188172f0a17b430d81e110ca1c7c42d91bd098a00cc94d85090a1e0dec24480cd10ee4b022f2c38301224b1409196af124d0e0e037803d008601c4491860d070613343a943839246024433b83f707064b1c2e189510bca251c4fc89188bcb254403780711246183420c80910cee0fdc1c1973d10c6205c3ea85c30bda179401980430806186cbc281e104ee259c21d837b023e5e9482288792581259e048867707ee248c1c1973d10ca1c7c96382790b865d8c47849519246024433b83f707065cf443187d504f2170c2f28891112a5a24270843b25190e0e01f803d096a0e0a4a5c4031231248e491871101221b3403485a90b4e0a143018019003601c4180813704c249844b381d092474b1c13c80910cee0fdc4558965143a24da48ec337099226ca47dc6830a7d1d0e44b87110e85225e4fb874f931a1a0c2a0474381221b34021865f00d217644c045e5a58e09e404883f700de00fc00b8019008601c409b96b1096a1334208874f0bca1a6493084250b4e0a7cb5684b30e8623c4270889691e3024433b83f7112a252c4fc891c912f3d4c7c38f950a0e1aa47c545e587ee00fc03885e5091a3d4c7c385071f151d3e09b96b1096a00fc01e815f05a64b1c13c80910cee0fdc276945510c21faca16889712a217444fc8922899704dc0af42c18bb201a2048d2bf05821d3c4b688f1012222340d3870d0082010c9b48d13128d0b0616084cb12791d2643888172f09132e160809111160b04386936923ba133c1fb874911de246449381a709b64792160c27911f60b0426588b329be22aa265c4cb0cf614541fb868d007e01040f4898312160b540d39209163210d47ac49838082010c340870d0db620c42f18909131a0b540d383372115132e4c780930d0220c44fb42c191f60fdc179827905a60b04a8792d310ea132c4c7809313ee260c94789f289970b4c1fb82eb142e1c4403485d913260cdc58c42c191f60fdc17982790d1a005c00c88b3199222ac34097611306282414f8565114a12d42f982c11026495444884cb112a226420f96e291f7323413c88fb11663324340870d0db6178c448833711221834037804300e21064201917091f70fdc2f68ccb07ee1a0438686db0dba178cb1b809303d20fdc17986bf10e221b48eb94b311fe23cc30788fa99975cbc4854c8d85a60fdc2f68279191a5ccc664c8b301262272646c2d307ee19ec6468cc9199622cc26592db1131332ebae83f6999317b4b998890991b0b4c1fb833705d62c62160c67b0a2a0a641fb82f30d1a1afc8de91f70ece1bc4a8782c1083a107c26a8123112e609c44c4b199166242ca8795db2391287634697468a83010402185df0a81284e2f686169413212436f88b291f7133c47d47c18082010c3e049f985e60b646ee49b3a7c2370c8e4499f9006207a4c7c04313fa197c50b49838af65d824b3c35d3061253645588a9114923ae2f685c329c5132e2f1803d00860e7c26583e0915b069c29648a78806534244fc4e10bf2538a449c51525f92206107908490ff108ca5b484f8b861b521fbd21507ed1ece33b85c329b91dee2e1877a87ef1ecc04888b90e1a024c500890f034e0fdc8ee8a1b012628040378041008601c4268899908320cdc201909e87ef024c50080410086175c1fb84d11a26266240cc4cf23b91ece4878a230f662064500884f13d6069c2e882db0cfe01bc01e804300e2131436b88631b464fe44cc84cd073e55cc1eb484f8f66174416d867f097e1b5c42d92a52d8226f240cc90f0f66174416d82050cfe006402080430cbe1a0cb56853f1436177c2b285791332284c26485eb0dae218c40b85d10c2a0ff44de47c18d064f2a3d9c8b904f30b9c13c478d903241923c5c43b211d1dee26e97e08eeb1a3c3b4c4810ec30d3491d4753882e0f5a3a7c957012625b23a4c92d012624f23a1c5c90ba2227234dc5d11b9518de03c80bf1aca5f4a313c515250a1df486445e589c2137c4cf455789b613844d245338cf64d12298c5cb034e59521fbc70b272d0f2e0d390a2870704dc0b0432b866e472213cc27f2cc906ce2e1929281271a14bd6409185da07c42f2955480af014c02785bb0b5e09a2004c04b008e23ac7d78eef0122002413c8e8b0656015c2ec85df0366096c7d58fd90c6e3ecc10688ad113e024c2948fcb07963f0a02bc09111d6015c2ea83f707063f2c0258faf0656024402b85d503663eac13c8e8b0766224c4c1820d0a523ecc3138fd88707012c7d7832b0122015c2ea81b31f56))) (q (q (ReplayFast.packedGroup 6 0x197c01e8041108600cc00c81cd1152092449e88c1111624b448c89310d7a07942fb83aa849300cc00c81cd1152010c32f803d0082210c049824911ca22cc4fe8a0d0386278a124c295006600640e688a901261c4403485a10086197c01e80411086183417686bd049222e4441894d113a53640e1843320de14a48614249806600640e680930e2201a42d080430cbe0bb4037803d008201c431492f507ee2364a6c81c312ae3ab4837820d049118a602086308127024c34a862905d61a0436d85a12f6d18a63818092849307ac1244627806607ac0f4888281271c341768093103227aa049c2ed01264da44cc409385da024c50089bd0c2f5f0491b96c08aaf070c92241ab83563c9479383e51e4515061cb92432d810bb62a088f10a820bb445f85570c2e18a437588ab0e1a189c44482e1111a0bd442692d310ea5f8c270889491131a0402186db11124492313c6270a821bac3868681117e0bb42ab88ab0b82185c31485fb007e00f402182d305461b6c7448f7d0bc614a444888970766527a313c5410dd61c3434088bf05da155c02080432146189c36d88898bc60cdc44846eb917e0bb430b86290a82155c0d3870d113118a6484826f1111185e176854100de00cc148803d008218a4444870d210e3aec10886168c5301bc17680330522150401f80410c521c348438f67054643b418582e1135243ca314c8bf05da15042ab806f00660a4402081a70e1a421a313c2eb0a81155e03780330522024c02089f7113a23fc137870d210e155c30bc2eb21d9155e01f803d04220a8c73f45418aae242c30b82ed006601bc01e80410c4e0a44375855700de0bb4019862705221f044fe867d142e170430b8541117e17ec01e8041127a1a3494a862910e225b46d1881705ba21e4297861b1d420ecc4c946eb85a6248a30bc55705da285c30b88be8a83155c1768a17117e150430bc26b122515062ab890b0aae0bb450b88bf006600642a088b30f8227f42e0861703c607ac4b682dd2aaa073449e85a1252a21c441288170ffa284c50685652c99185e2ab82ed142e150445987c113fa1704493803f0086185c477883d142614a47be82a3062e449230bc55705da285c2a088b30f8227f42e08927117e17ec01f804100863d9cb32980b05460b7430b896d107a0bd43754541924e155c1768a17117e17ec35f803300de00f4021820503ca171c0d3829113fa43dc75d8ddf0d0623cc2a0883f13260eb48e3492785da00cc037803d0082189c13582910636248eb33855705da285c45f85fb007a010c3e089fd11de170441e861b07f2100c4c985e707b9189e2ab82ed142e22fc313891384de167c45946278aae0bb450b88bf0bf623bc41e862713fa1a0c479c04100865b1429f85bf2c5523be2ab88bf237a4a5449e46278b82186c1ff89b685db189c2ab890b05da18340208043131e1c440d380692146176419b89928c631c4498d46278c4e0bb401e870f0c6223bc10682eb1d8923be17686270e1e2266318804105d64252318c03d00824cca313c62705a6537c2ab890b0aae189c16982ed05aa22644b646278c1a155c4528627131d18a614b94588c4f155c452890b117e0bb40f285fb0d7e01042e681a72192189c3bf87c3239218a43888317210d18a61c8803d0082010c84a907d1d4218c431483ad07ba264a452c2eb29bd179617294de85db0bb42ab803d0082537c42188b285db155c17688b30bb61792176c2ed11490f0e1e19810914b175c16988bf0bf6222438782e1111a0bd40f58297109a51643d686890f124c7445248bf806622fc019855711ca23bc44188f18d0247aa477c0330aae239404988d90082010c0d3870d21460cdc9b488cc91ab0b5c32248c7ad360f722cfc2e72cc9155e33b855711e2167c463895f04de23cc48948c78b3e23c433b8033118e2874460459f91e2167c33b8033008623bc46388c111060a6434682f329565bf446a48ef91e2155c2e1892312260bd4b0c88ee924719dc2ab85ed007a010417b88f323a609ac1698229120e2232479c59f0aae170c2f6803d00864a5417b8871277a205c25a96430c3523c616f8899807e00f409a815e912f00cc4419295111521e601e804103ea0b74a7d485185ce0a42322c2f50c89167e2ab8033103a167c46692951231167e2ab881d0b3e00cc42888c72c6e2302428c5570b8617b4201881d0b3e4dd443188170c3609bc33b826b007a0104428888d05ce08a2428c5570b8600f402082f50c8a21441698228903b21b43c1c71b2ded167e2ab80330b3e230494d84e1119d167e2ab85ed252a170c01e80411232252c9ba8863102e186c135826f11160b7411443af898e100c8cc43ab85b6173c28a81a7075e47241d593e110c61e0443c882c87570eac1db985d0b3d0ebe16d85cf102620743e192850f06218410c83af27c12146483885090f30eb410c48498d16137ca7147438bfe60c2322c1eb0c89155e36680330082010c33b87431092197c38880690bb221e44c08557119a23cc4af82db034e4e4c4a348798d9a1c4403485db0086197c496888b123a23ba43bc2f52811212649b874380661d0c470803f007a4a54436871b26ea225c9dd932b096a0b4c0b3475383d619dc36680430cbe01a42df85d90bb6241cbc8970123ee13242ab87532e2626023a1c74300661b34021865f11b2) (ReplayFast.packedGroup 6 0xfc00a4069861e0bb404992dd00d2006402180710b0e1f041fb85a12d5900fe8b1824721c1005e18782ed01264b7400b8237007e006e04982ed00d2006a01fc9890ace260200ac093002a01bc01980bb1e3e0064019830f05da024c96e81d5002a01bc05d83ab007e01047858f031dce08ec1518f13062e3c62049c30505d900f633c8382802f01a401e8017126d00f603482ed046e263400dc06f007a010c03883f7082e0f6a00bc03300d2238417682a50aca13ac50381c30d22024c50b831b13ee172435e8019002a005c00d982907560bbc17f896503d61c74a0444eb806600640e6966e854b01a418d89f70032005400b801b305200cc47085fd00de01c420b82a487070b5cba2431b846e01a43a7430f8e0e0bb2152c043007a08dc034898d07ae12d40498a170d7a00cc47083ab0a5a069c45588790bce25941ee82d703d60e44940423785da1c1c11b80691362100c11b82a5112a167c037807100d20e9c20983ab007e0104021830f0636427c7bc82a3062e447218dc237012626dc1d5806900de01c41d38413063620fc38d8382863708dc01988cf00d226c42f88093136e173c30d430f80d201bc03883a70826440a152c033046e233c03489b10be2024c4db85cf075619e435e806f00e20e9c209803d008608140f282db04de0a4475a90f51ba20edc1d69282846f08dc019806911c217bc1d5809311ca0ff415288830b9e1af41c9806f00e20e9c209804123b6218c26387d5102e0ef430d8207041a365441642a5806601a411b88e107fa17bc04988e50b9e0e4c0378071074e104c17683ab0032010415284d5061e0e0c43187df102e0fbc30a83490aca0c6cb6581d511ba152483b430f80d20bb41d5803f0082010c038909f1ef20a8c88e830f09d60c6496e87c10b0d13ae17680430756010484f803f1ef20a8c88e830f22de13ac18c92dc89d700cc00c801b008601c40ea835f11ba43442a49164861f010c3799170854b0bb4152830f062623221c1c5cf0cf21b4436783b70c610c6e0198041008615942948778861f00cc034823711c20ff42f7809311ca173c1d5867900de01c41d38413002a02ec01f803d0032006c020804303aa0d7c46e81ab061e0e0c1f68ed11f0e42a486b83b706350e0e0198069046e23841fe85ef012623942e783ab0cf201bc03883a70826005405d803f00823c0477183831e0e0c6e15186d70a925342187c093006623942e78679007e00f40208ecb1efe42941db82a30dae218c40b87c10c2a14a446c42a5806601a411b88e107fa01bc03883a708260bb400d86f506be0a94275919a854b00cc00a806f01763cca11bc23707f601bc0348033061e0a4403883a70826005405d803d054a09bc381820d063639e2152c5d303ca01bc0348033061e0a442fe839300e20e9c20983ab012600fc0208dd51ec642046e882a50546471c938883f10c6186c3688a16846f0c3c0348093115608dc459431b806600f400c8eb5047a3ac2187c3fb00d20c3c1d5806f00e20e9c2098015006602ec01f870306363ccc77182a306323c5a18dc30f0e0601a40498a170b9e0eac33c86bd00de01c41d384130ea608fc122831b2e2a216c99f431b875600fc68b8e4f1ba20a8c18d8df28ea701a40498a170b9e0bb41d596192d862592381c0690126285c2e783ab0cf21af42fe806f00e20e9c20982ed002a00cc05d803d0082010c6ca909f1e023a941db933d10c6216cb509721048a25941849098861f01bc0388069074e104c1768015006602ec02083fd061e36546cc8f010dd60c1484c46eb8b8a08fc12292b12e2a20f2187c01500de00cc05d803f007a01043758ee31f120c3c18e8228861f0c3c18d8f75047e3d8a375c3ab054600f402082e704520c7489a423787fa1714037807100d20e9c20983ab007e010402186bd0cf208dc36886cf0c620edc84f82a31ef118c601f803d00823a0c1518ea4870700f40218f25076e39e211bc3fd0b8a17f41c9806f00e201a41d3841305da005401980bb0032218c42d87df102e186c30a856507060fcc67e83492e2a5b2c11b81d51e0d0e0e1fe85c50066006411c823d2e2a07346d942ed875601a404982ed006601bc03888e91446286c4de85f10d7a19e42e1841707fe18c44cc8393267e218c40b861b04de0e0c45c89730f8207acb7d92f48c63024c1768a230b8600cc47485f1007a010402183d7096a5cf443188170c3609ac13788b90bce231a314c5bb07b9189e13796248bef19e4b9e459f84d6167a1c1c2ed006623a4135826f070622e2219c2f12c310fde34a94d687570bb4487870700d22424176890f00de006c03883ab11f20c1496e841711ea0d7448283ff069a46021d5c2ed2db2243a124d4b3034e47dc8f640698e22024c03485db07560924169803305be0fdc4598883111626a444682950ea50fde0198019039a22a4388809300d21764021865f00820fdc99282ef0866239449e89fd141a264c0d381c3066e41ca219c711012601a42ed85d90b7e010c32f80330866189cb5c84c9052e1d4c466443392ae24744a343f78e22024c176803311d2288c4a08973052a3abc3a943ab85da0eaa124c2ed04920eae3f0890e8493024c38880690b4200f4020884305da09241d58a231166536416a896c87570bb448382db111a536445c424981261c4403485d90086)) (q (ReplayFast.packedGroup 6 0x219426d84bb2825178e1bf95e4878721cc26d86ef078621cc26d85f910662eea1e1c03f0dbd093e340857b262e53a4b4e89230d7100fe26d88730dde17ec95085e310ca0f0c1278987091e537c26985d90e2231e432b803f15fd178e26d88730dda21cc1278865078626b4346863f09b65f8c3408939126a1c3490786db17ae178c5d586ef0b2a5fa24d6c4db2fc64a8463e43c392c21624a4e424f90ca0b4ca2a84db10e61ebca2492a110662e4426d92a110660b945dd403f8c0e1d0c2bd88a9007e4c5c1e1824f2085261e2f9981e87e30fc4ac096c908e5022e04580aa8aa7154c90c490384de594246dc0dd2a260cf420b46a18d421e7a1dfc03500760efa209c0db082523567468ed9089e3b3a460c539275d20ae33d94a88fe30364148479fa44a041a3cac82b0f2913a617b84e88f3b1facc09468585de0c7a09fc13f13b2235440c8a0a877f100c1dd413f896e240c34289f10cfa235450583bf130e13442f1813f0df20a5c01c8037083e5a343f8879f055a0b4c41e468591aa282c1df898709a204fc37c8903052e00e401b950d05a6107c33f968d0f3a0ab21dfc903006a00ec1ca8685077e1f4c3f5841f0cfe5a32451c039007619f4297468591aa282c2e285cb0ba628144f888a30d0a552a09fc8d5141626b40fa82e5006a00dc46089870152134409f8e852af65882460c8d514160b9401a8039118227c446d920e935b235450582e5006a00ec4518903083e19fcb4687ed1b461f548e489f10d0a4ee44c383950ba60efa497d4bd2391236e46a870d14152356481867711aa228c01c803705b6476c4308799055a0a5449748d591aa26b401a803b11b61be49ec89870726173c26383bf0faa218ca53890291b7235401c803705ba0bec9af8903052619e4155879910c24cfc9ec898691ab26b401a88d5130e173c26391e90faa218c99e8679120523564f98a05135a235450887072db21dec4e348d593e628142e189ad11b649ec4ec92070df2235448149f7860a0fda4f9c0350e225cec17380a90df23b1416b890293d703240ec920b06ed1dbea1b82a30ede1d1c08243418d1e0d342fa84e3072e108c3ee83ee802b00541a049e3802a30c24eec01525dd26f600a92f6936f005480749b1802a60d214dc0150535208600a882093530054ae34141802a05024d2c015278d266600a8c088c7b005431e4993802a4b824c7c0152e0d263600a96ce93130054a79486b802a21aa23dc01508f5260e00a971093030054b45497d802a59224bcc01525d925ce00a92e292db00549c64145802a05124b3c0152ac512a600a84a892cb0054a1c4429802a10a24afc0152695255e00a932292a3005498a494d802a4af24a5c01525d5252600a926e928f00549314941802a488249ec015243900c600a803089d3070c2744937841e082c75249319d8a083484a492d8cea491a184c13506124a5a274d24524ce13a2493c5150cfa0a5471c4923802a0e2c96a49198cf6578a489c6992f99162e35e858a8fcf01343f3490f8d824ea235dc5d10d7518c631894ae80230ac400842f981860be201ec2970079242e685808e92130b5cb5c49078d7a4a02482c675289523fe2e596a891f319ecc0b48f589b6304a479c6c12fe523be33c97c891d319dca6e48e58cee4c7a470d6152fa10c6e1fe831a91bb0b54ba148d98cf260e2467c5d11a21233614196808ca317ec32848c78cf65fba460c5cb2cfd22fe1789730911b0b54446487989be21e2082c117020907161b481c491730304ab648b38612591a455c5ed2a51002602480088ca719ec329413b8bbe04ea44ec677295522662d7947e912f1b049f941f983f259023c3c5eb0f0d225635f977c912319f46c1488d8cfa54da445c6792c1d0e8e2d383a291131b04b4f460f8d82183a441c4db239521e626293b2820b038c08247e7819e1f9a229c3b308810d3e08b80e308a60d3ca9f402990f2446c907933903724274b16820b21e659840148025068a452c4418b45066e2cfa441c2a3020e3dda43cd11b241e53fc62781b72c5a054c16582cd0cba16a436d42bf8e36475c14b94a70b1e0afa434c86926791fde3ef87f6907b1a0437047cb896e13144f347c18cbe287a3bcc6550cb611e23a9c921230623423a7c05500a21d3a2b1c0210b0201bc2b1863a8e9f109439ec69908f11c7628090588e0720a4a6092548de75bdc3c28ae28d7707a416c930f0da118c690c857b2a325402008c23b03b200422cfc6ab0d4603da22ac5f909c2108c1cb96e308aa14041f7457d8bb21d0c454851f0cae4c5ca74803f049e404ca7a4075802a01d22a5c015241914f601a91fe869f1cf43e580b1001e0d3a296d4eb020d13ae2a586bb07dd111e1c58e268883031cacf43ab806e00d473e43838bde205c3ef83fd27390c6e1c985ef07dd0c3e11f823d21950bfe7888f0904763c72176c27f280a097c91595ee854b171c0f2826f042908de08d810c825b111c3218440816708a4049c22f032206d2038c6072c9e5404b25406f8baa1604a334069802a04b2021c0c507ce02ca020c677097e4d54b1f403f8bb217fc205857d0c6500ce37b801b8b4216c411840199dee091c80b4017807e3cfa00ac23705da00cc187809300d2006400b80150036233200cc041008614fcb0f853c802b01a400c8033061e0bb404992dd03aa) (q (ReplayFast.packedGroup 6 0xbee38686812676229420786810e1a23c499d920f0db616842d4881905f60bbc2ad868509aa08d41fb9751063e598454b895f04a61a641f8848b0f52227477c9031201a3a641088636913b413474f959b1df91ea627f84fd23251a1617783f704d20984a38895f0d0a48b40b4815e8d0b135454b869909165b6c35c455b8b521684af042fb8d021c3436d85a919961a0438686db0b420bbc1fb88f1114a4cec90788190d0a156c50487a9113a0bea3d4c2d50f5128265068b3914122cdc5978a291679227644e8c212d4a2d3244ec89d145a0bdc50681a715c128b65c78b9517362e5c514c4db2fc9227651582f7149d1ea644e8a2885f71a0438688f1114a4cec907868505de0a4406c8073068e0354a7c8eab05f642ac78290a3039a0ecc83d945f048e0ffc57845dd807600e401a8ea28ab70bbc1fb829100e653e406c80d5068e44d47628f1b224a566c1d9914528be0f9c279912b08c24c621a2c1d312821a5c2bf951b0ab50bee340870d11e20bbc90781b926762294017802700560d148518107063e3d7cb308291202a3aaca7c80d521563c141d98d3327850b8601482b511e21c3417082d505e60bac9078ba703724c6a170c2e105d6333c5c742e18d1a0bac452870d0d021b7490784b5199e2fcc5f68bef0bda136c33e841f2dd90ad6478870d0d020ad453182e119990ad64788a5105e60bc4516402991e21c343d4886d23ae00a4a5982b52e5629ea15ac8f10f5221b48eb802929662944175870d0d021b7433e851523ae52cc14b88f1099e29e4b1c88330d262a04b6c8a7680531ea4438802905260a5415a8b8f1b462294386868105c24eb436d920f17562b1c2d08ba71992335c5d442b591e22942014c8f1154a0ad4478870d0052313c37c40298f52177443887891b4623c43868cd715460b849078ba72d3200a417d8aee95471ea44388da30bba335c5f7870d2e5517764528aa2856b22942ee82b51547334c5f945dd8d2e1a042ee8579270d0ad615a8cd317dd0ad634b87a910de1e8c43887891b4646f4478870d0d02069c9ae940f05a6159436d85a10aba06e40dd883715460ad45c78ac705f6427215ac68d05692a8e6698bf7242a2b623d4c8a5081e2a8c3408cdf052e0b54a5991f70f5230d461c935d19ca30ca61ac8a5186a17b4b998ba08f532a8c452840f19be338ca5987af100622943d496c11032310a3d4d4b323ee0b5414b870d26ba1ea4b958c4c8f531a0414b82d5296647dc9ae83ff0bde48543d48aef19cb177493947a98b8e52cc3d688170f51337e452870d19be33946698bf317ee0ffc182915499cb2294671c5f909c25f8c378868d1755337e478870d17d2313e1708aa785fa00a2551c8f115462a966698a62954723c44528a7d0e1a1a0414b8aa305a61b7436d920f0b7e1c24267851514f229d4b6084d910025f8c4798a2d950248545164aa391e2229453e8a7515462a0427097e2954723c490a8a2d2f221ebc40196c1103229e2550c29704912a5e9849306951f05fcba480ba94d714a41ba943c94b32d0c14a8b94946b2e7c14a8b4c945329841788a3a913b0bd41798a288e131c2453582fd11411c2645082ef15422a9c44e830114b228d4346829928b20b4c3868681267629ec4ec8709152d22765508aa7113a1a3452c489d954a19dc45082ef15422a9c52c8299113a2a5c1808a35252a21b438d937514f65ecc20d84c526252a1633c82d72ee9291e17a888a9143291c450870d1549228633b8a4715422a9c52c868d11421c4455196f5098a024454b93bd151e0bcc23d8a6a948f29645508aa7148e29ac5428aa50cee338cbba4a8595422a9c52c868d114a2a8c2f693691032337a523cc4f152e291c552868105c21b6c2d496a6948f313c54b8aa1154e296434688a10cee13140a48a47052a11ec5478a85083a1dec5cc9313154629ec17b89931469313e5508aa714b21a346278ce51549313e20f8aa1154e296434688a505c22a8c5238c4f0bda0a5433f84b509b65bb2672d3a11509338e16b8a4699bf2a5c9368a7a95431c1c550921514692a8652c8cdd09e213bc5478a97150a337cbda8aa099bf070c25b866899bb0c149f8485d8a1e217436a4cd78ace503a0a1c29d02860b2a66acab108062a02669c2e1199f1c343408ccd8db616a4665c2fd2c79332634b8da30f12503c9ed81bb039a20dc17794fe991b107c1ca8337283a479463c881b09f61f5c1dc4c79866e4d0ca0e4c31ad8231d2609d4bd077530262f684030b7e4a6c438870d102e4ccc30d4b8785ce057a58cc2f10079288e52282d9168502460488ae2943b0a5c4494a1b82424b0250bc11903110e26106955286530e24194834281e312c40788106942301ec0944a0d970e0bcc17b8ab49417031c4bb4a0996f62aec17b8b34940f01a40e983592c01004600895868753171440b83a910592816065959e9403145c1a691c4857f0b5c15f49fd8b261644b8c49f981ce04aa4f9c51d0d0619ca4f8c3c309b64e624ecc3c309b65bba4e3c71129c11bbe26d83c30dda1bbc4019416935b1c0c9cf936c927300dc08e80cd0e3124d6073844d02191fe617a942688ab0f0c3fc92d7069a1152419c68d0786200c26d86bf096e107c24b85930b2e1bc4a69886c8787136c43986ed09b621cc37785f90d1a136c43997e310660f0c5dc483390e6) (ReplayFast.packedGroup 6 0x2932298c8a511e2292415485ed0a621a1c34c935909ca290a298c8f10e1a483c3848681135a139c520425b99a600a4386920f04b62dcc19b867b0a2a22945bb868126762d0c3618531166a1a3414c860f23c61a6434b8b6916ea1074b2b882a8c1f183c12d80290e1a483c5b983370552452a307c53104b61c349078b73114a0aa434086db0b7e16841808b350d1a2ddc2f68b4303d22aec137878716ea1a5c928967110e114c612d8b4303d21b0c4528b770e1a483c5b9802916f6485455d85f103522d8212dc2490d021c3436d85a9236e00a415486810e1a1b6c2df85a10dba12d4907933b114a23c412d8b7d13b22a9417dc695269a13544d6425b80520aa4340870d0db61684907825b168a2764bf28b4d09aa4d3212dc02905522764340870d0db61684907825b13ee2e0212dc70d0d021b740148403072a1b6c2df85a1096a096c17d921508c7185c5b342fb95864d3426a97e484b717c440f87d7066e0ee2014c2a90e1a1a0499d825b00522d4a12dc25b05521c34340933b11e200a449b82fb154e2cfa17dc6810e1a4cec1548029241e2d54597867b25b5096e15486810e1a1b6c2d0933b005227dc5ae424984b6048c154870d0d021b7425a8249083e27c2124c2490d021c3499d88a507962e2c17d8b5c87971a0438686db0b4227da17dccd304b60924340870d0db6168490788f1024627dc5c08b4d2cb22004bdd860e84b7092412d847f05521a0438686db0b7e1b7425a920f267622944788a4516a62dcc5bb840305f60cac6698b7b168607a490a8abb16861b0c28a83372d8e2d82195d1f12fc50bee12488a516ee23c4522870d0d02048c36d85a90b4213549a68b7b0bda332c5a1951516690926386920f11e209240dc832a8327064c0db424984b61a9c340870d0db6168c36280fb05f6138426d825b05524cec014920f0dba5b2409185a9096a22944788ccb0a62118c33995910d0a0924534833707950926124833722960c04519918314ad1a163848c111796328416a975c88c711fc20d84628a630a5c52c44638d7e2fec5d98c67052e1a34329424985aa0922195c70d0656451438686810dba0cac12d814f241e4cecb6488f102a642d41518e871ef61adc5068f928657333c12d86a70e1a1a0417d86e304b61b6c2d186c501f60cac23184f286571c3434086dd26760bec1548029241e096cb6488f102a622940b99591053e0c7c0108923222a0cac38489d9066e2a6c201914886571c34154962c85f7048c340870d0db616844fb8cd305521a04386933b0052483c41782fb05aa07a4a5987ad1b460a5c96f832b19490bee61085311831096e15486810e1a4cec47886dd02a6096c26a8aa305f600a490788a50d0a31ac54d8ca1125f5f0419b892e8d0b1c3434086dd2676229420782a902a6096c26a8aa305f600a4201817322a90bee386920f11e206e434086db0b424cec4528a4516a62cd45b98b7708060cdc49886850d2a0fdc20791e306220bec87a4931880616fc94d8c090bda21c4498965a95471c3434086dd2676096c26a812305522a8c5778395072e00a45a74aef896a126c01fc803007d2a8e340870d0db616844fb8aa2926f0aa4340870d267623c40148a3e85f724dc17d4aa399a61c3434086dd2676096c26a812305521b6c2df84b5241e2294478817309e620bc9fd831f0d322004402826b0d72368c40b92d30aca2a943428aa3281e52cc2f78bfc954b220462b8cbb242e3232551c6850c3252cc450482f91e21c3490787090d021b6c2df86dd096a4cec4528cd515022a7c19b9659072a20ba550c4db09be2da24b2cb7b09ae2dc2440c67b0cfe2e0223bcec308ee082c1088eb888ef2204754425b914a1a04386933b081e096c53c906a84b72294340870d2676103c36d85a1269a483c47881b9055216a454b86990d72096c0b587a92081096e54b869908ea11dc02a825b0ce204cc0cd896494f70b545504a79a912466a516c69326dd28a65a482f3167128361088a098a521c2246ec07305212286a08840307fe2fa244ecfef1ffe184c80342fba11a083475f42e1841a3b0215ad12905763fe2154c70d241e23c40dc88190e1a1a0436d85a105de0fdc2d4920f2676229466582a9056a28b45cf42b5855223c445286810e1a4cec90782ef05f60c7c135881905c20ad459a8b2f2fca2cda15ac8f1114a1c34907868105de0c7c13582a905c24cec36d85a107ee0bec40c82b50e122f2c5ed8ba705aa0e5441485ed10023824bb642b591e2237415a97e514ad0b865eb8b3911ba2972154c8f1114a1a04386920f0db6168417783f705f60c7c13582e105e60aa465d8ab111ba2e2a154c2ef0e1a1a0436e82fb11e24cec90786db0b7e16841fb831f04d60b8414c82f3103212d434282a90d021c3436d85a105de0fdc907933b056a237462642a98cfe100c44e8709194a07a416a841f10524b7c83a87ff0246025c3cc82a902bd2276bf288dd153d1a165c08b7b2fca2d72170c6810e1a1b6c2d48ccb10321b742df84b5241e4cec45288f10ab60b845a28b3f2fca2d0a170c6810e1a1b6c2d48ccb10321b742d083f7096a483c99d88f1052a0b8434288a12fca29a2342c68511390b861708bf6913b0a5433f8c111842107c346971a8d0b069cbf2941d1832204c8de929a8ab7307460a940d14de2d245f981a71919)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3e17d84d285ff05f4306840f272e4c148cc8aeb2c020c3c17f8d9521dd36be90d902c9b5b022405546298b5218a26d5c4a509a50e866cc8159168902561d080949b33168c2d983d887c3168c2d983e09b2b091c85e40fd8cde19b407e4d9381d60452664c04919913636a7683dc861f0c3c17f4d85847608fc77a4d83804e06d2118c5a30b6a08c210ec21d044e16f26bfc5a727a135e62d0970a9aeb0e041b14d7383d254ea6b6c5150a2e32da6b3c5ed3075359625d8a2c9ac7345cac889f29ab7169cb4d4d53806e354608e92c08473081c11c86369a931cccae84d478b86171cbbf4d3f8b86534469ec67929f934e601b803b006a3a0268ad5ab28da345267fccff1a7133260268cc89a770ffcbb44cff819a33fa69cccff01a2032474c4d37aa7a61443844d359f823f542948fa8928f01fc63340fd81fa251a699c5211ead34be1c5948299d303346744cd599aa33a2695c76b2a65349e08c92f1031133560688cd49a3f3e7c7a79031201a1dbc80c4d1980f2489c69f875f04de549a68bc193036e345629186729a2311249c24a7989fe141c88347a98f5229e2587cb0f08f134360ef81db20ed33d60678cf49a17033c8814531809e14c2684cfef1d76114c87b4d05ab1e02aa681cd03233a0dbc8c04d0386f20dac8c64d019e2a517c75d4cff99fe031c0678eb499ff3a5c06590248c3b187477b80bf1d2d33f602780d300e933d60608f3299d7457c282915499d35114a208f0e986b30d4b689104986b141c28190fe8c3f0e1461a461d818e030473a45898c3e162430e4ce78a0a440a672c70d0de130d606d8c3499c725f419843df8b4a16dc1ef4cdf8c0e5a7264fc11d193d33560618ef8999f0f34ac5437d80aa0df403a4ccd823a565a008c1190021332e10687089993011c7754cc1818603247394c43819a310a64fc11f022e3e82633ccc10161313e08c81211e89310e0618efc986b563ca37410f809a043a619c0f3022930c63068416982308fc69f4c098bc22d8e34191fc9687208c142950895432a845b18b431c96141c35a8e58968713f427f86b51c7d2a865b18d6d0d6a2d0a4b2caa112c92f0e02480370e322e7e3a5848d0892211a5bac04d25812dce60c84d918092b3617982f515992d8e7298d7f09fe39b2119c37104652d4e1c0848c968b168c2d983dc968735e427d8d72838b0f9cae2874103892cf61119660961f05b42394af184a6073214dc2cb059a0a6c33285b12d390a6e95791df0535224614b82d511210d3e1f6834e95df046408b8f4c954f3c043b78f16954b3b641d9917495473c541f390fa94830ba41f483e51e5927f64fe96ec946f1d0c37c4a2d8ba2079435e83970bfa28b4416880110c64b3432193e8945b193432094da90832104934489589c217e42e782d903d241c436a8647112a218a4fbc949066200c24f8c42326c65f1a4ccc7051331093e34b824e93bb19e494e49d9a3ee46f414c82f32991241e1cb85ef120d26b62e89822926f07a416c94ca92634f8c94a48f18d82100c1ca861b107e49d49a391c6914b013c4ee421f86461edc3df947d06a1064610f8191036120de06d83852b4902761c6809c905f14dca3683290ce520ae35e93d48fdf1fbc5374203840616f240fc515052e1b0c347965719ad206e2408ae309be47c240cc4a502f91fbe51b8a5d117e2aa2154c02705511f5e77c9019047a40923c3c29705322cf23b2c76509b6137c5464765953e135c54a470d8d1a1a243458bc28dbb13cc0c046858a0e3ffa30ccb2f05322cfa307c2f105ea2eba2c9cc0f09ae30622adc5071f1114c606a8074879717b45b142fb85d600a2101c19904060aa6012829e84b70a5434696ec84930d249cd4029903200a201fd1252da644d2014c8a5007e1c3490782fb194200a4201824904b60aa434086db0b7e16846678c1129661eb43c488170796329490a8695161e2f2c2f8826f106e5a6430c81bb27b6327a1e5c25b0e1a483c01f82fb199e2294478868485f7092401f825b00520aa4340870d0db616a445288f10cfa069c1e58ccb05f50f2e0d394b30f5a368ca0e42fb8d021b6c2df86dd096a483c99d83cb066e5074201881b0f861f5c3f7884107720eecbf58593180e1a648f192cb2249092612488f10e1a483c38488a5007e2a6c01482a90d021b6c2df85a10dba12d420182fb13ee2a7a17dd7e3065621c423f88172f0a15942b386b90d2e2a62124c03f11e21c3434086db0b4213549a6977b153d00fe12486810e1a1b6c2d491b70d021c3436d85a1241e0bec298803f13ee308201fc03f0552096ca5987af100614c417d86810e1a1b6c2d0920f13ee30c2298c03f04b6069c33e80290d021c3436d85bf0dba12d464643cb896a156a17dc2a913b200a201fc70d055200a417d84db0d021b7401f882885f723c4386920f0e1200a434086db0b420f2c17d8a7287971a0438686db0b42229447883cb13ee2ac21e5c02904b623c4386920f0e1219f41e585310a2a0e5436082490d021b6c2df86dd096a183c51d81eb2df61d943f687d72d0d183e478825b052e1c3490787090cfa1454014830114c206e43078a2d1529183e01488f10e1a483c384833704b60aa4340933b0d32478c4d69113212e1354151974f020e3dca298c8f10bde2a2a12dc0290d021c3436d85a111e2096c522853113ee) (ReplayFast.packedGroup 6 0x18b6bee89f48957100c1ff8c3887ef109425540df862e037a1e7d24d079e416c27c919a879f13dc282906a86c3170c92c884e821f605426940df8632037c087836102aa01842248d571afa38046a04361821e1adc6f680df0c1a023c01d961508920d840ad840f074e37847378d7d1a4638dc066862d07ee04741e745b79dca08ec11f8f0c8b4b16942db83dc874b49841d280ba8c270bac269453d86460da41a9410f8d6e043a22dc7c506a50eae9c787b0843f13643fd410f8d6a122c06f860d021e119423483ab1b5e103c3068daf290a0e9c1e4845b203e3a7c836906b20a6413477e83ed043e352222dc45b1b5d0f3e026872300ce1ef43e68612875718341d5840f0c1a122c06f83ab290a1ad41d3810f08d211941e78ddb1a010f3e0ad83c91a7211a41e78ee11f2e46348bd811d009a0da4baf827104ea229431b8f3e879f0f3c1e48b6302b60e9c0aa853c8c270c8ca3e83528a7b34e4234853d023a3d2c6928e891efa3e0c4898441064651b43998f5f0f7e5aca29ec1e108d20fdc0668b7507ee3fec767853d114a15621d5c6b5021e11946e5846901be056c0ae8d0310a2047401b8cff0c260eac3a8c4ff2205184e27f919c875707843098b752301043e06f815501be1ad40ad848b08921e347d2860d1b5e52140878e971fbe3d34423874d1ce2381c707959e821f3f9474f80c907563a7c7aa906d108e045c0f0874d0ea22f0c0878e7106ea414cacf95e920991e3635a860d1a161e34703c0bd29d91e3606f815b0c1a122c68594850f19342e70380cd1a151e36224878d1d1a3804749478d8f1a1124700811903121d743a588471e951e363068f9b0f1a33cc707c3a7081d381e6d78449113a3354700c1191a57039c6954dd781ce54ca6cac68920e119ae1378a72840719ac1014d63946a399a6a1c08f0666520c1f0840e989f10948fa4a3593624c1248cc4c112311e1e36096be8baf1e1c51a424f8bae093a49ac1211269304638894149207171c4814aeb8b8649a217cc1d905f12a9e08e8c4e873b0e74b8248b389de22ca4c6c5cb2d0d26062e2969289d717d4275453d818e14f241cc679107107ce17381f292e71a7c4c646c58d92260230ec5bb12e50f7e7ae820d1d0d04be37c8567183d037e06f8157029a04bc24586b50d4e1adc357974107be0c2c03a80d71bb90f7e6f68db30f3e1b141ef930488b718346ed40df8632037c027848b0d6e01d417d80b701ae36cc6d796f905ce380206fc61d02c2116c06f848b0d6a1adc6d9813705f61f2c03a445b88b618760a8830b1bb9116e1c582fb0d5e1adc35386b502c204dc22d830b1a862a9c30e915f1dba3e44833910f18223cea553d305074e34049828aa705ce375a22dc1610d6a05b422d8aea98230474608445b8c1a103c0b0817308c2116c0988135026e0e2c17d86af0d6e1a9c35a8dc3154e375c6f28f671ac63652575c61d15d538066eb8ce69beb1834a414d639a66358a362c6c50f3d37c627892b29bbb05f4232818295d7419c575910e9a034444a438d009bb7035ca764dd99bb2138426d8af89bb32c5c26c8b009baf52641378dd0954f097c9c89365245e48ac553802f2b9d3756423874b1ba71d749da4c1180f230426ddd17b1b7643da4fcc07f13f1374625b84c51629372e8cd92f3222137261bc85709b7b16842d482609b7341a4815861320b136de7ef8fe30c263f8269ac0c1018e39da14fc20b041e3a520ccd591053e06641154d1faada484c7474b5796aa159c5ab4cc18bda1c34520d2570c3514ae2e085c70e110f5e1eb917c85d3290429582e88c3b330430e4cc9870e4ebcb64966b0d0634ca575caeb1fad1e3608e81191e910fde1ba836f22d10f5e1f68f30805300a466e408987160f5a014c0892cda00a2044c0890c1a55dca7642ff8182031c73d40898d6e1a5401487070c1a05cc90886f701120bfc0a88dbc85ff568c1ed4089805237240a982fb00523724044816d02e21c1c0b992dd1aea332434a86f70b424844277869d2aee568c6db930502a236b41fb8b3d03a636e41028f5b06ce1e3468f82ff232d1e36203976b1a7634d43c68119258215bc0d290b09b931a54383802902e61bdc2d0921109de1834abb8db705f60a442698dc385ce059a6dbcdb70d021b6c0aa86d89b7b02a43f8831e9ac7358cae74dbb8c2645c2014c60d2aee53b40144d0d832a0732679c189095a1102014c6950e0e1b1c90880292a860c1437b85ab0d5e52540be40298d2a1c1cabb869d00520c1437b83db070e01d22c5c6770b15255e32c866f0cda255a674d84319e533060668cc099ab3f747da86131f992a9e2d097708ad733a466a43f784465a5217fcd0d05fe046496080c11dc62a9c78342ff9f763eb47a18eed1f4e091c08e80c10ad500a617f80290d8e13bc18284d307ee058c2d597d09b6f134c6db4db9863e036403a44b9932a12e44f34db589722a7268ccebb1dc2184c76948519ece3e5c3098f8885ff1c1c34a82ff0c1a55dc4284aeb82323b7468c8f3a85ff0bfc34a87070d8e1834277840f091a2bac1c7815b1b6a36de9828db39b6646626dac6810f3d36ce88786132351365621e90f690a348444284aeb8c1a147c28e97391bd90bfe34a87070c1a4844abb88510e0e13bc34a921105fe550c187816085ff13bc18287070d2a484437b85a105fe)) (q (ReplayFast.packedGroup 6 0xb5c5f74a7d8fb24c1253acdf91bfa140c6b049f79cce397c2818d7c89ef13dc4fb4a1d8d86287241dc5ed107512c609b84b094e3100c261881a935b26b453849ffa07e4564281915c911f223c79e499f933e27fa538d137206a13f489f4a4b8cb6198c35c49f793ee292c27e84ff231d27de82e906309f6415a38ec8210d7113de27b871c935b27dc4d64a6b881a102c03a4a6583be29aa525d1950a0e467a4ffd067234213f48d3488f911e4184280905a8e3b292c38e905e933f267c4ff44f789ea13e427b90549497140c2829190928f03044a34a4781b6022a522d27729c928be2408f349453140c88549ffa0d6140c8d149fd8786200c24f49f789ea13e481948238b0a208a4d6d0370a0644e24cfc4f509f241824adc5a70b5e18e24abcb2b250e30b234fc69f303124260f081dd03b241e2307caf50c1e2fda457c2fd03011f66047833301520f8222fc4db096e107c4fe43f7a31646ac2a490de861b17440f483c081130e1c0444243811e0dd41b48e3483530bec0d485b307ee117c3f0848b0352168c2d9952b08be22bc38885ab1212119412186b73021090e388952b0b66168cc0a83e128ae1f641fc815702a203f4121830d2e6d2426388848b035216ac2d189090d6e18d2457c71109a6043c1fc840d062e090a3ecc0a707c1184e25287e48bbb13344d8445f88be06a42d983f789da0fda22fc2e70fb206a428f80df05a6098c5ee86890be6117c4578a191b22277a22fc1a90d32122ca9585b30b46278c22f84650c2660542ee46138cce376c6a1948302b6255a22fc1a90cda1a6428e86670cb2345c06f845f0c264c146ce8e6509b650a4650445f8352278c245952b0b6616d42d18523302a520c6ed845e92974b4caee4909861a10bc4a548ffa312529486e445f812a05fc028845f08d2044c4fb4287850e01d2146c28d00e906a618b81a8843f12dc10f48cd883e4adcb6048b7a4ee1b4c42d92a5109f46f442b41a983521f6638396d88f7f0a6414b8b34875747643fc42078b921c220d4c319035107b695281ec835306a410386b70c75081e10383ab0bbb037c2ee82df05ce0b4c23f94550cee1314432871f0f7e5dd43ec8a87239e29f23eccbb9112a2eaa3dfc2d328aa219438f84c517e6473c60045dd85be0b9c17d82d318522e245578c55084231f4270892c88430bec4ad43ab840e0b7c17382fb01be2e2c6628c2b1562315c48e93e5098a07a465d93e110c6216c3ea8c7f254a1a0c17d8cc5098a1af434c83932f4a5b04b3c8333195e2f742bc83ab0a7d081e0d4820701be0b4c21094550cee1314430885b0f320b7c173848b05a617743df9775127601d23dfc96900e917768fb91bd014e1774bba8a5d135a1efc2ef87d9119a2afa3ecc6b711b20674a3347bf83724aec79c84ff289228a45eb8643852e23ba2eeca6f180217442fc84e129c6142e3468b9a8843037c103972305be22da103c2df05ce0bec06f82d3198a2ac442784c526a6048c42d92a5294207b6c068cae83531efc20788ff03520fe424584112a3e035c23f82d30c860b7c1739455098a216c43291f70e3e142426a84e103da29d45328a830b9e191409b8183060228ba0f6c6570d3207b41fb86b72eb507b616f861317f6267c5b041a98f7e5ef447f86bf0f7e103c32b83f905be0b9c17d8699091611fc05e80db13fe06e4b6485dd040e29fc45a8a892f0629c45258709066e17e41c984e12f525f04c1e81a90fa61f3c3ea81ed03de1f0c3f587d9101a5074096843f07de142c0ef811d020210841b791f2840f5b2435f82df05f6081c0f4890916b62d945bf85f903512426b6482fb05a624246258c7309c224b41798bd8925b17e42e981e92966502c9698647266924260d38d1305f629ec1798bac840f1afc6018bf51696307c2fc81a7066e06a483f82071d4523fe3df840f0cae0fe417382fb0d32122c16984112a3e035c4ff8a45098a23fc5458a810e1224b492e97c091ff0b4c9a988630faa24245ae8b6711fe2e02484c2e705be0b4c9a9885b23ee291c0f485d10d3224244cf82ef02aa3772523cbf7169a29cc48e8c20948b2e345598c5913fe32044978cbc93ff01bc341865f271e4ec24cfc1e905a60a5c162812302c21abc3cf48b785f6256c3fd47bf87f2122c3df840d2e46090a411c5812be22082121c5d9262e0b7c17382fb05a611fc5e18243116e5f1441185e90c86267c4ff94991466291c52249ff935a37446ec8d951621267e5fd8a690df213142708d948c8712ec32148b78aca160441087cb0c86275c47e88ad1135190e26d8b7518d62024321863f2745090e98b82fb116e208c17d824300ea24fc50788bf11cd090e1218074916f160441087cb137227fc45b89e704864b942fc8397133d2f0e17382d3178601d445e89c113de13642e888e497870bec51380748f7f5c8c3df484f971633146158ab103d20a5c262911f26a51efe1fc82df05ce0bec06f82d308fe1efc4278a2912b619e45e18c6b89765b545ba4bc3982a0bcc5e74b7589b612ec284495b98520bcc5f1484f81be0b9c35b87bf06161fec45283f905a611fc70e884f0bbe519c9c7895b12260612427d3fd109e19e433a8b7c909f1b4442d8865237a1c7c26286ef0a12138463547fb85f62e24656883317c51efe17d8caf1716331455884bb301e4f823c6c4b71959) (ReplayFast.packedGroup 6 0x198432c86b901a218bc006801502a6346c047803b0b6a168c2918155045e06dc6f098451b7e36044b3804b00c625666e78d7b2581005600a8163002a0c644fb401581a225640af80150c5e0c74948401587a2036c2da952f0b4608ac682806d002a38724acd52f308a034468d86610a3a147c32c815d06320c2c18b86b91b16161c3068dbf009637846c0890b011e00ecc158d7b1c361e4a485c00d1aba032466847359b3e023c01d83330a3a34dc00692c081a3548406882fb2a8236ac0a989fe81a31cd406842cfaad63342068c4b51ae2346c047803b0b5616d4337851d30a60344a9286b305f6611418c83130e0e54bc6d282cf04c2612498889932aba5514ab292c10576242c4ac40d1801a35ac0688d5c9af7385c0474d619ac204846fc4d299c3e34a26b8c08f06e20dcc71e4d1b9a36556a4b1cd591ac233445068d7a920324044b193029a5335c408d8d289a5b012c0248d2c9c5761146d24d8183ba07646c04e2780da01ac20c4e25af3260dc3844d9587ce3652711d1550a0e456a342c685200538861bf8e188db35aac36c4e1d87a2103a70cc3d12a3d385e1b483731c6135de017833e932735dc70b82f71aee264c572466b8cd62ba2674cce91ab9092e2fd824a8b6f16dc87990bf048e3c523d4c7a91db1383ea50926112b65c94bad4ddd807600e48504a098aaa075223bd1432126448c23b8a0894b344b47078ddc88cf2a9c52c445d9c4211ca1f4c46708b90f5e1eb83e507d23caa64fc4fb204d296664f8a5902363d0270bcb9b13262f922bfc57f2c9938560ed81e12175384e24580749c2315e45b1457f8afe01d2707c4fd09f640c2703cd3b27ed02ce2f380b29bfb069c2e68218909f20d48f7885290130ffc287880b101249d442747618d1e1d82420d2490b1a2102630cdfd185e100c6304dfd87fe508a6f4c1e90d8659e2385c3ff1035093e38585ff049d37768988507206d376e86c960521a537668f892c292970bd44a597909b6b0ccc6044d9d84de0d8216ec71105b936561b58e2c867b1a0c2c1833c9b230bf40c34d77998a37a46158cc517162ca458c8be497c31a3c3498be09a931a4c1604d438c0e5a8a6a0c5c704de079410b496392c6255a5a2c1851866060a4c9c2f513252b4e20e86c3052e19fca2649bd8d061ae2415c41d1055264e1798ad28d9715e45a2939a85db0c041764057937a0c1c3658057132534961cb92432f8d0b7617e828b05ba0c7a68bc1b100dd2626437886d2dd6243a0c3c149030e2622680c67b04490e0e2e2838289d70d342754ccbae4a5462650c603050a3226388959896eb1074a39482b8cf220aa5a2d38518112136349829910950a0630182812c610eae17a83ab10992cf635a831e8ff31fe48ec8d009543065c0e64a758b4e16bc31948439086438a52ccaa7193e3d424ffc08f06662d123c6c4c50f19086e10d89fe8d0b1a147f247a99d3e141c769421b8f52086a4ffc7a920c1210e88c908919963af20fec07b00fe39ea04ac1fd01291f5e26284c313291b863888d792b32024a2c9c3d115420f1a10ec6ad0d4a19ca10dd06b09f6416a013cb3d0446009c0d840ef820e03bc8d940d98c46086a045c0d9043a022a107c20f136e1f5c32c85a30dc229d42c984f31cca35dc2818e568faf26c410745018a023dba3dfc7bf14b11db638894e88a031db421b84391ed50f0633c82970781083e17d820e85c3345c0c4420b8416423c17090e6841f14041078d9302c51406107816513fe13dc06d8501010e2a3a280c20f13fe05fa27acc350fae14142808efb047a406a10dc62b0516291a107c21b09ea27fc421899f16ea052c6a1831d135a0e9c6ca820f152e418c8cf81211a152dd627b8167079a3222421cb7513fe26b44cf884304362a5c6929499041e0c74883850320552dd64ff84f709ea0f340a5821b152e2dd47a9843d20912dd627c8503194113d609a89ff108613dc5ba8d411a8626b44cf821b1a9205bc0b485e309ea364410795591b2b443488284fd205136463b29063233e3f4c8c380c7089e2a5453382f31a4d35264ff884309ee2dd40b38d93133e0c4c0c24d439db63b5427e8e9a9a83086c9824d259d3a140c76b4d17824204647e74731aef236d43984d0babf6500a421c21b1086342c0548d129a17086c4ff8d13260a20dc6854d1382ce03b46354d0b8296322654b919f22ee10ec7c749ff843613ca2c9cc8913fe259416b85929a030bd491e484389e613da049c28b0bb6024c42149ffaa16322416b8964895b489c256955289eb13d44ff4c35986a50ec68090249a070e7c20748db91b6103a3ebc7d7186a140c86a823d1e5d340628090268e931d24bf144a7a45a05f210dc13702ca058c10d84f7111e25b4364831d06261a8c35580f1244a52542d3839f094e05f4339819928e132d638686e894df29bc16d8b488437086c09b91f502c610b4083420b84163adc10890828417083c1058ea699433e2c8cf843d22e5086e10d840e98cf030463344f5994213f427a903c9943455c27c903a98d7041c0b34bc3898a5e8a5bac0db1b592d8638686ec96ab1c349fa4331870a0dfc198421b826e058c0b28711111e364c41b865f2c2e14b4aa1817d01e20c44a3c821a840f17441034b118e1a2c4259acc51283a32d2588c6e9258617e42fd8afa950f1204bbb4a8396aa))) (q (q (ReplayFast.packedGroup 6 0x484a3b2c5d10da11cd62f792848033361400c4731829e05fa36dc13503051a861a680fc86bf0d7c5fb469badfe0602339c2d5125919be46089f28cdb0bd457c466785ea5dbc32392508cc304d445782df05fa4814b5e465991ca30e231fc13505be58ec17e9205258a0c7c14e87f10c67041c0af462f85ce35e2316c5f11b3913ae34784ea87d30c4418b82c8801b00341f4408b801a022a2c9c00d0b250876006821c81b3003406c4613801a291a2eec00d236503be00680ee8407003410145bd801a52522dac00d105d16ce006879e8b570034350459f801a167a2d1c00d0f61161e00689128a9b00349944251801a094207dc00d01f5152e00695a08a470034ae040f7801a03da1e3c00d078d148600694768a3f0034912446b801a11aa28ec00d0b79144e0068672897317442e78a8089671e14bf1448b86460d4a22ac63f2e79104e2d485b10c650f86b4197c6837f06fc2a643c18cee5cf21d0c43b22d90d7ea4b8c20859f0b5c1e0429f8bf6252a134c4bb1489098e25b88cc828b12dc0a24011819a004212ac68b17c1090e2609253257218fc1ca86492de2125a119c67b131908c62e288f0845b00dc11941b7807229920d6c67d103d051633d8c8c81fb138c4f840eb898e2252068c67b18f102863478454811f01ac036841680c712e425d84c712fd018616c869a802b25943b282d52a150036050800d0d6a1adca97801501ba611449189a9011e0ccc28e851f2f3218b200ac00d0d6a196400a85a30db60184031808f06663664ba08d6280c7018400680150d6a1adca978159046203f2030c5a3001a1ad405086b7011e00ec19985b32a5e018c06894f71b3226a41c598451a9e090c0348d9f00c235f2068c06301420054068897880c70284a97800d0d6e0054047803b066616cc2d180eb29ee26a46a78243028a06b41c583d1308a01a40db8d9f00c3018403192c0835b0034050808f066616cc2d194f70d6e1ad433085ab0c660a4490883112c8a17747098a9709e639aa0a2c0eb2a5e0054054823081fb023c28e8e0b1cde33bc5068da081d7034400a85a30cb2003435a86db014203f41c580dd091a341407540fd81a2028400a85a30cb2003435a86db0d6e16ac3199845062203f4075869d028903f62d585b528e209a43f840d18142003435b86b50b5653c4068838b2465034600686b50b56028413f86b729e2611400a952f1cde39440688d3b01f903467058d2305463682050c00d0d6e03442d186b50b5618d4050808f0666366469783e081a300542da85a3014203441e8822f001a1ad435b829e81fb023c199851d0a3e2df45c18b39309a2afa068c0a1011e0ccc1d080152a5e003435b86b51bda614c05089ff0a3a133405180a702a60c7c07e8e1301a227ea07ec69d01fa0c140bc8263305a39aa050c00d0d6a0282075c4d3002a0514309815e814300342d585a304aa18d4a9780a10716104c07540a1835a16d42d180150142196412a952f04561b6c16792891cce08b439898591ab10b3ea97814b01d506b605082552a5e056407540a184aa0034050838b0b4616ac31a80150b6a104c16741458a461484269814502bd028600a80a104aa16ac2d186391bda06b44f18162814309542d180150b6a0284167c22f053f616c07540a1801a198432c82551bda16ac2d18639002a1b6c336866f0a3e148c290829f091606b4269814509665b5c1af846517ba03f4bee80a112810a7e0068255002a1a744db952f1bda16ac2d186390cb21b6c2da85130a3a147c11580d118e2323c6598cb9189230745be8709281a10742fa868f0d7a0a5c3dc42558d6e0032031c11d0232341a00ac00d00c6095400a800d011e0ccc6cc81a905f61a7451a4255801a1ad400a8e66845b141472841ad811e14744c8833713f500560ad801482af1334279401582aa0052075c5b50b4608b404783330a3a3892068c08f25f2368200ac00d002a018e1c581a90919005600686b70cce1ad428f85210352309c6a7815d308a367c047803b1afa39446918d5719de0474119400d801a59b4068801502ca0c64075401581a200340ab80eb001a0054ba0922d0e0e018c10740eb93ee0346006801502b254bc0ad823101a21acc18e984501d634a412a40eb81d606b212ac0631a5a373c6bd8734835b198433680511b2625440d6845c81a3003400a81592a5e056c047803b0cc2147428f86590d72362c3178587308a242c6f0860d01a236fc6c0804b053e09542a580eb01ae06b46948d7b25820b3a14fc04b011e00ec02880551a5235ec9608d4519a20a7c4f542cf99d21e4a12ac54b01ae2542068c08f007637e46a68d6119b636246e38da906e6083402589ea802b5484068800d2a5e023c28e95250d660b3c0ad9849046206dcaa28a0d002906de118808f0a3a258a068d52102b2003200acd9b0a0e365a006c25512b206dc18c8167036e168c4ac8319107a0034c2d87d912ce1f5c4d88a7c801b034400a89591a36363c0318dcf1af61acc6a7800d011e00ecc228d9f2581199e04783330cc219b4333851d0cb234524b3c08f1caa10ec68e495993ee06de0db831d12b106de4ac86b3036e00540a9808f066616d428e85a302aa08bcc2d8d3692b335f40dbc1b7063a346c0688015001a06dc359808f007638acc22896700c634b44ac499380da01ac20841b78a3a) (ReplayFast.packedGroup 6 0x18dc12286472e290ede3118d78876b35d4a4086b8873b28f416c8b3a8677107c1ca937e85ff4eacb7e83850152544409d80b2837b388c82041b7900221c442b41519eda1b4204ac0a30129052e151985e820b04140db8f1a820b3bf40288ef1004204640828f050362093410281511cf60bfcba08ee9037a3ca40a58c08837b015479680531e1a156429b8f3f03b60dbc77f83a7037905460828f05004206c40298f0d0152088c00981d9019a05440288ef1023201547968559006e06f47948369258106f6011806d067d04160288ef10232015479680531e1a00e40eb81bd1e520cecba08ee90ede041410287470c3e1f9c799433b80a63c340288ef11cf608443b78150837b014c78681d700720144778811900aa3cb42ac8369037a39ec17f82111dfe1c8c3b783b71ce23ba479d9553029e3bca0dec15100a63c340eb803900a23bc408c80551e5a01ac036876f020a08143a38d050fce3ccc1e8843d1e7506de77e80531e1a0144778830b062e3c84008801282a35d04774414b88761adc79b410585460412088c323007601340ef80670f6a5acc20181b6813f012c9b04013a05a004c78a81512216027c0a58fee813f004c78a833b220640b40de8ebb018e044473881512216027c7da811901ce11041d385e321f61dacabf433b82a2442c283902c837b0544885902d076a004c78a81bd28e2034c0a8910b205a140c8879543199638720dec151221640b4283910307a223020a5c1711199044604f8fb5205a1d340de8111108e375c0a58f6682231d3419d90f3013e3ed408882b1217e06f40a8910b205a004c78a8de5089e43ecaa1825904ba0e741dac50722050e7629085e282230544885902d013e3ed408c80131e2a233c226811086770544885809f1f6a004c78a902d02de05ec7f78935222106f68168ebb018e1d7c04f88e482a340b40a89103013e3ed408c81bd0ebe033c0c441bda05a0544673910f037a05640de8e7100263c548168151220613fc88881711bca238468441bd8eb21d14738809f1f6a004c78a902d02a2440c27f911102e23fbc073847f1ece617c33f81bd1d7601ec50281c188a64d6c09541bda05a004c78a8151220613fc888817b19ce443c0ae831e82a3004c4528f14813f40b40098f1502ee444448580131e2a40b40bb9111114a1d42009d02d00263fbc0a8816b1f6a05cc888809f018206f40a78f6709fe0cec88141bda05a004c7f7815102e606f20a8c0131fde05447da816d222240b418f81550c3905468168119013e004c7f780c103121d7c738831f029a05540a88f670676443c75d83b52205027e0098fef205a0304885839d02420704888816d1f6a027c224814f1ece0c863b58846813f004c7f7902d073a054c75d8079038244440b990f302da3ed4252910b024203040a781551ece43b4071809f1aaa56a485f8235054613cc84392dd2d2d0706485902c81631d64aca4013a05a004c7da8119024602b40bf80b101820704182818909e61d74247875713f107060098fb5205a046406084491a55004e9168012837b187488840b18026048c05684a6802740b40608f67199a3d9c816811d128e40b47b380c1276a23c42fe8f67205a0474091968f00263ed4072807f015a377c3ae875f0eae39c4094812b091e107c05882ef030613540de8aa32206563488597cb087220dc9668ebb10021104b2f9552837b11c427993850dea35d4be540b180fe3d9c072875d0eae04ac1cb88f1025207ac3af8e710bfa004c7da902d1bc6377c8798179222213fc1f68491220643ec8878e211d761104aa985d3248252ca009cf6701ca40b408e8037024623c403f80c1008e02b4084817d05de06f43ae87630e6e1d2c3ab80b11bae233c09485fd0d260a6400981eb0f4906f67b3902d01824ed2009c449037a0704394801306ce0d2c190835d21f5242e27e910a91e340b445c87370eba030447893b51ecd23c681688b90e6e1d74060902d245a239650b8fb4919f0464a2348cd89fa4442460c503221d052e0a58fee889b11347f78171222122ce34181b48c3b13e4887455ba8b6026a1ceca29221d0cee1c582e3a76a2e7c3ae41f58ab63e3209cc13905c604d4a48413d9dbe3a7c27e8ed882734aac17180a90bce04e40fa96210c3a4814b9d8289027a00c419d83dd1166196c90f839c91670cec2f388db07b904e614e813926cd073e4eb89db2ffa261a0d5c1ab039e10ec79a46098c121bda457d219031e48bcb51489581ce0ac4085488b847e355204fc2b1013e5622433c02f2b5920f641e8a2305b60b5c534483d982e2a7416a8b788ecb17443b28867042920be0289046903f27cc341853f8a7e54149c745a38d32168a249c5f50a2e0e5c36185d103d235cc6f494c310b6124c46747d985ce09fc0f885e10456067446c47b18182033c1fa46fd85f61bf45f587d90f6231023eccc3f0dfa2fac5a88ba30fb2485457647d988660bc444585c3097630f494f8c3a8dfb30fc5a88679026a0bf416f963b23a20b349578665174629dc2d88aed0ba20b6c3ec8c4111661bf461d8c2f09aa35923ecc2f70d1a5bca3dcc4bb24c91ec63d88ba28e4358244ec87208f631ec417d8c3e8f6319dcbba82d716a11e7e28b868f16ea217a3c2c2970f091e4e33c91db05b650923c2c67905ae5094aec46f5a5ba05e437a473f8e7e)) (q (ReplayFast.packedGroup 6 0x248417988551f7e41040f7811918cd088e398894f0602248446882fb1372170c21988f681fb01ac02a801d009e014417489c10e62253c2178a8f0602048c3a9409f80c602fc0298605013e03f411186fb135e234449081c3060a433a111c9b5013e13c4014805500a2268c1828e2326e103f605f8063013e01540278105060a073a04fc731013e03f44b488e305e224ea07ec24d013e0bbc111869511a24fbc26a860511be5c7caeb88d301fa235a111c09f049a0c0c0f582f10be2170c177971f0d2a575c492892b0646145c18a82228647181449943158d7a12ec692430385de181437c93ef09aa253c277971f12aa03f44a9424d849a0bec4b7424d813e0bec47382f1127d027e17786950c11018e0318315013e075c39883030447248446882f1129d075e4e081d70ede23420ebc2f50e62253a04fc063264a0c544e08063017e455402a915106d6013c08280c500a6433c0288fbf07820c54306804500420934a6297411eee00dc08b809f081236543f181d903ae39c4009909d2ba206c41118ec8813f01548a880511f7e0dac0278105018a0d3c8b0860d049a027c39d94431fea131c47a915f094a276c4ee88fc813f01447df8117006e014c867809f0b02458a126c02300da093484e83230686452a191c053219e075c01c805522a2013c08280511f7e011419183512e823dda1a8c36b018a045c0338d950cee1f3494e835087830c5417d89b8838b0bd40e24315817e06ac027810500aa018c0e78247062a1dbc17d88e6867f013c082805500a20cfa18ac063017e0c5219fcbf11f8d0c560d5804f020a01540e7824705d2135418a876f11a613d439888d72e1e5cdc46583970846221c091849f100a200c96988650d750c5667881ab009e041402a81cf048e1dbc27a87312e1e1bfc476927d110d073e8aa83e722a10716398896e80c702fc02a804f00c61354174960d1382136c26f875080c71f8403189c1060202fc0d580550e865e820d5c04f020a015402990d307ce4362031c2ef017e0154029804f0e86018c174918b21be10044d7854910e20fdc6d18581135606ac23e89b883574da492a897a80c701543a186e305de02fc0319369080221b40d584ed0f9607143a386e3035613b402a874305de1004436871b24ea01ac03693bb25ca275460883c0838b269c73489b8835713cc26681aa80c701543a186e305de02fc028840110da49d4031874729be1a0436f8563096a133c2798699035211e435c841b0aca07144bd92e512fd071697381ce80c7131405f86e30d9a018c17780550e86008c036833f0cbe0c52031c04f020a0154011806d00c613cc0b9844909a60cfc8029189233207148bc4401a5864a844d743c18e3619dc73493e911350c5626a84ed07820c544d789c913164ad44fa43c19382274c4ce92b514050c56961920310e626144d58b47138906ae0358021004601b42ec93ab073e5ecc1ec865b104606c4ae740fd869a1a3c2fa8397008a12ec33497c701fa2004401848509061f7c412886507de217c9dd83ff0802076c43e943c817f1c1c0d580bf0e220c541e084e309da27043bd89d289c70f040d580bf0e221b3426a84e313810f0605f86cd0e2206ac18a86f509aa1f2c1e046f5862613d609b9736878313d4436871b078113d62f685c3009e0144bf186e905de1a340be8123254e24aa18ac0230042007400f98290e0e287c36684d500aa014c027876917ba1bd434b856111c615e435889fb0cea172493d89df0e9e04dc4e5893b2e6e1a2c17b831527ea12d427a47698046008400e801f3052287c26a92c310de21b43fa92750ed213b43e592e513bd1da650f86890046008400e801f305213543b489ca8f4b2554495918311ad1dbe029804f2e191bfe4f7895505ea235a05fc2fb0ede1c1c50c81ab144e17b437f87d7132a1714201881b13a213b44ca87d7144e06ac26a804f00a2134c4f38f311f9249b420f90750d1a02fc69390568dff06ac51389b907fe1e9437f89e68f4b289c029804f00da13342768137091a2744b9b881b062a0c0427a88e68edf06ac38787050e8f289c02a8743141e1a2426a874713a226e420a84ed13cd1d1e961886f0fea12043b089b889c7138c50f473185fa04d4b9b44e3944e1ecc4f741ab83560c1421741ab85f61d1c0d5873109c6112402a804f00da1dba398c2fb03561e943a3873113a6136425d882f08fe19dc47c8263251a280c19987c08e630bec0d587a50e8e1cc402a84bb2662272c3a193a10d1227223d2c747144e1bfe20a868d127d06ae17d81ab0dfe279a1ebc34d141d06ae17d874700aa013c03684c507ae06ac4f784e10e62270c3b7c48d145d1cc635a882e8357008c03684cd067e1f940d584e109ba274a0d5c06d091a015402780510e6206aa3a3c9b913821d1c23ec04f00a211f44d196e92f26269a23ec0550e861f944d7847d134d1d1e4dc89c1136a19dc26287470122136c3a8c9a30fca269a3a3c677098a09e434689208deb1a5c66f43038c021814027828506064d92369d3370da91b462e797a7293918de2f7926a8c3f1364966461d8bbe2d8a1ebc3d7102117f6689816482df51c40b7815e894f13fc64f4491af3a1b4a229c67f2ce51136227918087db17bc1c983fd07e909162e785f90d7a131c270933f10c6216c3ea87df237a47a47b092a10dd2) (q (ReplayFast.packedGroup 6 0x149454081a719a6316416d84bf05be334c24784d32122064e0c9963a844b089416e85c1085e19f423c885b05f65b8462c4479844a118e23183971871118e95282fb18b2118c8e042dd844a0b7462b447585f6316216ec42f08c612dc17d8c59115a2a0423a82d705ba2fda23ac5c90cb1118e26c8c38844b107c217867d072a12f4381853309f6089208fc41f097a0cdc463811f087d10be2318b5c8833107c0f48297111a0b143d687af1b46200c8e4843d09390b9634082e52771105e1ff868909c23092204d3df0df10e0e20b84c508322ba455a867f085e2b7456d97fb09c20e0c56c972315be107c12d8ac4870713141c18ae50da20ccc19b865f15c10e0e2178add0d321064574847508f22b7c55a978f2e4604dc5738ad924c22b6c2fb84090b5e13844318689070511e620b841915d211d42e1927915b511d62178add096a5be456f84bb082d10be20c8ae905f62b9c2178ae50cee1314b748adf026e11d4a2a937505a62b64b1493e9145511d626f868b10c2216c3fa91bd24024b0c1a48a36885f106457484df05f62b9c34585c32ee64ae220cc41915b510a625f949a883310a456f96c110062194217841915c910be2148adf04462b8430b8ad90e0a5834b6087ff0fea1364278857d15ba1dd437c442995b613bcb068ae52f562b7417d877b15cd1066b7b841785f62b9a204c677098a601c13c44018cf64d0421f43f787fe2e821ebd3d9160103ee28f80fb02bd0f06b60954d0c6d0eae8fc83c287070e0c37c43a3a9e20e34b194351866e368c3ea941d23760eea1a7c2d903d21d9219fc5fb2fe90cee16a83aa864709acbc442ff83d60b3a005c00b05fd04e60058138862b002c2bf43038016384a175c00b0e39083e005820e85d3002c535428780160a1a146c00b05190b1e00589228587002c410414180160502126c00b134908ae005863c8447002c4cc413b801604ea0ebc00b131d073e005886a838b002c1d141bf801611ea0d5c00b130505fe00586c4820b002c4b640e9801612a205fc00b08510286005895e813f002c4a6408f8016252203ac00b209500c6005803080db002c03a406b8b26148427b405594f243f2029ca79220101467e88fa50a0e3f32027d02b094e4092011cceb208100862f68a40803f04640908fd0803b3ec4869844f21b5002e010801d003e03a40278051003a007c17d800b013e0fe44f389db00464b0a028c01d009e007c17d800b013e00843718051141e13cc4dc842f05de0282028c04f2dd20072027c01f05f6002c04f8021003a1b8c0278051139227444e192c30976203c091978a808b1704bcd401f808a0bec005809f004201ac02a806d082e1c4434e801f017e12048c2401f804201ac005806d0822133420b8711003e011617d800b013e008400e83f900d601540298045009e0144036887b139227442f98689082e10444d18711099a138408284c50cee4b0c9d380fd0a1e43747eb918910e2122424380c10a92209469381bf2581008e439871f23cd008601087e5011e008c02a8051004211d423f801d00160fe44f384db013e283c3e58dd8811f00843f28021003a013c028873102fe10bc09182ef06021e9426d84bb17fd008e005806b00da073a010c00b00d601b420b81ab0046008409184d5003a1b8c0e2813702e608ac0eb8135134e253c11184bb011d08ae00e8021004606ac0e2812309aa05cc3b781350456093417982f51189093646582f7122d08ae00e92a110da49d48eb82230f722552111c76f003a0b0c11182c7247a078c61188868447192c9ee87a4838b048c26a801d137204dc0b9813513ce1dbc4b7839711ce071432889fc83df0a542494021803a002c035804f00a201b40be84ed05de0c0420b81ab004226e44f383c310061f2c9724021801601ac036841700aa008434f873109da00740f7868d0446255454288fc84475bd400e41ef924224ac4998689274106ae38781aa839f1a041758831277210620d5c00b26d21a0417588311c4d03f68f886e881d3137c26d89c2813f01ac02a806d013d02fe1eb89b8811f4b4c43a87af1006126200ec01d0e22023a04fc743082d02062e5833a803b002c035806d003a1f8420b4063845605746ad40239326002a00ec023144e020400e801f13a5007600e89ef0046289c25d8063003a27bc0118a270976020404f800b00d601b42c08416813f0154029960311fe2852040c911003a27bc0118a270976002c1fc806b00da19e4040809f142a02fc20c8a1f07925cf42e185eb10c6205c30a85650c3902fe0118081003a002c05f84d30792187205fc5810101027e02a8053011e15dc2af408f811e002a040c01d13de008c51384bb00c7280c9dd885b254a5b044e04023803a27bc005806b00da12dc01184d10821008e010961126e622f40d889111406069c859401f8902131434e91a0803b002c035806d082e10442ec839f099a5c8c09b89d30db21a7496c8a268017027c0318081143e007c00e8021004660a42fc800a810307bc2f7800b817e0cfc0d5809f01fa1354027810500aa1cc49bd8cf5023206243ae87370e96002c0e7830101d20c44009823d2bea02bc47688cb01022152074c11903121d743a589771a4e042c4a28917118a1a2c07487f880170ac4005958883df02fc04f804f020a01444e085ed0e62253c11197370246) (ReplayFast.packedGroup 6 0x652057c1d9015d084e1098d5e832b56cc2aa81952c261472109c36d03cf37bc193877103cd02be066811f015e33dc0bb81e789fa37fa057c04b0a36145c11e81c70ee61ddc38c873b000202ba0e4c54b1c1106969c28dee80d30e1406e8068834310ec6fb41939be6141c6af4145819e03346f982c71b8904e618e8e08823f357c08c8d31023a48b468741018bf213841fa40cb8bda5eba04dc86310e2115495c408380ae200203ec4ed299d015e1c985ef0b8a1f543ef8817105a0ef47b082390c6d0106020807d2f62010425b8525110201f4041805716ce32049f085c90dae2a2c16b81391809015e03e8041096e020cb9a8397008212dc20f852500fa1454360861f10021ffc3cc809b1566173491c8b2b17ce032c09a805681972e3414a8ab312ba4ffa04dc0a905ce024a041c41f10b64a94041861f1901020e20f885b254a026c04197d7151604e460285c9177a2c641eb4083883e216c952809b05b6020a04dc61f16cd020e42d92a52d82149444088610f32218c3c08b67034e020c07f809b11b2301204dc13500ae2c040f28dfd05be5a12041c799055a0a545de404185f6010404d807d027204046164041823e020c17d80410196610466240cb8136020c02081a505be047c065809b010601040d284b703264f8443089b305b6069c2928881034205120c9c525032506963358c2a83431e6435a878b055d051616d81a70a4a06e484a4041896e032c08f81a70b9a020c04d85251102051416d93e110c621843c087992192084c2ce81e5012e01041c1812315ae0a5415680ff05be057a0a2c2fb023e020c59582fb0a2a173466285f103ca32040a1c6c10a81047e04d8a73010628ec55880cb083e01f436082e5026a2accb7b886310c20b7c17e88252922298416681430ffa35242d88201155a25cc54a4101813601f409c84bf083e5cd442d92a50c3e3012041c2fb0196026c03e81451856020c9ec8c2d0b82257402083971809020e61684bf185617044ba89710a4a220428a93d914e625740d393e11366218442d83350f32175c1568101180a047c04181e70eb5051603e8139028a032c9628123034a2ac40d08a8a834b048c25f85c905b601041cb8bbd052a23ba0d0c4bf2cd2200c43296f6828b032c6628c8100fa0514661813915665b0430385ef072e20046d187df281e1594b51834907fe0fbc1f984d5015a0c1c36d414597ce0a5420f85251102145436093010ace1d9c409940f02722aca065c09b169a4afc561809b169a01f409c8a4d03ca2e2c2e0851516ce222440096c08137026c0658b8b05f629340f485c105721494440851512ba2e3425f86d710b62d9c08fc6c1072e1cd2065c09b052e032c55882fb198a12fc47740cb81360ae4292888100fa0e9c17d895d0b82107c0658ab3296e2a2a065c4b701964a94b60829711de3202065c1e9034e170414b88130efa1e5c99788a3281e57541568a250ada15bc081847c813701f417d8515013633142e093d91656032c4798c8081970bec4009796813701f404d93d91586032c43197348197172428a88f316cd026e2e4829705ae149444084bf0dae216c8fb809b024601f405482e702be03fc41c409bacee010203ec09b2cf60bec065807d185a1e74065842f083e12f404d82fb00fa30b40a2965902460b9c19b867d088a06843e987d50f86218c08f941c834312f41194145866e19f440087ff1006368c3f58865283a111408fc2a32831032e03e8bf72cf6026a040c39907361c4a03ec225085e19f424781450a4e020442d807d05f63164b5d82d70dad01f6040885b0fd21f3c11281450a5210bc0d2852700720a5c04d82050cfa0e54162841f097a506c463811f087e0ee406582a306f6049c3918e712aa2026403e92de824f0bec5124081885e089404d814508c60e5495285290342149c01c8297040a19f428a86c1083e12f441496590ece049409382fb039211442258325010210fc3f687eb0faa2184a0d82c50196554451296b483930bec21782250136051423192a52cb2049c09282970cfa1454360841f0ece20a425e83950a5206842938039040a0724040843f06f21fb43f587d510c2506c16280cb2aa2289439987b70e2e0c941f2854506a907262178225052e051429385290136118c95288290cfa1454360841f0ece0bec34384d5097a0e54292848f08fe13ec1dc87d30faa1fac43188c7058a03fc1518c9d07e2134c1738500828b10bc14b867d091e07242c7814505f63164b5d82d72e7e1b5a0a2c1c90b1e05120e4c1c9085e204ca0e82b2858b130416b9418856711d414b82d7265d0726217809b08f647dc14b867d091e0bec62c85c92d760b5c36b82c510c2048c3cc82ad01fe0b9c269816281370894217867d0a2a1b0416e841f08f2266c4cb8a8117ee17340d3829705aa07a420084832192575410c81e108fa106404d81030e660ab444687770f361e5c0928da323ee1d9c29794b3066a1c5c39582b304760722241c2d5052e069c2e6867d0efe1e043e1879910c614bc156843d27c211d223ec1e905aa0a5c0d385cd0cfa1c9c399847d264208620e4c547039111f620c809a8803107c1bd83750ad215b42008c5318ae12fc1278c5888330b5403d839b083111e6217847d0c2e2a2a16ec42f05ba334c23c847d834e11ee2e5814488f3246455942dd885e))))) (q (q (q (ReplayFast.packedGroup 6 0xb47b896dd087210ec41b9141079200fc9078dab02bd01a68a284fd2071019e0f080128087019c89a806906ce0e1c1c0838f00ea019c81c91472256449489a80431f7200b47b8811700ee431c4578111212901de01b804903b6354203ac0cf207101a681c802d1ee2019c89a80cf00860b8c7dc4067805a0e2c03380691c32057a034c067005a058a033c221089200b47b8903900d2019c7628153079a450421e912480d3088422480431f7200b47b880e3022e04343a5875d20720e2ca8f93c31d89019e0218fb9005a3dc407195330e961d749e14065804a041a016d03900ca019c7f8806922820564762913d2632010c7dc80750892113c895837f06ba00b40834075818e010c7008fb880d3140c89e406780ca44f481c814f0a064502032ce0d0a46041a021c067207201948a2804309fa44f2021c469225640e4032914500d213fc27c913522820e2c021807506de0da48a3912507920d1c2c0840e80eb01d435b914680eb013481c922d058e3dc400981e11aa1010e06380431d8901a601b922d1ee1019e81c8065228a13fc27e9135044244f2032d03900ca019c89e816d02f23fc488d817702423c6c03f8d55046a091cb0090c680cf05dc0b68ff120723c6c03f80692256019c7b8811d02f2446c44590ed058e44d41f3894680d301945a940679b2601960328465227a40e40908e0d02da05e40bb85031fe2446c78d914100fe4c641e88e1d111603648764065a45a119489e9039024205b40bc81771fe2446c78d81fd11164c6487680692db9010e06680c121da3c6c71780c11e36021c06690ed019e44d405e8e0d078a0f4c02140479ce2209a021c251017500d60218d3100ca343c07181e71bee019c11b874d0a32146c0218d3100ca343c071803500921c540f38df7008e37ac0628385106e336421c80791bf633dc1e495e480cb011c6f580c5070a065403b8065008634c46af80750eba285a03ac0c5008e37ac1c2807501ae33dc03c8035008634c4024851b0a321c4c070810680ef02bc04e8035008e37ac06280431a62012408f85190a2e03cc3e281391b8a03243928807028a381403b8def06a61124ad14145815e145c28a85708273027416380c481e702bc01a80431a62012408f8719018e357a057c0471bd6027406282c71b8a07840ee8e051b0e14dc296409d818a011c6f580431a6237dc03380f31bf6579c6f7836d013a1f346af87551bae02ba076c0ed02c903ce2818d5e806b011c6f580c5006e343c01a8cd901b60e1403a40c59be6357c0628037006a343c66c8159027103166f98d5f044a03140b880f2818b03cc6f980431a6233dc0a28d0f01c6031403c8cd902a637ec6af85051be505166af8df3029e04e62828dfa81e7357c6a58df3027201ec66c85051abe37cc0238deb032637dc1c38dfb07aa0564ad38d0f1bde0dac079848c8273010c69880e70092146c28c87150ebe357c0218d311be6033c50b40c5818a011c6f580431a62012408f851b0a321c5409c874d07ce04346888dee8273146c28c934e80cf011c6f5804300ce34c204ec5190a2e113c1a940678892113c0d240478a32145402381e71bee0dcc21d83391a1e02740f38df7086e37ec21d8d0f008634c428b814f1a96039c03381391bdd019eabf8fc500cd04e602381e71bee10ec68785190a2a0dcc19c83a7086e37ec6af80431a62053c6a580e70076012408f851b0bc60dfc7108cf70822336469a807f01ba1c543898dc50e721c8c397837704da484a079c0431a62146428b8449031637bc27f84611bfd02be0a78d4a813b37cc1d983b119b205646fd407780ee33dc06b809d1c1101dea898dc5071e01d428d851701b6336403b8da7047a1cfc0e34077ab6200bcad940478f761ef439b875f1abe011c1b3806506e20dd41b48df31c0a37bc03b8dc5276a343c03a80d701b633dc66c9213046a08f46d395b1005e282203bc04706ea38141b895131be5011e6af80471bee05146af87bd0ebe010c50b8d30808f011c21d8d0e80cf113c29e404780761eec3da8d5f008e352c6af814f0a0637ea023c74b008634c4024811f0a3614646eb80e7126a112422787131bfe37bc03b807f00f633dc66c80d3017605ec6f388951b4e094c2378dc51c0a03340f080668087010c6f5803b0a3614646af922d1a1e02bc6ff817702da33dc6a58047018201fc07287131ba502be0578d5f198e13f40e48df6815f48b46878d5f008637ac28c85170a2a112408980af1bfe13fc27e8df31bee3824a818def009a0da424587c70f8a1ef419c83a7088e1ac46e28e0503c224e2057d22d1a1e010c6f584650341010e0218df7015e064a021c0430426352a021c0af1be604e46e2851902da03cc0b58c3302d237fca818de7089233dc6f7823f2b3a1d040214213870e084c03f807b19ee33f466c42139abe02bc6f9821319ee05dc112c4ff1bfd084e0578df30272371408f84ff111637fc0bc8de68393072408a40af815e37dc0f3c6b51c1102be1c280af006a065666c818f81b601b2057c0af1c0a0dec09c8dc503c2357c11981e6815f357c09c8dc5198e084c0578da7032a37bc112823303ba361c0c785350aa616d2112c039044a361c01795fc84670134066811f0a32145c39487190ec61f141a984491b264ed46874225807200d46c38ccf19b1065619385512916) (ReplayFast.packedGroup 6 0xbec616444785f6330a21dc2fb193110de17d8be2885f0bec65c441985f631f2209c2fb164d104617d8c8088030bec66243f385f62aca1f3c2fb11690f9617d88b087b30bec61443d785f631b21eac2fb19610f4e17d8cac879b0bec65f43cb85f62cea1e2c2fb17190ec617d8b6e875b0bec5bc43a985f62e121cec2fb186d0e6e17d8c5487330bec579438f85f631121c0c2fb17590de617d8b5a86ef0bec5fa437385f631421b8c2fb14fd0dae17d8a3886d30bec54e435d85f62a4a1abc2fb15110d5617d8aaa86a70bec557434785f6328a1a0c2fb16390cfe17d8c72848b0bec62541cf85f62dfa0c3c2fb183d03a618c80e881ef1b242d940e981ee1c1c18e83130e221b2435186ab0d6a1acc27685bd041e073c2528187255e550c074418785f61b2427685bd041e073c05684b509aa13342d9808708ce51c4aa18205046a061c19f83411c0e09141a38b8b0ef62d9a1a3c68b0796120407e42458dfa2dc45af867704890cfe17d83470dfa31845e38c9d18c63034346833e868f0bec1a38c59198a3204065883523de3d821a3c2fb068e31545cc8c7c868f0bec3858a71186d0d0633c82d711420d041a38c2b180a120494643478d162a1a1a0c6fd181e09145fc433f87260bcc8dc4187881e061c19f848118c1061e8189133030e439219fd13b21ce40cc0c3c1e12bd903de18e83130d461aac09b81870d9206040c180f70b7a168c93094a12b2251e4a38869a839f20640c240ef83c24aa2074c1cf01d21b24077815e8673301426e8c0e85d7035c45282ea84d30cd417d8a6104d2295419f8a5714a6297c33b8338867f0bec19f8a5d14c2136c52f84bb1cd24edc9e487db10da1a2452886ef14b61764372874314a60d241cb83ef07f21db219fc2fb14c2297c25d933114a509a617d8a6114be09a419f8a6084d3295c1348a52866b1f8419a8a5c867f294c17d8a5f24be21cc38f886d0e3621bc3f584df0cee13145cc949d23ce5fac52885bf07f20ccc1cf935086730bec52f82452e46294219aca5305f6297c33b877b2d9a295419397ab14ad0c9e25d973d10c6205c3ef85c309b20ffca6d91b10c9a2222192c60305860a1c31a405585f62cac5f385571985013e027805309fa0152183d40f04250be6026804908b10b965458a95109e2ab2086c41d0cf60432171c1e50f020ea46a042dd85ee20ca164c68919ae473495c42c78f324ffa162c56724aa52b402241cb8d7e46f49e7876682670a5c2cc40b9aeb2531c0e5897c812b04cc05c8094846f139c11b42b382b23d92157c68f0d410a3e2e186cf10ca1c7c431881707fe137431b9269251a143c0f0837b090a5d7a136c031017e338a132c6970ac1094608e876b2aad014e029902a849f1c240208a9e84731e046d1851503d20b548e4940f219237f430883ad2ed908de3c388712585034620e80d0844b16b4132421384662f5c1098bd9046e2f041128bdb0c021c046f84237846e2f64109c23904262f6a11cc2330fc22f5a11bc23317ae093c5ea868f0a2e1b7c26784d10bca2cdc5e58ba7172e19fc14b936e846708945ed8707044a2f6c18296d9176a4b745e083ff17aa08cc2778bcb09020d02119c22519ba2f6a112c2fb17b2084e1128b97176a084c5e584bb24fe49ec9988ba7040e5cec5eb4213976a08945cb86770466084c5d3423389c2131c99f972910b62f048de92a105de06fa112c233174e19dc112423384262f2c25d84db1cd221b419f8acf27b22ed41039278842713141094225976a03ae0758244842704dc1cf960b099a5c8c9e08bb509aa2f0420d870b0cee17e4345848117ae069421f80fd0bb259d20fec489090e4b020c5c18b09be51420f3c2c30c7507660f081d921c1076e344888283931074429834d09021f720e3c86110de4e920d2c7e90fd646f443093a4834314a42ba419b995e010465d41958bb20f720c9d6bb308e31620c5cb1709ae2c320b5c23d11724c3417c41658dfa30dc62c8bad15e613a4628415780fe04846aa414f85e60a643468720828f0dfc2c2863a828b1a544de4139852e114a098d4bb2da618ea08fc2072dca1b52012c7e10049045e026804b21a504464808956821b1b0c42640638b4e018a07ac0cd002503ce114847681c308a442140158dc6005206cc4e71011031620f8988815f0a2c370409d8d82117a03bc6a90b550096057828f00da0c4418b8077050a0a2c388809d018a03646d680ab28e2009408a817c81b3161453a86570bb2550c06c86a70d5e0e1c2de83d902a605f206cc0d9041d02763888657020e148c01280bb0139031618b81670e220a3c0368585015e29d418b807705f603142ec83dd070e03660ab821a818b132c26940af86220c5c03b87110cae0a1414582fb058e18ac31182e90a9a184c04e808716890276107814f1b2605f203bc7110cae0a2c14782fb0d320c0c18b806d0b0a0bac52580770c56188c174837f0c26051c3bc922d010f057c6d5816680ef1a6414783030e220bac32e828500da5d540e9858514960c4418b91c3051606e417d84130592066c03b8685037a4c644ae806905760bdc1c14077961e0d5c0988133006101d665e8041196101a603a86cd00d20b6c16b8a4e80eb297c5ce82d5167501a61ce8b2c80872b0c59582db147500fe07a9506805b010c98c8043227a01a41fc8043227a)) (q (ReplayFast.packedGroup 6 0x1d7c738875d0eae001c002812905721534763909b06ea0e2488b831721e115660048557009a413c2ac80d5140d1566004855702ea40fcaa18e9d02d240ac0e994af119240442a6820d23be221445d82f704d1155e025800902d23fa40ba90cd203a02c415d90c500960c6486f455580b60174a388553840a57b22a8c6930b1502c602c805b0162488a2a6c8c30a9a245417a89428a9b230c17b82f112e90db6026836d2582143a2a5c2fd0e22009418f4549899e0fcc0d383c48a7f133c1f983c508ea24bc208453d913e300227ac2e706a512ce20183ff07390d3e33a81a7069d11c625d85d110fe28b4565444186ba299c16b8a4287fb11ec1ae82d507610f1e223845f08aa58bc225431b840a08449c7900a861b0b64186425783d213d211fc3fd0726218c42d87d50fbe205c8de95df077a0fb418d92b125424b0c11f92130e8214f20e0c30f0bf905e6b7b8b5882b712ccb7b414bb0022dca03fc3871b1901e625d92750e365f6430f4011a0c2047407f9193019e06243ae87370eae01e40088f3702961a1407295c500fe4614094815b057606f20a5c153111d004603c888f0022009e0a98684802301e4830811d2326033c0c4875f0e8a0b4c731888f0436052c8578191004e0f1caa1817b02ee095c12e81bd00a200440094027804e05ec18f4079a0c204748c980cf03121d7c738875d0eae03fc76c8079074e05e434280e52fb6284416a955282f3223c294821a80f341848c98f8d023a3b6403c8f37019e06243af8e71043611040b8868480f3033c0c4875f1ce201e42a48c6682b7086c0bc8f8d20c21a140ad93190692464c0678e5d1cc201446ea821b09aa14fcbed8693083a19fc90082a126f9056e0e0815a8023004486d415ba0c2464c067888f02aa056c0ae86851f1a3b6408e8cf3270a2a920e0d0612326033c10d84d5111e1124238805102b63e3407188471c521d3433f8e710eb205540ae86851db201ec0e0959e8a930fecae8453f80a209440fa44ad9e6e141c7994375842212b20d0c3750341043628a810c888738449c2939a834b131433b81a5088513d6179981b247d13c632093d687d71fdc900437788fe05b2171c8a7267d092e15f886d05ae512496791d4808f0b6c35f81e50be209bc2e391db0cf2586c43193950eca1e043c488170c8e1a240d18d410496240c30d82e32ba2011c6e4432180ae2032019c655116600ca170c56528cd0a2e26384bb17490a1629f85128483029460d418f831e2e3a111c0251911077626d84bb04f1063e0c78bf70d1a0ddc5f481dd0df209045f784e1258621b438d8223293a51545f985d114c60b4c32f828b1822322441b83b684830ddc2e481dd0df22fa40c78bf709c20faa0eec1dd031e2fdc346824117e60ddc5f4828514c617440c78bf70bf21384bb986e8850b0a142ed82a78e224c5a120c18f17ee0ddc5f4868d044719dc27084c504f107760c78bf706ee0e0c17b81dd17e607ee40e94ee83bb063c5fb838305ee2fa42fc868d06ee17fc927886d0e3619dc26297f927d22fbcc128a62831f07745f6929f031e2fca0eec37703ba1bf42118be90976187c4018865031e2fcc11193bb17dd0776278818f2c1a2fca0c7c707031e2fb490a838306ee2cfc33c832717d1063e34a97d482db03a435c414dae9e5d4405c403b835200ec8d04085829a057416983d509ea12d416f82e716f6306454f867923b60a5c0f485d110c2216c03082cf0f3205b40098793054e03940ce81dd041a4aec676811d01ea06243ae87630eae1e440958085250a0904bca827a82db0c5c0a6c3d5005a05b40a68a9e82db59ec01683d518320b5c5bd414d85b62dea08dc1ff03f60b3416585b104020a744b94055889e0154208410981b60e2c03640c1abde08a4bf69717071a063a01dc0c1111e00ec4cf40678d5a16ca01dc11b0092042422490670076544c00980cd05c20c843ae8f910e9633ec802814d02e60c7a01dc6990d7246a43bc91bf06f60dfc8bc806d007602f406e8067258103067eb91a1111e267c833816d02f205dc2388121200a457c2ac8f3b231201fc1b690671116004ca8991a90a92355411a82472a2243741c294af1bba03046aa92c1046a091c0ef90dd295e42ca2a4d067111635540098235048e544c174862b21ba5efc0e9454788262c4c33a85c92ec9151636484ed0b7913a635e93e685f709a41f9835d06aa13a41ab416585f60592065c2fb019501d617d807480870bec021408785f6021a034c2fb00d1150617d883c8a6f0bec3c6411185f6044229ac2fb166914ce17d8bc2821f0bec087412f85f604ba297c2fb1ba1064e17d81928a530bec6d5452785f6351a291c2fb12b9148617d97c28a3f0becbab451d85f6598a28dc2fb2c0d146617d93048a030bec7c044f985f61e9a27ac2fb2181139e17d8ce089c70bec97f44d785f64c02269c2fb13c9134617d89e0899f0bec65e44cb85f62882260c2fb17bd12f617d8b9c89530bec5e844a785f62f1a252c2fb1629127e17d8b22893b0bec560449985f62c2a249c2fb139d122e17d89cc890b0bec601448385f6318a23ec2fb16c911ee17d8c0c88f30bec5a5447785f625aa237c2fb182d11a617d8ca888cb0bec5c4446385f62b52230c2fb1775117e17d8be688b30bec57f445585f62caa228c2fb1929113e17d8c9c8897) (q (ReplayFast.packedGroup 6 0x326ca1680ff0c0e219438f8c7f106a315cbd984cd02fe19c4216842b02c2177c0fc80a30061017e5588b8b000e01c40cd8cbb2942247462b405d800e2e2c14b85d100b6216c95288612d6e326c63f96c11bd232bc1c8965c80b7001c5c582d728a9002e169800a80b31074a6a40098e0e0c14004405394de0b5c16c8a48800f001c182840105de014a003c00700b6100402c8421000e016c200805380a61fea02dc7072e3d016602983d3000e04d421b92c505be104c184846505ba1002029c0072f5604dc00384ed00a6109420c972307360fec2078ffd2c3a10042328d9107b241641c884370d1a1084339915323720d4c27a8301062251e488094af02d6435a029c0072f5610042708418800f10dc0298401000e1c1ca104053800e4afc00381350876014c1e984e508461afc34984130bf60bdc378886f05fa0b7cb1d84650526224c217829b08a60f32029c00700a303a431f4007800e100421d869309be0f6417986ed10de1fd402883cd09021d8420c405190de1fd426f83d90d2604349008249085d001e383843b060a001a026c5792736593c36593852a0223ea019c51f0de1009e09b83a50305007e34584a6803b04dc078974a803750041c1401785fa01a2008c60d0fe1002696e93250d2a1824b8f8007001200a45848c93178a074c0e190cf05e250846054009a64a5c7c003800908761a545b686790c122c24aeb8c87097650846058bc505ae1242004c695000e5c7c30492dd0012004caeb831f05a60b9c16f801104de295454888bf14cd004624c8b0715ee2c0c55c8acb14620e0c348867903dd002634a80072e3e4fbc26a8609264a09ac18b802d00120a443f880dd01aa1bdc2f495d70f520044a1085410882171c10482310782517a004c3170d2a182496e81d304d6001cb8f86f70bd2168499282050512027c29c95d70012550c05d8d830035002600e80090906317c62d8c5d0cea005a00ec499160e2c0c55e8b05002f12ecbf34009802e00745b584510012321200ec3ff0a2e070c6e090cf1e1a408486c90db0dd6140c09090dd1a163874759401796662efc25380098cf20c9a003c01d0012001c34a860925ba074c00b81c30902436a00bc009002e0d3434a860925ba074c0038b31004e00b418b801f0b6d009e23082d728422e4200fd3ef0012005c1a6801f000e2cc40138013063e09bc1738334804f11840b88317005a507c16b8b90802f007434a860925ba074c00f8009000e5c7c9f78027002e454486981c3048e3cb40b8954302ee3fec767905314163f1a00bc01d0d2a182496e81d3003e0024003971f0dee16c436396052af20cb49189481076a16dc40f80170cba0fa42b381bd176a0bc45fe402789aa0ffc02985650ace051411981c31bb5007e00e8009000e5c7c34a8609264a4b740e9848122b6436c0e1824717723cdc1a6957923090076b8f8009000e1a549f784d5264a007418f82e705a64b74014868f0a2e182416f87ef2bae007c232851b15a60f6200fc5d1003e22fc5dc8471179d007e60a887f18010076b8f86950c121adc37b80090b5e16849f7932525ba074c6ba80292aee123414884ef0a6e23fc18780a900fd002600486b72e3e002434a92dd264a00a463b83cd08fe001c9f784d5170619e426295d7194e23e45168263196636d45544011895a3bf2004c027000e5c7c34a860925ba1b1c004801100261ab400e85bd0476013200ec6ad0b7a074c00e40118d2a5c7c3639513062e00b435680670b7a4dc402881f50022141c2264009828a1a5435c802725ba04fc003971f0dee18249f7932503a6045c00480130b6e076400f806d01ae06f411d90db21b2141c810401faa860d9c0bb937111aa007cbc040098cba16c496e831707d200b437c803300e62374004888f081e02a444c4033813e544403482f10379002618b802d11ba0814004801b006614b4015811508ce4dc446a8087074e342a004ce1d001206f2013c0072e3e1a5437b85b10c124c9496e96052af20d941b183b5005e19740ea85b711ba0c5c1f481bd111e00b401986f900130aec0134007ae3e001c014869527de135430492dd0012016402985650ace05143bd834080b31dec24f405387fe13ac420885e80131a5430494210706001c96e8afb00122ada026d35722a10026347851708b2170c41540078d2a18249f7932525ba2c8457e84ef08262c4c2a384bb16360abc1f08683273d001602f80530aae00240ba8005000e08d40b4805900b60174af682052a0201ac02695b9200242b47c597db054644e418c91a2809b01347fc914f01620ad418c918a80d748b4004405f801248b402f8d2108fe014c2ab8005000e097412c823500b60174af682052a020f7c035855480bf014c2ab800902ea0014003823502d2016402d805d009a017c7fc914f016210e40c495ed056a461c3af82051ce25404853815d07123b3202fc557000a001c05b837d12820dfc28383a080a7155c004800504a602dc02690f92b7225041bf8052800f01348278557000a094c81580b7046a250449e837d06fe41a48248db900b2017413d878f0f92017c04c80070ae5026602c805d04f61e540d040078a8648648084005801205a40ba95430ab2155c0e988c9295e001402c805b03121d7c73880071d223fcc7f380990a9a08340ff8af11fd9001e02c805b0312) (ReplayFast.packedGroup 6 0x602419c409ba37a276494a8382809f1ba4961868d0981012e1ba84108073301420883a3151500666078bc905e22c32008c2df05de0044012818b063d004617794ff026a477c0d892bf0012010c00c801104d20bdc1f9401185de04d416685a905961974008853b257e0024021801900a216c43328d0d0aba01d417b84c1079612a410984db0591004695f813505de477c00886b3063d006617792bf026a477c00c801184a614c40be80112dfd006617794ff00124afc09a91df0596014402182cd0b52197418f81b10d661ad429d801904d20bdc127401985de0b2c33282cd1a1a16c42ae85a90cba53fc0d8853b0b86010c2f88201053a00c42dd8671057209bc05882db00720064025861b107e205c38d804f0a0613f404d93bb1701013e87e80db0415012e20185070095006600c831b01a63a5a025d1090416029c5ab403985720bbc1658671059a16eca7f8201053a00c40d8804304de02c40368367066202f40278c35080e00e428390bb22123854105804b1aa60aca01cc0191b6e4024805901702ee00e47ce810701ce0ac457783e2817b420485c8211048e3ad4aa18f0e8163408c8738feb20fa43ac05881210072077c1bd93d32582439405e833100d90b46074831e8293062c012807f00a636440a482fd05a21974332854505d605f21d4c3b1069a0ea21efc52300590f66262885c87a70cdc26483b8879b170c25d807909b20ffcbcf43c1831e0a5c30c43b7804a01fa1dac86128a900fe2368177044a097c01f85dc874b0d649c8424d896a09340c943a38cee0c321d0c137061d032606480cd1d3d0b1610984c1058a0e021cdc85100fd0e261f9826f08a90df62e186370f0620fa1bac6772dee4e2ca164307860e09a21b2c5b302c10d7e218976280a3183402840078a96001a012c025000d0a4630682908183030400341798c1a05e2120c241000d016e02d8006864b0c9400342eb85d6001a0cac195000d079e0f38006826304c40034147828e001a1a9c3a3000d0cd61db8006865b328400343278c1a18fa140c281000d0c263068e1c860b383c00342e9ae06001a161cd17000d088e1118006815f02bc00342bfa9e2001a15ac60d1a050abe4ad8006854f4ba400340938126001a151c2e9000d0a4eb8b8006850f0a1c003428d851a001a13dd727000d098e306958284bb1834a7642599686001a129c60d11b9094630688da84774de4003405380a6001a11bcc11000d08ce3188006846315f4003422baeb6001a037c06f000d0826161800683ff1d0c00341f98c1a60ba0fad519000d07cea03800683df08ac00341ed83e6001a0eed70f000d06ae0d5800683b3589c00341d5a9d2001a0e6d51d000d072e8e180068393197c00341c7a62e001a0dfc8a9000d06f632b8006834b183490f41a18b02001a0cdc57b000d062e388800682eb1894003416b8c42001a0a2c603000d04fe2ff80068253176c00341178bb2001a075c5d5000d03762c2800681ab183430540cf881a001a051c40b000d026631c800680ff18ec003404380860b7c2a54043ac760b7c1498051026a0bf416681e323be00240038099023601fc22a8ac300862c5c59285c30cf253f44318787160101fe17e8135059a078c08d800723be01fc1b584a5093e171c11b845880ff19dc00385c305fa01fc09a91df03ba2aec51982db113e2be203fc68d0d1201fa04cc18b0a5e0264051845515ae010c2a88b0c8147028c231849d0d1a031494d40a3adea1bcc3468aca81332c5c25286f3160501fe09a811b15a101ce26c8079254501ae0e6964c80c713740e4405f9506091202ec5bb00c5016e01282a680a700944e3401b86be112a005c2851a29001e0048007098a19dc02d800b083a120426f88790d1606949d381c723ce1fd4067845701c6006cad4829504a1006e0e386bd0396212c42d84f080170174035805f09da364400380530016016c03f80730036021e18080e925a101fe003936b167101ce00384c50cee4a5417b886910da2fcc15f8b5880d7017402d800700e601ac34696f516ee0b6cb3d8a9a80d7017c02e82d300d501ce02e800700b619dc03982d716ee4b6c59c4073800e016c33b8c15083e142c441405f800e016c33b805f190e107c441868d1789017e02e800716da0b5c0288c0a80bb017c5b6805b00e62ce4003945510b646f4262868d029e4a54b7a805c80e7001c02d867700e65dd4043407389da36445a4405f800e016c262867700be01cc03f84ed1b220b9cb9193e5010e1a340a7853c810f13b46c88b9b2e462ee4003867701d62eaa03fc07300b6001c33b805118165dd45e2407380be016c003945510b647dc8de807310ee4a54996407380b6001c33b807f083e220c346807280ff001c2628bcf029e017202fc05b00be00b403980e9179d01ce003805b098a22dc5dc406b80b6001c33b82fd026a06fc08d8bcf17ba107c0ed405f800e00b4a2a885b237a1314346814f252a5bd4074805d982a4afc589405b800e131433b86bd1716016c61582fd2cf60b7c09a8ab117ca4f8416d886110b600d402c8c9b023606fc5ee8caf083e13a202dc00717160b5c02e82e7005a03a402d81ed10b501765c5800705ae131433b805d165212445f2405d956201745ee805f00e2066a02fc0070cee131402d88610fd62e2c14b8ab1061a048c02e8bdd00be)))) (q (q (ReplayFast.packedGroup 6 0x1b2407b85bd00d2214401b83a12f260604185816e806f335407180491b5e047401b8dbb061e1b24247805f0a52128444e851300160aa40558d1919fe5e041d997db28ba068c13a908080d30054293805f2aee26a435a822100521adc1358311062e0a446a1802d00d2148c201915519820bcc0584015891a0e1c1b3957713521ad435786a70046088425a80290d6e0e9c266833d0a5602241ed85a52d4616cc2de80c5062e057c091802d00d2148c00a8541253617b4386883b254e21bc1d8847b09c6140448740c59b5e34644288cff19aa04740248d0b1aa609d40094089899a1ad425a802902a605640ae80891b5e0c7c0168851113a0bbc0348523002a150407a97db2fc61a3415080c481131ad435786a700520c442798a97030239b42de40238052063c35a812f004612341c3838b01120594054831707bd04be35a83268047008c2f686b5031e1adcabb848d13520e1c1c5833d0112594c0b283cf01525a8c13584d50a5632d4438886d102e1c6c50996f7025d008e35a818f057212341c3838b011205940548311062e008c01682f300d1064e0b88160831f017c20195770d6a098c8cc81798986017a0b2c6b71b6636ec6d785051ca61a9c35785b3087a0e6a0a8c66f0391052620f84db096e0eaa07ec0430705039e18795bb225d020e05484cd0d9204dcbd9865b0cc60d92031c00908961b0c0318083089e1044add84dd00be100c2998481106a38ec19040838012039c22586c307aa104426c95bb0326017c201830f2d82390404140e781d2018c06fd65d09da0ad410d40638d6a018a06dc6c90509018e004806301be00b406d852281cb1a6434186b90b0601b206dc69906061abc35b80a5051208a40e086c9084a3324005409d8aca3402031c0630012113c22f869308960a64361805f0a66120420e8653099e117c349841101961374500844727360d241f594cc80c7002402f844b03d20fcc208845f089e1a4c03192b5088e1b2c267406187260e541eb405f80be0184004847480c3002402f809d01ca063c5ae95d910c6205c2e182d70f02036c030885b05ce2a0414b8679061a03f437e8c3915d6159406f81e9254a21843cc869901ce017c247816d00f61a0c0d38c4c81fb017c5ae809d0cf2265c4cd8c390a660a3a06dc05f05de0c0406d406180be14cc072818f00be2d7404e95d910b64a942e18061029203f417f8af504fe0b440738c3881fb03940c782d7013a017caec88630fbe03f42ca859d057a07ac8178f6915ea047413f8cf905a230e42558c4709b20fd207ec0e5031e0b5c04e805f2bb221843cc82970cf2170cb8080fd0fb209fc62682d11872241c62340fd81ca03f20a4c0e5031e017c5ae815101390186072818f00be2d7416b809d005a57644318781052e19e42e18a8103d20c34030812301fa05240af815181fe1e120a4c09728e2085c0c1817d04d6089401f859f022903f602f860e81cb027402f813505be4afcb3d82fd292209340218b5d15020b340d885f104de19e4b0d85a924b60b84626409d813a001c0c7409d80be027414c8bae813b017c5ae818b013901ee15682192baa039403d855a81cf5b04623409d80be02740ee8a810cf20ae4299806111de183c1968c4c813b19e416b805f05de0c0457a809d02a1036eb0c8af4813b00b417384b8812705140c582e7050207cc1a9951e80bf024c003805e8127017c008809309aa198402f409382b6024a02fc18f0126027454282f3169e17e4bb3893710da28fc38d809302f25fe4a2a805f05a608dc11181c9106e0cd204ec3c1031e024c59782d7013a0a2c5d288b71741027604e84e117410276049867905ae092c14f82ef158e2e842fc809d01b61ba444f886f0b9217443cc82130fb209a206dc0250d161a2437e8ba9031659740cd822a813b2e842fc80930cf2170c47583f710921a2469f86fd17521594276814c81270de4049809d071d001e16f8006813b0e04419801105e6063a049c6e3013a00940c5837901260cb411181c90d060764037823b106e0594317938f0b45024e122818b004a0e04371809300fe15940cd83730be6036c37e84df01ce0dc414081648127024c0c580250dc608ac07e812903ea016cb2e816481fb0dc41c0839d01fa1bf40a482d305be095c0c741498dfa009416882ef303a05240c740fd804a062c115965c812709141ce85f909c20e042b280dd2a3e024c1b880e7a81e2244409818f237a0044bf8409385ce024a06dc2af2cb902761c0837901b61a640738373073a56ec25984e1253621c440b80fd013a05b42b285790a3a49a207ec39d09c24a6c439871f10de1a6434686bf0d06091416084e12df213b425a83f106be45b2073c0e70d0614741228567082e0e72073c0db0d320e0404e816d0aca24c41cc92c7031e0bcc422834900f9036e1bc86fd01b6039c1b940db8d2e036c3418579013a05b206dcae310de0de41c086bf048a10746a4409d88fe0de435f809d06e6036c37e84df0d162b8c20e886f0fea48ec1a483812736352412240db86f219fc2f680db0a320e3c20f84db04b60e0206dc39d09c212cc23f85ed07021a34a2780fc813b0de433f847f0bda1a2407386fd07020a5404e838f2df212d41ce84b301b5039e34485170d7e2b8c20e886d29a60e0206dc4e101f9034e76c820d215d02f61c68df48163) (ReplayFast.packedGroup 6 0x400180212e460504011847a8043000c0008021008a014423d85ed0047129c01197328043017c00180450bda5be427684b52b761984010848508fa5cbc2304021800603642f686bf09c2391c02b88712ece4a6c0278111079601c449782128007000402280d90d7e0d74b7c972309da09a425a805f2b760d5c34684e12572391c02b88708003011409b80d900c200042df858d0b8e149c1b5817f06ae181ca5c8354800317b400780d9008a0144571886f0fea21cc38f8871102e185426f868b00420784046827709be1a2c240841d2532144417c8119142e030c3ae8001000611dc3a58757025607a442a810a811b17b45718871102e036430a84df0d1600840f088730e3e21bc3fa83e707ca120406180cd0a21018657188730e3e21bc3fa8871102e137c34580d90bda0184137827304e20f9c1f2808d0c2a030e2409299240214441b7971c811b018413783e507ce09c41398ae310e61c7c43787f510e21f7c26f868b01b217b42c6835707de120494c834b2e3a1442030cae310e2205c022844901b217b4bc4861b0b12017c29585652f661a0c19e8663091a05b2022c0d9001e17b4254868d09f20f5c0228061257e0c049ec846f06d2171cb99802104d60312030c00f095203642528307011a09ac137806106d21d2449880a90b8211a43179825068d023600784a90d1a4ae443888170fbe036425291b1060e17b431b91ad0b1a17040e183ef068e09242344061801e134c26880d90bda09bc139827106d203b419591e106f6286a022c00f09521a3427c92b910de1e8c43888170fbe0f5c26880d90bda1afc02f95bb0b8a4ac403083ed299a52d413580ad01860d241b7856503c201142528307236208f4416864f1ad2023415b404581b2003c1808d432bee54242349219008a519c1a340d9801e0ffc1eb840300be0ffcb91808302820d5c241848515c621b48eb846105e652cc23e400f8bda003c2e189612dea49ec008868d1722136c00785c30852216c95291c1072239a441f824300be5bd434686870bda258417792350246107c33b81db24f65ba417a85c317622b245db94b1012a02fc06c811302fa02dc181845d06b201b206cc1d704da02e410983330aca2412007c4b709b617b41908325072e29b41ff8415036e03640a4821f0d121f7c3d882f50912121c08083ef031235543ae800f08b50c96190832505e61182190c321090a0044192c461106611f2190c397082a0524346801109790c6e1e58461094e12f41cb83ef084628741a4834d04264e6c260401f8d1a007a096c1890ec6354cae5812c861b5f8c43888170bda1d24287861b0a12206c0f0837b0912122c249975e860f004408842dd897a03f416e847885ff084410c843304410bee0b2826f04c90bde02f95bb075d0bc607684c700bd05e626692350109059e0bc80ed81520b9c25a82f101da059a178c0a905ce12d463540b1804a062c03f86b7111d002600480b08073002401c404b8012012a126c00904990066004801883f300240fc42eb80120e22172c009078d0b86004854885b7002429f40558012015216cc00905f502160048084859b0024172424f8012093a0a5c0090295032e00480ca80eb002403a40418012010200dc00900350956004825482230024088420f8012083a165c0090a650b2600484aa857b00246b642b38012359a158c0090bad0ab600486dc8553002454b42a18012148a14fc00919150a7600488aa8537002426b4299801226ea149c009137d0a4600489ec851f00244f4428d80122432093c009024d0a2e00484ce850f002426542858012303a140c00918c909fe0048c9684cb0024586426380122dc212dc0091779095e0048c7a84a70024580424b80123012123c00909e509160048bc8844f002460c422180122dea10cc009162d085e0048caa842300245e9420d801231ba105c00908bd0806004845483eb002422741f38012112a0f8c009088d07560048410839700241f941c780120f520e0c009078906d60048b66831f0024526417b80122a2a0b7c009153d05960048a94825f002461040f78012324207ac00918e903be0048b1e81cb002465240e380122e02067c009196d026608b8145050e0c940678098818f031c913875f1ce256fc18740d5828a00940f882e727b20a4c14082412e49024e9ec8092818b0b4c16885408157246c48f80ef060d027613586370049022e19983372dfa017a044c391004a062c157822b07f2027203bc1c9044600940c581a100fe20dc2d686830d32072c2d981a902be0a8c09b81c080d30b7c17e81350535012609481ff03aa071c1bf828c806f070caf54029860603940da402387fa110416d82d91681005603b81608017002c35b8221076d002e35a83270d5e1a9c01182210d6e12341c3801505ce00a426680a90bce18a42d280fb07ba53ec197800a80530054abb89a90d5e1a9c01180290d6e0c3c36485bd006e0e8413f831101ee1b245c38181044e1284251808b0a262a8413280d4806f1a9c3578023061e1b242de80f7002a0b9c246838706ce55dc35a82210d6e36bc4288cd5063e012401b8dcb0942002caf7830102f60d142b580131212354a01bc6b5002a0b9c18f80230d4e1abc18786c90b7a03dc26a83a12f260c04aa18b86802b12341c383672aee1ad435786a70046088435b8015061e)) (q (ReplayFast.packedGroup 6 0x17a495f80210002092c0da817b05660d3c02680f4806b0c0495f800105420b4459e95bb048e2962002d2bf00420004150802d005200d42e186bd000a19dca7e886310b6205c04e8281036a016412d4005860200041688b3d053e091c35586a3041e40dc87491391c0629648a18b45019a04842d98309079207841bd80051a724b02014c001257e0084150802d008a00a414183130d6602dc12f95092a02519a014c045050600a400092bf00420a840168301016e089435586b3008e181ca63814d016a00fc23580b901f205f2023c0210002093c95f84c50cee0a84a7e885b254a010c02396c10296088432180e4808b00a426280010cee4afc01082a129fa216c9528863102e00b434c806d0d660e94027833d00865b04022404f80020b240734047800219dc95f8021054253f443188170b86010c474804595d6085c2b380e48087083402080f480534afc0108001054203a4016402185e2010cb3d80210b86000400c804505ce00a414482291afe0bc4021967b0b86000434c965d001e010401e86830bc206bc11785b903ee03ec05f81990a2500a603682f1008659ec17385c3000200a40228dc3170e0e8409b833d007a02cc020831d010901161788043053a5bdc43187d50cee170c00080970152017c16482e3077647a42b28333066e302407a402985ce0bc402180452cf6000415896f710c21e6433b802101fe48b4083966d02fa00ac1888313005208a4054815905ed00a6000819d00520aac1314045adbe550c05d806502bd010e173800127b25ffc04382ed0d461ad435595bb05920c3c72284f70b6605c40b1403d81c6084c0978b1901dd008e00080f72fbe0a0200cc263050a099400c803c80430bc433b85c30d9e21843f58863102e1f5417386bd000259ec15883752fd603fc1998021083a022cb7e813700be057c2018097077a26042cb8565109630243498212804300042e180232cf60dd407f86770d9e216c95282e70042017c0548b87024654b400740238cee4f6402f92bf05ce021c010d33f10b64a949a491bd0d7a00040fc82210422016416b8034801f0bfc113400180021bcc02180230042003c5b440438002010c17880230042003c33c8091008a00446038a85177d0116000867900860bc404880230042003c9de8bbe80870004379804500460084000800f180e2a3495f80110086011c5b440458572008c01080010b86003c2f685410c8a011433c8d3d1092216c5818a8d237a131415492c30c8632140388c82808b008c007802100021bcc5b440238046582c26a80210002170ca4e86f3098a19dc4318279102e1a34022856515d62ec2022c0232c16135400084c50cee09e434485c3293a219438f88610fd61bccbd9842b0cc6106c32d84cd004205b423f95772b260974bb1843f18be0cccb2996a28047008400085c30bda017c2638023293a1bcc43188172f1209ac02882d105a601142708009029e2ec2022c0010de6170ca4e886310ca1c7c2f6867705c6205cbc481e1098e1f541df8403004208fc2878509019a048424389a12581008e17782fd0602000426380210b865274379867710b64ef48fb8b93159621dc59940218002008417781fb00420bbc18082fd004659741c880010b8652740ad886310b613848de8b910cce2b22011c02105de0004007980502b5008601080450002170c007949d0046013c02b885b237a003c270929b159a2e5202bc66d17f5013e00085c3293a216c8de800f2ece53bc5d940458002170c0078021293a216c8de8677098a004416f813503665d9c08d8c6880474afc010802300be4f640228317001e0c742a0802c808b011426a92bf0046017c9ec800f018a008400085c3098a0ed433b87eb04f21924346968d12522ecc13483ff06fa4a3413b83d904ea07f2022d2bf0046017c9ec800f018a025401086990002170c2f6974f008a02dc26286d510c62094181804f017e00c4047847306b60d240d2922909ee29640878dbd0376153c54c8bcd126e1be2027c045016e0c0c011805f2e9e4afc9ec800f018a1a640179493009e015c1e8842704ce30c40b48473071a292c18c863280af296418c821a809f013c27b86b5079d013e12e89ad0632267a022c001098a4afc011805f27b2003c06280210002170c36a886310b6205c022856515d62fec4ec8bb2808b57dc0a681d1044a57dc0c281970b0e00040078021029a19dcafb8197005e008c02f921928d24afc9ec80c50b861b54430822503061afc3df8045063e26b401a8a590bba054cab7841b01c203cc373884a808b055418c803a804717b402288170646008a022c00110c64dd2011c817257e52d4011831f0d6a1aac2f6978903c20e9cadd84030002131c11a80210d32003c18780e71c8a13dc82b85410b6600fc553855280470e9cadd802103520c64187888e8043008cb91813709da021c0c08183245a51c40104023826e13b40c08183245a550c010c15f000706a407480de8003011400080870042000c276802306220a240134023808a04dc010800324c216bc1c896f9096a0004043830709da020c02f85c505ce03646bf805d012e0294ba994af077a044c3e78315038a46f40d794ef058900860228001010629c402f4003808a0004043808300be1714b3d80d908f6126426182f5003e5b9c439871f09ce0c32000c0450bda) (q (ReplayFast.packedGroup 6 0x1454a6a935c8003000c000800903ea00140e0800d038e00440828141041612d402f8693052a100c20e84812702166c3294011800600040f98011039607a415080050a4a0b84031800d038e070400481f50b8210740d681f1002a1dfc3d58627042a52cc9e2820104d60bbc0919493278210b42158095006100560008003038200440e5800503e60a8414b82c68023000c000800d038e020c031400d800201040024009800a000c00080090082071a004c00300025c8c0288062800b000c000828b000a018c2ef800d0012110c0f8400980060004145800500c60cf4006854306c607540fa834d00120c440f98683062e094426e83ff224e45348bf82bb048e04dc7fb400d8006000400281f3001a08040f581d5019600241458063067a5c8c0e3801103e2145c0a185c7013e072a008c0030002075400280632e46071c1cb84d907fe032c14596c110021f7c12483ee801b000c000800500c60a2c19e80a10013000c000800503e61b0c14580630bbe00249ec81cb0b8e07a400694672c9615940f885170bd6070414b867f03aa1e7c0fa97230286071a006c00300020014031800927b20a2ca80833d2bee02dc03640098012000c00082e705d60a2c00280630bbe1a0c185831905ca0c1c6e686970af24e6cb258e110d724e3c00695a28013000c000828b000a018c19e806d060e029c00482eb054256d2004c003060e00040028063051604ec31781c7083e000c000828b0382001433f81f3052e0804361820b304a1e840f84005800600041458005063a0c9a002c00100064afc002967b05d500160008003257e0804105801105fa58ec034924b216e07c2001c009097e107cb7b885b254a187c001800104a6002425f841f2dee216c952861f0002123c02185f1002a002425f841f2dee216c952861f10c21fac43188170cee170c35e80010d06001430d978900be0cf4b4883332fd6111421f847f09f648d48e081230b2e006434386991096098c14a8244803303fc35c806d0632029c0af40058042000400240158aca002425f841f2dee216c952861f10c6205c0008021002a240c0bd4015801212fc20f96f710b64a9430f80030002094a004c00100465bdc4318817002a1dec00481b4801f46d400c4009800219dc011800f00a20ac401082a1002a05ec00480388047003c02881370006170c0008699084a5284b2e805f05960b2414e867707220b8c99f856510c61f541e983b9007a0ccc34180da801f000c0108001043205bc110961b01ca0004108802102de000c10c85c323b6003c431801100d21e24b4c8216802b000c01085c300020bec31b828080131314a7e88610fd6218c40b8781000600041ba877b2fd6040c12982930c5a3504152890303be08b2002c26f02f5000e00192bf0042000415085c3002a19e469e886310c2216c3c088170f3247dc014816f044e08349e281e9052e2bac2b28005074e01ec0ce81a728d20392002c0210002000c014816f0b864afc15080151a7a218c40b820d0c6e09dc1ff85ef10b647dc11393c5098a0a440028009035208d402f95bb2cbe38ec6b484fd02ae008a014d2bf0042000415080151a7a216c95288630fbe218411a84bb005200d42c892bf0002092c14b803f121d00d695f802100020a8400a8d3d10b647dc11a88630fbe4a94014824b02f64f1414b84bb10c219e4002800903521af424a8035007e225c42584ff09f635ba01fc021000205ec95f824b0c8603d403882570d22096a01ad2bf0042000415080151a7a216c8fb823510c61f7c9528029049605ec9e28495024a0a5c0f48299052612ec432871f102e218418080090b86186c69f827504ee159412d84e904ae5d640a681bb09aa00d424b850f0a120204090837b0e3100a625d85c30bde0ffc0398397079a13641fa81570935005600192bf0042000415085c3031e0a3411081b5097617bc1ff8073072e01e41e684d906c203343ed880b024209d41b683ee8007002400180048013131495f802100020a842e186d510b64a948fb8009002a048c014952d0442089c9e2816e806b067c0c640238b861b5443188170fbe00042f783ff15d618dc1fa86d303c20dec1cb8121051e4b0200ac009048e0aa495f802100020a8400a80230b861b54432871f0002217428683ff09020a02011c00500120c0415485c300020ab4916802302ba017c18c800b02f23e5409e811d018d008e18c91a6802b0e9c20195bb061e4652004d2bf0042000415085c30daa218443186bd002a133402f80350012008c26e81b502f608e414b845301ea01c412b40238042170c35e800102ca0a0401181e9072659f4038827e806b001400a815d062e04dc26695bb19fe0004164805f257e008415085c30daa219438f88630fbe08d442e86d3024206243ae87371a3e0fb48f38280802b04dc95f802100020a842e1801507f20ad425884af01e2196c33184d502c21b4c05e8376802b04dc3648301004200d4b0584f7079e060ca388014806b001426a80350632466201ac48f257e008400082a10b861b5443087990fd6218c3c0840307fe101c20282810526092c0da817b00960a5c0f48679059e01ec24093bf0206068c09640298542059414293c504c5001695f802100020a8401686b3257e008400082a10052170c002805f098e100c36a8863102e00d4135809d06c2) (ReplayFast.packedGroup 6 0x40c58007060200040038005065a024c95f8145004a0c7c011827b05a6007ca3880b700da08241b3805304c2074401581070006064c4cf4003820e000c02f84c7040e1b5442d91bd10c6368c33b86bd00420c3c08a801508ce135400482b1059a0af40088255285d0026000820725861c340098b610df2227c06482f301562cc2003c001000e02c4004830b001604242fe400b80020c2c00d800301620a8c02f85cf098e00944cf820f005a13540b9807702c619dc29680c1002d0026000801b0006001c05882a300be173c2638025063e07741698009001604c436a886110b61fac007809b22f20cdc109400b8002072416183851aed00260008025063e000c00380b10546017c263803a800f00040de8025001200740058007061e0e84006821b002a037435280672a3e057a00ac00104560054b0e400d8002009400e800b000e0e84187805f00120c7c00d84b5037a000c26a801900a601fc014806f0392003401381b08053000400e82ef003612d40128003005203040ce80af000219dc1fc85cf096a025c71081ff16aa173c01e941d0116304a014c6770b9e006c016801785de005a00cc00100be173c17786a50412019c33b815f014a006400bc01728620a8200ec0010036009434c8077004203740cd86b7041200a4053801c80530c3c1d084ed10b201f2010c00100fe08ac151965d061d0026004801f8352002a004c01f0012001e2668247000d0026000801f02ba0b9c169801b096a0094001805f061e173c010807f0476086c0cd86d509aa218442d8009237a2c42010c001004207241618027805e55ba010c5cf096a06e436a886110b61fac8de800f0136004c134802101a64aec27e9376804300040de84d5094612840108b11027e07fc433806a801f173c007803c804300040b581750406087200fc001061605740aa801b004a1a6403b801d061e13b4013818301ae086a00ec001037a0a8c03f82af032a03743568343065234ca00cc0010342081c36a885b10c219dc0cd805f00121c3494e809b023e2b42003c0010436267c151830e800700040128007000605141808005004609ecb96806d0412079cbde814714960064187899e8033091c0bb873c8007007400183070786200c00c96c108f9006600083070042007400183c325ae147c00384f90036009400c823b00ee07641fc801f19ca21bc419831a80330c1c00d800305ba138c00c80290d1a29ec13440298a2a000c378890f10dd006600182130e1200641a040218002007400183c31006001c27c82e7015e02a4414805e803b0004001800709f2006c1eb846f0bf20eb4254868d05e65fc4437886d0f46475ca5983690252024c02d84a5006e11a200dc001004a0b7c17e831e802b002c5254007802a000c00d84e70006007c1d8847d079610742fc800708f20bccbf8886f0fea043490081cf27120ea200dc001002a1094276970900be01dc0e784c30112597200cc68d0675005600a8001000e04dc00186bf00321334b9197b3073e06ac118801d09ce007c20d8307006619fc169886f10da04cc20484bc80330004003802500061afc02f85d3003217e4270839300360bbc183832d00421f6c3e880230a02471c0f497c1030d008e0008025033607fc03f85e304b100860008f61299a02b41a481ff04f5006e00083fb0726000c27085f90ba6001c01286bf0ce612f434697f1237221c405687df299a0d240ff86f92cfa006c0f180fd06020a9a00cc00700061184346848505e652cc9698875004200cc00c84e6804300040018461000e121417994b30f561e6416a8295065a4ffc19f40198002000c23082f300ee29ec19f40078002001a00ac003002a09a43468137004600a40108708802b005400c40298002009419681d905b20daa010c00106ba120420e802104d20a5400186bf124e44843f9805f240208c40d582d90a41008e000965d2df25c8c03b84b500be02243844021800613841ab401b90de1e8c01b40198002009409b800302520b9c04981ed00b60c1c28f816700be02bc06080a5032206740f38305001a0fe42738ce510e221bc6d183510f4614d410980370681005600080030d121a3413480490981002600082a100be15940cd80090035004600180f7123a098a004c0030d7a600c07180f70272033a001c0010006088c0008003039201bc0088233037e002400a8019246207d40e5805f0ba607c428b820b0bd20514100805503aa07940e1924907260d346d8872c803300040de806f01d61a649c78150802b0004001801103420cf415181ee802300040c540098012000c006c001039200941738237106e0ba2004c5b10002088c001c00103160004001800903da01d2004c0010012080402f800305ce0094102820b024e0a1c0ea83fb001a16c409f862f03a609040f895430386004403f951f2f7a0d9c1bf8013234a4384621902103c2048413e4011800205ac86c400d8002000c0ea805f05160afc2b297a88013000406a8002800b00040a281170132028c0e640038002000c0fa81c103960a2c105807505b6045c26694a3189e016c0f982a1024607c43618815111a0a6c3d687ab1b460b0421a91c880070b8414580030082071c16982a10282093402f848101a1000e1458041038e07040e5841d00061b0c0f9814105b5000e105867d052a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34603 : (runProg 6 (evenMask 217) (s34603,get4 s34603 0) p34603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h48 h64 h78 h79 h92 h96 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,Z7389,(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),Z4690,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2039 48),(R Z5538 u103 103),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u117 Z2834 117),Z6558,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3971,Z7506,(R u1 Z187 1)⟩,⟨Z1212,Z5137,Z1212,Z1212⟩,⟨(R u48 (R u42 Z2243 42) 48),(R Z5752 u103 103),(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6740,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4292 u90 90),Z7675,(R u42 Z450 42)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5267 u103 103),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u48 Z2465 48),Z6082,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3292,Z6953,Z3292,Z3292⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4490,(R Z7822 u64 64),(R (R u79 Z754 79) u80 80)⟩,⟨(R u68 Z1853 68),(R Z5407 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2703 124),Z6350,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,(R (R Z7422 u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z1113,Z4729,Z1113,Z1113⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5576,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2891,Z6606,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z256 78),Z4168,Z7542,(R u78 Z256 78)⟩,⟨Z1294,Z5178,Z1294,Z1294⟩,⟨Z2322,Z5824,Z2322,Z2322⟩,⟨(R u124 Z3084 124),Z6796,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4328 u91 91) u103 103),Z7744,(R u4 Z564 4)⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6160,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,(R Z7008 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z873,(R Z4519 u103 103),(R Z7845 u64 64),Z873⟩,⟨(R u117 Z1907 117),(R (R Z5443 u91 91) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),(R Z6398 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3574,(R Z7197 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R (R Z7460 u64 64) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1138,(R (R Z5077 u90 90) u103 103),Z1138,Z1138⟩,⟨(R u42 Z2158 42),Z5679,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z2916 57),Z6657,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4194 u91 91),Z7588,(R u4 Z339 4)⟩,⟨Z1470,(R Z5206 u90 90),Z1470,Z1470⟩,⟨Z2356,Z5865,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6843,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4366 u91 91),(R Z7765 u64 64),(R u78 Z635 78)⟩,⟨Z1761,(R Z5331 u90 90),Z1761,Z1761⟩,⟨Z2611,(R Z6230 u64 64),Z2611,Z2611⟩,⟨Z3390,(R Z7038 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z928,(R Z4552 u103 103),Z928,Z928⟩,⟨Z1950,(R Z5475 u91 91),Z1950,Z1950⟩,⟨(R u53 Z2754 53),(R Z6447 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3639,Z7268,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3876,(R (R Z7482 u64 64) u80 80),(R u4 Z152 4)⟩,⟨Z1177,(R Z5101 u91 91),Z1177,Z1177⟩,⟨Z2220,(R Z5721 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2936 121),(R Z6687 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,Z4238,(R Z7632 u64 64),Z387⟩,⟨(R u96 Z1530 96),Z5229,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2409 48),Z6000,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3209,(R Z6883 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4403,(R Z7795 u64 64),(R (R u78 Z700 78) u80 80)⟩,⟨Z1815,(R (R Z5365 u90 90) u103 103),Z1815,Z1815⟩,⟨Z2663,(R Z6310 u80 80),Z2663,Z2663⟩,⟨Z3471,Z7098,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z989 4),Z4641,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,(R Z5502 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2786 117),(R Z6490 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3686,(R Z7301 u80 80),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3758,(R Z7398 u80 80),(R u1 Z10 1)⟩,⟨Z1084,Z4695,Z1084,Z1084⟩,⟨Z2053,Z5554,Z2053,Z2053⟩,⟨(R u117 Z2847 117),(R Z6565 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4126 u90 90),Z7522,(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R Z5146 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 (R u42 Z2255 42) 48),Z5794,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R u57 Z3010 57),(R Z6747 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R Z4298 u90 90),Z7680,Z493⟩,⟨(R u79 Z1595 79),Z5281,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6110 u80 80),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨(R u96 Z3299 96),Z6967,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4494,(R Z7829 u64 64),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1860 68),(R Z5413 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),Z6362,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3540,(R Z7162 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R Z7430 u80 80),(R u65 Z30 65)⟩,⟨Z1123,(R Z5058 u91 91),Z1123,Z1123⟩,⟨(R u121 Z2125 121),Z5582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2900,Z6622,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z274 78),Z4172,Z7554,(R u78 Z274 78)⟩,⟨(R Z1311 u28 28),Z5183,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2334,Z5830,Z2334,Z2334⟩,⟨(R u124 Z3090 124),Z6803,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4339 u91 91),Z7751,(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z5309,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z6174 u80 80),Z2576,Z2576⟩,⟨Z3355,(R Z7015 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z885,(R Z4530 u103 103),(R Z7851 u64 64),Z885⟩,⟨Z1928,(R Z5449 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3591,Z7211,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R Z7465 u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,(R Z5084 u90 90),Z1151,Z1151⟩,⟨Z2189,Z5694,Z2189,Z2189⟩,⟨(R u57 Z2921 57),Z6662,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4199,Z7597,(R u4 Z346 4)⟩,⟨Z1495,(R (R Z5211 u91 91) u103 103),Z1495,Z1495⟩,⟨(R u42 Z2365 42),Z5954,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4376,Z7770,(R u79 Z641 79)⟩,⟨Z1765,(R Z5336 u90 90),Z1765,Z1765⟩,⟨Z2623,Z6242,Z2623,Z2623⟩,⟨Z3418,(R Z7052 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z942,Z4604,Z942,Z942⟩,⟨Z1961,(R Z5480 u91 91),Z1961,Z1961⟩,⟨(R u53 Z2758 53),Z6456,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3645,Z7279,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R Z7486 u80 80),(R u68 Z159 68)⟩,⟨Z1181,Z5107,Z1181,Z1181⟩,⟨Z2224,(R Z5727 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6700 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4250,Z7649,(R u1 Z401 1)⟩,⟨(R u96 Z1541 96),Z5234,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2418,Z6018,Z2418,Z2418⟩,⟨(R Z3232 u64 64),(R Z6900 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4408,(R Z7802 u64 64),(R u79 Z742 79)⟩,⟨(R u4 Z1822 4),(R Z5382 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2669,(R Z6325 u80 80),Z2669,Z2669⟩,⟨Z3488,Z7128,Z3488,Z3488⟩⟩,⟨⟨(R u53 Z1032 53),Z4645,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,(R Z5521 u103 103),Z1986,Z1986⟩,⟨Z2806,Z6534,Z2806,Z2806⟩,⟨Z3707,Z7329,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z7408 u80 80),(R u1 Z15 1)⟩,⟨Z1093,Z4705,Z1093,Z1093⟩,⟨(R (R Z2078 u103 103) u112 112),Z5560,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2866,Z6574,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z213 65),Z4142,Z7527,(R u65 Z213 65)⟩,⟨(R Z1231 u84 84),Z5160,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2299,Z5806,Z2299,Z2299⟩,⟨(R u57 Z3014 57),Z6776,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4312 u90 90),(R Z7686 u64 64),(R Z518 u15 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5287,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R (R u48 Z2479 48) u64 64),Z6138,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨(R u124 (R u96 Z3308 96) 124),Z6978,(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4500,Z7834,(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5420 u91 91) u103 103),Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6372,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3548,(R Z7169 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7447 u80 80),(R u65 Z34 65)⟩,⟨Z1127,Z5064,Z1127,Z1127⟩,⟨(R u42 Z2138 42),(R Z5655 u103 103),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2905,Z6634,Z2905,Z2905⟩⟩,⟨⟨(R Z303 u15 15),Z4181,Z7562,(R Z303 u15 15)⟩,⟨Z1358,Z5189,Z1358,Z1358⟩,⟨Z2346,Z5837,Z2346,Z2346⟩,⟨(R u124 Z3095 124),Z6812,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4350 u91 91),Z7756,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1706,(R (R (R Z5316 u90 90) u91 91) u103 103),Z1706,Z1706⟩,⟨Z2598,Z6193,Z2598,Z2598⟩,⟨Z3373,Z7023,Z3373,Z3373⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4538 u103 103),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1935,(R (R Z5455 u91 91) u103 103),Z1935,Z1935⟩,⟨(R u117 Z2745 117),Z6423,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3596,(R Z7226 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R Z7472 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R Z5090 u91 91),Z1158,Z1158⟩,⟨Z2206,Z5700,Z2206,Z2206⟩,⟨(R u57 Z2928 57),(R Z6670 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4212 u103 103),Z7606,(R u4 Z353 4)⟩,⟨Z1499,(R Z5217 u91 91),Z1499,Z1499⟩,⟨(R u78 Z2394 78),(R Z5970 u80 80),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3180 u64 64),Z6871,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4386,(R Z7781 u64 64),(R u78 Z686 78)⟩,⟨Z1788,(R Z5354 u90 90),Z1788,Z1788⟩,⟨Z2645,Z6270,Z2645,Z2645⟩,⟨Z3427,(R Z7077 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z4616,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1965,(R Z5486 u91 91),Z1965,Z1965⟩,⟨(R u53 Z2762 53),Z6469,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3672,(R Z7286 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,Z7492,(R u68 Z167 68)⟩,⟨Z1189,Z5113,Z1189,Z1189⟩,⟨Z2233,(R Z5739 u103 103),Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z6712 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4258 u90 90),Z7657,(R u65 Z422 65)⟩,⟨Z1564,Z5254,Z1564,Z1564⟩,⟨(R u79 Z2446 79),(R Z6028 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3237,(R Z6916 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z746 79),Z4417,(R Z7807 u64 64),(R u79 Z746 79)⟩,⟨(R u4 Z1831 4),(R Z5389 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),(R Z6330 u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3495,(R Z7136 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u117 Z1053 117),Z4673,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1999,Z5527,Z1999,Z1999⟩,⟨(R u53 Z2810 53),Z6542,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3715,(R Z7361 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7417 u80 80),(R u65 Z22 65)⟩,⟨Z1101,Z4716,Z1101,Z1101⟩,⟨(R Z2082 u112 112),Z5565,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2882,Z6594,Z2882,Z2882⟩⟩,⟨⟨(R Z249 u14 14),Z4158,Z7533,(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),Z5167,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z5812,Z2318,Z2318⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6787 u80 80),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4322 u91 91),Z7739,(R u4 Z551 4)⟩,⟨(R u96 (R u92 Z1645 92) 96),Z5298,(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6146,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R Z7839 u64 64),(R u65 Z854 65)⟩,⟨(R u53 Z1888 53),(R Z5426 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2732 53),Z6379,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3566,Z7185,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3809,(R (R Z7452 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1132,Z5071,Z1132,Z1132⟩,⟨(R u42 Z2149 42),(R Z5662 u103 103),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z2909,(R Z6652 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z321 79),Z4186,Z7572,(R u79 Z321 79)⟩,⟨Z1447,(R Z5199 u90 90),Z1447,Z1447⟩,⟨(R u48 Z2350 48),Z5858,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u124 Z3099 124),Z6826,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4355 u91 91),Z7760,(R u78 Z631 78)⟩,⟨Z1735,(R (R Z5323 u90 90) u91 91),Z1735,Z1735⟩,⟨Z2607,Z6214,Z2607,Z2607⟩,⟨Z3384,Z7031,Z3384,Z3384⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4548 u103 103),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1945,(R (R Z5460 u91 91) u103 103),Z1945,Z1945⟩,⟨(R u117 Z2750 117),Z6434,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3621,(R Z7256 u64 64),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,(R Z7476 u80 80),(R u4 Z144 4)⟩,⟨Z1167,(R Z5096 u91 91),Z1167,Z1167⟩,⟨Z2215,Z5707,Z2215,Z2215⟩,⟨(R u121 Z2932 121),Z6680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4230,(R Z7622 u64 64),(R u68 Z372 68)⟩,⟨Z1509,Z5223,Z1509,Z1509⟩,⟨(R u48 Z2403 48),Z5989,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3205,(R Z6877 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z696 78),Z4399,Z7788,(R u78 Z696 78)⟩,⟨Z1799,(R Z5359 u90 90),Z1799,Z1799⟩,⟨Z2659,(R Z6294 u80 80),Z2659,Z2659⟩,⟨Z3443,Z7085,Z3443,Z3443⟩⟩,⟨⟨(R u4 Z976 4),Z4629,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z5497 u91 91),Z1971,Z1971⟩,⟨(R u117 Z2782 117),Z6478,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3680,Z7290,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3931 u103 103),Z7499,(R u1 Z176 1)⟩,⟨(R Z1203 u32 32),Z5130,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2239,(R Z5745 u103 103),Z2239,Z2239⟩,⟨(R u57 Z2953 57),Z6725,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4278 u90 90),Z7670,(R u65 Z430 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5260 u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u48 Z2458 48),Z6066,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3260,(R Z6940 u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u79 Z750 79),(R Z4470 u103 103),(R Z7814 u64 64),(R u79 Z750 79)⟩,⟨(R u4 Z1837 4),(R Z5395 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2694 124),(R Z6340 u80 80),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨(R u117 Z1062 117),Z4679,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R Z5533 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z6550,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3722,Z7380,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7391 u64 64),(R u1 Z5 1)⟩,⟨Z1070,Z4692,Z1070,Z1070⟩,⟨(R u48 Z2044 48),(R Z5540 u103 103),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2836 117),Z6560,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z192 1),Z4122,Z7507,(R u1 Z192 1)⟩,⟨(R u96 Z1216 96),(R Z5140 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u48 Z2247 48),Z5790,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6742,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4293 u90 90),(R Z7677 u64 64),(R u42 Z456 42)⟩,⟨(R u96 Z1588 96),Z5277,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u48 Z2467 48),(R Z6098 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u96 Z3294 96),Z6957,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4491,Z7824,(R (R u79 Z755 79) u80 80)⟩,⟨(R u68 Z1854 68),(R Z5408 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2706 124),Z6351,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3534,(R Z7157 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7424 u80 80),(R u65 Z27 65)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5577,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,Z6610,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z263 78),Z4169,(R Z7545 u64 64),(R u78 Z263 78)⟩,⟨Z1305,Z5179,Z1305,Z1305⟩,⟨Z2323,Z5826,Z2323,Z2323⟩,⟨(R u124 (R u92 Z3085 92) 124),Z6798,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z599,(R Z4334 u91 91),Z7745,Z599⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6166 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨Z875,(R Z4520 u103 103),(R Z7847 u64 64),Z875⟩,⟨(R u117 Z1914 117),(R Z5445 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R Z6400 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3575,(R Z7199 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R Z7461 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1141,(R Z5079 u90 90),Z1141,Z1141⟩,⟨(R u42 Z2159 42),Z5683,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2917 57),Z6658,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4195 u91 91),Z7589,(R u4 Z340 4)⟩,⟨Z1471,(R Z5207 u90 90),Z1471,Z1471⟩,⟨(R u48 (R u42 Z2359 42) 48),Z5868,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6845,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4367 u91 91),Z7766,(R u79 Z637 79)⟩,⟨(R Z1762 u106 106),(R Z5332 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6232 u64 64),Z2613,Z2613⟩,⟨Z3412,Z7047,Z3412,Z3412⟩⟩,⟨⟨Z935,Z4592,Z935,Z935⟩,⟨Z1952,(R Z5476 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2755 53),(R Z6448 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3641,Z7269,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3877,(R Z7483 u80 80),(R u4 Z153 4)⟩,⟨Z1178,Z5103,Z1178,Z1178⟩,⟨Z2221,(R Z5723 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2937 121),(R Z6688 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4240,Z7643,(R u1 Z389 1)⟩,⟨(R u78 Z1534 78),Z5230,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2412,Z6002,Z2412,Z2412⟩,⟨Z3211,Z6895,Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4404,(R Z7796 u64 64),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1816 u103 103),(R (R Z5369 u90 90) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2665,(R Z6314 u80 80),Z2665,Z2665⟩,⟨Z3472,Z7112,Z3472,Z3472⟩⟩,⟨⟨Z1023,Z4642,Z1023,Z1023⟩,⟨Z1976,(R Z5504 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R Z6491 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3690,(R Z7305 u80 80),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7399 u80 80),(R u1 Z12 1)⟩,⟨Z1087,Z4701,Z1087,Z1087⟩,⟨Z2068,Z5555,Z2068,Z2068⟩,⟨(R Z2857 u103 103),(R Z6566 u64 64),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4130 u91 91),Z7523,(R u65 Z207 65)⟩,⟨(R u96 Z1223 96),(R Z5147 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u124 Z2276 124),Z5795,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3011 57),Z6761,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4306 u90 90),(R Z7681 u64 64),(R Z514 u15 15)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5283,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R u48 Z2476 48),Z6114,(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨(R u124 Z3301 124),Z6969,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4496,(R Z7831 u64 64),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5414 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),Z6364,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3545,Z7164,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7431 u80 80),(R u65 Z31 65)⟩,⟨Z1124,Z5059,Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z5583,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,(R Z6626 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z277,Z4174,(R Z7556 u64 64),Z277⟩,⟨(R Z1312 u28 28),Z5185,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z6805 u64 64),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4340 u91 91),(R Z7753 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z6178,Z2581,Z2581⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩,⟨⟨Z887,(R Z4532 u103 103),(R Z7852 u64 64),Z887⟩,⟨Z1929,(R Z5450 u91 91),Z1929,Z1929⟩,⟨(R u117 Z2742 117),Z6414,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3593,Z7212,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R Z7466 u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1153,(R Z5086 u90 90),Z1153,Z1153⟩,⟨Z2195,Z5696,Z2195,Z2195⟩,⟨(R u57 Z2922 57),Z6664,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4200,Z7601,(R u4 Z347 4)⟩,⟨Z1496,(R Z5213 u91 91),Z1496,Z1496⟩,⟨Z2382,Z5958,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6863,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4378 u103 103),(R Z7775 u64 64),(R u78 Z683 78)⟩,⟨Z1770,(R Z5338 u90 90),Z1770,Z1770⟩,⟨Z2634,Z6253,Z2634,Z2634⟩,⟨Z3422,(R Z7067 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z956,Z4608,Z956,Z956⟩,⟨Z1962,(R Z5482 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6458,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3647,Z7280,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R (R Z7487 u64 64) u80 80),(R u68 Z160 68)⟩,⟨Z1182,Z5109,Z1182,Z1182⟩,⟨Z2226,(R Z5728 u103 103),Z2226,Z2226⟩,⟨(R u121 Z2941 121),(R Z6706 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4251,Z7650,(R u65 Z415 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5247 u103 103),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2439,Z6022,Z2439,Z2439⟩,⟨(R Z3233 u64 64),Z6910,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4413,Z7804,(R u79 Z743 79)⟩,⟨(R u4 Z1825 4),(R Z5385 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,(R Z6326 u80 80),Z2672,Z2672⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨(R u53 Z1038 53),Z4646,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z5523,Z1990,Z1990⟩,⟨(R u53 Z2807 53),Z6537,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3710,Z7333,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7409 u80 80),(R u1 Z18 1)⟩,⟨Z1097,Z4706,Z1097,Z1097⟩,⟨(R Z2079 u103 103),Z5561,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2878,Z6578,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z214 65),Z4143,Z7528,(R u65 Z214 65)⟩,⟨Z1235,Z5163,Z1235,Z1235⟩,⟨Z2302,Z5807,Z2302,Z2302⟩,⟨(R u57 Z3015 57),(R Z6778 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4314 u91 91),Z7733,(R u79 Z532 79)⟩,⟨(R u96 (R u92 Z1639 92) 96),Z5288,(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩,⟨Z2507,Z6140,Z2507,Z2507⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z845 65),Z4506,(R Z7836 u64 64),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R Z5422 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6374,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3550,Z7170,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R Z7448 u80 80),Z35⟩,⟨Z1128,Z5065,Z1128,Z1128⟩,⟨(R u42 Z2141 42),(R Z5657 u103 103),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2906,Z6638,Z2906,Z2906⟩⟩,⟨⟨(R Z306 u15 15),Z4182,(R Z7563 u64 64),(R Z306 u15 15)⟩,⟨Z1359,Z5192,Z1359,Z1359⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z6817 u64 64),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4352 u91 91),Z7757,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1712,(R (R Z5318 u90 90) u91 91),Z1712,Z1712⟩,⟨Z2599,Z6202,Z2599,Z2599⟩,⟨Z3375,(R Z7026 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z913 u84 84),(R Z4539 u103 103),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R (R Z5456 u91 91) u103 103),Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z6425,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3611,Z7235,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R (R Z7473 u64 64) u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,(R (R Z5091 u91 91) u103 103),Z1161,Z1161⟩,⟨Z2207,Z5701,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z6672 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4220,(R Z7617 u64 64),(R u68 Z361 68)⟩,⟨Z1500,(R Z5218 u91 91),Z1500,Z1500⟩,⟨(R (R Z2395 u106 106) u112 112),Z5974,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3181 u64 64),(R Z6873 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4388,Z7784,(R u78 Z687 78)⟩,⟨Z1789,(R Z5355 u90 90),Z1789,Z1789⟩,⟨Z2648,Z6274,Z2648,Z2648⟩,⟨Z3428,(R Z7079 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z4620,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1966,(R Z5487 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z6470,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3674,Z7287,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3885,Z7493,(R u68 Z170 68)⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨Z2236,(R Z5741 u103 103),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z6716 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u90 90),(R Z7659 u64 64),(R u65 Z424 65)⟩,⟨Z1566,Z5256,Z1566,Z1566⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6042 u80 80),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3247,(R Z6931 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u79 Z747 79),Z4418,Z7809,(R u79 Z747 79)⟩,⟨(R u4 Z1833 4),(R Z5391 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),(R Z6332 u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3498,Z7137,Z3498,Z3498⟩⟩,⟨⟨(R u117 Z1056 117),Z4674,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2000,Z5528,Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6545,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3718,Z7367,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7418 u80 80),(R u65 Z23 65)⟩,⟨Z1102,Z4718,Z1102,Z1102⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨(R Z2883 u64 64),(R Z6598 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4160,Z7536,(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),Z5168,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2319,Z5813,Z2319,Z2319⟩,⟨(R u121 Z3036 121),(R Z6789 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4325 u91 91) u103 103),(R Z7740 u64 64),(R u4 Z555 4)⟩,⟨(R u96 Z1647 96),Z5299,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6150,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z7000 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z859,Z4511,(R Z7841 u64 64),Z859⟩,⟨(R u53 Z1891 53),(R Z5427 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2733 53),Z6382,(R u53 Z2733 53),(R u53 Z2733 53)⟩,⟨Z3568,(R Z7187 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R Z7456 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,Z5072,Z1134,Z1134⟩,⟨(R u42 Z2151 42),Z5672,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2910,Z6653,Z2910,Z2910⟩⟩,⟨⟨(R Z330 u103 103),Z4187,Z7573,(R Z330 u103 103)⟩,⟨Z1450,(R Z5200 u90 90),Z1450,Z1450⟩,⟨(R u48 Z2351 48),Z5859,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3105,(R Z6828 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z632 78),(R Z4356 u91 91),Z7761,(R u78 Z632 78)⟩,⟨Z1744,(R (R Z5325 u90 90) u91 91),Z1744,Z1744⟩,⟨Z2608,Z6222,Z2608,Z2608⟩,⟨Z3385,(R Z7033 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z917,(R Z4549 u103 103),Z917,Z917⟩,⟨Z1946,(R (R Z5462 u91 91) u103 103),Z1946,Z1946⟩,⟨(R u117 Z2751 117),Z6438,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3632,Z7259,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,(R (R Z7478 u64 64) u80 80),(R u4 Z145 4)⟩,⟨Z1172,(R Z5097 u91 91),Z1172,Z1172⟩,⟨Z2216,(R Z5717 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z6682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4233,(R Z7626 u64 64),(R u68 Z373 68)⟩,⟨Z1518,(R Z5224 u103 103),Z1518,Z1518⟩,⟨(R u48 Z2404 48),Z5990,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3206,Z6878,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z697 78),Z4400,(R Z7790 u64 64),(R u78 Z697 78)⟩,⟨Z1805,(R Z5361 u90 90),Z1805,Z1805⟩,⟨Z2660,(R Z6298 u80 80),Z2660,Z2660⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩,⟨⟨(R u4 Z980 4),Z4632,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z5498 u91 91),Z1972,Z1972⟩,⟨(R u117 Z2783 117),Z6482,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3682,(R Z7291 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3938,(R Z7500 u64 64),(R u1 Z180 1)⟩,⟨(R Z1207 u32 32),Z5132,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,(R Z5746 u103 103),Z2240,Z2240⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6730 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4282 u90 90),(R Z7672 u64 64),(R u65 Z431 65)⟩,⟨(R u96 Z1581 96),(R Z5263 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u48 Z2459 48),Z6070,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3261,(R Z6941 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z751 79),(R Z4472 u103 103),(R Z7817 u64 64),(R u79 Z751 79)⟩,⟨(R u4 Z1838 4),(R Z5396 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2697 124),(R Z6342 u80 80),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3505,Z7149,Z3505,Z3505⟩⟩,⟨⟨(R u117 Z1064 117),Z4680,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u48 Z2032 48),(R Z5534 u103 103),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2821 53),Z6553,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3733,(R Z7382 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R Z7394 u64 64),(R u1 Z8 1)⟩,⟨Z1076,Z4693,Z1076,Z1076⟩,⟨(R u48 Z2047 48),(R Z5541 u103 103),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2843 117),Z6561,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4123,Z7509,(R u1 Z193 1)⟩,⟨(R u96 Z1217 96),(R Z5142 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2249 48),Z5791,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 Z2977 121),Z6744,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4294 u90 90),Z7678,(R Z461 u14 14)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5279,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u48 Z2469 48),(R Z6100 u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u124 Z3295 124),(R Z6958 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4492,(R Z7826 u64 64),(R (R u79 Z756 79) u80 80)⟩,⟨(R u68 Z1857 68),(R Z5410 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2709 124),Z6354,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3538,Z7159,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7428 u80 80),(R u65 Z28 65)⟩,⟨Z1116,Z4731,Z1116,Z1116⟩,⟨(R u121 Z2121 121),Z5579,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2897,Z6614,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z268 78),Z4170,Z7546,(R u78 Z268 78)⟩,⟨Z1308,Z5181,Z1308,Z1308⟩,⟨Z2325,Z5827,Z2325,Z2325⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6800,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z618,(R Z4336 u91 91),(R Z7747 u64 64),Z618⟩,⟨Z1680,Z5306,Z1680,Z1680⟩,⟨Z2560,(R Z6168 u64 64),Z2560,Z2560⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩,⟨⟨Z879,(R Z4522 u103 103),(R Z7848 u64 64),Z879⟩,⟨(R u117 Z1917 117),(R Z5446 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z6402,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3577,(R (R Z7201 u64 64) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7462 u80 80),Z88⟩,⟨Z1143,(R Z5080 u90 90),Z1143,Z1143⟩,⟨(R u42 Z2161 42),Z5685,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z2918 57),Z6660,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4196 u91 91),Z7594,(R u4 Z341 4)⟩,⟨Z1472,(R Z5208 u91 91),Z1472,Z1472⟩,⟨(R u48 (R u42 Z2360 42) 48),Z5871,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6847 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4368 u91 91),(R Z7767 u64 64),(R u79 Z638 79)⟩,⟨(R Z1763 u106 106),(R Z5334 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2621,(R Z6234 u80 80),Z2621,Z2621⟩,⟨Z3413,Z7048,Z3413,Z3413⟩⟩,⟨⟨Z938,Z4600,Z938,Z938⟩,⟨Z1954,(R Z5477 u91 91),Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z6453,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3878,(R Z7484 u80 80),(R u4 Z154 4)⟩,⟨Z1179,(R Z5104 u103 103),Z1179,Z1179⟩,⟨Z2222,(R Z5724 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6690,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4246,Z7646,(R u1 Z392 1)⟩,⟨(R u78 Z1536 78),Z5231,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2413,Z6006,Z2413,Z2413⟩,⟨Z3229,Z6898,Z3229,Z3229⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4406,Z7797,(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5371 u90 90) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2666,(R Z6318 u80 80),Z2666,Z2666⟩,⟨Z3477,Z7113,Z3477,Z3477⟩⟩,⟨⟨(R u53 Z1027 53),Z4643,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,(R Z5505 u91 91),Z1982,Z1982⟩,⟨(R u117 Z2788 117),(R Z6492 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3691,(R (R Z7306 u64 64) u80 80),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R Z7405 u80 80),(R u1 Z13 1)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z2072,Z5557,Z2072,Z2072⟩,⟨Z2859,(R Z6568 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z208 65),Z4134,Z7525,(R u65 Z208 65)⟩,⟨Z1224,Z5157,Z1224,Z1224⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5802,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u57 Z3012 57),(R Z6763 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4309 u90 90),Z7682,(R Z515 u15 15)⟩,⟨(R u96 Z1634 96),Z5284,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R u48 Z2477 48) u64 64),Z6118,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨(R u124 (R u96 Z3303 96) 124),(R Z6970 u64 64),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z833,Z4498,(R Z7832 u64 64),Z833⟩,⟨(R u68 Z1863 68),(R Z5417 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z6366,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3546,(R Z7166 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R (R Z7433 u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z1125,Z5061,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2902,(R Z6628 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z281,Z4175,Z7558,Z281⟩,⟨Z1313,Z5186,Z1313,Z1313⟩,⟨Z2344,Z5833,Z2344,Z2344⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6808,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4346 u91 91),Z7754,(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z5313 u90 90) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z6182,Z2582,Z2582⟩,⟨Z3359,(R Z7021 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z4533 u103 103),Z888,Z888⟩,⟨Z1931,(R Z5452 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2743 117),Z6418,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3594,Z7221,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3839,(R (R Z7467 u64 64) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1155,(R Z5087 u90 90),Z1155,Z1155⟩,⟨Z2196,Z5697,Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z6666,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4206,Z7602,(R u4 Z351 4)⟩,⟨Z1497,(R Z5214 u91 91),Z1497,Z1497⟩,⟨(R u78 Z2383 78),Z5962,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3158,Z6866,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z684 78),(R Z4379 u103 103),Z7776,(R u78 Z684 78)⟩,⟨Z1782,(R Z5339 u90 90),Z1782,Z1782⟩,⟨Z2635,Z6254,Z2635,Z2635⟩,⟨Z3424,(R Z7070 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4613,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1963,(R Z5483 u91 91),Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6460,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3651,(R Z7282 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R (R Z7488 u64 64) u80 80),(R u68 Z163 68)⟩,⟨Z1183,Z5110,Z1183,Z1183⟩,⟨Z2228,(R Z5730 u103 103),Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z6708 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R Z7651 u64 64),(R u65 Z418 65)⟩,⟨(R u78 Z1546 78),Z5249,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u79 Z2440 79),(R Z6025 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3234 u64 64),Z6911,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4414,Z7805,(R u79 Z744 79)⟩,⟨(R u4 Z1827 4),(R Z5386 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,(R Z6328 u80 80),Z2678,Z2678⟩,⟨Z3491,Z7132,Z3491,Z3491⟩⟩,⟨⟨(R u53 Z1041 53),Z4647,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,Z5524,Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6538,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3712,Z7340,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R (R Z7410 u64 64) u80 80),(R u65 Z20 65)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨(R (R Z2080 u103 103) u112 112),Z5562,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R Z2880 u64 64),Z6582,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z225,(R Z4146 u103 103),(R Z7530 u64 64),Z225⟩,⟨(R u57 Z1239 57),Z5164,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z5809,Z2313,Z2313⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6779 u80 80),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4315 u91 91),Z7735,(R (R Z543 u76 76) u91 91)⟩,⟨(R u96 Z1641 96),Z5290,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6142,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3319,(R Z6981 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),Z4508,Z7837,(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R Z5423 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),Z6377,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3551,(R Z7171 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R Z7449 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨(R u42 Z2145 42),(R Z5659 u103 103),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2907,Z6646,Z2907,Z2907⟩⟩,⟨⟨Z310,Z4183,(R Z7565 u64 64),Z310⟩,⟨(R Z1363 u28 28),(R Z5194 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z5855,Z2348,Z2348⟩,⟨(R u124 (R u92 Z3097 92) 124),Z6823,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4353 u91 91),(R Z7758 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u42 Z1720 42),(R (R Z5319 u90 90) u91 91),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2601,Z6206,Z2601,Z2601⟩,⟨Z3380,Z7028,Z3380,Z3380⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4540 u103 103),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1939,(R (R Z5458 u91 91) u103 103),Z1939,Z1939⟩,⟨(R u117 Z2748 117),Z6426,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3613,(R Z7237 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R Z7474 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z5093 u91 91),Z1163,Z1163⟩,⟨Z2210,Z5703,Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z6674,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4222,Z7618,(R u68 Z366 68)⟩,⟨Z1505,(R Z5220 u91 91),Z1505,Z1505⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨(R Z3182 u64 64),Z6874,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4392,(R Z7786 u64 64),(R u78 Z688 78)⟩,⟨Z1790,(R Z5357 u90 90),Z1790,Z1790⟩,⟨Z2649,Z6286,Z2649,Z2649⟩,⟨Z3430,(R (R Z7081 u64 64) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z969 u91 91),Z4626,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1968,(R Z5494 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2780 117),Z6471,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3675,Z7288,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),Z3886,Z7494,(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨Z1195,(R Z5127 u103 103),Z1195,Z1195⟩,⟨Z2237,(R Z5742 u103 103),Z2237,Z2237⟩,⟨(R u57 Z2951 57),Z6719,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4270 u90 90) u103 103),Z7661,(R u65 Z427 65)⟩,⟨Z1568,Z5257,Z1568,Z1568⟩,⟨(R u48 Z2455 48),Z6054,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3258,(R Z6933 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u79 Z748 79),Z4419,(R Z7811 u64 64),(R u79 Z748 79)⟩,⟨(R u4 Z1834 4),(R Z5392 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2692 u60 60),(R Z6334 u80 80),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R u117 Z1058 117),Z4676,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2001,Z5530,Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z6546,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3719,(R Z7369 u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R Z7420 u80 80),(R u65 Z24 65)⟩,⟨Z1105,Z4719,Z1105,Z1105⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5573,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2884 u64 64),(R Z6600 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z251,Z4166,(R Z7538 u64 64),Z251⟩,⟨(R u121 Z1280 121),Z5170,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z5816,Z2320,Z2320⟩,⟨(R u121 Z3037 121),(R Z6790 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4326 u91 91) u103 103),Z7742,(R u4 Z557 4)⟩,⟨(R u96 (R u92 Z1650 92) 96),Z5301,(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6154,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3335,Z7005,Z3335,Z3335⟩⟩,⟨⟨Z864,Z4512,(R Z7842 u64 64),Z864⟩,⟨(R u117 Z1903 117),(R Z5429 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6386,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3569,(R Z7190 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R Z7457 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R (R Z5073 u90 90) u91 91),Z1135,Z1135⟩,⟨(R u42 Z2154 42),Z5676,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2911,Z6654,Z2911,Z2911⟩⟩,⟨⟨Z334,Z4188,Z7574,Z334⟩,⟨Z1461,(R Z5202 u90 90),Z1461,Z1461⟩,⟨(R u42 Z2353 42),Z5862,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6839,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4362 u91 91),(R Z7762 u64 64),(R u78 Z633 78)⟩,⟨Z1750,(R (R Z5326 u90 90) u91 91),Z1750,Z1750⟩,⟨Z2609,Z6224,Z2609,Z2609⟩,⟨Z3386,(R Z7035 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z922,(R Z4550 u103 103),Z922,Z922⟩,⟨Z1948,(R (R Z5463 u91 91) u103 103),Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z6442,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3874,(R Z7479 u80 80),(R u4 Z146 4)⟩,⟨Z1174,(R Z5098 u91 91),Z1174,Z1174⟩,⟨Z2217,(R Z5719 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2934 121),(R Z6685 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4234,(R Z7629 u64 64),(R u68 Z379 68)⟩,⟨(R u96 Z1528 96),Z5226,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2406 48),Z5994,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3207,(R Z6880 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z698 78),Z4401,Z7791,(R u78 Z698 78)⟩,⟨(R Z1813 u103 103),(R Z5362 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2661,(R Z6302 u80 80),Z2661,Z2661⟩,⟨Z3469,Z7092,Z3469,Z3469⟩⟩,⟨⟨(R u4 Z982 4),Z4634,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z5499 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6486,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3683,(R Z7292 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3958,Z7502,(R u1 Z181 1)⟩,⟨(R Z1208 u32 32),Z5134,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,(R Z5748 u103 103),Z2241,Z2241⟩,⟨(R u57 Z2955 57),(R Z6733 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),Z7673,Z436⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5264 u103 103),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u48 Z2461 48),Z6077,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3263,(R (R Z6945 u64 64) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4482,Z7819,(R (R u79 Z752 79) u80 80)⟩,⟨(R u68 Z1848 68),(R Z5404 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,(R (R Z6346 u64 64) u80 80),Z2698,Z2698⟩,⟨Z3527,(R Z7151 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z5536 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2822 53),Z6554,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3735,Z7385,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7397 u64 64),(R u1 Z9 1)⟩,⟨Z1079,Z4694,Z1079,Z1079⟩,⟨(R u48 Z2050 48),Z5551,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2845 117),Z6562,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4124,(R Z7511 u64 64),(R u65 Z202 65)⟩,⟨Z1218,(R Z5144 u103 103),Z1218,Z1218⟩,⟨(R u48 (R u42 Z2253 42) 48),Z5792,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨Z2999,Z6745,Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4296 u90 90),Z7679,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u79 Z1593 79),Z5280,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u48 Z2472 48),Z6102,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z6965,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨(R u79 Z757 79),Z4493,Z7827,(R u79 Z757 79)⟩,⟨(R u68 Z1859 68),(R Z5411 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u84 84),Z6361,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3539,Z7160,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7429 u80 80),(R u65 Z29 65)⟩,⟨Z1118,Z4732,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z5580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,Z6618,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z269 78),Z4171,Z7549,(R u78 Z269 78)⟩,⟨(R Z1310 u28 28),Z5182,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2332,Z5828,Z2332,Z2332⟩,⟨(R u124 (R u92 Z3088 92) 124),Z6801,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩,⟨⟨Z619,(R Z4338 u91 91),Z7748,Z619⟩,⟨(R u65 Z1689 65),Z5308,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6170,Z2573,Z2573⟩,⟨Z3353,Z7013,Z3353,Z3353⟩⟩,⟨⟨Z882,(R Z4524 u103 103),(R Z7850 u64 64),Z882⟩,⟨Z1924,(R Z5448 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6409,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R Z7464 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,(R Z5082 u90 90),Z1146,Z1146⟩,⟨(R u42 Z2162 42),Z5686,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z2920 57),Z6661,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4198,(R Z7596 u64 64),(R u4 Z345 4)⟩,⟨Z1473,(R Z5210 u91 91),Z1473,Z1473⟩,⟨(R u48 Z2362 48),Z5914,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6853,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4374,(R Z7768 u64 64),(R u79 Z640 79)⟩,⟨(R Z1764 u106 106),(R Z5335 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2622,Z6238,Z2622,Z2622⟩,⟨Z3417,Z7050,Z3417,Z3417⟩⟩,⟨⟨Z940,Z4601,Z940,Z940⟩,⟨Z1959,(R Z5479 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2757 53),Z6454,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3644,(R Z7277 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R (R Z7485 u64 64) u80 80),(R u4 Z158 4)⟩,⟨Z1180,Z5106,Z1180,Z1180⟩,⟨Z2223,(R Z5726 u103 103),Z2223,Z2223⟩,⟨(R u121 Z2939 121),(R Z6698 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,Z7647,(R u1 Z398 1)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5233,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2415,Z6010,Z2415,Z2415⟩,⟨Z3230,Z6899,Z3230,Z3230⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4407,Z7800,(R (R u78 Z704 78) u80 80)⟩,⟨Z1818,(R (R Z5372 u90 90) u103 103),Z1818,Z1818⟩,⟨Z2667,(R Z6322 u80 80),Z2667,Z2667⟩,⟨Z3483,(R Z7117 u64 64),Z3483,Z3483⟩⟩,⟨⟨(R u53 Z1030 53),Z4644,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1984,(R Z5508 u91 91),Z1984,Z1984⟩,⟨(R u117 Z2789 117),Z6533,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3696,Z7317,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R Z7407 u80 80),(R u1 Z14 1)⟩,⟨Z1090,Z4704,Z1090,Z1090⟩,⟨(R (R Z2077 u103 103) u112 112),Z5558,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2865,Z6570,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z212 65),Z4136,Z7526,(R u65 Z212 65)⟩,⟨(R u96 Z1228 96),Z5159,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨(R u57 Z3013 57),Z6773,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z517,(R Z4310 u90 90),(R Z7684 u64 64),Z517⟩,⟨(R u96 Z1636 96),Z5286,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6129,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨(R u96 Z3305 96),Z6976,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u65 Z840 65),Z4499,Z7833,(R u65 Z840 65)⟩,⟨(R u68 Z1864 68),(R Z5419 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3547,Z7167,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7444 u80 80),(R u65 Z33 65)⟩,⟨Z1126,(R Z5062 u103 103),Z1126,Z1126⟩,⟨(R Z2131 u106 106),(R Z5654 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,Z6630,Z2904,Z2904⟩⟩,⟨⟨(R Z302 u15 15),Z4176,(R Z7560 u64 64),(R Z302 u15 15)⟩,⟨(R Z1314 u28 28),Z5188,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2345,Z5834,Z2345,Z2345⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6809,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4349 u91 91),Z7755,(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z5315 u90 90) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6186,Z2585,Z2585⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨Z897,(R Z4536 u103 103),Z897,Z897⟩,⟨Z1933,(R Z5453 u91 91),Z1933,Z1933⟩,⟨(R u117 Z2744 117),Z6422,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3595,Z7224,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R Z7471 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1156,(R Z5088 u91 91),Z1156,Z1156⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u57 Z2927 57),(R Z6669 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4210 u103 103),(R Z7604 u64 64),(R u4 Z352 4)⟩,⟨Z1498,(R Z5216 u91 91),Z1498,Z1498⟩,⟨(R u78 Z2384 78),Z5966,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3179 u64 64),(R Z6868 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4380 u103 103),Z7779,(R u78 Z685 78)⟩,⟨Z1787,(R (R Z5352 u90 90) u103 103),Z1787,Z1787⟩,⟨Z2639,Z6262,Z2639,Z2639⟩,⟨Z3425,(R Z7076 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z966 u84 84),Z4615,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1964,(R Z5484 u91 91),Z1964,Z1964⟩,⟨(R u53 Z2761 53),Z6462,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3671,Z7283,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,Z7491,(R u68 Z164 68)⟩,⟨Z1186,Z5111,Z1186,Z1186⟩,⟨Z2232,(R Z5731 u103 103),Z2232,Z2232⟩,⟨(R u121 Z2943 121),(R Z6710 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4254 u90 90) u91 91),Z7656,(R u65 Z421 65)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u79 Z2443 79),(R Z6026 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3235 u64 64),Z6914,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4416,Z7806,(R u79 Z745 79)⟩,⟨(R u4 Z1828 4),(R Z5388 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6329 u80 80),Z2679,Z2679⟩,⟨Z3493,Z7133,Z3493,Z3493⟩⟩,⟨⟨(R u53 Z1043 53),Z4648,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,Z5526,Z1998,Z1998⟩,⟨(R u53 Z2809 53),Z6541,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3713,(R Z7342 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7411 u80 80),(R u65 Z21 65)⟩,⟨Z1100,Z4714,Z1100,Z1100⟩,⟨(R (R Z2081 u103 103) u112 112),Z5564,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R Z2881 u64 64),Z6586,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z228,Z4154,Z7531,Z228⟩,⟨(R u57 Z1242 57),Z5166,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,Z5810,Z2316,Z2316⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6781 u80 80),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4316 u91 91),Z7738,(R u4 Z548 4)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5291,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6145,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,Z6995,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z851 65),Z4509,Z7838,(R u65 Z851 65)⟩,⟨(R u53 Z1885 53),(R Z5425 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3563,(R Z7172 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3808,(R Z7450 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1130,Z5069,Z1130,Z1130⟩,⟨(R u42 Z2147 42),(R Z5661 u103 103),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2908,(R Z6650 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z315 79),Z4184,Z7569,(R u79 Z315 79)⟩,⟨Z1367,(R (R Z5197 u90 90) u103 103),Z1367,Z1367⟩,⟨(R u48 (R u42 Z2349 42) 48),Z5856,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6824,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4354 u91 91),Z7759,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u42 Z1729 42),(R (R Z5321 u90 90) u91 91),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2602,Z6210,Z2602,Z2602⟩,⟨Z3382,(R Z7030 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z915 u90 90),(R Z4546 u103 103),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1942,(R (R Z5459 u91 91) u103 103),Z1942,Z1942⟩,⟨(R u117 Z2749 117),Z6430,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3620,Z7254,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3866,(R Z7475 u80 80),(R u4 Z143 4)⟩,⟨Z1165,(R Z5094 u91 91),Z1165,Z1165⟩,⟨Z2212,Z5704,Z2212,Z2212⟩,⟨(R u121 Z2931 121),Z6678,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4224,Z7620,(R u68 Z367 68)⟩,⟨Z1507,(R Z5221 u91 91),Z1507,Z1507⟩,⟨(R u48 Z2402 48),Z5982,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3183,Z6875,Z3183,Z3183⟩⟩,⟨⟨(R u78 Z695 78),Z4398,Z7787,(R u78 Z695 78)⟩,⟨Z1793,(R Z5358 u90 90),Z1793,Z1793⟩,⟨Z2658,(R Z6290 u64 64),Z2658,Z2658⟩,⟨Z3441,Z7082,Z3441,Z3441⟩⟩,⟨⟨(R u4 Z973 4),Z4628,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R Z5495 u91 91),Z1970,Z1970⟩,⟨(R u117 Z2781 117),Z6474,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3677,(R Z7289 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z175,(R Z3915 u91 91),Z7495,Z175⟩,⟨Z1198,Z5129,Z1198,Z1198⟩,⟨Z2238,(R Z5743 u103 103),Z2238,Z2238⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6721,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4272 u90 90) u103 103),(R Z7666 u64 64),(R u65 Z428 65)⟩,⟨Z1571,(R Z5259 u103 103),Z1571,Z1571⟩,⟨(R u48 Z2456 48),Z6061,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3259,(R Z6934 u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z749 79),Z4420,Z7812,(R u79 Z749 79)⟩,⟨(R u4 Z1836 4),(R Z5393 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R Z6338 u80 80),Z2693,Z2693⟩,⟨Z3501,(R Z7144 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u117 Z1059 117),Z4678,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2003,Z5531,Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z6549,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3721,Z7377,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R Z7421 u80 80),(R u65 Z25 65)⟩,⟨Z1108,Z4720,Z1108,Z1108⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5575,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2885 u64 64),Z6602,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4167,Z7540,(R Z254 u14 14)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5171,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2321,Z5823,Z2321,Z2321⟩,⟨(R u121 Z3039 121),(R (R Z6792 u64 64) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4327 u91 91) u103 103),Z7743,(R u4 Z561 4)⟩,⟨(R u96 (R Z1656 u80 80) 96),Z5302,(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6158,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3337,Z7007,Z3337,Z3337⟩⟩,⟨⟨Z869,(R Z4518 u103 103),Z7843,Z869⟩,⟨(R u117 Z1905 117),(R Z5430 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3570,(R Z7196 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R Z7458 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,(R Z5076 u90 90),Z1137,Z1137⟩,⟨(R u42 Z2157 42),Z5678,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2914 57),Z6656,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4190 u90 90),(R Z7577 u64 64),(R u4 Z335 4)⟩,⟨Z1469,(R Z5204 u90 90),Z1469,Z1469⟩,⟨(R u42 Z2354 42),Z5864,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6842,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4364 u91 91),Z7763,(R u78 Z634 78)⟩,⟨(R Z1760 u106 106),(R Z5328 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,Z6226,Z2610,Z2610⟩,⟨Z3388,(R Z7036 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z926,(R Z4551 u103 103),Z926,Z926⟩,⟨Z1949,(R Z5473 u91 91),Z1949,Z1949⟩,⟨Z2753,(R Z6446 u64 64),Z2753,Z2753⟩,⟨Z3635,(R Z7264 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3875,(R Z7480 u80 80),(R u4 Z147 4)⟩,⟨Z1176,(R Z5100 u91 91),Z1176,Z1176⟩,⟨Z2219,(R Z5720 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R Z6686 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z384 u80 80),Z4236,(R Z7631 u64 64),(R Z384 u80 80)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5227,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2407 48),Z5998,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,(R Z6882 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4402,(R Z7793 u64 64),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5364 u90 90) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2662,(R Z6309 u80 80),Z2662,Z2662⟩,⟨Z3470,(R Z7094 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z986 4),Z4636,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R Z5501 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R Z6489 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3684,(R Z7295 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3959,Z7504,(R u1 Z186 1)⟩,⟨(R u96 Z1210 96),Z5136,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,(R Z5749 u103 103),Z2242,Z2242⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6736,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z440,(R Z4290 u90 90),Z7674,Z440⟩,⟨(R u96 Z1583 96),(R Z5266 u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2463 48),Z6078,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u124 Z3291 124),Z6946,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4484,Z7820,(R (R u79 Z753 79) u80 80)⟩,⟨(R u68 Z1851 68),(R Z5406 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2700 124),(R (R Z6348 u64 64) u80 80),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3530,Z7152,Z3530,Z3530⟩⟩,⟨⟨(R u117 Z1067 117),Z4688,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 Z2038 48),(R Z5537 u103 103),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2833 117),Z6557,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3737,(R Z7387 u64 64),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34603 ok34603)
