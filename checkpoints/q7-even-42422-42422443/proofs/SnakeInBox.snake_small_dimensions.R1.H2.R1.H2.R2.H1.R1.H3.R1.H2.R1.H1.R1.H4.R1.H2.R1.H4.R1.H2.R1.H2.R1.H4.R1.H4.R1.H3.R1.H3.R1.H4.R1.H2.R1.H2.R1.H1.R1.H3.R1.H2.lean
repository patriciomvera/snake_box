import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 846753699786522636) (lf 90117)) (node (lf 52231030431771) (lf 105557411610631) (lf 972867685371478052) (lf 52231030431771)) (node (lf 1564735) (lf 9371810775139363586092) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1022398488803180558) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1384593) (lf 3457325) (lf 7969840194643703595022) (lf 1384593)) (node (lf 6641602578041397330052) (lf 864793387331960839) (lf 8191246182614638837816) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 138546787418158) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 1022438071759241238) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 5570207763) (lf 3359067) (lf 6051252714582900473878) (lf 5570207763)) (node (lf 26941189349391) (lf 1144030862645379156) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832771275) (lf 1135026961187029046) (lf 14832771275) (lf 14832771275)) (node (lf 893003) (lf 1130507971215212582) (lf 893003) (lf 893003))) (node (node (lf 50029859659795) (lf 105562176487429) (lf 7010609509406131847194) (lf 50029859659795)) (node (lf 35737953558581) (lf 9297996769550045495326) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 8043735292514105196622) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 1130512371275055172) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1204359) (lf 3260685) (lf 5903624714399380570126) (lf 1204359)) (node (lf 122606352326799) (lf 139647037456430) (lf 846767993437683750) (lf 122606352326799)) (node (lf 69823216705567) (lf 9371927868729675431980) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956382669815962) (lf 1130506870092955662) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 13624369291) (lf 3408183) (lf 6051207677487115059220) (lf 13624369291)) (node (lf 126455112851590) (lf 1144016568994218042) (lf 8560289152679581302844) (lf 126455112851590)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6241853473) (lf 1022408385615937568) (lf 6241853473) (lf 6241853473))) (node (node (lf 10182836929063844724740) (lf 3424613) (lf 7010510428015306260502) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 126452763508836) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784527) (lf 8486430117691059191866) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056395) (lf 124807320944688) (lf 2056395) (lf 2056395))) (node (node (lf 102815008776331) (lf 954849991481524254) (lf 8191093047033168429088) (lf 102815008776331)) (node (lf 34638710399003) (lf 9298113863140357341214) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510599237781) (lf 9298140914424935563348) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798647) (lf 1044959922079203408) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1220741) (lf 3211543) (lf 693632411162066958) (lf 1220741)) (node (lf 8191210140627843072142) (lf 1035926877187244037) (lf 7305766428382346068006) (lf 8191210140627843072142)) (node (lf 4362592317) (lf 105557411676206) (lf 4362592317) (lf 4362592317)) (node (lf 2072797) (lf 1130491477332590612) (lf 2072797) (lf 2072797))) (node (node (lf 81604190059559036492267526) (lf 3244349) (lf 6125057704176870785044) (lf 81604190059559036492267526)) (node (lf 12416524453) (lf 1035933476337795136) (lf 8191327260602071187536) (lf 12416524453)) (node (lf 5436416071) (lf 8043744285419708792884) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 1130522264463933472) (lf 1859747) (lf 1859747))) (node (node (lf 84023517438318590189256710) (lf 3391851) (lf 7674701301061115166742) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 1144052852877934716) (lf 31339638464533) (lf 31339638464533)) (node (lf 113813078204559) (lf 1144016568390025274) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958095) (lf 1022424879901212728) (lf 1958095) (lf 1958095))) (node (node (lf 10805747853) (lf 810742499852582956) (lf 8191183119025716002848) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 981879282806931500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 103367511432038939215151174) (lf 1144034160576069722) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 5534689831825006821388) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3293473) (lf 8191075022739054264334) (lf 204817)) (node (lf 11208532131) (lf 105562176487478) (lf 972880879511109680) (lf 11208532131)) (node (lf 4362477601) (lf 981890277923356718) (lf 4362477601) (lf 4362477601)) (node (lf 52232909873183) (lf 1044959918052671508) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 2214731789) (lf 3457359) (lf 7305766418486741418004) (lf 2214731789)) (node (lf 33538393350181) (lf 1135020364117164039) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564335817) (lf 1144016568389681206) (lf 14564335817) (lf 14564335817)) (node (lf 1071983720075411622) (lf 1022424878559035428) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5972893717) (lf 3375485) (lf 7231844337501482516506) (lf 5972893717)) (node (lf 6936804533563976614036) (lf 810734797969588254) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712273) (lf 9371900858127027437632) (lf 1712273) (lf 1712273)) (node (lf 811091) (lf 972880880249536572) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 1035922481221517356) (lf 8191291205416773091360) (lf 1302559)) (node (lf 12953559227) (lf 1135001672419295276) (lf 12953559227) (lf 12953559227)) (node (lf 972895731106496662) (lf 1022408384273760268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523800687) (lf 8191029985643268849676) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 8191201122429109239820) (lf 548871)) (node (lf 52231030431759) (lf 116557292929070) (lf 8117396144929766834212) (lf 52231030431759)) (node (lf 69823350956091) (lf 9298086849239174463532) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357895706) (lf 1022401787338113038) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1646761) (lf 3440943) (lf 7674701296663068655630) (lf 1646761)) (node (lf 810742502202318980) (lf 963872583899070522) (lf 7231979464182001549372) (lf 810742502202318980)) (node (lf 1613893) (lf 1144052852273938478) (lf 1613893) (lf 1613893)) (node (lf 6376104025) (lf 1022407285701640218) (lf 6376104025) (lf 6376104025))) (node (node (lf 10403094675) (lf 3490139) (lf 6936696430122569564182) (lf 10403094675)) (node (lf 61026184060943) (lf 1135024762902249558) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832771269) (lf 1135033558256894006) (lf 14832771269) (lf 14832771269)) (node (lf 909387) (lf 1022431475763118118) (lf 909387) (lf 909387))) (node (node (lf 10404368998033136959498) (lf 774706006386376734) (lf 8191210137324945391642) (lf 10404368998033136959498)) (node (lf 11511025036863824265240) (lf 7896071241543333707806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51133264076821) (lf 9298122896727891165262) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 1022439174357893188) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335435) (lf 3211535) (lf 6124994650483552600078) (lf 1335435)) (node (lf 122606218076311) (lf 837768495797583924) (lf 999890383049981990) (lf 122606218076311)) (node (lf 69823216607263) (lf 9298194935630231552044) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725718605909) (lf 1022425976594284558) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1206973497100812292) (lf 3522871) (lf 8191029990041315360788) (lf 1206973497100812292)) (node (lf 3288670247) (lf 954868679756480517) (lf 7969930293024530235454) (lf 3288670247)) (node (lf 118211393167559) (lf 8043645206227906461748) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 1022418281220735008) (lf 729169) (lf 729169))) (node (node (lf 12147925139) (lf 3359079) (lf 855766396733620246) (lf 12147925139)) (node (lf 3691405347) (lf 138547525812324) (lf 3691405347) (lf 3691405347)) (node (lf 100949364644900102929465358) (lf 954865382295502906) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389501029) (lf 138001997414448) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073868939) (lf 981871589245796382) (lf 7969741125347505913888) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 9371909846634584522782) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003002018649834406084) (lf 9298194957620464107604) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443449529) (lf 1022439175968505948) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 122887) (lf 3162395) (lf 7231817309306648477710) (lf 122887)) (node (lf 4362346527) (lf 1135006071070359604) (lf 8191246172719034187814) (lf 4362346527)) (node (lf 35738356162593) (lf 864793387331960878) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523604059) (lf 1022418280415428628) (lf 8523604059) (lf 8523604059))) (node (node (lf 113810124972175) (lf 3178821) (lf 6936723450620822208532) (lf 113810124972175)) (node (lf 1400875) (lf 1135012668274344000) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 9371927873127721943092) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076771388835266596) (lf 1130525562998865952) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 711652314142883974) (lf 3285391) (lf 8191237156723686408214) (lf 711652314142883974)) (node (lf 93091568007182266614972436) (lf 7084324430306089467934) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131406606491791) (lf 7822347334334842257472) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040927441) (lf 1130525564609478712) (lf 16040927441) (lf 16040927441))) (node (node (lf 14832377997) (lf 837764097616855084) (lf 8117414157129253093408) (lf 14832377997)) (node (lf 35738222026797) (lf 810742494550982700) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610110882003) (lf 1135033558256894052) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072701) (lf 666609713886167052) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598057) (lf 3195173) (lf 7010510423617259749390) (lf 598057)) (node (lf 12013854883) (lf 8926298166) (lf 972881979022753840) (lf 12013854883)) (node (lf 106115691389089) (lf 1144019866924613678) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364353055) (lf 1130494776001740822) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 5436088337) (lf 3375445) (lf 7969930269934786052116) (lf 5436088337)) (node (lf 33538124849165) (lf 1144027564110495822) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 981890277923356726) (lf 6107553867) (lf 6107553867)) (node (lf 13282128667113555558440) (lf 1022438072698765348) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893333) (lf 3473789) (lf 8191075029336124031002) (lf 10268893333)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 9298122889031309770816) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1022438074309378108) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165851) (lf 1144008872278605868) (lf 747687701318516772) (lf 52229017165851)) (node (lf 139100906021045) (lf 7822257251347178405932) (lf 139100906021045) (lf 139100906021045)) (node (lf 5973401685) (lf 846753702403866636) (lf 5973401685) (lf 5973401685)) (node (lf 140204511707358) (lf 8191048000041778364428) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 7674737324360576057356) (lf 286739)) (node (lf 88521357615255) (lf 9060515886) (lf 8191210142822503530532) (lf 88521357615255)) (node (lf 35738356146207) (lf 9371900847131911159852) (lf 35738356146207) (lf 35738356146207)) (node (lf 122610379350171) (lf 1022408384407977998) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812045835) (lf 3211569) (lf 8117459183229922230286) (lf 1812045835)) (node (lf 56628540203047) (lf 102263641899066) (lf 8117423179721670639676) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1144013269854765108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376071249) (lf 1022421579353014298) (lf 6376071249) (lf 6376071249))) (node (node (lf 12013723795) (lf 3318163) (lf 7674566193072293806102) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 1035947767908483077) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960239354052) (lf 7822284280641524072506) (lf 120960239354052) (lf 120960239354052)) (node (lf 614443) (lf 1022439172344627238) (lf 614443) (lf 614443))) (node (node (lf 14698143899) (lf 86865042718727) (lf 8117504225823265783834) (lf 14698143899)) (node (lf 106115288703129) (lf 9371810767442782191646) (lf 106115288703129) (lf 106115288703129)) (node (lf 102762089264516544363790356) (lf 1135020364117344334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007221) (lf 1022435875957178438) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3326223) (lf 7010438366023221690382) (lf 1597603)) (node (lf 105014031999119) (lf 864790093561856052) (lf 7231952430489609371686) (lf 105014031999119)) (node (lf 140200551866527) (lf 837768490630152238) (lf 140200551866527) (lf 140200551866527)) (node (lf 139103053766869) (lf 1130522263255973902) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1155211) (lf 3277113) (lf 6789095454835348815892) (lf 1155211)) (node (lf 3825541157) (lf 963875882433953856) (lf 8191345265104976052286) (lf 3825541157)) (node (lf 127008023109831) (lf 9371810779537410097204) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986931216839938277408) (lf 1130506871300915232) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 14295441557) (lf 3506535) (lf 8117396137233185439766) (lf 14295441557)) (node (lf 12148170915) (lf 1135033558861054054) (lf 12148170915) (lf 12148170915)) (node (lf 122609573945547) (lf 8486466146488078221370) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735143) (lf 124809334456368) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684894363) (lf 1134993975837704199) (lf 846764694902800416) (lf 12684894363)) (node (lf 105016045559979) (lf 1144001175227236382) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002017000365523092) (lf 9298140915524447191126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16376332472) (lf 5534662810227242549260) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 1171591) (lf 3408159) (lf 720654008926339086) (lf 1171591)) (node (lf 12953329823) (lf 1144013270325116980) (lf 8191345251910836518950) (lf 12953329823)) (node (lf 35738222010401) (lf 981886979388424238) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376054815) (lf 1022424877485293588) (lf 6376054815) (lf 6376054815))) (node (node (lf 927820697673220230) (lf 3342661) (lf 846758097833033748) (lf 927820697673220230)) (node (lf 11611234467) (lf 1144019867529101376) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798918) (lf 124805575999524) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 963857191810515078) (lf 3424627) (lf 7969930271034297679894) (lf 963857191810515078)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092016033906830) (lf 8486430120989594075200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1949904) (lf 882808887701962812) (lf 1949904) (lf 1949904))) (node (node (lf 14832607381) (lf 954857688062918700) (lf 8117423164328507850784) (lf 14832607381)) (node (lf 68723570860077) (lf 7822230229749414133804) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610110881943) (lf 124805576613924) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389369917) (lf 7231790286609372577804) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253511) (lf 3326245) (lf 855761998687109134) (lf 1253511)) (node (lf 29140078338083) (lf 138547391594550) (lf 972885277557686320) (lf 29140078338083)) (node (lf 106115624304800) (lf 981901273039798318) (lf 106115624304800) (lf 106115624304800)) (node (lf 140202699612367) (lf 846759199962005526) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14026940559) (lf 3490133) (lf 693636809208578070) (lf 14026940559)) (node (lf 95119232770189) (lf 1035944469373550597) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 1135020364117164086) (lf 1663171) (lf 1663171)) (node (lf 1908967) (lf 124805710217254) (lf 1908967) (lf 1908967))) (node (node (lf 10805780629) (lf 3383707) (lf 7969741122048971030554) (lf 10805780629)) (node (lf 34638441930775) (lf 954849988058726430) (lf 34638441930775) (lf 34638441930775)) (node (lf 14295916739) (lf 9298140903429819285568) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 1044959920737026108) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 98965106622510) (lf 7231871364596804927524) (lf 34636831121423)) (node (lf 12953559221) (lf 9371783753541599313964) (lf 12953559221) (lf 12953559221)) (node (lf 14564384981) (lf 1022424876948422668) (lf 14564384981) (lf 14564384981)) (node (lf 1040509) (lf 7969714092754625363980) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 8191327223218675843084) (lf 1204357)) (node (lf 88521357582479) (lf 138547391594542) (lf 8191345250811324891172) (lf 88521357582479)) (node (lf 34638576148511) (lf 9298122878036193493036) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029675210) (lf 1022418280012775438) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 10403045515) (lf 3375413) (lf 8191327224318187470862) (lf 10403045515)) (node (lf 88859811120685952419553286) (lf 1135009369605242938) (lf 8191246184813662093372) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 8043618184630142189620) (lf 1630279) (lf 1630279)) (node (lf 6376005665) (lf 1022431474957811738) (lf 6376005665) (lf 6376005665))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 6125057705276382412822) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 1135026961187028999) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960239304844) (lf 8486367067296275890234) (lf 120960239304844) (lf 120960239304844)) (node (lf 1958091) (lf 138001057775664) (lf 1958091) (lf 1958091))) (node (node (lf 14698111115) (lf 864777994168942597) (lf 8191345245313766752282) (lf 14698111115)) (node (lf 12953526441) (lf 9298086841542593069086) (lf 12953526441) (lf 12953526441)) (node (lf 121510599237843) (lf 8043744303011894837332) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523800679) (lf 1130525565549002822) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 172037) (lf 3277077) (lf 8117243010447808053262) (lf 172037)) (node (lf 7010483411371519295630) (lf 963869285364187188) (lf 7969840207837843128358) (lf 7010483411371519295630)) (node (lf 1144019871287689374) (lf 98962757812270) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16980353243) (lf 1044959917650018318) (lf 16980353243) (lf 16980353243))) (node (node (lf 1171471) (lf 3440955) (lf 6789122476433113088020) (lf 1171471)) (node (lf 7046897705) (lf 105559827677189) (lf 8117540278809540624454) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 8043735278220454035508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811075) (lf 1130511269347491872) (lf 811075) (lf 811075))) (node (node (lf 47830836387863) (lf 3228009) (lf 7969840199041750106134) (lf 47830836387863)) (node (lf 837768498751226002) (lf 1144040758250029158) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 131406606508239) (lf 9298140900131284402234) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735087) (lf 1022420481854636088) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832328853) (lf 1144001175831429150) (lf 999887084515098656) (lf 14832328853)) (node (lf 105015911211163) (lf 94561624244268) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232775720983) (lf 9298194958719975735382) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 639588116121894924) (lf 1024123) (lf 1024123)))) (node (node (node (lf 57349) (lf 3178785) (lf 7231844330904412749838) (lf 57349)) (node (lf 12953329809) (lf 102258474139655) (lf 990893079265738800) (lf 12953329809)) (node (lf 4362575905) (lf 1144016568389681198) (lf 4362575905) (lf 4362575905)) (node (lf 52232909938767) (lf 1022435872601735188) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1140973581) (lf 3260743) (lf 7010609506107596963860) (lf 1140973581)) (node (lf 12550758539) (lf 113258623959118) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 954865381221548086) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 846766898154012708) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410071) (lf 3252619) (lf 8191345243114743496726) (lf 3825410071)) (node (lf 103916265447573) (lf 981871586225537054) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712335) (lf 8043735284817523802176) (lf 1712335) (lf 1712335)) (node (lf 958515) (lf 1022425979681292348) (lf 958515) (lf 958515))) (node (node (lf 990895282853200020) (lf 94564711235589) (lf 8117459193125526880288) (lf 990895282853200020)) (node (lf 68723570810925) (lf 9371756731943835041836) (lf 68723570810925) (lf 68723570810925)) (node (lf 118211661586583) (lf 1022399588180606988) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054572732) (lf 6124994649384040972300) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1253509) (lf 3260711) (lf 7010591488410552565774) (lf 1253509)) (node (lf 88255274414891845003001860) (lf 139646432886791) (lf 7010609525898806263864) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1144031961552699438) (lf 4765294659) (lf 4765294659)) (node (lf 122609976598687) (lf 1022424877619511318) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 936836693155233932) (lf 3473751) (lf 7231817313704694988822) (lf 936836693155233932)) (node (lf 95119165653132) (lf 1135023662652096519) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698537163) (lf 1144030862041055286) (lf 14698537163) (lf 14698537163)) (node (lf 1908937) (lf 846767996055027750) (lf 1908937) (lf 1908937))) (node (node (lf 14563942553) (lf 3506559) (lf 855768595756875802) (lf 14563942553)) (node (lf 93696104730989123407855654) (lf 7822257243650597011486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1144019866924908608) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1130522266477199422) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870935) (lf 102263507337262) (lf 8191102056431446442020) (lf 34636696870935)) (node (lf 12685058221) (lf 8043645201829859950636) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 1022438071088152588) (lf 14564368537) (lf 14564368537)) (node (lf 211114689265728) (lf 6936723446222775697420) (lf 211114689265728) (lf 211114689265728)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 972854491231944716) (lf 90119)) (node (lf 34636696838159) (lf 105562176487470) (lf 990882084149395492) (lf 34636696838159)) (node (lf 35738356244535) (lf 8043708252224643252268) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 1130484879860072462) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1646737) (lf 3522861) (lf 8117414147233648443406) (lf 1646737)) (node (lf 774711505958748292) (lf 864793392096739386) (lf 8117540271112959230008) (lf 774711505958748292)) (node (lf 14161600707) (lf 139646433263662) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088606) (lf 1022439171270885398) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1812127763) (lf 3391835) (lf 6125039690877872898070) (lf 1812127763)) (node (lf 34637904994343) (lf 981902375571374166) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027415693) (lf 1144034160575987766) (lf 14027415693) (lf 14027415693)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971))) (node (node (lf 50029859659787) (lf 126452897726469) (lf 8191201130125690634266) (lf 50029859659787)) (node (lf 31339772813353) (lf 9371783745845017919518) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972369477) (lf 9298113889528636407886) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 1022431477776384068) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335431) (lf 3293453) (lf 8191020979543525720078) (lf 1335431)) (node (lf 122608365609119) (lf 98964972421172) (lf 855775192826642470) (lf 122608365609119)) (node (lf 34638307647519) (lf 1035922479141126188) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810525) (lf 1022421578547707918) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 6124994653782087483412) (lf 7453250302387237781643)) (node (lf 126455045701766) (lf 927847081589604357) (lf 7674737351848366751806) (lf 126455045701766)) (node (lf 98531217821732469624815622) (lf 7600923348458071916596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 761937) (lf 1130494776672829472) (lf 761937) (lf 761937))) (node (node (lf 10182981044251920580612) (lf 3457381) (lf 7305658333195195957270) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 126452897726564) (lf 3959857203) (lf 3959857203)) (node (lf 43435743043599) (lf 9298086856935755857978) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 138001460478000) (lf 2056363) (lf 2056363))) (node (node (lf 120407194820747) (lf 963857187447488519) (lf 747685502295261216) (lf 120407194820747)) (node (lf 34638576115739) (lf 9371900839435329765406) (lf 34638576115739) (lf 34638576115739)) (node (lf 134704738771141) (lf 9371927890719907987540) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1022438076188426328) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1351813) (lf 3227927) (lf 6789095451536813932558) (lf 1351813)) (node (lf 8191210140077751713934) (lf 1035926879268028468) (lf 7674701309857208188966) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 119852807667758) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 1022407285298987028) (lf 1826911) (lf 1826911))) (node (node (lf 81605370651179753903570950) (lf 3350935) (lf 6936714443421567451156) (lf 81605370651179753903570950)) (node (lf 15637749925) (lf 1035933476472012864) (lf 8191345275000580702288) (lf 15637749925)) (node (lf 5973286983) (lf 9298122882434240004148) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 1022438072430329888) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 8117423158830949711894) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 774706000413687838) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439694991) (lf 9298194943326812946490) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 1022425979412856888) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894357) (lf 810742494416699399) (lf 7010609512704666730528) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 94564711252012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038939215151126) (lf 9298194960918998990938) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 5903624713299868942348) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598033) (lf 3359011) (lf 6125057700878335901710) (lf 598033)) (node (lf 11476967587) (lf 113258757996598) (lf 990895278289027120) (lf 11476967587)) (node (lf 96716463925156082222497824) (lf 105559827677230) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69825364451359) (lf 1022401787874983958) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288473613) (lf 3490127) (lf 8191210134026410508308) (lf 3288473613)) (node (lf 26941055082509) (lf 1135020364855738446) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 927847081589604406) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 1022425978070679588) (lf 1908841) (lf 1908841))) (node (node (lf 3825475609) (lf 3391869) (lf 7674566195271317061658) (lf 3825475609)) (node (lf 9002857885867424759972) (lf 6862999530218191224862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8043744292016778559552) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1022435875286089788) (lf 811059) (lf 811059))) (node (node (lf 18144022454295) (lf 1135001672419213317) (lf 8117540257918819696672) (lf 18144022454295)) (node (lf 139101174472891) (lf 1144008871808253996) (lf 139101174472891) (lf 139101174472891)) (node (lf 999917878962077846) (lf 1130494775330652172) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523604031) (lf 6125012663782550487052) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7305766414088694906892) (lf 155659)) (node (lf 86441664369572614550798358) (lf 117656804573230) (lf 7010609514903689986084) (lf 86441664369572614550798358)) (node (lf 35738356211759) (lf 9371873825534146887724) (lf 35738356211759) (lf 35738356211759)) (node (lf 104576584816600607743361050) (lf 1022405085873045518) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 7379454317793767374980) (lf 3457327) (lf 8117423154432903200782) (lf 7379454317793767374980)) (node (lf 1368103) (lf 981886982408585274) (lf 7305766440476973973564) (lf 1368103)) (node (lf 55531042021443) (lf 864790088797044788) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376104017) (lf 124804904910874) (lf 6376104017) (lf 6376104017))) (node (node (lf 12013707411) (lf 3539291) (lf 7010483406417541988374) (lf 12013707411)) (node (lf 34637770711055) (lf 1144031962157006934) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027366541) (lf 1144040757645852726) (lf 14027366541) (lf 14027366541)) (node (lf 909355) (lf 1022435873809694758) (lf 909355) (lf 909355))) (node (node (lf 10671579283) (lf 86864505847815) (lf 8560145018799807512602) (lf 10671579283)) (node (lf 11511056563710617518104) (lf 8043645194133278556190) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 48933972254741) (lf 9371909873022863589454) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 1130525565414785092) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3244303) (lf 675618012652552206) (lf 1597579)) (node (lf 105014032031887) (lf 864790088797028357) (lf 1044926379994775590) (lf 105014032031887)) (node (lf 106115691405471) (lf 9371981911925203976236) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 1130512367651176462) (lf 8389369941) (lf 8389369941))) (node (node (lf 1206988890263601156) (lf 3178809) (lf 5903651739295679725588) (lf 1206988890263601156)) (node (lf 3825541159) (lf 954868683179196480) (lf 8191291221909447508030) (lf 3825541159)) (node (lf 127007486189767) (lf 864790091213045812) (lf 127007486189767) (lf 127007486189767)) (node (lf 5973352481) (lf 1130504672277626912) (lf 5973352481) (lf 5973352481))) (node (node (lf 14295408787) (lf 3408231) (lf 990874387568001046) (lf 14295408787)) (node (lf 3691405331) (lf 139646903238756) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929432590) (lf 8486457139288823463994) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693613) (lf 124808529051696) (lf 7315693613) (lf 7315693613))) (node (node (lf 8043618172539877081226) (lf 86870479110174) (lf 8117315077937450762272) (lf 8043618172539877081226)) (node (lf 94905178115550791936065562) (lf 9298140884738121613342) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8117540287063797563540) (lf 9371981933915436531796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 15638143161) (lf 1130525567025397852) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 188423) (lf 3195163) (lf 7305604285601620901902) (lf 188423)) (node (lf 10625612834976808763408) (lf 1135006070465789959) (lf 8191291208715307974694) (lf 10625612834976808763408)) (node (lf 4362592305) (lf 927843783054671918) (lf 4362592305) (lf 4362592305)) (node (lf 6376087583) (lf 846758100450377748) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124955787) (lf 3195205) (lf 7010510426915794632724) (lf 113810124955787)) (node (lf 3154485291) (lf 1144019866924613637) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 1135006070466183220) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1044959918857977888) (lf 1892455) (lf 1892455))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7674737329858134196246) (lf 7895918115861830975622)) (node (lf 93091568025196665124454420) (lf 7822194193255813709854) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8781650092566125297862) (lf 7896134310629814681664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15973810384) (lf 1044959920468590648) (lf 15973810384) (lf 15973810384))) (node (node (lf 14832607393) (lf 837764097751072812) (lf 8191201133424225517600) (lf 14832607393)) (node (lf 68723839311931) (lf 6862999537914772619308) (lf 68723839311931) (lf 68723839311931)) (node (lf 119311441748167) (lf 1144040757645852772) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566573) (lf 6789068428839538032652) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 79791760605869320014184452) (lf 3227941) (lf 8117315068041846112270) (lf 79791760605869320014184452)) (node (lf 12013887651) (lf 9060515894) (lf 990896377800671280) (lf 12013887651)) (node (lf 106115557171361) (lf 981897974504865838) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099727) (lf 124804636475414) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5436219409) (lf 3391829) (lf 8191345242015231868948) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 963886877550231636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 105559827677238) (lf 6107521091) (lf 6107521091)) (node (lf 13282128667113555558440) (lf 1022439172210409508) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805780631) (lf 3506557) (lf 738675004505620506) (lf 10805780631)) (node (lf 9002857885867424645268) (lf 9371756724247253647390) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586579) (lf 9371909865326282195008) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 999902478013808700) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 1144008871808172039) (lf 6789149506826970382372) (lf 18144022421519)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 1022420478901846028) (lf 5973401625) (lf 5973401625)) (node (lf 140204511707326) (lf 6051252709085342334988) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 7969885229540465754124) (lf 548883)) (node (lf 88521357615247) (lf 126450682675205) (lf 8117450188125295378468) (lf 88521357615247)) (node (lf 69823350956079) (lf 8043744281021662281772) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 1130494775464869902) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1812062219) (lf 3244337) (lf 8191246159524894654478) (lf 1812062219)) (node (lf 88858040197222780681601030) (lf 1035930177802911802) (lf 8191210156016643063868) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 7084387492795500675124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778329) (lf 1130507970409906202) (lf 778329) (lf 778329))) (node (node (lf 14161207443) (lf 3375457) (lf 7969714098252183502870) (lf 14161207443)) (node (lf 35737416622125) (lf 1035947770123173978) (lf 35737416622125) (lf 35737416622125)) (node (lf 114362766885004) (lf 7896071256936496496698) (lf 114362766885004) (lf 114362766885004)) (node (lf 109412288176133264657432618) (lf 1130525563401519142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12550627475) (lf 86870478733342) (lf 8191291202118238208026) (lf 12550627475)) (node (lf 12953526453) (lf 7896134291938117009438) (lf 12953526453) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 1144027563506303054) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 1130522267014070342) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7231799294908138962958) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 927840488210939956) (lf 8191183122324250886182) (lf 122606218043535)) (node (lf 105565935583390) (lf 864790088797028398) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832853205) (lf 1022438071222370318) (lf 14832853205) (lf 14832853205))) (node (node (lf 11611021453) (lf 3309881) (lf 7010456383720266088468) (lf 11611021453)) (node (lf 7046766629) (lf 981890277923356677) (lf 8560289153779092930622) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 7822347327737772490804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859683) (lf 1022421579755667488) (lf 1859683) (lf 1859683))) (node (node (lf 14295670933) (lf 3539303) (lf 8191183113528157863958) (lf 14295670933)) (node (lf 12148170899) (lf 1135033558995271782) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945543) (lf 9298122885732774887482) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 124809468690480) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832378011) (lf 1134993976576671774) (lf 855771894291759136) (lf 14832378011)) (node (lf 105016045559963) (lf 9298194927933650157598) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002018649834291348) (lf 9371927891819419615318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134155989614776) (lf 5682236762817187397644) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1237127) (lf 3440927) (lf 6789122473134578204686) (lf 1237127)) (node (lf 106113677910169) (lf 1144013269854748679) (lf 846777889042399280) (lf 106113677910169)) (node (lf 4362575929) (lf 102261292744750) (lf 4362575929) (lf 4362575929)) (node (lf 8523604047) (lf 1022425976996937748) (lf 8523604047) (lf 8523604047))) (node (node (lf 927828394321764486) (lf 3162439) (lf 855765297221992468) (lf 927828394321764486)) (node (lf 12550774955) (lf 954876379760590926) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 9372080995515052818484) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798886) (lf 1022418281489170468) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253401) (lf 3473779) (lf 8191291199919214952470) (lf 1253401)) (node (lf 103915996995749) (lf 810734797835321374) (lf 103915996995749) (lf 103915996995749)) (node (lf 1712209) (lf 9298086860234290741312) (lf 1712209) (lf 1712209)) (node (lf 1900752) (lf 1022424880169648188) (lf 1900752) (lf 1900752))) (node (node (lf 14832607373) (lf 963864887183458348) (lf 8191210140623480274976) (lf 14832607373)) (node (lf 35738221977645) (lf 8043591158634331406380) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311441649815) (lf 138001326563388) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852565098911132447113276) (lf 8191020978444014092300) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384583) (lf 3162407) (lf 972855590743572494) (lf 1384583)) (node (lf 55528894341157) (lf 138546787041287) (lf 972886377069330480) (lf 55528894341157)) (node (lf 106115624272032) (lf 1135023662652096558) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610245034143) (lf 1022420479572934678) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 10805715085) (lf 3539285) (lf 6789095455934860443670) (lf 10805715085)) (node (lf 103915460059277) (lf 1035944471588290644) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794251) (lf 1144027563506122806) (lf 1794251) (lf 1794251)) (node (lf 15638257833) (lf 137999849750566) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416393365) (lf 3408255) (lf 8191102050933888303130) (lf 12416393365)) (node (lf 65425170178103) (lf 1134993975837900830) (lf 65425170178103) (lf 65425170178103)) (node (lf 14295916691) (lf 9371927879724791709760) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 1022424880303865918) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 8925921326) (lf 7305658340891777351716) (lf 52229017165839)) (node (lf 139101174472885) (lf 7600923344060025405484) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564384969) (lf 1022425976460066828) (lf 14564384969) (lf 14564384969)) (node (lf 8523849793) (lf 8191075021639542636556) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 8560289126291302236172) (lf 1335429)) (node (lf 105014166282391) (lf 138547525812270) (lf 8560280132286187012132) (lf 105014166282391)) (node (lf 69823216705591) (lf 9371909854331165917228) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1130504671069667342) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 11476787339) (lf 3424565) (lf 8191345238716696985614) (lf 11476787339)) (node (lf 92370185240710) (lf 1135009369739460666) (lf 8191291220809935880252) (lf 92370185240710)) (node (lf 56630687899719) (lf 837768493448773684) (lf 56630687899719) (lf 56630687899719)) (node (lf 778273) (lf 1022438072027676698) (lf 778273) (lf 778273))) (node (node (lf 1220629) (lf 3514795) (lf 6936714444521079078934) (lf 1220629)) (node (lf 11215908654132681310224) (lf 1135026961925505114) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 103360737280048) (lf 1958059) (lf 1958059))) (node (node (lf 14698373275) (lf 864777994168942599) (lf 6125057710773940551712) (lf 14698373275)) (node (lf 12953526425) (lf 9371873817837565493278) (lf 12953526425) (lf 12953526425)) (node (lf 119311307530437) (lf 9298122900026426048596) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 1044959921408114758) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 303109) (lf 3293461) (lf 8191029986742780477454) (lf 303109)) (node (lf 8191075032088930599054) (lf 98962757812229) (lf 8117414160427787976742) (lf 8191075032088930599054)) (node (lf 139650863194270) (lf 1135006070465789998) (lf 139650863194270) (lf 139650863194270)) (node (lf 16980353237) (lf 1022399588717477908) (lf 16980353237) (lf 16980353237))) (node (node (lf 25840603766799) (lf 3473723) (lf 7674566191972782178324) (lf 25840603766799)) (node (lf 11342766245) (lf 105562042564672) (lf 8191327255104513048646) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 954862083760619572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811043) (lf 1022425977802244128) (lf 811043) (lf 811043))) (node (node (lf 47832447000599) (lf 3260777) (lf 8117414151631694954518) (lf 47832447000599)) (node (lf 1482805) (lf 1144052852273938437) (lf 1482805) (lf 1482805)) (node (lf 122609573945487) (lf 9371927876426256826426) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449731119) (lf 1130506872911527992) (lf 7449731119) (lf 7449731119))) (node (node (lf 12684845197) (lf 94566925844524) (lf 6936804522011184791584) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 837764092583591980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106488855) (lf 9371981935014948159574) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 6936615359831718608908) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139271) (lf 3211553) (lf 7305631307199385174030) (lf 139271)) (node (lf 864779649745617040) (lf 102263641554998) (lf 999900278654697520) (lf 864779649745617040)) (node (lf 35737953509409) (lf 927847081589604398) (lf 35737953509409) (lf 35737953509409)) (node (lf 69825364451415) (lf 1022438071625023508) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 2214731791) (lf 3342663) (lf 7231970434992514236436) (lf 2214731791)) (node (lf 837764100167843978) (lf 113258758176846) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027399365) (lf 981886979388424246) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 1130506871569350692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3449251) (lf 720660605996105754) (lf 5972893719)) (node (lf 101716973625493) (lf 86868129857566) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448521) (lf 954868680830386240) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 1130512370738184252) (lf 974947) (lf 974947))) (node (node (lf 990895282853200012) (lf 94566926286892) (lf 8191246169420499304480) (lf 990895282853200012)) (node (lf 11658900736126696718380) (lf 837764092583657516) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 122609976533143) (lf 1022401787203895308) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104999932092) (lf 675616913140924428) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1384581) (lf 3309863) (lf 8117396132835138928654) (lf 1384581)) (node (lf 95119098552483) (lf 139647037456438) (lf 7969840217733447778360) (lf 95119098552483)) (node (lf 5570650179) (lf 119853479051310) (lf 5570650179) (lf 5570650179)) (node (lf 140202699579551) (lf 1022425977131155478) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1204243) (lf 3490135) (lf 7305604289999667413014) (lf 1204243)) (node (lf 103365704237196) (lf 1135023663390621780) (lf 103365704237196) (lf 103365704237196)) (node (lf 13893197963) (lf 1035945568885194806) (lf 13893197963) (lf 13893197963)) (node (lf 1908905) (lf 1022420480646676518) (lf 1908905) (lf 1908905))) (node (node (lf 14564139161) (lf 3539327) (lf 972862187813339162) (lf 14564139161)) (node (lf 93696104730989123407855638) (lf 7896044219945569435678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569923) (lf 9298194946625347829824) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 1022439173955239998) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915351) (lf 102258474074119) (lf 828752495148138532) (lf 52228882915351)) (node (lf 16980091061) (lf 864785693166534700) (lf 16980091061) (lf 16980091061)) (node (lf 977398781112287384) (lf 1022439170599796748) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 7010510422517748121612) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 999876089398820876) (lf 155655)) (node (lf 52228882882575) (lf 113258757996590) (lf 999889283538354212) (lf 52228882882575)) (node (lf 35738356244527) (lf 927836087949836332) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961290) (lf 1022399588314824718) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1384601) (lf 3359023) (lf 8191201123528620867598) (lf 1384601)) (node (lf 810740302977712260) (lf 927843786880041018) (lf 8191345261806441168952) (lf 810740302977712260)) (node (lf 14161633475) (lf 1135033558256893998) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915530023070) (lf 1130525562327777302) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 5570224147) (lf 3440987) (lf 720658406972850198) (lf 5570224147)) (node (lf 26941189316623) (lf 117656804687958) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624713357) (lf 138546787418166) (lf 13624713357) (lf 13624713357)) (node (lf 909411) (lf 1022425978204897318) (lf 909411) (lf 909411))) (node (node (lf 50031738740763) (lf 138547525812229) (lf 7305766421785276301338) (lf 50031738740763)) (node (lf 31339772813337) (lf 7600923336363444011038) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995624981) (lf 9371900865823608832078) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566517) (lf 1022435875822960708) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597575) (lf 3326221) (lf 5682272792713718054926) (lf 1597575)) (node (lf 87421577519247) (lf 98965106638900) (lf 972868784883105830) (lf 87421577519247)) (node (lf 69823216672815) (lf 1135001672419672108) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241869909) (lf 1130507969604599822) (lf 6241869909) (lf 6241869909))) (node (node (lf 1155085) (lf 3473719) (lf 675621311187435540) (lf 1155085)) (node (lf 1384489) (lf 927847085280706624) (lf 8117459209618201296958) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 7822284277342989189172) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6241787937) (lf 124805307564064) (lf 6241787937) (lf 6241787937))) (node (node (lf 10182981059645083369476) (lf 3506533) (lf 8191102048734865047574) (lf 10182981059645083369476)) (node (lf 3557187619) (lf 138546787418117) (lf 3557187619) (lf 3557187619)) (node (lf 52232104501263) (lf 9371873833230728282170) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 124807723647024) (lf 1663147) (lf 1663147))) (node (node (lf 120409073901723) (lf 963857190736281630) (lf 6789149504627947126816) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 8043744273325080887326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311307415701) (lf 1135023662652227668) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443580633) (lf 1022439175700070488) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1613957) (lf 3277079) (lf 6936669404126758780942) (lf 1613957)) (node (lf 1318945) (lf 1035926879402246196) (lf 8117423167627042734118) (lf 1318945)) (node (lf 35738356228129) (lf 138546787041326) (lf 35738356228129) (lf 35738356228129)) (node (lf 6376087639) (lf 1022408384810631188) (lf 6376087639) (lf 6376087639))) (node (node (lf 81605370723237347941498886) (lf 3473729) (lf 7010501419716539875348) (lf 81605370723237347941498886)) (node (lf 15637881001) (lf 1135012667535654917) (lf 8191345279398627213400) (lf 15637881001)) (node (lf 7047028807) (lf 9371909858729212428340) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 1130524463487221792) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 118208171548823) (lf 3506539) (lf 8191210135125922136086) (lf 118208171548823)) (node (lf 93089501971846011145191444) (lf 6641602572536254922782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609439662223) (lf 9371981919621785370682) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 1022438074040942648) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832378005) (lf 810742499986800684) (lf 7674692299359418548256) (lf 14832378005)) (node (lf 1548349) (lf 1135001672419229740) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 9371981937213971415130) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335897) (lf 3522851) (lf 747675606690611214) (lf 335897)) (node (lf 12013838499) (lf 117656804573238) (lf 999902477677985840) (lf 12013838499)) (node (lf 106115691421881) (lf 1035933474257109038) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364418639) (lf 1022405086409916438) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5435957261) (lf 3178833) (lf 8560145015501272629268) (lf 5435957261)) (node (lf 33538393350157) (lf 1144027563506122757) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 954868679756480566) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498697) (lf 1022431475628900388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5972959257) (lf 3416479) (lf 7969714100451206758426) (lf 5972959257)) (node (lf 9002857885867424759956) (lf 7084360459103108497438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 963875880085143616) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 1130522266342981692) (lf 679987) (lf 679987))) (node (node (lf 18144022454287) (lf 1135001673023848492) (lf 8191327234213792120864) (lf 18144022454287)) (node (lf 103916399665325) (lf 7084387488397454164012) (lf 103916399665325) (lf 103916399665325)) (node (lf 999917328870719638) (lf 124803965386764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457101795695841518534718) (lf 693631311650439180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 8191210129628363997196) (lf 286731)) (node (lf 86441664369572614550798350) (lf 119855827861550) (lf 8191201135623248773156) (lf 86441664369572614550798350)) (node (lf 35738356211743) (lf 8043735273822407524396) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825607806998102042) (lf 1130491476929937422) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1138699) (lf 3522863) (lf 8191210130727875624974) (lf 1138699)) (node (lf 56628540153895) (lf 102261292744709) (lf 7674701321951836094524) (lf 56628540153895)) (node (lf 55531042054213) (lf 981883680853508148) (lf 55531042054213) (lf 55531042054213)) (node (lf 778333) (lf 846761398985261082) (lf 778333) (lf 778333))) (node (node (lf 14161191059) (lf 3244381) (lf 7231844335302459260950) (lf 14161191059)) (node (lf 91277957943850287122169894) (lf 119855693725786) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832771213) (lf 1144052852273938486) (lf 14832771213) (lf 14832771213)) (node (lf 811083) (lf 1130522264866586662) (lf 811083) (lf 811083))) (node (node (lf 10671579275) (lf 86870478667806) (lf 8191246166121964421146) (lf 10671579275)) (node (lf 11511056563710483300376) (lf 8486367051903113101342) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 51132995510293) (lf 9298140911126400680014) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072821) (lf 1044959921273897028) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335443) (lf 3260687) (lf 6789077437138304417806) (lf 1335443)) (node (lf 122606218076303) (lf 864790093427638324) (lf 6936804525309719674918) (lf 122606218076303)) (node (lf 140200686117051) (lf 9372080991117006307372) (lf 140200686117051) (lf 140200686117051)) (node (lf 1567320846287716436) (lf 1022431474152505358) (lf 1567320846287716436) (lf 1567320846287716436))) (node (node (lf 1206988890464952324) (lf 3211577) (lf 6125012668180596998164) (lf 1206988890464952324)) (node (lf 7046766631) (lf 963875879145439237) (lf 8117540274411494113342) (lf 7046766631)) (node (lf 118211393151171) (lf 8486367063997741006900) (lf 118211393151171) (lf 118211393151171)) (node (lf 729121) (lf 846764697520144416) (lf 729121) (lf 729121))) (node (node (lf 117110136283283) (lf 3424615) (lf 999881586956959766) (lf 117110136283283)) (node (lf 3959840803) (lf 139647037456484) (lf 3959840803) (lf 3959840803)) (node (lf 100949364644899552838074382) (lf 9298113878533520130106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389500973) (lf 124809065988144) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805797013) (lf 1035914782559158277) (lf 8191102054232423186464) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 9371927861033094037534) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002018649834406036) (lf 9372081013107238862932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376463576) (lf 1044959922884509788) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 319495) (lf 3244315) (lf 8117261024846317568014) (lf 319495)) (node (lf 10805829785) (lf 1135006071204577332) (lf 8117540261217354580006) (lf 10805829785)) (node (lf 4362592289) (lf 954865381221548078) (lf 4362592289) (lf 4362592289)) (node (lf 6376054863) (lf 1022420479438716948) (lf 6376054863) (lf 6376054863))) (node (node (lf 711647915559436422) (lf 3227973) (lf 8191102047635353419796) (lf 711647915559436422)) (node (lf 3959791659) (lf 1144019867394883648) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 1144013269855141940) (lf 5973352521) (lf 5973352521)) (node (lf 65427989127207) (lf 1022408385884373028) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 963853893275631750) (lf 3359091) (lf 8117459187627968741398) (lf 963853893275631750)) (node (lf 103916265447603) (lf 774706004037566494) (lf 103916265447603) (lf 103916265447603)) (node (lf 8781587041621250719886) (lf 8043708263219759530048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1949928) (lf 855787289937690684) (lf 1949928) (lf 1949928))) (node (node (lf 12684796045) (lf 864785695381127212) (lf 7674701306558673305632) (lf 12684796045)) (node (lf 33539064504365) (lf 7084360466799689891884) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441748119) (lf 1144052852273938532) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566525) (lf 6936642381429482881036) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1106053) (lf 3260709) (lf 8191102044336818536462) (lf 1106053)) (node (lf 8338730055520019054755) (lf 126450682740741) (lf 999903577189630000) (lf 8338730055520019054755)) (node (lf 869299194305118368) (lf 1135020364117164078) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140202699612375) (lf 137998776008726) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9731956877) (lf 3424597) (lf 5903651740395191353366) (lf 9731956877)) (node (lf 90673421238057828838834188) (lf 981901276059746388) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 1135012667535654966) (lf 6107521035) (lf 6107521035)) (node (lf 1621353597059530792) (lf 1130525563267301412) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12416393367) (lf 3539325) (lf 8191093043734633545754) (lf 12416393367)) (node (lf 31339772796951) (lf 837756396002263070) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430150867) (lf 981890278594658368) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 1022439173821022268) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 1144008872412823596) (lf 6936723459416915230756) (lf 34636831121431)) (node (lf 16980091067) (lf 837764095402262572) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 1022421578413490188) (lf 5973385241) (lf 5973385241)) (node (lf 140204511576254) (lf 720652909414711308) (lf 140204511576254) (lf 140204511576254))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 8191246158425383026700) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 126452763508782) (lf 8191246171619522560036) (lf 105014166282395)) (node (lf 69823350956063) (lf 963864884968865836) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 124804099604494) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9597722763) (lf 3260721) (lf 8117504219226196017166) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1035930177937129530) (lf 8560145037491505184828) (lf 88859811084653856798556166)) (node (lf 14295802051) (lf 7600896326860307644468) (lf 14295802051) (lf 14295802051)) (node (lf 6376071201) (lf 1022424877887946778) (lf 6376071201) (lf 6376071201))) (node (node (lf 12013756563) (lf 3408225) (lf 8117288050842128351254) (lf 12013756563)) (node (lf 26941189365777) (lf 1135026961187028997) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960239353996) (lf 8043645209526441345082) (lf 120960239353996) (lf 120960239353996)) (node (lf 1958115) (lf 1044959919260631078) (lf 1958115) (lf 1958115))) (node (node (lf 14698111123) (lf 837756396002066439) (lf 8117540254620284813338) (lf 14698111123)) (node (lf 12416622761) (lf 8043708244528061857822) (lf 12416622761) (lf 12416622761)) (node (lf 102762974726246480931749908) (lf 9298194954321929224270) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549813) (lf 1022438074980466758) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 3195157) (lf 7305586271203111387150) (lf 1089541)) (node (lf 122608365592727) (lf 954862082686615557) (lf 8560118003799113007142) (lf 122608365592727)) (node (lf 139650863194298) (lf 954862082686615598) (lf 139650863194298) (lf 139650863194298)) (node (lf 16980353243) (lf 1022439170734014478) (lf 16980353243) (lf 16980353243))) (node (node (lf 1187981) (lf 3359035) (lf 8191048004439824875540) (lf 1187981)) (node (lf 3825606697) (lf 981890280809250880) (lf 8117504250012521594950) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 9298086853637220974644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 827491) (lf 1130507970812559392) (lf 827491) (lf 827491))) (node (node (lf 7822230218758660702340) (lf 3178857) (lf 7010609507207108591638) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1144040757645852677) (lf 12550824099) (lf 12550824099)) (node (lf 131405666967751) (lf 981886980059775034) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 138003608223792) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094669) (lf 1144001175226662917) (lf 972865486348222496) (lf 10403094669)) (node (lf 105015911276715) (lf 9371981904228622581790) (lf 105015911276715) (lf 105015911276715)) (node (lf 1761367) (lf 1135024762163855446) (lf 1761367) (lf 1761367)) (node (lf 15571026104) (lf 5903597691702104670220) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1368199) (lf 3473695) (lf 6936696425724523053070) (lf 1368199)) (node (lf 106113677910161) (lf 1144013270459334708) (lf 882806686598234160) (lf 106113677910161)) (node (lf 35738221944865) (lf 1035930175722176558) (lf 35738221944865) (lf 35738221944865)) (node (lf 6375989279) (lf 1130512368053829652) (lf 6375989279) (lf 6375989279))) (node (node (lf 927828394254614662) (lf 3211591) (lf 999880487445331988) (lf 927828394254614662)) (node (lf 11611234443) (lf 963883579015348302) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 864793387331960886) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 846766896543399972) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1677910037) (lf 3506547) (lf 8117540252421261557782) (lf 1677910037)) (node (lf 99517816152213) (lf 837756396002197534) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 9371873836529263165504) (lf 5436465225) (lf 5436465225)) (node (lf 958563) (lf 1130511271226540092) (lf 958563) (lf 958563))) (node (node (lf 846764701211852940) (lf 963864887317676076) (lf 8191237162221244547104) (lf 846764701211852940)) (node (lf 68723839311925) (lf 810742497637990444) (lf 68723839311925) (lf 68723839311925)) (node (lf 122609976631495) (lf 1022395190134030348) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105000128732) (lf 5682272791614206427148) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1646727) (lf 3211559) (lf 990869989521489934) (lf 1646727)) (node (lf 88253503491431971867082756) (lf 138547525812278) (lf 990910671452045360) (lf 88253503491431971867082756)) (node (lf 106115490054304) (lf 1144030862041055278) (lf 106115490054304) (lf 106115490054304)) (node (lf 140202699612319) (lf 1130506870629826582) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14026940557) (lf 3408215) (lf 6936669408524805292054) (lf 14026940557)) (node (lf 103915460010125) (lf 1135023662652096517) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 981901273039798326) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 1022418281623388198) (lf 15638257865) (lf 15638257865))) (node (node (lf 14563877013) (lf 3441023) (lf 828746997589999642) (lf 14563877013)) (node (lf 31339772698647) (lf 1144001175226859550) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698602707) (lf 1035933474257403968) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 1022425979815510078) (lf 2056371) (lf 2056371))) (node (node (lf 52231030448159) (lf 3624255495) (lf 7674593222366639472676) (lf 52231030448159)) (node (lf 12953559213) (lf 7822284272944942678060) (lf 12953559213) (lf 12953559213)) (node (lf 14564384921) (lf 1022431474018287628) (lf 14564384921) (lf 14564384921)) (node (lf 1040449) (lf 738667307924226060) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 5534689832924518449166) (lf 1597573)) (node (lf 122606352326807) (lf 139646903238702) (lf 8560289139485441769508) (lf 122606352326807)) (node (lf 34638576082975) (lf 981879283478380588) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956933029609626) (lf 846754801915494414) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13624270987) (lf 3473717) (lf 5682272796012252938260) (lf 13624270987)) (node (lf 1035920284480454790) (lf 1144016568860000314) (lf 8117540273311982485564) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 8486340042399976734772) (lf 56630687948871) (lf 56630687948871)) (node (lf 6241853521) (lf 1022439171539320858) (lf 6241853521) (lf 6241853521))) (node (node (lf 46732801122323) (lf 3375461) (lf 7010501420816051503126) (lf 46732801122323)) (node (lf 11215908654132547092496) (lf 1144034161180262490) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232238784583) (lf 9371810782835944980538) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859787) (lf 124807186710576) (lf 1859787) (lf 1859787))) (node (node (lf 102815008776339) (lf 864777998933950494) (lf 738678303040503840) (lf 102815008776339)) (node (lf 864792845361676440) (lf 8043735266125826129950) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 121510330785941) (lf 981901273710936148) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800631) (lf 1022435876628267088) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 565253) (lf 3326229) (lf 5903651735997144842254) (lf 565253)) (node (lf 8191210140627843104918) (lf 98964972798004) (lf 8191201136722760400934) (lf 8191210140627843104918)) (node (lf 139650796044446) (lf 1144013269854748718) (lf 139650796044446) (lf 139650796044446)) (node (lf 1810645) (lf 1022401787740766228) (lf 1810645) (lf 1810645))) (node (node (lf 43432789811215) (lf 3506491) (lf 7969714097152671875092) (lf 43432789811215)) (node (lf 12416524455) (lf 105562176782400) (lf 8191345269503022563398) (lf 12416524455)) (node (lf 1646665) (lf 9298113875234985246772) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579))) (node (node (lf 47832447049751) (lf 3309929) (lf 8191201127926667378710) (lf 47832447049751)) (node (lf 33538930286629) (lf 1144052852743716988) (lf 33538930286629) (lf 33538930286629)) (node (lf 131405666967695) (lf 1035930175722520634) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958119) (lf 1022421581366280248) (lf 1958119) (lf 1958119))) (node (node (lf 14832328845) (lf 94561087356935) (lf 7969822190140798730272) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 864785690750468140) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 47834326425623) (lf 9372081014206750490710) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007707) (lf 7010402336126691033100) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204807) (lf 3244321) (lf 7969714093854136991758) (lf 204807)) (node (lf 2617548835) (lf 105562042269750) (lf 1044936275599491120) (lf 2617548835)) (node (lf 4362543153) (lf 954868679756480558) (lf 4362543153) (lf 4362543153)) (node (lf 52232909938719) (lf 1022439171136667668) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288473615) (lf 3408207) (lf 8191201126827155750932) (lf 3288473615)) (node (lf 1417261) (lf 1035941173053407310) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 1035930175722176566) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999238) (lf 1022421580024102948) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 2214797333) (lf 3187075) (lf 6789122479731647971354) (lf 2214797333)) (node (lf 134702591025317) (lf 1134993975837835294) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448465) (lf 8486457142587358347328) (lf 14027448465) (lf 14027448465)) (node (lf 974931) (lf 936852083230507068) (lf 974931) (lf 974931))) (node (node (lf 990895282450497676) (lf 94567060504620) (lf 7969930276531855818784) (lf 990895282450497676)) (node (lf 106115557187765) (lf 864785690750533676) (lf 106115557187765) (lf 106115557187765)) (node (lf 999917878962176198) (lf 1022405085738827788) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1139548161054572732) (lf 7010438364923710062604) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1646725) (lf 3375405) (lf 8191183109130111352846) (lf 1646725)) (node (lf 99517413499043) (lf 864793387331960837) (lf 8117423177522647384120) (lf 99517413499043)) (node (lf 13356277955) (lf 1135026961187029038) (lf 13356277955) (lf 13356277955)) (node (lf 140202699514015) (lf 1022431474689376278) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1543675923) (lf 3211609) (lf 8117261029244364079126) (lf 1543675923)) (node (lf 846771849111306380) (lf 1144030862041055237) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698504387) (lf 1135024762163740726) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 1130506871703568422) (lf 893027) (lf 893027))) (node (node (lf 7969822190145161576596) (lf 3309953) (lf 999883785980215322) (lf 7969822190145161576596)) (node (lf 93696104730988573316399126) (lf 8043618172535514284062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569875) (lf 9371981922920320254016) (lf 14698569875) (lf 14698569875)) (node (lf 1126034062429536434) (lf 1130525565012131902) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 34636696870927) (lf 102263641554990) (lf 846766893926055972) (lf 34636696870927)) (node (lf 16980091053) (lf 8486367059599694495788) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1130525561656688652) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 8191102043237306908684) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 7010609501709550452748) (lf 286727)) (node (lf 52231030431767) (lf 116557158711342) (lf 7010591500505180471332) (lf 52231030431767)) (node (lf 35738356244511) (lf 8486430109994477797420) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961242) (lf 1130485979371716622) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1646745) (lf 3408175) (lf 7305766415188206534670) (lf 1646745)) (node (lf 810742502000967812) (lf 954865384644313146) (lf 8560280143281303289912) (lf 810742502000967812)) (node (lf 8338874188302428700867) (lf 1144040757645852718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915261587614) (lf 1022405086678351898) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10134659219) (lf 3473755) (lf 6789122477532624715798) (lf 10134659219)) (node (lf 34637904994319) (lf 1035945571099918422) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832722061) (lf 139646433263670) (lf 14832722061) (lf 14832722061)) (node (lf 1007727) (lf 1130512369261789222) (lf 1007727) (lf 1007727))) (node (node (lf 10404224882845061103626) (lf 774706006252159006) (lf 8117423161029972967450) (lf 10404224882845061103626)) (node (lf 94298575369917379513745432) (lf 7822284265248361283614) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 46734814781461) (lf 8043744299713359953998) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 1022438074846249028) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1204363) (lf 3162383) (lf 5903633721598635327502) (lf 1204363)) (node (lf 105014032031895) (lf 837768495663366196) (lf 990883183661023270) (lf 105014032031895)) (node (lf 69823216672799) (lf 1144008871808630828) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369947) (lf 1022424877082640398) (lf 8389369947) (lf 8389369947))) (node (node (lf 9887652990688889487364) (lf 3506487) (lf 6789077440436839301140) (lf 9887652990688889487364)) (node (lf 2751782949) (lf 927847085414924352) (lf 8191246185913173721150) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 7896071253637961613364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 761889) (lf 137999447097376) (lf 761889) (lf 761889))) (node (node (lf 10182981059645284720644) (lf 3539301) (lf 846759197344661526) (lf 10182981059645284720644)) (node (lf 3959873587) (lf 138547391594596) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 8043735281518988918842) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1126030763894587562) (lf 124807857881136) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 120409073868947) (lf 981871586225405959) (lf 7305658338692754096160) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 9298122870339612098590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 1144030862041186388) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443580601) (lf 1044959922616074328) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1105927) (lf 3326231) (lf 7010456380421731205134) (lf 1105927)) (node (lf 2214846489) (lf 1135006070465789957) (lf 8191210143922015158310) (lf 2214846489)) (node (lf 4362592313) (lf 139646432886830) (lf 4362592313) (lf 4362592313)) (node (lf 6376087631) (lf 124804502257684) (lf 6376087631) (lf 6376087631))) (node (node (lf 81605370723245044590043142) (lf 3547567) (lf 8191093040436098662420) (lf 81605370723245044590043142)) (node (lf 1044936279962468516) (lf 1135012668140126272) (lf 8560289170271767347292) (lf 1044936279962468516)) (node (lf 5436416069) (lf 9298140896832749518900) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 1022439171941974048) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 118208171532435) (lf 3539307) (lf 8560145016600784257046) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 6862963501421172195358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405532684431) (lf 9372080998813587701818) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 1022439173552586808) (lf 17114718415) (lf 17114718415))) (node (node (lf 12684894349) (lf 94566925910060) (lf 7969840204539308245024) (lf 12684894349)) (node (lf 35738222026805) (lf 1144008871808188460) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038389123694614) (lf 9372081016405773746266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 6124985642184786214924) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598041) (lf 3178789) (lf 6936723447322287325198) (lf 598041)) (node (lf 11476983971) (lf 119855827861558) (lf 891817184522125360) (lf 11476983971)) (node (lf 106115691421857) (lf 1135012667535654958) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364418591) (lf 1022408384944848918) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 3288604689) (lf 3244369) (lf 8191246162823429537812) (lf 3288604689)) (node (lf 59927477755949) (lf 1144027563506122759) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663051) (lf 963875879145439286) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 1022435873675477028) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5973155865) (lf 3441021) (lf 8117288053041151606810) (lf 5973155865)) (node (lf 9002839869819446395028) (lf 8486313008707584557086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 8486466149786613104704) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 990895278759051324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121435) (lf 1135001673158066220) (lf 8191345248612301635616) (lf 34636831121435)) (node (lf 12685107381) (lf 7600896322462261133356) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 1022418279878557708) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 6789095450437302304780) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 8560145011103226118156) (lf 548875)) (node (lf 86441664369572614550765582) (lf 8926298158) (lf 7305766427282834440228) (lf 86441664369572614550765582)) (node (lf 69823350956087) (lf 9298113870836938735660) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610379350227) (lf 1022407284896333838) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1006739467) (lf 3178801) (lf 8191237152325639897102) (lf 1006739467)) (node (lf 30239724199971) (lf 102263507681338) (lf 7969849227131725791292) (lf 30239724199971)) (node (lf 11953868501719538221060) (lf 1135006070465806388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376103969) (lf 1022420479841370138) (lf 6376103969) (lf 6376103969))) (node (node (lf 10403111059) (lf 3293533) (lf 7305631311597431685142) (lf 10403111059)) (node (lf 91277957943850287122169870) (lf 119855827943514) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832672909) (lf 7600923351756606799930) (lf 14832672909) (lf 14832672909)) (node (lf 811051) (lf 1022438072832983078) (lf 811051) (lf 811051))) (node (node (lf 12550660251) (lf 810734803405406238) (lf 7969930273233320935450) (lf 12550660251)) (node (lf 106115288703145) (lf 9298023791147809767454) (lf 106115288703145) (lf 106115288703145)) (node (lf 102762974726248130400632900) (lf 9371927887421373104206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007253) (lf 1022431477910601798) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3293455) (lf 6936651389728249266190) (lf 1597587)) (node (lf 122608365592731) (lf 864790088797028359) (lf 7010591501604692099110) (lf 122608365592731)) (node (lf 140200686117023) (lf 98959670804526) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 1022435872199081998) (lf 14832853205) (lf 14832853205))) (node (node (lf 11610988683) (lf 3227961) (lf 693635709696950292) (lf 11610988683)) (node (lf 3288670245) (lf 963875882299736128) (lf 8191327250706466537534) (lf 3288670245)) (node (lf 127007486173379) (lf 9298023803242437673012) (lf 127007486173379) (lf 127007486173379)) (node (lf 663585) (lf 1022420480244023328) (lf 663585) (lf 663585))) (node (node (lf 12147957909) (lf 3457383) (lf 6936804516513626652694) (lf 12147957909)) (node (lf 12550840499) (lf 1135033558256893957) (lf 12550840499) (lf 12550840499)) (node (lf 114912858300615) (lf 9371900854828492554298) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 138003205521456) (lf 1957999) (lf 1957999))) (node (node (lf 10805797005) (lf 1035914784774340638) (lf 828750296124882976) (lf 10805797005)) (node (lf 105016045559987) (lf 1134993975838277662) (lf 105016045559987) (lf 105016045559987)) (node (lf 9002984002601856041108) (lf 981902373222563926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16376463544) (lf 1044959923018727518) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 581639) (lf 3277083) (lf 8191048001141289992206) (lf 581639)) (node (lf 10805829777) (lf 1144013269854748677) (lf 8191327237512327004198) (lf 10805829777)) (node (lf 35738222010417) (lf 963872580610506798) (lf 35738222010417) (lf 35738222010417)) (node (lf 8523604055) (lf 1130506870495608852) (lf 8523604055) (lf 8523604055))) (node (node (lf 7600770206283894702214) (lf 3293509) (lf 828743699055116308) (lf 7600770206283894702214)) (node (lf 3959808043) (lf 1144019866924613639) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 9298194940028278063156) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 747687706351681572) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 963857191877664902) (lf 3391859) (lf 8191246163922941165590) (lf 963857191877664902)) (node (lf 101716973740197) (lf 9297933719155262193694) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092566125297806) (lf 927847083066114112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15973810384) (lf 1022421581634715708) (lf 15973810384) (lf 15973810384))) (node (node (lf 14832279693) (lf 927836090164428844) (lf 7969849211738563002400) (lf 14832279693)) (node (lf 68723570860085) (lf 7600869300864496861228) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610110881991) (lf 9372081023002843512934) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389500989) (lf 7010429357724455305228) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1187975) (lf 3309861) (lf 846754799298150414) (lf 1187975)) (node (lf 1351717) (lf 126452897726518) (lf 1044939574134423600) (lf 1351717)) (node (lf 106115624304824) (lf 1144027563506122798) (lf 106115624304824) (lf 106115624304824)) (node (lf 122610245099679) (lf 1022418280549646358) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10805715087) (lf 3473749) (lf 6051225692985136201750) (lf 10805715087)) (node (lf 103915460059301) (lf 116557158842452) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 1144019866924613686) (lf 1695947) (lf 1695947)) (node (lf 1621353596925313064) (lf 1044959919126413348) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14563877015) (lf 3359103) (lf 6936723453919357091866) (lf 14563877015)) (node (lf 34638441930791) (lf 927828389891850270) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698586323) (lf 8486484164185122619456) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 1044938474623098940) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165847) (lf 98964972404782) (lf 7010510435711887654948) (lf 52229017165847)) (node (lf 106115557138605) (lf 9297996777246626889772) (lf 106115557138605) (lf 106115557138605)) (node (lf 12691760790363645214744) (lf 1130507969470382092) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555359906676926) (lf 6789122472035066576908) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 7969930265536739541004) (lf 1138821)) (node (lf 122606352326811) (lf 126452897726510) (lf 8191327236412815376420) (lf 122606352326811)) (node (lf 34638576148527) (lf 8486466138791496826924) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 137998239137806) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10403029131) (lf 3309873) (lf 8117540248023215046670) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 1135009369000722437) (lf 8191237177614407335996) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 7822257255745224917044) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778321) (lf 1022425977399590938) (lf 778321) (lf 778321))) (node (node (lf 14161240211) (lf 3473761) (lf 8191075027137100775446) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 1135026961791287386) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120959836651660) (lf 864793389747929146) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056431) (lf 124806918242352) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 837756401169678366) (lf 8191327230915257237530) (lf 12550627467)) (node (lf 12416622745) (lf 8486430102297896402974) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400518164) (lf 9372081009808703979598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 1022439174492110918) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 106501) (lf 3227925) (lf 7969669057857863204878) (lf 106501)) (node (lf 122608365592719) (lf 954862082686615559) (lf 7010609516003201613862) (lf 122608365592719)) (node (lf 1144019871287689374) (lf 981883680853491758) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810651) (lf 1130525561790906382) (lf 1810651) (lf 1810651))) (node (node (lf 1417357) (lf 3391803) (lf 720657307461222420) (lf 1417357)) (node (lf 7046832169) (lf 981890280943468608) (lf 8191291226307494019142) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 9371873829932193398836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875))) (node (node (lf 1237015) (lf 3211625) (lf 7674692293861860409366) (lf 1237015)) (node (lf 12550824083) (lf 1144040758115811430) (lf 12550824083) (lf 12550824083)) (node (lf 114912858267791) (lf 8486484160886587736122) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 846777891659677752) (lf 8523735119) (lf 8523735119))) (node (node (lf 12684845205) (lf 1144001175697211422) (lf 990879885126139936) (lf 12684845205)) (node (lf 105015911276699) (lf 9372080983420424912926) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232775721031) (lf 1144031961552814166) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 6124958620587021942796) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3490079) (lf 7010483402019495477262) (lf 1630343)) (node (lf 12953329817) (lf 102263507337270) (lf 891813885987192880) (lf 12953329817)) (node (lf 4362575921) (lf 1135009369000722478) (lf 4362575921) (lf 4362575921)) (node (lf 8523603999) (lf 1022431474555158548) (lf 8523603999) (lf 8523603999))) (node (node (lf 1187857) (lf 3227975) (lf 7010591491709087449108) (lf 1187857)) (node (lf 12550758563) (lf 981897977524863054) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 927843783054671926) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 1022420480512458788) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797335) (lf 3539315) (lf 8191327228716233981974) (lf 2214797335)) (node (lf 103916265447589) (lf 864777994169073694) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513254010252492816) (lf 7896161332227578953792) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958547) (lf 891816086956720188) (lf 958547) (lf 958547))) (node (node (lf 990879889287708812) (lf 981879285827190828) (lf 7969885240535582031904) (lf 990879889287708812)) (node (lf 68723839311917) (lf 9297969755648862617644) (lf 68723839311917) (lf 68723839311917)) (node (lf 122609976631447) (lf 1022398488668962828) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105000128700) (lf 5903633720499123699724) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1187973) (lf 3227943) (lf 999877188910448654) (lf 1187973)) (node (lf 88255274378863047984037892) (lf 139646903238710) (lf 999920069864292400) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1135024762163740718) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 1022421579084578838) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14027071633) (lf 3424599) (lf 7010456384819777716246) (lf 14027071633)) (node (lf 103365704237220) (lf 1135023663256404052) (lf 103365704237220) (lf 103365704237220)) (node (lf 13893198019) (lf 1135023662652096566) (lf 13893198019) (lf 13893198019)) (node (lf 15638257833) (lf 1130504672680280102) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416458905) (lf 3473791) (lf 846761396367917082) (lf 12416458905)) (node (lf 34638307581975) (lf 7084387480700872769566) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1135012667535949888) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1022435875420307518) (lf 1859795) (lf 1859795))) (node (node (lf 17044242358287) (lf 9060139054) (lf 8117315080136474017828) (lf 17044242358287)) (node (lf 16980123837) (lf 7896071249239915102252) (lf 16980123837) (lf 16980123837)) (node (lf 14564368585) (lf 1022435872064864268) (lf 14564368585) (lf 14564368585)) (node (lf 1024065) (lf 8191093036038052151308) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 5682263785514463297550) (lf 1138823)) (node (lf 105014166282383) (lf 139646432821255) (lf 828753594659766310) (lf 105014166282383)) (node (lf 69823216705583) (lf 9298140892434703007788) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 1022420479036063758) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 11476885643) (lf 3522869) (lf 5903633724897170210836) (lf 11476885643)) (node (lf 1035920284480454790) (lf 1144016568389681159) (lf 8191345264005464424508) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 9297996781644673400884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 761945) (lf 1022407286104293408) (lf 761945) (lf 761945))) (node (node (lf 46732801155093) (lf 3391845) (lf 6936723451720333836310) (lf 46732801155093)) (node (lf 1466419) (lf 126450683117573) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 927843784531230778) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 138001326243888) (lf 1859755) (lf 1859755))) (node (node (lf 120407194820755) (lf 927828393717252126) (lf 7305649331493499338784) (lf 120407194820755)) (node (lf 1531963) (lf 954849989132714014) (lf 1531963) (lf 1531963)) (node (lf 121510599237829) (lf 8486484175180238897236) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798679) (lf 1022438075651555408) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1155205) (lf 3162391) (lf 6125012664882062114830) (lf 1155205)) (node (lf 8191210140627843104910) (lf 98965107015732) (lf 7231979452087373643814) (lf 8191210140627843104910)) (node (lf 1581121) (lf 102258474139694) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 1022405086275698708) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863667727) (lf 3522875) (lf 8191075026037589147668) (lf 43433863667727)) (node (lf 15637749927) (lf 1035933474257108997) (lf 8117540284307098763344) (lf 15637749927)) (node (lf 4899528773) (lf 9371900851529957670964) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779))) (node (node (lf 84022336846697872777953286) (lf 3359083) (lf 7305766419586253045782) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 1144052852273938439) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609439695047) (lf 1135009369001066554) (lf 122609439695047) (lf 122609439695047)) (node (lf 2089199) (lf 1130507972423172152) (lf 2089199) (lf 2089199))) (node (node (lf 14832607387) (lf 94567060062252) (lf 8117396142730743578656) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 954857684640055340) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232641372183) (lf 1135026961187111002) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 8190993956846249820172) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204805) (lf 3277089) (lf 8117288046444081840142) (lf 204805)) (node (lf 87650737709102135901454371) (lf 105557411676167) (lf 855787287454646320) (lf 87650737709102135901454371)) (node (lf 4362543137) (lf 963875879145439278) (lf 4362543137) (lf 4362543137)) (node (lf 69825364451407) (lf 1130525562193559572) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5435957263) (lf 3440975) (lf 8560136008302017871892) (lf 5435957263)) (node (lf 33538124898341) (lf 1135020364721520718) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012101) (lf 1135009369000722486) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 1130507971080994852) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3825410069) (lf 3219847) (lf 7010483408616565243930) (lf 3825410069)) (node (lf 134702591025301) (lf 1144001175226794014) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712329) (lf 9298113881832055013440) (lf 1712329) (lf 1712329)) (node (lf 974899) (lf 1022431477239513148) (lf 974899) (lf 974899))) (node (node (lf 990895282853150860) (lf 1035922479140667397) (lf 8117504229121800667168) (lf 990895282853150860)) (node (lf 106115557187757) (lf 94564711317548) (lf 106115557187757) (lf 106115557187757)) (node (lf 999917878962176150) (lf 1022407284762116108) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089087) (lf 7674521151578461880332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253521) (lf 3440941) (lf 7010609502809062080526) (lf 1253521)) (node (lf 99517413531813) (lf 864793391962521658) (lf 8191210153817619808312) (lf 99517413531813)) (node (lf 14161584323) (lf 1144034160575987758) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 1022435872735952918) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1812111379) (lf 3227993) (lf 8191048005539336503318) (lf 1812111379)) (node (lf 103365704188044) (lf 1144030862041055239) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698504331) (lf 1144031961552699446) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 1022421580158320678) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 8925921287) (lf 8191183115727181119514) (lf 1269787)) (node (lf 1515577) (lf 8486340030305348829214) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 9372081002112122585152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 1022425980218163268) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 105562042269742) (lf 855774093315014692) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 9298023798844391161900) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 52233044189211) (lf 1044959917515800588) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 828739301008605196) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p34973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35e29fac7c30f8e10d49fa53fb82ee4fa43d58ea70d5a3cba9fcd3f90896113475353f98f861f1c68b8d79083633aa9fbce131de60c1c78053f585423c029f9cf231e020c1471253f18fe21fdc6bc53efa5c62282473c81312b2239a9f4c7170e993a4e3f88dee90d725644354def96562cb40454db58f8a1f0c3db87210f8e1da46e68dbf1a7e4f7c74981bb037e37bc3d787b10dc61bec37c86f11b9236d428a4def9d2606ec3e18dcd0f8e34fc9ef8b2727ce0fc41fa846507320a246128def1e460b8c76f53e181e2022a749c7c71a7e1f146df93e1175e06143e18dcd27be3a4c9f487c31b9a1f1c69f93df0f8a36fc3db87170ed24fba9f0c7170f6e1f0c6e687c51b7e1f1c69f93df0ed24f849f7c7b10f5e1b8c37d86f90de237249f6c7511b6b36d42ac8d909b6b1e6439886b716522c9c32f87e512ee252c49793b51b6a17d49f5c56101154fa623293e2a7c34f8423293e79aee4f963e187f51b994f863e18dcd27c24f8e3fa8d76a7c31f0c6e687c71a7e4f7c5948b270e2e0fc41fa8251184a11cc1cc8f230ea21d3414484e31dbe4c3417180f51bdd4f7e20d8d04a7bb197c6c453db859a0f441d447d98f821f629ecc3a90a5618329ebc575090612ca2d9c2af04e916ae2d5876d0b654f569dc861f0e4e15f42bd82d505a200ca9e9c48308fa16a296ec3eb25b923de0d881bf23a1214e19b833526fd17163de8327030a4bb4303852b917e231c485420fa7a614ac35486af0b8a083c47b895b10a54f4e46f88e112b6252c47b88550b8a1ab410753d18f861d0c3f553b78f464eda318c7c50c611e4e3e087930c7e1f529e7c95b11ed238e48d88e2a79b231c45f53cb914a4f264a5892ea6cb1c4c9b288baa6c71efc20d9362a78f1efc193841907494f1625886dca7874bfc4b053c18f7e100c9b153bf8ad2191430253bd8f7e06143258608a7774df4393536d8d6e4db29dcc71d0eee187a9dbc13d06f94ed624e86d0a767125401953b18ab215329d7c4df011524fe4818941127d4e0e279856f0c5e187a967c7c7259a0f049678335066e4e0a9d6c8591093257442453ab90be205640a806aa59b1f1c39282d705b24b329d4c85d115f256445748b3922222ca9d3c5690b85250e4a18712a74b1cfc3f453a389f24e329c0c7c70ef60cd419b93810c414e862c492ae92c71f1c30d877b07852016402896289f713ec47b539f8ede1dec2d6539d85a60fac9cdc0b705f524064b88900a6631f1c16c81a907811f663c9863f0fb14bd61f687c725e924663a093309013202448c5399821e05429cbc5e90b854e563208514a72715c42b98032a7231f1c21887eea71f1f1c0d2937aa71b1d0439344fb92b625d227bc4fb09ee00ca9c5c6b70da94e2635e86c1053924fe30287610e252036406893f0e254e1e389830d128225944434909901224229c2c96512054e0e27f938189fa00ca9bfc4f509e200ca97ed2fd12054dc69b88974a6fb1afc3608032a6f715d43378620a6f306740d08032a6ef09a4151488d8d6e1c4c4a08805110e24ac4b983110daa14943f248078d6e22dc45d8805100e221c495894306221b5429187129017202c44653698f760b2c9b45375889e0de29b9c88926e3256c496536f859e0c329b6c49d0da94dae497894b11f14da6209831326b31f949ac830ca6cf1c4c48393659296250a9b1c32707494d86167832707594d7e2b285c08c631e4c31887d4a6bb24049adc97112c1222e4a5888aa6b3222c4a58976a6af0354069802700fe052a9aac10702694d4e02a829aa6a30e2c03588b1102b252440a534f88fa12d21b5c04305760984142436186c21dbc1b5534d906a4d2e4af885aa69315d430d534781c2092a085c10d02161df29a2c003000a061a9a1c32f07754d062e4877ca67f01040b9808aa6531b6426c9328a67b1af436d8726a677098414153398f220d9299bc057090213bc259533585760bda29fc53f266612e425b853308fa1442999c4d309aa144229fc53f25914cc63e382d30e4d4ca602a9328a65f015415e808aa65b13cc3935319855e003400082e104ea4c6418b532b92be2242994c29f006212da993c05709b2022a992c6bd0f861df2991c39d26431e441b4531f88ca0d5c1ce531d8382071c1b4531b92ca24aa98cc89110d3257c434531580aa4c5298bc2bb00aa098414f5315853e006c04548d392ba234a989c8b712ca2142988c7b9116a22f4406880912c2242430386090eae1c043e9530f883a02fc106530d87320e6c045530b8f761e7421387e4a6131e0c3dd879b0aca4c1e98287d312c2203445a894d074a1c3c3b353058dfa1c0c3b383a5260725444ad88b8a60301fc2fd41a38aca17a42e0419f833e068c01952db8aea1f1496d862109fa12d297fc97111694bf64028972a5974b2c31052fb8f8e0b4c1ef83bea5bf1ad43c4872b25bd4be61978368a5ef1f041fe92f58f1a1f5a979c7c509e6187a978c13303b14bbe1c98364a5db06141d652eb84ae09fc04552e98f8a15d433584f90c314b9e3e285750cd613e431052e592e64b8e4b288b6a5c30c8c1d252df84e61b2296ec2d3077d4b6e27c85750c414b6619383aaa5af1ef42b386290c094b5623e84d30f1e125a969c7bd030a0ea24b7c97112dd4b463c987dca59f187c3bd83c0a59b187c965c57b0afa00ca964c4810975) (ReplayFast.packedGroup 6 0x22c0a985f502f205bc0ba867f0972385c7a48f351cbe3e6471293e515de37f423a4e258fe236cc6e2849d1b1d37f670b87c50f8619fc3e186270fe23eac28683f107ea37f41448eed05c60d045ec4e178f86385c70dc6450c8e19246c54e178f8a1f0c706cd871b6619346c74d878c9e194c6c34aef9e923cd47648e851cbe3e6415a80e7009600e43538fab0a123e2c25f935106ea0dc49fa4309a7d21bc437d86e313ba2a4438b875115de0c2471287c30f8e10d2701c16f029121864578892861310fc3b487b10f6e1f0c3e28eab1d6a218418480f10116054c2fa817902ea380c2ac93dc9c07156407887c50f860344069867f011a02540f08f351d92397c6fe80e7007202a41258de3a6962072430c6b5191231f464286490e621e643f2897712e6252c4b2892f1206218463985f10bf231dc04593b50aba31b2430c6250ace1814274855918d90c263b487b10f6e1f0c3e28eab1d6a0a8421f830910c24fac02687c50f86054c2fa817902de05d46f18e0d1c36385c7038e371c06039c15583750cfe14cc01c8d0919fa38ac24d93509bc71f143e183051db63cd2430c7690f62378c9ee855d011605e44304de38bea022c07b886190c20c1434d8ea690c31a6c70643098ed21ec43db87c30f8a3aac75a8ef71de6384c1848f230ff225f448888611e7e3c4c780808b01ea03dc2ae8de31d46365c0b180bf268d3cfe3e187c51b8e191c2ac8d969e471ad43e287b71e46370c3cc86d3125a256c4ba87e50ca615646c64f238c923c4c9f58f018f8a1f0c2fa8edb8ab219fa75ac6b516362d0459987310f32286c53a82910c924c543694e258ed21ec47558f231d6a11cc0bc80f70116014402a8e251e020c1450d4eb58ed21ec47558f3f1e46117456493eb1e7e3c8c22e8ac90ed21ec40bc93e29d571f0c3e384011d6a3b6c045817908e63aaa76dc40101ee11cca004aef9db62bbaa00c7c30f8e3aaa76fcedf083e10246334edf991210146bf4eaba7be35fc7558d469db71f0c3e38edb1dbe351c7bcc42518ad3b7e20d841719113b6e3e187c71a2f337c68b8d0c9d6b1f0c3e38b411536106c53a4aefa7d21eac38b87510de21bec4ee8a910e462bbc1c9839b1db63ad4986932f00462ccc53a828514360bdc14884651e013ad638b87510e4603d407b82fb08ca3de43568eb49db70a249f587c71536279c52683cd04e63b6c2328edea7fb1e643d08d0ca7f70c8c1938c8ea7cf256c4514aefa7d21bc437d8a9127f64f9c57753fb8e2e1d4407b806f27d21bc437d93e295df1f0c045932f15de2d029fcc78927db256c4a88766a7cf01c40bb93e29d8b1a7c76248ff92b223fa413c95d104d4f969f28ec8a7bb1f143e193dd1b8e365c32c8dbca7bb4f9c9ee8db0a7cf196c3328d8ca7cb118479a53e38f861f1c21a93f51e463ad42308d7b18ce0a4467653dfa7be346c20d8ceca7bf10242078cde8da31e6439885e10da2177a98ad3710fc91b4632184990fca4dc43684aef8f861f1c21a8b3314362b2453a841315dd3d569e488ba9e77105c6864eb18f3e17049b586d09d5710146444e9392be2072727c7f51a3536d620d8d17883e311264dc3d1079e27025eac7c315a21f1c5418a03083e10d45308aef85223c024eeca910e2e277455ec6fb0e992a4638b87690df21d2c508c4e10f59277674989dd1d5636d439187170f8e1d443a686f10f563cec5088a9101ea0bec55e839315de4f8c64d4aef879e2f5255ecd1707a22fea548ca9115762af40454a9187262a449868a8f079e28f2548ca91079e28fa508c7c31eca4fc475893151dfa2bbc5918a6b05222842577cf650ee61da4986933f008a393c7aa85af0b162bba758c0f70d5a3ac279dcb2716524faa78cc0f701153a4e9f2843f27f527766da89dd1e763a4c22e8f1e9d2736d475587690f5e1bec37c87170ea23a4c5938b291aee4f9c04549dd9b6a3aac3b487af0df61be437886e30f621f143e187b70e2e3c649fc89dd079e37346df8dc927be4fb278cc45708a63c629fcc7170f8e345c5488a8f27f127763ba87230e2e1da45ea8365008227745948d7727f3022c3a893e781ee11d24eec0410e460f444ee8abd17f64f9c04549dd80824fe44ee808b04b211d29fcc72308ea070417d4bd5947e332c51e83d101162f549f3c0b305f53aae6da8eaaa7c70f645f64eab9d564f8c1cd93e6a7c71f0c7558dcd0ed21ec40bc847527c53aae3e187f11d5605ec0bc87f708ea35e2755c7c70f861fc46a087690f620e5c0bb839b199a35e41e78f1f08c23ac26dac7691b6a4fe43d787b10de24ff4a0281791d563a9c22e87f10ed21ec40bc87c50f8637046e58d790c4e50042008472a80b4fe46da87170ea23a4e3b487af0df21bec2b087c31d25500e0258841028136be3248daea7fb09143b493f90f5e1bc437c86fb0f6236d43e287c327fa1fc46e08dcb0c4e2c3c2398401280215846f754018f8e1f0c6a083c50f6e17d42fc8db71b4e15943cf8783260e0c9c6834b0f8e2e1d42586cb0f161a022a9fccdb50f864fa416286f90de21eac9fc940127e21c5c23287510fe21f0c5968def01e21ab41508c831c623de41858f0ca80336d43e187c727fa11942358eb50fe2350468393ff882e320a9fecdb527f71f0c9f853f99b6a1f0c3e3817707364fe49fd93fd086a3ad29fec4610fe2)) (q (ReplayFast.packedGroup 6 0xa7654e8a1d059e0c8c1d2873526c90076494876b0ef21b2c4f28a49003a1bc4036801b00f6286414e894e93cb01040218bd4929f384c7204929958e00743788b310dc6011459386b5008201b400d804300f60c0450c829d0e6a1b2c75a8a710f420a4476791f121821b4c494892b12e2259448e894f13ca1e441c9836106ce0cbc2338a99082e47ba4f2c6f1166229c43d086e3164e1ad401f80190036010c524878906421b1c3b3872b0ac6161c4f28af705f21e3c1698eb986721df275ac01d0de22cc439a86e3164e1ad4020804314e21e8414886d31256259445b8eb514921e441c9836106ce0cbc1e2831f15323aae3df82cf1d553ad601f804304e60c844f282f905fe0b2416983c515321efc755c41707493a9e0e585169ceb0a441c0922e9cdb00fc0218b169cd30cbc1f383689cbf0d1c491c92312962272587c2cd07924f02563c01d0de20104036801b008601ec50c829d161e2b1c7208a491cab0e4c1f883609c8300743788b310e6a1b8c0228b270d6a0104021878914e21e8414883211d9e47c486086d3125625944a787670ac6161c57b878f0c7a16c2563cb0f00f601b400e86f100360a7450c8b3100862b1c5388291233611848f44b0f803a1bc45988a190e6a1b8c59386b50082010c3658e1314921e441c9836106ce29c41e283ef07ba0c7c3d0829113ca2a6436982cb0f7e105c5874e13964e09cc49689e4961f3d541d2492d808600fc444c3f505fd1b2e00e86f11662286439a86e3164e1ad41808ac7161e29c43d082910da624ac496896512b622dc4448e1313ca0c4c3654e318e361d42715d1cd0d52473a712c88b117538869818766910b25c44424e13807e010c17c82ff05920b4c1e28a99278229c200ec01d1c0f1c543a64b57854e3c521b6c36d00d52cf6035836d01592c5e16983eb05f92c3e2008413167a2b7e39f87ea93bb00fc021888d8e9a1c6c17c47b7808601148f592350d8648c236fc73d0dbd1da633d93a4803b007459e87218e7e1d32365c2cb0619007600e8adf0a471d043a6401d8ca61cdc50c801d14e21e743fa8721158d0076593806d003601ec4f2801d16621cf414d86de803b1cac00b851b00da01dc0688a19003601ec365829d0ed229c403e801d0a3601b436584b50f320b2c39b87bb007e010c21282910a464d6417082e31ff11da603d806d00361b2c14e807d003a146c25a87990e562864165801700ee034439b87bb00860f1453884250522148c9b4880704e62b1c9b18a4907ba2a62291c7990e6e1eec212829120c647cc291888c8e4300fc02182ff078a0fbc52482f90f760b241698a99083e1f94191897325c60e92180c3010e421da43e187f516791da63fb87218602010401f8043008a4fa437886e313ba1f143e187b70eea1c8c39087c70ed22c3c2a982f90ab2145c3118b170e521fc44f48acd16ae2f561c98366962f1ad458b8b3d15322cc44f28adf059a1e64398872b0c9213a449f896511ba24ac4b985290da61f941858a1896af1e0435a87c30f6e1c5c1ec82730fa628a43634aeb9296248a548c7f113d11c5e3f88a5086031c5c180875090272564409806a91cf239c0354a6f83e22d5c20f8b76948b0fc41b24a299242256c4b34a0582da022a41fc95d107d272e9e48906861325944a787668603277418493e90de21bec54887230f8e1da418087b10ac2281470380230fee29141c9828514de119417b8aeb17aa272c1ec8a2897ab0f3c1e889c494df015402887c717aa2a5450b8a6f082e4fca5eac7c31c2e015402887c327ee0a4472f4aeb8ee6014c02b85e100aa01447b28e211dfa3c7c7ad8aeb1ce9291602a87c317aa2912703c7690f621dcc99f8be58b5e14242d64af395de2f941e78bcc95df0f441ec8c9295d70c142dd8a0a940b1da418087b10f021bc437d8aeb15de4c3401284970ab22812577c7c315de015452287f717a92bbe3b487b101164cfc0bb8ec115de14247624aef9c823b0475c858b0fee1f0c3f88d6095d71da418087b10f021ca437886fb0d6a2bba41ac95f1069291659c87f3158528163e287c30ee61f1c1c9839b261a4c9c99780530042178409a8a05152a2ce45898af3160e29bc50b8a45064e105c31483cf261128163b980530bc21f0c5028b0b14ca1e645754a0580a2381c7978e311e1a3e4c182849d1409381e0288e071e5238ac7c08e551e0e162c1828a089c0f014402985bb093a39b47038e69060a2812575c7c50f861edc3e38aeb16162a245058b03147218a42b3841f064e0f3c9834aef8f8a1f0c3db87c715de01547518e171cbe0a443568f0c95df022c98683970d4e1fdc3f88d7d19de35846588d731a3a1e8419383cf0ace1d9c3e9935b1299207640e932b063925065ec83cf17e1180603580a706db3a4c40843018ac21eac37886fb0dc61e0439486b50f861edc57785f10bf2022c029805100aa389470b8e5f1d461cd43d082910da6384c77b8ef31cd224ac496830706020db44b2895b1282253c4ba87130ece15a430087e516153a8e3f88b389cbf1fc453d4aef8e521ad45774e258f8a1f0c72f4aef8f8a1f0c3db87730f8e1564577805300ae01c42fd85e50c86389472fc7f1163938de18289f69c4b385c31387f1167229ec5508ae90e6a0a443d082cf09d21b4c98d893e9c2f1fc45104dfd81fa0502577c7c50f86) (ReplayFast.packedGroup 6 0x1adc6e449cf88be46da4e4c78f0bf21ec24e3c45d08c247024e0c6530c9e36224ddc5df130f1db43d8497f8f1e17c43d849518e721cc4642493f85a60fac0d782fa925f17c42f1492d8bc6177c24184b49253194c3248d8c916b1e9c3d2817c914705bc0b687b091131eb43d7817b073921f63c7856f0ef9201e6bd849d1ad11c5e039802305090f9684692ab0a3e4a9a14ed059221a07dc8b0429ba2ce44540fb905e80f71d042ac875080f31e3c2fb87ac80db1d042ae8750806b25bc48e401b87ca01040218e550035007635b87350f4224b200dc301003a00d456f8717060200d456f801d00361fc4595401b803a0c041f28079006a0a7456f806d003601ec403829b111222d44ff8273008647bc14887f1166d201e180801d07ca01e401a829d15be222400e830115be21f4403841f14ed21f6139801d0e5a1e141808adf10fa1ee401f80451146201a45ac417084a2a72444c7f11439201e3f88a9c853b2b7c4e34035803a0f94180807910fa1ee4036801b00f6100401a829b13fe0a744f78a3d144e290c35a8729059e0c9c1d282910f421cd445d8807129622d4519429d80da01ec00d8301003a0f9403c887d006a0a6c4ff84010f720a743968889141e2a3c59082cb17aa1adc14887a10e6a22ec403894b15b222d64978741116e1b4a444c01d06020f9403c887d006a0a7439683210f0a01b403d801b053627fc20087b90082011435a8273111227e450a82cd074a1e8445a88b912e2256c4b08a2d12a21f4c50387670c461e3c2b185b091130c0400e83e500f221f401a829d04e6006c00b82dd05b61cb43c2806d00f60a6c20087b9007e011444488a397aa22d44b88961127e1f4c38c8928911309cc4ff801d07ca21f4021830115260a448f684672336010c76687f10d4e1abc54e91f723ea1cfc598429d80da01ec00d829b13fe100403c87b9053a283c54789db16422f5435b82910f421cd445d89dd12961b8c49786d2853b00fc021829d111226ea14ec40100f2228c3f8829c925b0a4436948a380da01ec00d829b13fe01e49d2842f0e520c8420087b912fe0b3c5ea88b912b6228c49689e1130e0a443d08735100e4edc4e7867713a525fe01f80431112272243ec03f00860f1417f8c9b144e0f644e4403580f22704511872d080210fc3dc80350f0a295c534897f13e60b3c1918bd50d6a09cc45a8971123a21f444c86c70d920bac1a3834b056e132c18a89cd82be4d424e3c03f0086222454849c1807e010c44489c6853b2cac54c829d166d01e603c8791065e279203cc06d00f6006c14d89ff008600fc58b807915be2a944e689c107b227bc5288a43084a0a448f782e91ff527060208043137627a44e089e1084a0a448f7834321952736036807b00360a6c55787f1008628745288b2b166e09cc4e64aaf937627a44f0842505220f8491b4aa58fe229da03cc07b003601b4021803f162e0a6c4ff842d08561fc403c4a7f8d6a247444c86c7068e1b8c52ec37f0f5d28b63c087290d6a1ee448e889912c21b241a5858d0fa5273614883e123d901e600c807900da052400b8077019a01ec00d829b008628745288b2b14ee26dc4f48b3707b209cc14889cc93ff1af459349cda3da4464831846703d6466a49fc6b5123a1b1c45bc6e30e99220644e86d5929622021f2c01d0f72010402186d50ed61af43bc83e5116e1fdc55d89ff14fe2b0449f8a2d0e521e041b4836714ba0f141bf8417064e0a443d087d306f24f9c4b3493f8e3a00fc02289288d9713a496b43e580da01ec36a93890d7a00fc02186cb13fe2b0445b8a2d154a0f9452e89cd05223bc46f082e31d9922de36a86bd0d962b044ff806d00f64e2403c804100860cec52e839d05223bd472283411d991ede02080431c9a3b5c1a08f388dab0074022804100da006c021807b06021edc36a87df127e1fcc55d89ff14fe28b435a8739059e107c14d8a5d086a2c9c3ce832715820a4491f91ef0d861b4c495892f12ca252c45b88a526c60de41e2837f06c124fe49f8a2d07ce2a9602080430f224be249fc7f30dab1ee4036801b00f60a6c5938af70fee2aec4ff8acd14fe297456086b50e524e9456f82cf0e6a1e84148864308661da433e8675155e2a9455a849d09d2189c49f931b0da92bde02080430fee28b43c88e688f6f00743f887b6949321240c347b780da01ec00d829b164e01e403b830114922bdc03c833b00f60e74036801b053629dc5668a1d16562cdc205832107021ad439a87a105221edc1bc86e311521b4c4638932949301b403d801b05362c9c03c833b073a00741808a491c2629dc21a8acd143a2cdc2058e749c271ee49d28adf080210cc33e87f7157627fc53f8a5d15822a9439483cf059e2f5439a87a10522201a5eac2cf25c1292600e83011cda292439f8adf0ea2010401f8bd507660ec459881d697ab010401f81df03aa0ee4598c5010e4d29265248b2a964f1bc436f4af7a74a2b7c111825a958f08bc0d54a998de229c639e874c94931ca43c287b9008200fc0218acd143a27a41ea82cb062609cc175919d23fa220c22688c723fe25b41d987d30c46075a50cca19252923864a588e094331b0c944494f8c2206aa14ec7290d6a1e143dc803f008a2a7414e8a1d059e0c8c1d284e7116a25c44b087d31253188c28b46cb8fee00722e5c5cb0ef9))) (q (q (ReplayFast.packedGroup 6 0x4cee8ab81eb21314cae0b58148a65313cc96d531f83364c5298dc2d307754c5627986370c3d4c26197877c91cf239c2ab530781360352982c2d705b24e4a981c17701154bb6258854aa5c30f7456c52dd8e861fa296dc0b70a294b663c593ec89f713ec2e146c595d61b1296ac9090c0d4b4609985faa597066c96752c984ca0a02929c19b07c24b3a91fc47d096548c60998331276616c2917c7810e52241c4848aeb12d61b1c3e9826f078a0d828ffc56d0b5147de37a86dca3eb0afc9a951f382e60e728f6c78d23e501e62f98089010e020c3c7856d00f24c9c26f91eca3e70fdc31c87dca3e3242448151ef813203328f6c5af0bc2041c0a451e9821e46ee0b681489d9f24b40b681491d9e00bc25a519b85a60f028b0c3e70781171e2748569125624c49c288e311f6183429681f70b8d43062e093cf1209418e15688128ebf108445f875e9ff709cc53f4ff9813203527d5c811112e0c6a7ccd35d0fa53e4e39687d29f170f841dd4f818ffa20a27b2c3f707da10ca7adc83f10053d2604c80ce9e7f0fdc3ed462f8c5e3cd62b786189e5f18d43ea4f2981e2034a791c4e91e0e4b5a78fc8e1120d3c4e32087da9e1b19043ea4f07920e23842944f018ace3bf627486049def163c779c8ed12093bb608781489db7204444b831c9d9f178c2ee857902913b162ba86189d831ca43e94eb5859e0eb2758c7470fd1237e46f93cf0b8139d616589209c0711f425b4dfd921218125eac6e30f5d2cf63fd880294ff1e2453f420f8caa083a368c7bb0da12bbe01b8b3c92fb1f149ea49718f7e4f624b2c7bb26b1257e3dc930692bb1adc75845c5883217124adc7c525951bfe37f930492b31e7c9da453f80ae14fa4abc05725b525563df92ec87af0f5c577487d8f8a21f24a9c7bf17a925360258dfc8ed31f0c3b4494b8f7e4f6a4a4c7bd277d16ce01d85b2928f05b41ce494380a64d5a49ec41726c124ee160931e87531efc1d446c58d6a1b12090c039024109de01d827684f300ec13c4275807609d2248c03d0921123e01e848e892700f424940ab806e02aa053c037014d02a601b80a8815b00dc05641438096050a0a0c04b028104fe025813e8183012406040c580920312061c0490185031e02480c6852b013414a4297809a0a5a149c04d0525049e01c81268533013414c412580720492091c039024524e63df92d88943013c25044a3809e128a24fc04f093d129e02784a6894b013c25246d38d6e1b4a475c96511d5247e4b2891e90c725c4431481792e2205a400c949100121e64a4887890db252443648219292208248dc949127522564a48894905b252441648d9929223623ffc9590ffd235e4ac8938919b2564466487792b221da421c959108520de4ac8836918f256446b425f918e097a454c8c71151227e463889e9107231c44148fb923623ea478c91b11e1215e48d88569243252c4a1489b92b6226a476c95b11d923464ad89209187230c46848db9186236a488c9111279225e488889690f7244443d486f922221ba4a2c91112f91ff64af87fc9197257c465484b92be212a3fdc95d0ff521ce4ae88728ecf255c3b3490392aa1d9a432c9530ecd218e4a687668e27251c3894819928a1c4a12fc86504bd205e431825e80d720640354811902e01aa407c81100d5200e407806a802b200c00a4801900200523ffc7ff00291ff63fe8014917f22fc463897b0fc91d7e3318421030a0e9c3b287bb07521c443af870b0fca25cc4b289030c190e963df83a4875b1efc1d643a78f7e0e9a1d5c7bf07551f4e3dc87d28fcb1eec3f246098f7a1822306c7bd0c1918163de86048c0f1ef4303460b8f7a182a363c6b50d8d1b2635a86c88903015c2404a0780ae281a56fc0531c051f063e18ade8dbf1af436f43018f820c02736c05727ad39a63e392dc9cab1f0c9d24e4180aa4dda709c2bb26a5326e3e092d0966301049aa4b2b80ae4d3a593c05327312c863e2937a95ef1f149a44ad98f8e4d0a560c2bb26752aee15f9328853f015414f42a380aa0a8a25bc057096d12ee02b84ba896b015c25a44b380ae12ca25cc05709712ad602b92c88fdb1f0c3f647eb8f861faa3f4c7c30fd11fbe3e187ee85430154150428380860a0a30ec7c50c39186e3e2861a87871f1c1e146218f8a188230cc7c50c31187e3e2861e84db1b0413644878d7e121a068c05101a1035602880d48dc31af4370414b80a6052a0a6c053029905460298150829f014c0a740d380a2034a066c0510199033e02880ce826b010409a414980a6052236ec6bd0db90a0602182808513010c144428580860a12143c043050d125e022849687771f1c1dd43bd8f8e0ef21dfc7c7077d0f063e383c08fbb1f043ee47db8f821f6a3ebc7c10fad1f563e087d493e71ee44f949e18f722782557c7c527051c5e0218716954b1f149dc4a9d80aa4e22548c04525a92a3e0c2931125a529a61f0843c8ff71fec00a4a579c4a0c42521c4b70d7e120c3be4a3d8efa04645114a338e3e0b6416b877d144f15dc2bc803294471c7c38e80a326f9285650a91bb08ba46c250ac45f08c2494a507c0270afd281e2978481890212d24fcc76b0f5927ce3de87bf1a7127be395827305d5279632b8649175527863de87bb1b8d27763a086bd0de24f12496c92d00ae178a4edc6c10e3e0a1417c49d38d6a) (ReplayFast.packedGroup 6 0x48aab4c0ed012a0332ab3c043007e0bf2ab2c0e12ac70244053556181d60374716555faabe393419e8e42aabf0cfc1a08ed6aabb0acc1568eccaab7133c2658f82aab355644075471906a51c2aacc835024d555e1ad9522aaab0254068552f89ae54ba71cc3051c71554e41380c0aaa3216441f813eaa471b04a91554fa5fe2262aa6c5370969552e0ab8140aa93039c76d5547809e012c73d55458eee1af435f85e10bbe14cc25a4f9d9f3a1aac3528fa29f3b3e7c3508f9caa6754b4a9955438d8255061618284aa7f3adc2c58ebeaa7b14eca27553b9c7e1ab472c55398d7e1e4c24b55378d7e167c24b553580ee020407a89daaa673af43548ebeaa632444408552f8d7a1afc2e784b6a8f70c14a3d552d8d5a1abc7ce552b858a1d32a94c4db092d3d167618f4508b63cc2a93c17b01160b0417c55258df21d2a508c76b09c62842a91c2c1050954863c486c3068d547e7548e9f068238faa8ed51d1d521174752551d88be118478b551b9f2e3e942dd8e82aa330b141ce55178ed61f52a8ac90b279a0e9aa89c199032a00caa37c16f28dd17662ec877caa230af414f4b3182d22cc2a87c26105014886185922098731e143c08c38aa1b0cd416b83baa3eb1b848fa86dcaa1703dc2385009a01248341719264aa1315840798514aa0f066c31b92ceaa0b03bc8f754ff834a4e04a7f5503a9fa0f02a80c911107553fe0d294fd07854e063bd9380a9fb1c9416b82d912b553ee986808b0df61ed2a7cc4f30c3153de0168284a9eb1cf4378874aa9e716bc28785ac87d30fa4a00534f84e64d3a4acc6b712b153c63bd860f0c2a4b341e154ef885a1faaa76c3210f46218aa75c16d029d53a603f8148a703188427f9380a9cf185496754e589e62c82a71c0e3062e029c7498890a9c30ccc0858368a69f5114190934ea9bf0b0c14454dd91c2149aa6dc13706f5257624e895ca9b30b341d254d782f2535607b825aa9a70ccc0948364a9a315bc3199348a99f066c55754cd8336532e2ba9314a7bb1f1c9ee54c9803a0a4449988a906f9531e0898adea98b53146068627181d5316312862b183d530e37d801b0115530637884b88227044408994bf8f4a1df2a5ec1f728a152ee1a08274a9730534a5bc11302221df2a5ac49f1063236c41854b382de174c0a554b18e32144a283c5070e4d52be19a82d7078152b60908387295722cc41d54a9897e11e40919489091d529e3678294a94b078406654a381c200dc02580fd2943517c407549f8e4a1452a4ec17701de4ebaa4dc7490e4d52661ad8134a92f013c025914ea92b1d0c3f7547b9022225c18c49fb882610142058ce093eb287c4fd841b13e9219ea3d8866904b123c4618824a92704fc0088292a9231e3c3d7548fa912048aa46c4d9097118be279862ea91718f42d65489918620f2a43c7191d4f071c75354858e321c6c05b8ea705f5520e26288128f2b1e543ee54818a061c9a2d1c59b0b461df2a3fc53701a151f69e48864a8f721cc14a5479906e20aa08ac1150ef951de07e8122a8eb0994142547380ce018c034827510de20ec41194718242002c053546f8ba60532a36c45d071951ae4378822a8d3207c053546781fe048aa32c5330bb612caa31c94d28c32104a2fc83502455176437883aa8b70dd412e8296a8b311f424b5451811e5142a2bce931051515609094250281514e04780c4a8a3030ca288828909b040c0c4814110862132a28ce930151513e04a80ed019d513627c86730c41512e3cb813328930d941b4944785820a0aa22c32107020d1a9d7c045275d510e6578bff079a346aa20cc9f07922f5aa1fc3d3078e2fbaa1ec62b0c4e367aa1dcd671a620f2c6dc54398ad215946d054378f2e4e4c2d754358f02257aa19c093018550c60bb825aa85f162409146ef902224443774e03944e177a6dbc4d31c0536be12e8274979736bc6db4af395e60f5c1e583d517954c4e20e82cf261e4c4c1d4432585a60efa138c32504e20d2aa16c5650b2550ae0b5814ea85303bc06954278242509641a8840a84710a4a10c7390fc9507e0fb9056a83b0c849c44f938f063e4aa0dc8211071506619183c7074d505e087814aa82b1044165830ea8270b4c1f583baa82304f41bd540f859e4b4aa06c4330fd5259639c8964a8171d1425886dca81309cc3c486c6a80f1c441d65405879e254a98dc3df263550063ca87d6a7ef1e541f987d6a7eb10741678954a7e706141d553e984e60d1a9f2c5670c0d4f8e21d807d87ce01f29eec32f14662b629edc4e90e7614b29ecc13d0492082a9ebc291276d4f5627b8726a79722a43b353c591264f06457838ca77f28cc1e052ed8e8a4bb29ddc70d0c094e5e3c2872d272d3b3e4bf85f100f23b3a9dcc3c3037e0eea9dac09500654ece39b930aa7571e441c987b0a74f05a40a453a585220c329ccc7a1052200749e58378a72f0f643e953898d6e1e849f6407d865e0ef203cc07d00f139d639d8e74a7070b641df537b859a0f449e3430f817e1cec1875377a756092a9b4c327276d4d8609e87a30aca4e5a977c79125dd4d6e39282faa6b304f43d193a6a6af13a405f873b0a514d5619383a6a6234c441d3535182de053a9a7c89f0ecd4d2e277868083530af415041a78352069c1dc93baa6931e5c09985ac90c3218418e5343865e0d928cdc3eb2335)) (q (ReplayFast.packedGroup 6 0x1652b38c6b72ce1506629594189d7300bc0188eb8ad0b02940ea56838f7e0c9c58787a31c415a0622291b6acff4f244ac567d91e2240ab3dc52b075159e62ba877cacef1c441d5567592022262b39c4970a3159c63cf93eca6e70c349b986d284db0cc413645c7893a171c4ac566f815e076a305c4e90c1509b6168826ca3e31ad48f8566d89de1452b35c02f0355045608a81aaa21b09f417e5059a0b208148865109a226081482e5055a0aa442410291caacd3417c88a820523cd44ce899913d03e640ba899c1ef03d6421283ed07d2382441c1029052a0fb41f489981f3205942fe84f90bf040a4082b33cff31f6a08147eb56658ace1984274860cacc707cc81554fda9fa4e041e0566197662dcc1488b5cacbf1adc3d082912c51218e431891cacbb46ec0a4812f06c9596e38c8510acb3137424b513ba10647240f5913aaa63133ca9856579a1a102c644565582ea04d28fec3d323f9594e2b3860aaca3014c0288240890b12142bf496392c61c9430e564f8f7a159c184564da9fa4e041e15503834a540a0a5c10702951b1e39487810d8d592e279861cac935924a89861b0c3a15f427f8032ac9315ec27e8618ac8f13cc05b851684db09f41365645865e466ab21c2d305ed5906a57919b050558fe1e98313059627ba48cc4f9123157e639c8669017e57e43f2563d83221882a6cc323079a5362b1dc37f08dd530e37c94c2a77f1f1c9df41a78f8e069a368c6b70da158e611b80d291fb058447e40ab854e02aa1a8c17306a1530626a94c0a95b057ca5645c78cc2171a519c7c71465290e02b8a42ac3b1344b0e55b18f8e56c2af0c0df2bc1568604995a0a97b0364a5e54a382ae528aa64c7a12991539e30794e68ebf198c3af5637864e58dab0cc15f2c313c660298f18ab17057cac555a381be568aa35c15b28d5566e06f959aaadb0a9cab6562582ba048aa28c0d928a15276162949ca94f0ab4a5354bb856252ea40bc6bb102d097e35d825ea86f14ecb12453589b214d2a00c3fb280104b6096943686bf0b041af55d3857e574a6d7c2a71b5d52660b9949892b31ccc4ac546589aa5192a29c0d928a54ece33493b2929b05544a6493d8f7e24f2aa9c0dd0636554c447545989a65162aaac0ed2aa954de26e9536a47f134c91f4a0789aa281a595c4d316552b060218ac0ac6f0b3420d83a4a0fb07ac0f7907cac170cccb055635a6fe214c0c983c0a6af19849ab563387fa1f6ab18c24f049a022ab17c4f30c6e1872b16c52b075558ae1fb87d6ac530c244508378ac4f135429984b8ac4b08cc79456238096056c4095621855a1b0c12e8276ac3f03c429d822d1e9150be07f8161285d587615c961b82ce204ab0cc341024d585e29985cf29815856230824aac27118418e5611804a125ab07c53b1e5158360f295808daf1c6c17b40a1912a217a04fc0a1013e1c9a29ac6d70a6a12d2b05c3310065384e1308e12ac131d0427787269e3305ac78c5607864e0df49f783a4a6131f1c9845605832e064c9be45dd8d7e1af43bb85dd2c07135425a56018de21ed2affc6bf092d57e6afc820cabfb03bc7a455fb8aea19b430c55f990ae25e2051c2d501454e869d090e2abef1db43d655f58c3e085c30c51fd84e647f2af9c66f1d8957c60c488491065518607e9460ab6f131c23c851d2b6d51de0aa9476abdf022404285810bf557b674995caaa6354c437555eb811e57aa800c0d9200157ae06c80a885e30bc439355c78a3a571aaf4c0270199579e26588148033008400c817509c2022aaf2c4d70115568e04995a2abc7086406655e183fa568aa9ec2332a79577e2a28221289d577646d806aa8ff03c4a3f55db824252aea55838c822f0d041c64115822e0452aecc4e52b3150de0138021003200b4a1b559982f25662aebc3332671575625195950925574e36c829eaba3137c24b555189b212daa2fd551049523f62f7945f11f9573e090934d0495573626e85faab97024405455c98cee564aae3c4c1093d5716162808aab8718ccae0c56f0c3d56fe077955d8a76034aa30c15528c25572adec2bd073956ee04780d901854ea612593a9071556e626b84b2ab6f16fc24f55b585864c9aad9c107029926e62b7861a936f26e44db808aa907013ca4155b18f220cbc9a055af8032008404555a984ca0ce21aec017003e022a1a7c35d069e1df2a38c2292b51209674994708027004c0058825015156b627085330b9e12ca1afc34f05090d4609a835106be1df2ad5c15d28cd56a62e89416ab4f13840b785d10bf5543e15d950eab4b217412555a38a3e030aad0c1f7060a0302acfc1f72865528601c94a0ab3b08ac8f7559b811e029aa0bc16f282d566601f80f30115565e25f8479093e123cacac8cb11a9564e3a387eeab230f1c2028952ab1f19dc758558d8a82151c393546b8b760502055c0ab28d636baac5c0ff06820482ac4c10f15bd561e01580d0a603020c98055858ada17c43c785aeab07055407e81fb28c5560604980c0aaff1dac1fe87d6aafb55f478e845b1e7155f622884551e2d55ee04c937caaf31c7c17d557780a6043c9be818d029155d6aaf8ed31e720d0c72455739c7e058475f5571867e057c090556f82aa557607e813eaab704649be4fa1aab63e342638fa096af55745ab8eeeaadb0d0c6d74e5982ca057472c556b9072) (q (ReplayFast.packedGroup 6 0x2dfcac7866d1a4234dc39d80bf1e46154c3a853c3817e3c8a8f6d79516fe195432886571a425e3469851958c6e4ba28c8c4d7096d14fe27c86710c31045629f878f02292a4e24a96468a7314e43934115822a34dc8f68d4315265e4254ac3f527352a4e5498a95022a34dc5578199032a4df42b787c50e7e4f0c99682db04d61df28b3c5a9038a16ba29fcd190fee1e4c6a141158bfa5e545498a950f26350c31387f10fee351468c8e550f821cfc3c7863d2f4204540bf853f12fe01e49868465016a076a29fc6810a7e13bcb3685592d8104563c7830122ce1ab43578115232a46442f897a38ab21a0208ac78f060204547d1807b0be21a028b3d1671d86045604f8114af43095c12c84692f3f530c3d755c589c65712bcad7952f3b1e34786579b8cfa3ac2bcacd432f2a5e42bccc56f03225132bcbc191155d5e566a187f71a325e4e21787c0af231fc46a2578f86421e2c184578dab1e3512bc5c56d0be2177aa49c84310ee524abc4c08f01815e1e226846124d95e163c687d4af071ab4957534f87a64d3abbac4ef0ab21442b90c2911af95b26bba86392d91213e400884f030d1e5e099879706d15ac69cb83d904e65c844b35413a8265ac48cd578187ce04cc3cb9342aeff15a432c8efcaefb122408d85b0aef74d34093577981fa5282bbbc3cf079632c2433c2a710cd5a9626596a4a65b1f1499655bf844256faaf0c0932bc1568606e95a0ae6b1e6cb9a53298c6e4ca2a04c72b28115276028949c86bf09941af57758c720fb40cd83c10ede1f72918c76f2461397e395940904e6397abb9c63f07fa326abb8cc77190a12746365719864e5c647555365859e4d9475546fd8ace18a49dd87d30dfa1c049f6890525ad5dbe20c841716bd5db62ac854aaed71cac9b3576999525b145b2576787ee3c4abb2c3cd18595d8e13382a2aec31cfc3a8575f88320eb2baed39b0e364f0a1c8c3f1072124f697f893caeb7105c61e574b81265d2abacc0b705fd5d5e4058310aeab52dc0a4575392025ada755c3271d55515607e9454aea30b3c1d256d183225b42ba7c6491a99501e9719385280d5d3641b9476ae9707dc42657498e821532050c0e7063a028412553d58e824f52ba3c63313715d16026804b06f9501ea03860cae8709440c881d8ae6f1c6428b52fdae6e197c97e5741891216c2b9fcb2b0bc15cf631996e6ae77199c6d85739a79a25ec45e89090ad2196c3f287090c19219e12e886704f119963328d62ae6f1cdc32f87e4ae6b1cdc33287e4ae5f1ce4b9753a1a7424ac2b99c7190e995cc64a98bc4ae5f1cdc636547d8d6e51f400e572d8316051c11e572b8252062c0a38118ae5302c427a8514ae4f02fc334908c834f185c0d3572589f21862b91c2cf25d55c7e010971e87234e6c38d8390a7870fd41c897230e994bae1d293c30fa50e463a6875109c60fd405b856107220bfc97584748afb0544593857cae4702dc9cd82ff05a25502b90c89b068d5b4631b96d0ae3f01c409a571d8d6e1cd49b3439187220e3c04585610ea15c6e0298051047154ae16086d72a555c6614888b927ce0de29ddc96712c24fb448093baae2f09442385715a96e05427aac93d1eaa0072b89d44f2c3e1452a6dc37f29b55c463a08750ae1f063c1df570d857e0a8240cc72b10315c2e1918e20ae130c8c1a5570784e65024b82c9230695553e19182cd04e60eacaa7834aae071084a6c570188425c04a6c87051c415c0621086670e1e25cc3f256e387da5b8ab7fd3ed120a1812779c5931de61812b7ed2ff12395bee47087510aa64d5a4a5c3d112963e4ab7cc9072d3713a4b4d56f787ea11c2b7ad2e903664b9ab79c71b05f55bc631b94f8ac8f18dcb2356ef81de033aa07c41d281d5bb60cd919aac6718e4b1956eb83365912b73c1912dcd559e39284fd09fe559c01956e98cda3952b73c66f15ed252e9e1894a86a70d4c3be56e58c3206fc31053a585960c4c9d256e38c721f743b6876f2dc55a36445968cabf757ec38c96c6adc7066c31c83c10e4a187ab70c04300820da20a5c16902955b7e258874523e950561899414a70f1adc39a8291270d4e2e148938aadbb197c78056dba70a4eea387c7bf25c61c3a97ed2fd1df95b662b0932eadaf090411e809901a15b5626c85e2ada7555411d56d1816e076ab67c6711d611fb633d87ecad9b0f9ca8356cb8ed61f5ab64c19b25995b1e33687e88e1f1c3c18453918cf64e42b62c6752d870644b17566d8ab259b2295c52b27c95b0605a80b1019a1532b5fc5592d7b13bc289497189d20614203866112e15aee2ac84ef25b5509e07e8155284d3d6e7ad8140ad7305e412d56b78c4a5adaa01c7fd02aa500ab5bc6471e0115f62be9314ad6b13cc28a56b38d6e1ccc2748920ad63063c21d56af8e3a1df2b4cc3270f065a62b56c791065e28cc8b056abac161df2b54c5652ce11c3e38787630749187627c861cad331594b4c56a7ad024962b52c6c309215a8e31493e4aca718a4b2956a18eda1eca8b0c32f22c150463d19410ad3f1dbc3d9569d83ee426ab4dc73b12415a663d1895e8dc3015402b86e0ad2f1c9417c5695852621e442256938c525a3ab48c089053d5a3e3308f00a0f302fc83c460b8ace182ab46c411061d5a06b40926aad17110c22d91d0ad1303fc0905427a84e04fab43c039007a) (ReplayFast.packedGroup 6 0x3b347738edd060632246418c87187a311c63a8c390d8e1e84190858310c5601e00d86f90d7e5744c2198411682334ca7d9535300d610e6d38b01197e53ec1399535182161063dc86e30d7a1e0cc208dcb199a320c68382910f420c847818f0b0b0651f2c20c6f90036610452a856129f56106139983b0ac227a2c1dd54307ea60eac1fcc3d144209cca7d9535178d5bf6a0496fd29b160d6c1a983093d327a44f694f8a72b1c749ca583d9d4a0b8475758399282601c6694941b0722502c1dc71f05ed60e61ec83d1194160de09995feb06b1184c19c6ad1e59581650e8a212c0960c66ee8ea505c63a7ac17c9ed13d258121abc28306ae0beac16c3051d41398e7318e0903d63a1ac15c7790ed60ffc0e18366b05330b46a383c91afd609eb0283c0b04b0204042825aafdb05acbf658239e2e3b4c1718de6b0430ac415a8ed0b03f12242d7581d8e2a1d423b1c4e90ec5606e3b587b0b0330fbc23a58178d4e1f4ac0ac2b501ce0c72c09c6bd0d7e174c25b58118c221a12c07c5a52fe960363fb8ad0b01707040d68a22b0131de4bd8871f0d821dac1f8836329a65ee49be80af05f5601e6e6980584e630b2369c79f0da529163bc876b14891d6e38e875ab007189c6e255138d821afca89580187de0a0a1a3c323079e0d1abffce470b163c92bfec76b038e07243ee57fb84e6300254ec2bf15395fe63bb87790ee21dac10d82151479544ea898aa4afef06cc1e057f589ba57fabf9c6451ae55fc63228dc0afdf06dc09581cd144555f6abe8eaf1d52113c75257ed8436096ab38d67111715fae0059624afd3534c057937caaf7043cabd57e78ed61ebabf2cf3d1e42116c7594e399c723c52bf1c32106f15f8635f8ecb0f565744a9f52bfafc21abc35692beafc3478c35491deadc31c6c3a653dd8f225b849ee57df81c25f760ae824aa7c313849f057db8fe235c2becc7f11abd5f5e27496b72fab5b044835269889a49a2be9c5f10f595f461ac839ca9f31be437d808aa80f256408a53b1a586426c28f92bc932f265c5508f818fe21fd454d976715053cbe2ba94f8932f265c72a4a898aea3e02543c4f9280d265e4cb8a8514b71d0402b805109de4ec24cbc9972f3a2a6a4cbcf2f0aa6190c02a805100a61fc43fb8aa1150627fcbc9811514b6265c4fe8733017e0a44814813d151219b42f88a8b1e462a1a797d79d15365d843f88aa08e871e3479746e18e861b8236ec6f10db924c62b4892b12624e1447d977f0d3e1702adac0432b695f3e26b946f0ba600bc25957cd857a4d4a7c0c05300ae1792061cf810185473634891ccabf310a4afc429786ea0a5a9d3c107274d579602b95e4a6eb1cec19384030f460a449b6892b12664b8c40588a91d564dd49b7550787c2541abe5c2272b11272e274894913964db29b1c97325c625d444d89770daa2bac39582cd06460f34a6c878904e650249b182eb068e5be41a584090d92132c15b89ccad1b1b041518f1092e3101c330885109d20b3c0c289710c1a1154b468906861b1cd418657c992021d8477e536988324da2296c4e92efe3c7c29657c7819a47bc9c157c583ca4232b9cc56f0c6614faa03c7470aa11c2e32d85692e72501c1d689730e161f92b1dc417064e3aac1bc83c52c755f0e26a84b6af830c8c3c292eaaf7f04f4b03536d8f3e4db2bded2ff1d555aae3c887c50e3a13fcb5556af8f8a5abc31057198f321f9230ac6150fd14b663d0971892bf159c96c47638cc218223adc0b10a2d1d563b087550eb61d8c4af4e2592d22baca0448198d6a1efc1668818861b105c75582911c4a0c32bddc7911c264d4c15e8362af730b0c14142d7866a0b5c1e1511d85c64472bdbd07f238607ac89a538785960c4c9c3536d8e664db2bdac09700655ecea57944aacf31f14b3c48bf8322187a3aec7650eba107c45f8eb4af631e44021804106cd5ebe0c79160a5f31e44a698129288e4be2bd6c69925515eae41b87ff00ba0482bb6c4ef2ed9238699a82a0861f1efc187455587f25d62187c661030a13a4ae788bb120e0c3c9fa4247883a1954123824910a1091e20e818509d2214412388bb120e5eaa187c7650c19091e12380bf0e7613a420e82cf0f7e222c47096c1061e0c449ab82a90aaa5522428c18509d24c3c428938525c65eae30687651d6934c63dc8d30af530f4460057a78e7a47d25bfc0bf2d1e19845bf56c18d6a5b02bd2c26305b55e8628881d30a2557f610995fcaf2b19546c75791883e109466a578d883e2d72b7cc2ed01c60baab60c72b1ce95a4e256854aa85b17a4a164939859a24e2af9c4f324c718dcaf9523b8cc24f6a841d26321060c1491d567f859a10841d455cf859e5a6a9edc6cb0c523e6242ac8551116115c187442d885a1f028f6c79d0fc938860c893149a8b1b5c3a84a199432482a6a1c86d116134f63dd83271c424d8a69bc79d25f934c6b7c96929a5718dc34045c78f3e171a690d67f120d346607f8cdd82ba573a64ec4af23e9315627c862096ff241c47093da949312b42f248eb949220ca2e1c78f0f610456bce8d43022a1fdc68c4115822a34acbce8d430f061ee4bca8b7f0c5647b466e8c551a6215942f4813d0f46170c47a88eb100a164c08d8d3d0d6a1ca4184978f0fa60c7c64e83c525dd3156bce8d430fe2351439f8e5518aa47b408a8d2b2f2a))))) (q (q (q (ReplayFast.packedGroup 6 0xafc3d742278d7a1b0411382a31df5089e0968f39070a0e0419d86c106ea39ccb658227010a05a4142955ead970cec0968f390d821dac083955f2a860a147b880890d9e3d64c0987b2844f05240f08227043608c47478eaf1c3e036cac09605904e21641254e7780a60154c014c87990e0064b65871f0ef2322461e83cf18b258141e04e239282351cbb28cd2990f00645108c79825a1dac3bc83630d8231e4bdc812d2fcd31e6096871f05f61de4bd8876b2fd1095635e8019190d067e9d3980280331af436082a304aa006421a8eff18f20a44c21819f1e9e0f2c1e48dcf2afe30aa0cfc6bd0d820a8c12a8019086a3bfc148812d1e7a31e41c08cd1078a067c1fd8dce833f1af436082a304aa006421a8eff0522067cc21493f8702247e1398ed28033095409686bd003231e4bf08291166e247c7d2843b2fca3c84a8283051c45247e35e8c79025a1c7c3bc83c30876247c78b83751cd6086ca8e491f8ef21c7c1e186bd052204b418283131856591466883811c32087ca8e401984aa1af436082a31de2247c5668ad10031247e35e86c1054604b422e8ef480331af436082a304aa3bc409687150ef21afc3b58d79003200cc48f8c010e9a1d443d884e52f721bec766827305c632c46f0836701ea05d41ae491f84aa24fa00cc2550d7a35f46bc86c105463bc409687150ef21dac3d787b10dc60074495891f127e3004bdc94090ea21bec7668cb105c60d9c6f080f5003124fe3bc941284ab1af436082a3025a1c7c3bc82551cee0f8477d847507823bc449f81af305e0b946f04e7784aa0a441f086bd166e5f8475942559cee1af436082a330863bfc21e86bd0d820a8cc218255078a119c75086bd025a04546a0876b0f5e1b8c00e892b123e2014bcf8d472afe4fdc5f8940919415e7e3c08729302d0956550812d0ed61f5c23a825304aa5e7ac01ce7306ea3bea73bcbd5059e0c9c35e86c1054661241e2975111764f2400e8dcb1cee373c3c0872925d6067c77f84670d4e3a8273bd57f27ee612a0cfc6bd166e372c59c812d0ed61ec41678327073e1c743bb86c10d7e1e0439492eb0c46600c30c8aa5033e51c421e8e7706ea3cf2c01c6bd30056126096839f3091612e35e8dcb18565bf4668584988ea11bc128843cb08f094423a4bd5825a1dac5ea5845882e610e08a829118b161066158be305222f1a096c12d1c0d60fe0438089073960dec1b8ebab07313142618fa6b06f3a843678ecab067132c2688f84afa305ccbe858278d7a1b04a8857ff9be237dc2c58dd6afc329ec59c8291144154fea9f8e3eaeb7072c3ea572188ae11647524fa5833a06849be4c7998f231a27bbd7ff1e593ace38f8779304d36eebad8ca098f35c846774be588c23ada431c16d2b5e46ea359c6ad1f49160e10f9430825b1eac162876b18f204b41c9839b2a86218c27185830d6636ec7bb8f210d5a0c147598be51c451ace6418a1d144260fc04580f70d6536ee1cd87ab0ed60c2c18193791c2a2f9623580f700a21f5ca6145838d7a0e4caa187ab0d820b1414f871f0ef21dac61c8ecd08d61f5c1dd82f730723bea096c5830f561af436082c5053e2f941ce8dbb025a4facc218c3906064de29f5cc4718d210345af5379b0663a92096cdbb058a1eac2c18be5073a31e46e89843025a27ec934cd1d082e33ba6e8c71f0ef21b0435f8a1d188e2884634840318b24de41e14dbb858a1eac2c18be5073a31e47bb86ad30863aca63cc5830f560b1438f8c79086a10ec5f297af073904b638f82c50f562f941ce83e90eee1de43b5801b1b7616bc09697d107820684c20937c9b771eaca9984e3058a2f941ce87770ed61424c1b85ac97cb1ddc3b5817702e62f94a994c798f561c7c1c9846508d2550c17b8dd10726550c234839b0f561af436082c5053e5f84a998c390d66138c1488c83143a60fa2c1c7ab0b06611c6dd8c79073611a4934953298f3611c6dd8a2118ea287435e8c870b061afc3d5843b27d6554463c85e91f221274c228c6eb08f160c35f87ab0d7a29ec53b8d0b19f25f8421d93eb2aa233fc2f48f91093a33ccc22c55930395f8668387ab0e3e0e4c23284692a86324417b86b304e62f8a6ddc5830f561af436082c5053e1c7c6dd839308ca11a4aa182f71ba20a4461c4dd18d7a372c6688c2b04e61aca6ddc5830f561af436082c5053e10d421d8dd105222ce46e58b371afa36ac9f58dbb0bd21fdc6e7957f07d25ee46158cd104e63b9a9f5c7ab27d654cc271954502da08d4a7c806d0bb94fae3bb82230436177a6e8cf0b18721a4c1118f108b0737441cb85830f561af436082c5053e5f84c2195331872138cc228a7b14ee4faac22c6bd052235f42058f2108c23acac21c3970e2a1d4407b94012986610656898078fee2d02bf0cdd1072e6074934ca21143a0b1427193ea9ba3160c3d586bd0d820b1414f86e30ed60e7404388a302ee05cca99953b2a8a30e4bf08dd118d231d49348c78afc31eaca9d86e319f233bc67f9269afc217a423092689ba31af41488d7d1b5636ec20585e91eed30e678586ad1d41218e1c995430f561c7c3bc876b2a6611ac3eb83bb05ee218cc1c8ee50d523b9a431cf630d523d7a2c1c76b2c56160a359cee70d5a3a7a2c1c39b07261eac35e86c1058a0a7cc0e95430d7e574437186b30d7a601c6e88ed11dc2) (ReplayFast.packedGroup 6 0x607435e86bf097a018c3f187ab1f1a321c2628e7906323dfc42284b5105a146c29b959f1c4d1f8e07a803f1f0a60cc3f184c31f1a05b47bf82c5264d342e0268d0a97ab3c946a18bd501fe01dc41a812106760d0ca918ee09a8705dcc0e80f5007e01dc434816102aa3e1473c84e1265e3c6478182c11dc2071c7a982e12ad92f967928eb702ba3a5401c80e7102620ac5f28e272c1a0c14685d8271e052f9601c8eb702ba039c74a803f303a046c3bb87790d821afc028809500660464a9e8f8903d211849bb48918d820b7417194471dc101dec138f0300ee39e40aa8d43007201344208319101e22446f880e31e492cde0758f24912300fc78180771cf205546a18039009a210418c880f02361ddc3bc8f2501ce037475b8e2700a202540d7955a90c71b3c37643199cf21af435f84bd06321f8c3d58f8d098a3dfc25a84b70a6614dc2da8f891c4e08144a647e3897a1de43b886bd0ed63e142619545166d0c6678a8f8280ef3c943f18f7300ee035c07180e701ba37c475b8e27012a086c06640779e060aa47a787e31ee605b40268891007201dc18c880f02ba3adc10d8d0a863305b402984bd190e3e3416287ab10c6022c10d8043007e0c64c1a831a80ef3c0c1548f4f112201dc0408083303a0c6c78c8be49e9f1f8c7b9816d1e06013401c8f2505520c1471382310292009c06680d701de03c475b8f8302ba203c78ac4cd1f421eac7c247e39e061f8c1818f248fc73c0c4488f2505521f8c7c180eb08960c6a3f1cf031e4a0aa438a840111221fac22580190fc63e24a1b8e2701ba0c6a73bc21904b537463f580189a870aa47924d0b88d2096a67fc04d055a203a1c4c3891a8609d2643c4bd3066131463cd8131efd2b360d6810715992f560e38f52966f290c7bf4acd80a6288a149c2ab06ea0a4a53bc18d26f924fe3f7892b8fc6006248fc40f187d201635e86c106160a8c78144198f121e1461243f39ada09cc5fc43e981b6039c70a42558082602a113c76b304e3d3a096ce7703c6079470240198d820fa449f8287100a006435e82a3025a3b34113839f082e09546dd412d8d820fa449f8287100a0064096836f1da6247c35e97e10832201400c84010e3e1de4c22829107862cdc7d24227844e1af436082a307d224fc14383f3100a006476683e11b7624ac1398bf0844f1af436082a3127e0fa411388050032100438f87790776388cc218efa927f00641f483f3100a04b449f86bd0d820a8cc1d8a76927f1c5445b492ba7fe350220cc019100a24ac20c976f1705106600c8805125610642118c5892570fcc00c84010e3e1de47c5491f84aa30f21f9c01907e6201400c84010e3e1de420b842308162e4468e8ad1159a24aa1f4c80500321004096871f0ef25ec41f4891f082e108c2058b911a3a2b44495cfa50785247e1f4801907e710046e893ea87d31b0438a83e907e60fbc64343f38d7a1b041518019100a0fcc1b783711cce014c63c43f38e2a1d3435e86c1054604b477a97e130110fa609687790ed60fc41b143e3881a100c5c14227900a00641f183f30806105c11393f718d1089e1f486c12afe0a1c00c880507c60fcc201812d0ed6089a1f4c76b2c550f8eabf83e9127e1b04abf801907d20a1c3b587d707c620140968227844e1ebc371892a87e71dac3eb957f100a006409686c11a822fc448f84471a3a0fcc1438ca104e62f54495491faafe201400c891f27ee34742058c58923f2fc46a0812d0d820a1c48f8ca0927f201400c840b127d29de7a5836f1e2924ae7698eef06de2a747664805803210040968715100a33bc2398751025a1dac3d881790f5e29dc53d80f729f120166238a7714f60064200871f0ef227ec20883c31f4a2dd200cc12d0ed600644028cef12565474685975b003233fc6864d0b9e72117478e492b803220146778a7714f61dac1e287d71256343267fc019100a1fdc677492b87963acc67048058032341c096876b0f5e1b8cb6588052afe0fcc1f18be319225bf4670480580325b2c1e2812d0ed61ec43d786bd1a1629ec68387151a1a1ca43c087510ac233fca61892b1392201467c862b0fa533fe3718a7b0ab2158467994c312b217d467f56cb8ed604b43d787b114f61f5c23a817926231c543a880f729853d3e54e87ae9cef39940fb8e0a8f6f010436086bf01320424019419f830a192c31393108033067c3db83f50031387e16692ea80331edc00c8bc71906067c38a83e107e2316461e88b72df9287697f8a7e8f6f1c5436087b7143a321ebdc874c943b006463487b7127e1af436082a3025a1de43b58367143a321c70f8f211de210ec10d83751cd5387e22e8c68990f04b4a8e4a1d978e31a450e8a21025a608ca8e817101e62946a7c8e06927f2f1c641812d0d820a1c49f8c3c8f6f1edc1f5819e8f6f0064634812d086a3cf422e8f2084ab320c1398bc6833f006412a8c87033e3d3a113ccb12ff635e20cfc12d1e7239dc113819f0f6e3aca0cfc12d033e3ce473b8a511d65067e3bc871f07823ce473b86bd0ed65ec41b183651f4a4c5c0cf4227825a3ce473b87790ed65b2c7399765044e5ec41b293a7020e078410d823126fa3abc70f808d02c6581606d96050181089e1138c3ca783057c9e05765825a3ce421f84370436117c75756cb825a3ce435e86c10ed60dd477d829f2abf)) (q (ReplayFast.packedGroup 6 0x230601c80490d820a0c4608e8f1bd63d8c7b88ed7012602a40b082b306d923063b5877906d21c7c1e088c12aea0d0c7448ddf28a207840fe825b08d23b7259bc71d0e3e1de4360876b035e0724bfe81c703820f047b48e5b25b6512436082871dd227de1a188c1992a32d41e88bce915f1c7428a425582560952448c5d10d010e1e38a87eb0cfd0bd600c87770d7a2cac2f28e1b1b0d09d6a8d82750b6e16e473d42759f2216fc73f410980a6043c13a4043a74e1782020d457014d00460088e5105ea3e1402081c50d5a3ada020c0111ca20424083804305ea21e402041099cf20bd47c283871f0e00447288319021121e63bb880580a6015c2f042f5900a3adc02182f50ba239e41c38d42900b010c17a85d11cf20e1c0088e5106331c7443c404180821d6c9be4143a87a36a43128dc28087050c0088e5102ea010a084c6a11d6d010e0088e510212052c73c838700822014a898aa5036e06d40d68f531be23adc02183192af22622402c2f52a5e3dfc1138f0300223944084814b1cf20e1c7c386bd0ed6224440280511c4e1f5445786cf1f1a1eac7a083751c6e3c92457cb130c4e2cca448c71d0bf6138428848058022394409580111ca204240a58e79070e3e1c17a86a70d463adc7c195bf04a9050e0088e510212052c73c83870e3a050c43c8eb6828700447288109029639e41c381431f090e1e0088e510372071474a8eb706320e1a084c0111ca20424266c1692b65042673c8109099a3a520a1c6a11f0d042617a80111ca201040848143031a08bc9be8e271ee60154781880506ee27da266c0111ca21c7426681c510f3070428b47b780a24ed2266ceb703c2350c1c3c1570206004472881d1039e3d4c6f8809101c2010cab2881f10363a4c435884910b6061c12583c708a2089c7a08f032aae36bc7704319802239440f181eb1d2a050c7134317820e4df2149c15906ea0a4c1c5887911610bd638e82f50a2e3e2417a8f87002239440e0868f1d6d0bd67c480111ca2071434d8eb6828701443db40778d7a1afcbe1404385ca3c92008c01100ee0e1c7a04011862e3e0c03b8f4102be004473c80fd028637c417a8121166e010a17ac0771e821b0419d8341067e3b847a982f5050d050e0088e7901fa012c18b8f8300ee3d040af80390d820394021812106760d047709543050e3c947d082dd08ba3b6a021c0fd00963e0c03b8f4102be00e435e86bf106620e441f8815097a3e842608f7f096e16d40a18375153a3c0a008c3171f0601dc7a0815f0072014c18c84cd107222440088e270092203c74980431dc20d04ac581211d2a03ec45782758d821afc01f97b480870c5c7c1889100720c6403b8f4102be00447138049101e3a4c266883900a61b0435f804304ea0cec09080fb01fe00cc74a8097115f57ac6f8427580ee3c940248f4102be00e4360836b050e3c0c16e947a80230c5c7c18891099a20e418c805300ee3d040af80390d823c940088ee1008655ec74a80ff02420cec19f836b2a860a1c7a98f031f1a0b7417a8cff1be23a4c1ed4011899a20e479283171f06224418c805300ee3d040af80390682562c0908e95000a0044abd880f007e21a46f882e304e9224606b80df01ca03a47138df11d6e0254af144cd862e3e0c59b83171f060c6403b8f4102be00e43b58815009e3dfc26684d709b21eca266c039062e3e0c18c80771e82057c40a80491c4e013c7bf86bd0d7e12d4c0985451f0a1a447c44319897a13342608c791f090c5e03b8f251e82117418b8e9501fe01dc7a0831906760e1c0af95da90bb0b8c1ed43199e4a0c5c74a80ff00ee3d040af8319024220ec459838700ee3d040af946c87b7024407180a686330c5c74a80771e820e1c0af811b00721ddc3bc87710d7a1b0435f876b06820cfc7708f5300860a14aa18717050e0dac17a8f2501123e3416e8f031be2038c0269563103e204ca418c871efe553451e4317862e3adc38e87e3062e06bc75b4317862e039c792431780ee3d0422f80771e820e1c0af86c110ba092c18c8f73062e0cec1a0833f1dc23d4c142828705ea020416e8df117aa207c411889711210e1e15a8f24862f01dc7a0815f10ba092c18c8f7303c222bc40f88c111260c5c03b811b0ef21dac1b38ee11e82057c3bb8f25070e270c6f881bd03763e1c2d88f5305c20f6c3158bd0938700e417180a7104a270c0069473101d0e1e38f82f903760bda18bc6c11e4a0e1c143836b05ba54d47818317060a47bc713438780ee046c7a0815f00721de4360876b06ca3c541c394ad1162001400580fd102a06ec73c8c871be23e3405382dd2f713c561d986bd0d824c5c78183751cf2043c0a48085300210ca457c07727823d0242ec0771e82057c42e885f115e225408b8ee11e4a0ad4448833b0719224603b8f411e4a0ad40af80390d7a1b0435f9543050e0dac1428f8d05ba3c0c0449483062e3dfc18284b50a6e389a08bc85d115e057c1588116905b1b04bdc83ef2a850c660fa81f11f12587c71340779e4a20b475b80e7063201dc7498d43037a37c444880ac9a871a9c7c34d0b8a36127a5f2c2f907fd2f56053808f2b3a389a416c3190e3a06bc3f1c1b30a2d0c6603b8e931d2a0c646f88f2501c62244ab143199d2a03fc6858077106a2f5475b815d02420ceca918ee106322f941578f248633) (q (ReplayFast.packedGroup 6 0x1fbc00c86531e66153c18d45a781b2023c28d84a50172014c51180fb02f2395400c814f03c25fe4bc486531d3a3dec20f81868a9f1af479983052d19134e6f985251bf5129610e889084ab004428580b9008a2b34008980f0d7a146c595850b0a12129413a871d0eee18642f080b90d8209540e1813300e62c0c5829579050a28e432389d504e63baa252d80f0d7a2cac3bb85e10a121c5438e81ad0c3e19fc34082230fd5049635e851b16563aec28f85251d7a3b1c26d850b1bba57ac40f88372bfe160428487770ed6049471f85ad03ae51dca388e64824b23fc28584db2bfe1604022980f1d7e130c0928e650b76056c2f74125825604c405c80532aee288a062c0110d7a04940628ebb1656134c25285090a1614cc7618ddd1d8e51441028e6530261a2475f44a5a8b21af46db8b2b01721c5438e8ebd0a9e54bc2ed8ebf1cca1294287869d1d8512962c0871d1bba1454af585a7103e5d3471f40c58022129426d850b2bfe1b9c6f980d9011e57ac40d8827018a207c41b945103c2160407b80b9115e39ec029816b04aa394c67f825b1eea11a42338f431eb2057c19f8126915f57ac40f8837297a51dc74b81ad1ca51b9e26d95ff0a16142405c80450d7a36dc37380570eee1de43b8876b144604ac2d6981314791b9e3bb876b035a17c42d64557831629da252c0b900221c5438e87770d7a1afc3b584a52ba2155c595892b166d155e00884a501721c7438a854d0e3e1de4360876b17aa24ac96d88af1ca65ee40d781c72ffa3b8c98e8f59078227da252c92b094a02e438a871d0eee1c7c3bc86bd1a8615347cd8e53118207240d780b7038e5ff430f8e971eb20f0437385571b2a04541e88c068dcf364460283d11a3d155e01c84cf01be0124373855711ce23940aa8161104e39ec7c8943303c207fc4488f96918302e46a18f9b094a133c38e87150172153406f88c09a871c5438e87770d7a1dac5959459166f153ca97948a894b02e438a871d0eee1af43b58f8f165636dca2c854f0b0254bc2ed8e7d1256395ca7994771bea20e441095ea824b004459b8125094924ae0e081c5115d0496092892b190f1c543a74c79843646ea5f3c4690f5d24ae3bb876b09b6142407b95ff125657aca28881b03c2209ca298be7190e16b40bc825b19fe31e43d74cff8e2a10042148dd0990f603c4fc4c7988d23c825f3c92b09b657ac40d882728a6207c41b945103c23a4c06c80372bfe160402480b90d7a1b04183830518f238e414f82bd05760a947a58eef17ce58647d3980f1cc131e626d95ff0b02142c07b85090eee1af4360876b098a0adc407815318f2046c54e815f0b5a096c64381dd2b12399ca888e6e990f119c2358f3c98f3142c02286bd0d82321c63c80531446041c1518e4498f3136caff850b008a31e4c07812b14460154785815b1ccd321e0a98eed035a31e635e86c11c8a38ec14f82bd02b23922495c50b009237fc2628de501ba0adc4958c79042305ac0878211029131e626d95ff0b02142c6ec81ad1bae2a760aa97789257037426d95ff0b02142c0228ddb125637640fb959f105620dc4218c869257376c04982b701ba131407b80490172014c78c816b144603ec0838dd72942057c6f3932f058237846ef830504ba0314a53887b105d0da62ff85bf1099049624c812501b203741b4850b1bc9049635f95d109321ddc38f86c10ed6049440f882b2bd60da428480f70a16379449580c5018e024c0f08ddb153a10fc0d681b10b5a0bec6f587ab2f7255d498c8dde953b1ddc3b5825b035a05e42d6492b860a2a746f04369817231e2092c49901721c5438e812503c251441b481e1108620dc35f95d10b021c5438e87770a12142cafa855919fe376c6438dd9043608743f78ded125637ea643d4770206375ca358c8699ff1c5410882171bf61fa417a4125906e1afcae88581093202e43bb871f0d821dac67f800b011e024c63c85090a16376c0d681b10b5a375c17d87ab024a5ee4aba4cff8172126460186bf2ba203144178829112e3a4c0548c7901ee142c6f28cff2862272412d4cff887e0c6c11382a91bc1321ec078df698f31c5438e83698a9a37d4287871d0e3e1de4360876b25b606bcbfe81c703825ee41e083691ebe395c4fb8ee498072a746018f09060a3caa601ca9d0a16300c01b8de1060a3792601cc0301ee2a7441b86bf2ba216040248ef1060e3bfc63c8ef5056a2f9c785980f02f2391412d9619148a550c7664c7981ee31e2601c0f700920c141858f2118063c5c63cc4692861300e41b86bf2ba2160438f86c105562f9c796980f02f2391c12d9619152a5ee47684be78986586a252cebd09b6142428595ff1bba00dc04780d90152514440f881b03c2209c06284a5153a3a841828ea4894b20dc463858100923b2c2628be71d7e603c71f94771cca1294754815f0572204a252d8271d96131424c9837094a16d4a754be7898a01243bb876b0bce58742d68ea92aae3a7c1599623274e399259bc0110aa61a8c59b8ec32a6e54ca5eac6bf0c7a574259bc6a3166e00425e8c3d10fa516562b28594966f1c7424c87150172154c2a684c101be2cdc4604bcf853e2d5a460c779115e06cc38f81cb078218dc0e295370d821afc31e93952bfe57440418087011255e414188c11c7a375c7268e4328a20ba4601818517cd) (ReplayFast.packedGroup 6 0x424420871d0a2a225cbfa85810d7a089c4ed80fd28ee07ac41c954b104216d4af58db71be5276e008836509ba276c7cb98131d05276ea978e7b28e23a5a4eac0110a1602ac1b2953711ce1abc7cf49c390b6042600883652fea160444b80ab106a56aca9b89c328ee275428589db021239f43528e8093b700441b2953701563a643528e9a93ab00441b29537015637e46ed8dd90d1e51c46fd49c39d2620d4bf580a8937f0a9400883652fea0ad41548f4b1dea158402a85f9275d23fe05580e901ce3caa113c36500221af4495822711fe3a5a495ce292a5e38d247fc6bd044e587c7cb48e78d4e02aa472c0e12b562306a0d95ca912f00441b29537301e02ac3538e5a9123131440a43578e3e1b0476883572a4520b600594a086cb00441b285092a5a02aa411d5ed101d152ec13854a8bbb03fca5040ad9bc602b22a7c2c5275d0c5e029831687131e24b834365815600441b2850b1f390d9605583651e5a1a84798436586ca004435f871d0a2a1ddcae8876b0b5a04ac09880450a9e0044022836509be1afc3bb876b2ba216b409893492a861c7428a882d071202ac45786bd2a8a169c6db85dd1dce0b8c0568823112e584a41bc45b302920b6c1082af05523b4cb6c8ecc8bbb177417186a11dd11776aa38aef098617721c4c83701550d9600880450eee1dac1c484db0a1657fc2d681310256153c1b245dd8d423e522a7c6bf0d82014c01995770292053451180cb046617721b2c0110712136caff87770ed616b49a4850b008a1c7c360854f01720d9414387172fde0bea1b2c0ab0d7a004426d95451b6e20b42d395470a1620dc008850b06ca02ac06d86bd0d8257ac40f8813054a2f3a2a7c0110712136caff87770ed616b409581310156004428584db0d7a55146db882d106e153c05580e1006e1af400884db2a8a36dcaa386bf0a160114360805101e200cc045808d054a2242457c0e701c23792448c5a7101e3a4c05488379bee1a846fc482db0723e442688f9a8b4f05940ab8e7e8a9f38bc3508e328a97013c0268f0487133e740554365807600dc6ef4125898a038c54e40c585460b1a055c0ab002203147058051024a136c284850b01e23b0c1b2854b0712153c022871f0ed6549c3d7454f8d821dac14182c10f5d152e09284db0a1614242a59831301e57fc2c08ddd008a153c41c8821015a038c752454f9c7e0144a3b8e652af6075a2a5c1250a1212961c48ec286cb1424761836507131a7c75f4387858a4cfa1b2c50b09b60d946ee8ea501c657fc2c0980f0f5638fc754815f015a207c41b81270676550ca8f43658d820b74bdc9830824b3af4a9995370d463b0a062c011018a049470342278a6e2caa092d5372fea1c5438e86bd024a0d9428a85f101e636dc2a6854b012a088406641258f56137407b953902f204942ac94c300a6014402a8e051c3238441ba8a62818b00444fc80c50a12606ca4e8388818b137c38e87770ed657fca45863d0189049611389f9024a14241138387071338bc34f8e32870f136c07b95ff0eee14243b585ad02e254e402894c2844f049426d95ff0b02142c07b851b008a1c7c360980f02f2381c3d5838704b62a541138a452f720e2404582a501a638046ea8e191c2a383c0af96190682038ca0d89c28713014c0288e051c02375470c8e111c2a383c0aa837506820ac412e82e307110e1e092804509b6603c07b8e070f5605e4aff858103c253e4029805100aa38147008e19105a3842092c51b024a0d96a9b871d0a2a555471686a31c6504963bb876b024a57fc495948a824b137c4fc40c583821452055c011018a049400880ab0d7e5744bfa89f8815702acc0e42f585520b9418294e284ab088c3e040ab8022011438e87770ed6142407b850b04aa16b40bc80ab154a57d40d8825b2a26169c37387c106ca0062055c7770a121dac2d684a50a3602ac3218e5505e902ae2c087770a121dac2d684a509b603dc28d81790a16154c35e8b2b008a1c54055838704b607842a781dd042a085c0c78e831cba1fbc7bd899728c2106c00c454f80e61b042a7828507f20a0a2a7c7770ed616b407b817904b6015428d85810a9e1eac5ab8891044617c43e0867e9123012474184d31f2e39747d780d9098a2a722a7c0f702f2096c0f080550a9e088c7418e5d1e8e3c44416c37528c1153e3bc876b06ce06c4039871f0786276c2a745ef82aa51522a7c76b0faa60aa1c3c51b0eee1dac2d687150e3e169c3e080190dce0d943a6882d0be20be41c384d31e663bac2a782e3137d0d9603987790d821dac3ee8365050a55d42f746e78e2a1eac3a645ef8fe229322d3c7150e3e1de4360876b08ce11a43a682fb06ca5ee4aba89f104a202fc4c740ab8eee1dac2d681790b021af428d8b2b0172011438a871f0ef21dc4360808b147a0a942d3843f0bde06c454a944b050e02ac234874d044e55d43738dd91bae379c6f080fd06ea52b2373c0d92bd6207c4118837112e1b9c7298e4718060c6a373d477024e057c73740ab8a361af43e086852d1a134c72e8f6d1dd6023c1748343015517be0f082170a9e134c799808f2aa5169e2ab825a894b136c07b81790a1614240228f19054a55dc02981790d7a146c59580b9008a1c5438e87770c3e288c25284d301b257ac411881b112e209c42485a7028e096c0ee843f08ce)))) (q (q (ReplayFast.packedGroup 6 0x53642238aef07150bae1e682cd064609cc3c4872b12d2259c4b08aeb0daa226c97f92df05d65be41a3834b0756132c15a815f0bb9251e1e68da704e61cac3c68cf90646251a577ceab18e9251e53f97bd18e91d5e0b689470f225d522cbc15b028116462cb87570b212b3617f82fb04c60a1254ed053234a0c148d74a058036014c5024a7781be147c0634a458ba651bc01784b694731e0c3148f992ca528769ab8f1f2cc927de01584f52e5254a428b49db8f0a0f3cb9149d5a9b209cc50e40138026528200dd79d0035270e4e186a90d5a42ea4e1d0e90d5e42f2186c2cf061926fe3c493e8927f10cc3e0492b85224db247fc4e926ce5ada36ec73d0db923f619087ee91131bc444448e7a72e28a496f48e59212206246cc28b13fd22be0258a9c912f1bc43d648718f3a34f2422d52125bd1fbe35a93f88fc70b9490247b783fe07dc88b46dba0c207ec8134669a2be507c8854607aa2a181a2d7c79f0bd2155e24e935e89a71cb470f4041811e03640209788893f127c331866915ad127e4cf865f1351003e07182e32c4221c443588c3103e5a9400780a680b3012481d849f01e202040269125292e0a8436d86d90e9d002602c8009000e0014001805b06865eaca34449fa92e0134892849f0db23a14024903b0136151c29b874e893f525c02691251d0a012481d809b1d065d8cac6409b81a200ac014809b013a4cf4b4884b4882b03c426a85372b0e12d21f4d4bb28ba562a1b2c1fd2b01089e0848c69080e3162084c421082a312204ac1e302ae517a01fc7a128f9005e02287770ef2005c01f8e65038206bc08c83651c0a0374735403f802e00fc0da8045038207343bb871d039e187c75280dd1c160d940958129012a555caa197e6812b1dac3ee8ec30e3e0bdc74f983d298900fe00b803f008a01840318011012a06bc0de8e3f1d8603f42c681231066234c75280dd01d6382c75e80510212587c2ab8ebb1d8e513c23c85bf1a15025600b80450eee1de408c8365012a382c06e8ea4812b1ddc3bc8119012a005c030801109121dac0bc81c90b620fa406e822709c217ec2da80111d163cc4723810303ee1634a3143e98eee072400884890ed616c40bc836500c238047198e0901fa163470a956109c217ec2da94a92b0624aa113c71d002212242884095808a02547528ebf1c7e037407580fd1c163af40848ebb0b76089a04ac0170e3a1ddc3bc81c9035e5ff430f811906ca02541f48e2f0b76127a1f4c5b501be03747958f2d00ee16ec793409587d2127c06f80dd1e560c6404a449f9c2a38a424f956087d31ddc24c85e1012a037470080fd044e38ba1b2c03f0d821afc3db422780c600442c588fc812b1ddc00884890ed616bc7bb8f311b36189c6cc4017808a01840088489012a038c00b8227063201dc7938ea51cd60d940e28e471eee03f4a5443198eee0fa42f04227812a038c0728f2a802f025407180e51e56025407180d901ae089c0bc8e1500a20c64528801701a10c66008809501c6036470a81091e4e39ac113817909c21ddc28d853b0bca3ccc2fd85bf0b02565a12ac2550fd1089e04a80e3008a3a9204ac0951be601146ee8227063254bc1108dd501be37d424fc07707d31354aa24319844e127c6fd80451bba1c5410f893f1bd9089e0228ddd0022122411381c50631089e04a8df30d7a1afc1138dfb07d201dc26984ba87d3004424480951be6089c6fd952f2ffe375c1f48dd889a715146fa80df1ba90fa62da80fd008a3774030801109121c74a3b8833107e05041f487e31bb50fa606b81f71baa151406942279bae02546f98dd9008a3774030806301ae00443bb87790d7a1b0435f8643044e16d42ef817909ae096c25a8eb100320fa42c68df90366072c6ed8deb25de07ecabc9455050e0d0c6ef43e99bae03f4a3b8833107e195c0a042279bae03f400884890ef21dc435e876b1486135cbff8df70b7223f204acdd900221ddc24c8479044e375c07e83e90c8616fc2f284d30fde21146ea82050a4a0252422c0452a0a37723f7c4d30b7e190c00884790eee1de43b58ddb2d5e07ec04a86471749134e2df8643002211e424c80451bba1c540f0809509a6375410f87ef0ca600621f4c8451bf601146ee83e91baa088406b955c908b37d40758de4893f37541f4c0dd1bc9089e02282271bb90d96008848906af1c7428b42278022122438e81c50a2d025603080630129042629b80e98d7a1afcb014095812a0502055d695027d025642288d9093d011607380e90eee1de41f488af1e56014404a803f26fa011409b80ab1e6206f40e781188157039c45783e901d23cac06b80950d1e3ccc29d80d0808b39aca9e869b1e65004600880ab008a22bc28588fe808b02ac44b815d00220d94a9b89c311ce3cc4b0a88e700220d94a9b80ab2fea160444b89d51bf2239474d804502123a0402994712af63ea40f98e32821300441b2953711ce0d5c7d6822713aa37e444b97f50b0202aca5181ef098a04221abc8e700220d94a9b80ab2fea160444b89d51bf2239474d871d0a2a270c0ae82450f563d149a3869b1f52587ca388e3303d63a02113c01106ca54dc4738f310e3a275428a8227137e1eac7d64227854a0adc15c82b306ae3c5a084c9d5112e00441b297f50b0202ac08488e51bf654bc6f94109815600441b2953713aa) (ReplayFast.packedGroup 6 0xd163ca8a4111e60d123cac391165e1f64588863914521e521a2c391165e1f645888b1f13063ac408a803b007a00e419183c7068a227457592df2c66277a514c9830fb22c441c88b2f1d62045401d803d00720f141fd83fd1482277c19188f3068a384444e48f3870229b23ecc7d911e6189457848f38fb2188c1c88b2f19360e4459788f307f62902479c8f30f122c7a479c3c507222cbc01d803911e60d2c19183ed022923ce44e8aeb163e0e44597803d25be0ff44ef47d987222cbc01d803d00722cd408a8a2914820c8c58f878911e62bc4bb987d913be0f14b8292de91e728a45208b1f0f120e445978641166a0454191803b0072159cb4388f3113e0d2c1e287da9ddf00ec01e87890d912cd61c88b2f166a0b4c1f6939a966b0e4459783ed007a277c5148a41166a2bc42b3878b2d0e23bc708caeb25be2c7a59ac3910fb22cba514c39128022cba509c5672d0d26b65148e108723260c3fb87f1157e2cd439f87c1142629b4a778b1f080210bc08a87291c2226b448e92ff26f650144ef83911481384601d803d14a31e0436443db860e38421b6c0e305520db41ed48df85420a8c04480310969149e3cf849d0e661964274856911be149a00dc01b14a10c5e00d83169dcf006c9f04eb380363aca772c01b2a253b8e00d94f89dc3006cb554ed3803658c2768c01b2bc93b2e00d95069d83006cb264eb780364b2a758c01b2d913aa600d93d49d43006cbae439180360e4274fc01b29fd3a6600d94fc834f006c0d34e9780365ab274ac01b2d993a2e00d96489d13006ca814e8580363c6273fc01b2c6939f600d960a9cf7006c9294e79803653ea737c01b2aed39ae00d94f09ccf006c9824e6180364e0272fc01b29cd395e00d93be9c07006c7014a278036289a729c01b246128ce00d8a32947b006c51e4a238036288a429c01b10a5394600d92cc92fb006c4be4e4980364b3a27bc01b09ed391e00d937e960b006c9c94a6b80364df24adc01b12b5264e00d932e931b006c9934033803600ca045c01b011514fe00d930c84170854105853f01ee39143a8453f84161e4410a853f28621eba29fc01b0f2214fca7c8397127b05e43d8453f842a082c106c07104b5082e00d8791042a1004122817f08ce4fdc23481ad25de38241b0831f0ef60cc4199826f27561ebc0bc86e305861be4bdc825906ba53e40d58997036606bc17d843d0a7e39541648e010c8624f41d688bb117a2bac42b820d041626343638a1b017e2b8a4c6cb05027a29aa49ec9b3132626ac363891d127a263271ec2911c790c760ac93c50639391639f843a9c871ddcba080109c7f1e047604e3da6da4dc4b9a4e3b854206a415f87b486131ad43c4832106111dce3bb87730eda5c5237ec7b90df9257e3de895e9c73108c9eb4095820602524edc32313b50a4e15582929c6f0cbc9ee452d8cb214b271ac3cf2f811c2e3cd870a90a310744284e2f8f0648ea716c02d25f138a63de95ce9c4f1e14b584e1f8f064f6a1c4c72b071104262148108868f1e141a34bd18e5a2f421f1c40f07c5160e07785828ebb1ce43ae45c78e66171a70cc65d26b1385620b92d89bcb0f346f2412182aa04824a3c0f1128d291626b8a4480130ba40044e1181b65832543c671150d383e06c97889c131e449a14e078f224c22702c79129a50d8e3c8836280b3012c02c421384265412700c66d151137fe3c895409bf30f7cb214df78f225972116c22d2e2537d63de93ba9be71e4498e4df18f12397a6f3c4292e4d37963c4954e9bc71ef4b4d4de1ad165a026efc4e32c2d376e3c894e0824303f40904dd99bb22e4432a8d549bb3195c3298b849baf1fc458d4dd183ca40e2603c56d180d36be6d786270c4a2bea6d7caed0c562c6a6c3c56d0be222ca24fcd870e82127a6c3c05100ae127c277854c893f127c012807509e6144424b856f2de2301c3434d438b1a03f40aa94a89a7b1db42f04d1f88265e42685c05700a615d42f04c0780ae014c2f885e0925f07c40f6903a893f1a14038806f1a16096c24f8b1d15d2191c60386272ece2d0224fc06f00e2342c12d8685093e015c02a80530fe23cfc5718b1b180e27fc31286a316662bec95b892f093a2c22685c6851a3e127c69e8d0b133d34f6028805319fe4b0c35796689a3f2c7457486471a17301c67fc6a70d464782603c05700a24ec22a4c10f29d247ba12ec25d07d1150e2a485430e4d0d9e3c88366980717449a84a7182da5d5234ec7370ca615a427492fd0b821a7429346f38de629c25eac2e507b52f3e329864717592d5e00d95c4904700dc4114b3783c6050208bc15f022e4d1a57fc479097e124a57ec2c106b653dca4c4aef806e036440149478a6e033a460c01b0f5a261c162930291671e3c2d6488381c2572a41dc307060a49122eed07520d60c0c84542eb8f1e5f4a009cda704e61e243958323059a0f3400994092e0e397c48e892702be4bfc44183ab2df20bb446094668027251c1e682cd0646369c13987890e562bfc6d682eb068e0d2c2ee82b902be0eac45d8aeb0daa4b7cb7c82ed0996004a175c72b15fe0bac9cb86230dc60f341668273113a2bac36a92df05da122405297370e9917763958dad15fe0f34166832304e61e2457e834706960ae40af80ff024620e441d88b30bba22ec57586d525be5be4af345dd879a)) (q (ReplayFast.packedGroup 6 0x94c0be475f8f321d7a6ddc7df0a36194c34283e49b17009c19c4ce1ad6e13a4783452b8c96061429593f2998b015415f808a99830c8401f45958aca59f42ca426584ca0a1a64dc3231589275619183cd13a9310637182ea984f19243278cc0984b33243228cc498471e1c3c58ccc8fc740243f182e105d240123f1c7e31fed21161e68844983b1abc35692c0924726fc49192de8d871b0c1074013997e30440098d2e974b2e9432b86510c9636ca5d2cba5175a19145d44ba58c9e19245d24bdbadaa1eb25ddcbbb185e10a45b04bbb884a109c5a94a57977610945ed47d58faa295a60acc1525361a6c8e24c158d2e1abc8e54c05883e105c20e8b7497f71e741bc4bed8e563fea5efc7c108ca1ec25e1c69b0d26473a44ec6e31139211619196fd29b21b8c45d88b90f6a2bac44d837f10892ee632a86511b152e4e5c98b9b0c9a2ea25c9c6570ca6193c5c94b959c3638325a6c02b00620b6a59ace2b0d5a1abc9544b2f805e00c419c48378ca6192432b8b94801b20dc182800c964b034411d4b1fa1fe07ac8274089811202142fd4b118e6e1f94b9a880d0f3a33ea578c97510192b1664c832119b52afe670832119412aa65a3842917752a8e618842916c5295e5f18417178d1f5620f841b177119f6905927906824362217c3310505083e2178bfb041e309cbb387f1184910be551820f97862f7c72a842f041e2a64611420f97be2d342118e550f420a4433e8c15027a083c6028671183a2aa45fd842d17da0b3c193895527de4da2107c735017e1274107467d969a2f7c72a958f0cda301460e80bf0cfa2fb42168bfb0fee30943e08f651e2519f6148873508460b3c1938a5712a910be321867b0cea19f460a8c1d180a24c461193d1085e1f545fd49318f460a4424e893126d92ae606a80d3005202049a94ab3859e107c1d44aad86460f1c1d24aa98faa2f7a551c7f5184d272e27e8ee08fab30543fb8c250f1a1f543118a9918460a444e5807b18092a363be85a90912004253ec6731d3d29b603f839c833b0cdc0ce83bc94a31cd49c54a47a6a60af4aaf4a418a7e25fa51dc7f71b8d28a620b89da93c71fdc6b947ef86461fba4efc64f0c9236c24ecc2e32ac9224e26f888f88fe125a2d9d5c10c3e043409a400d81ba224c447886b104e16cc00680c0935b36ec20d84251861266616082fe93070d8c1989352930303f4ab849518e121c14b7f49279a3e310420d8c488313040c0fb8188923b066c760490387ee192496a40ab80720574073880280170aa4a49882b0182002c00680aa91f705d42d295cc91c7174410e814a914f040c2dc8b36818f1484063487f883e5082429c79d0be225fc2b682eb06fe1b8c1bd81370da11a761fb88fb11c6127434e47e18f3a0fdc48486490f7618942b386050e121c343f2978f12e50fde3f883f712f219243f0887f2e5e214a43fc87f0de2148a43fc91d0fc31f841fb864912f2203439c87e50f3a1e6c3fa8d090de221fc4538cfd13ba33c2453c9ff0f7613a466f8ced1c2633dc6fc96b71a0a5f545f047e187ee19244bc880d0fc21ce43f2879d153234223f0c3f712f219243f088538fca1e7462247e18e6e1c1448e89ff05161bc41fb88a70f761f844298c450ad20c9c1bc890306fe1dfc3d749258f221eba48ec3f70c9225e44068c8487ef0fdcbc2487f85d633f22e0c6dd0de212643d685e70b81214e63689dd18ed0fde4bc83f70fe221fc54c895110a521fe78983f7878a1fc432488bd123a24941fb83f107ea21fc493973117ad249ea6c9637191d24963248979101a1fd43f88a990c8235ea48ec7f112f21fd4324880d07da0f84477ca991af5227e3ce8d0890ff25e44068a990229214e324880d0fca1fc43ce8f131a11203639897188f2b59ec30547018c5213a451c860b0e0658b2364c7f71b9d18ee6aa86358fee365a2c8c4f1090d02561ba80948723096412b8ee2868b010c1e283e107e20fd41a2879513b21e5451d8795272e259c44d81a715190d161fa83f107c20fdc1e2803700762a5c52389e3059a0d14176887f11a23bbc59243458e562c920d3c7850721010e1a281a7155a010c2c886350c822b1231ac5910c6e2acc0d38635155916460d38aad0b222accbc28ac50c6b26b472a8ab91306190c48e89010f861ef44c086b7007a004439f958f0ed22a8c4cc8ab90e665adc2748efd277a1ca44068aa90ac629f4164878f0efa214c3934591834e2ab431a87f12bf62b2a021c6230b222b14313862b15662aa42ba92e90f1e17c46c3973d0b522cac02145918c465e120d3cab9034e188c2c889830c6916463118981007a0044493889f2f0a2b143c086270c562acc5548aaf0ade533c0ca819914fa0e445158e5310f9069e55c8591034e18d6bc28ac4834f260401e801100721e044c1891d124a1fc497f88f1159650b472a87c10e7e2aa4200863515662abc43e932d02fe069c18f82c9075a29f231ac9012efe01ec551459180721644562878113062494478942d0c7a2aa22c8c03b007a00e431a863b15662aa432285690bd21e1c2c888ef11d22bac48086c90e0218124d6c7f11595260e01d803d0e522942479c2c107391e5639489ad1c7d13ee333813d09f61e5244ec37f0f691f662128e3c8f2b199c9854391807600e41e79708868b1f645888391165e18e41a28f3f157d) (q (ReplayFast.packedGroup 6 0x7e48204f27a23a3f725e7c1ef03e640e241bd179173a189c5d04411882220dc7934411906e2f3a113c269148d04261138109083a104468e522ba39631cc3138c70a4372a443d788932435489e11c85d1047d486ea2c85e495231db454885e4a4131b6446f4fa79f4e427a903c6251b8d480e90192058c8e194c6b94c6ba40a194c3248c6aa40b31fc3238c6e8bbb0a842ee5203ae9e35520c4c0930311472e312862b18f93fde22d82b51fed47164ef8dc6a35f1a0c34384f92b8141d606d80e720e9110e221925b24fe11248e04bcb9796193cbf84feb82c6055c89842e185c20b947f549cd807227328d2c0f123dd425657994429ef73dec6a95051a12a4ad27bdcd23078e32d250acf7b1429031614380c48c0f159c3034f8b82f617ea7c3c50903bd3e167c58f869eb33d647c24f8b9f16598c8964a15a0a2285284ac5252129468e23981b108dd46761fa81dea31f357c3138d58a31713cc9a54f9996d22d141e88b628dfb1e0c37e4e638ed61de43bb8a3c825b04b47314e0bb05a382a7acc0e71eb1167e2cf851285d33f941748f98a20b44140ec515b816a093c0ed510583ae02dc1ff400b81ba002a860c39306c5414622c8453235d40263f3872685270c1414943598f220d643d74ff1856a4dda14ec29d1fe207940f190329c7b0b0c9644d8b9b1638f40f281e3205538f682881f72209374607796b88537430471e8dd1053520ee23090088def1bdc04545dd907617748ad926aa2f318ac3128baaa2d718ac3128d70a1d305648744f178e3a14421b0c361267110bea86819d1e2d0d862178360a2b70c2c9134a6b8ef21ddc535512f85a2256a891ce7d2671440603a80710bf50bc699c83610ef20bc287cc27d006543a61ba800a9ebf012c7af50cf86620d9a860ce3d21f942f626e888ea17705bc79950b9889249f2021c04326ed02b60569346907720ec2ee4f9d80520a1217ec71f05f93e267c48f9ca16f135c25c50b585de1c9a854c09d01a9110e854844308b6474a854d26d088a46e284ec6b50d6e372a1f1c3e316da10245ba435dab5e0d740d5506b95e641ac69f8bef23fa346a835caf3078e0f345ff504987b20f545ee5029a25e49e41bb922c968f2d1c1e78b4ea04335d46b28d4f0a4e35b2403c8071aa54026bee934d2b553fee65180bf186509768ad90b7235e467412e91a2990b31b463b8c850a4e31f27fbc16327513ae60148eb89fa300e401e80371fa13d7e0278f5e9f3b3e7484f815921713f1633d866d03553c5601c803b006e3f12159c02b2cd50ac615982b10572486a721c76b1c8519a678a86689d7300b40d544b58d7e12d2535c11914d51afe35f8eb89f53012c7d44ff1a09207ac87c4fad83e64092788c04b1f5919a63348f11207a080c87641ed83c607b40f791889f1305747c44fed813e00ca132c265050e1b043be4fb585620d040934faf856a0cfc0934aef95de209ca294fad809e01348914fa9809a012481442b3a4120acc9434fa7868244027d2cfa522f2080c87842e985d245da7d2c1fd03ee44a27ccd563014e023c8204c1d8d3630727b8cf991ee13e8601c95589f3b057c0ae8155220d3e6e26384929f333e640f281e320393e6684f81f720413c567888f1503e207b48124f9786ee51827c7d18b112246127c6c39308e90e3e13f838f06c10da60fd83688f671e441ca87b29f0b3e1482880d91fd93e2e0f581ef20ed3e260b18157214d3e1e8289105040a46e27c2c0e101b63ee27c1c1151a1e25646894f7f9aa635ec2e38d7099f733ec3f247478e8e5e6ca064f7b88ae28527bac2b5024d3dce23a817904b2022a7b8d01f215607ac84e4f4380aa3d0a7b6c2e3041d3d961ca808a9ebf012481a4f5981ba038c7da4f53860e01027a7d23f09663d2e24185b09e8b11549bb4f439cfa00cc13093209e8307cc0f590a89e7f07ac7f04f3d82ba5decbef4891809e2242799c10f02993cc62ed81509cef05ac0778e76984f249c634412782be52ac0934c25984e3092796c04b007222bc4018581107e17ec2da894c9e572534a1294769e4f192cbca4f2593c6371a5e7cbcf17353c863e187c50d050ab61569259055e4822156c2b1056a480a155c2ab055a0adc1549234855b0aac90f82ad24b90aae15582b9056a48aa78fc33f0686481a78cd48915fd175e2eb87729e2f4e0c01944fb8aca1e6c27d49038ace240a78ad0f722be07ac8234f119e2207f40f381f9204d3c4633481e503c640c2005c30500151ede36d87b703c607a481d46db9e221edc36d4f11a07a43b410291689e17117c23090ce843f087ca1442e9a2d60ba47f2493da86224f412d4f09af0a072c789452b8c4a14aa783c6dd0229125624a80329e0b05141294f038e66257277fc56921825dfa773c17701ee2d5a2cec6292d464d747c943538f220d4a2bfc0511dcd11fe2ce857f090a073c23f85129deb147caf0883109413bc61af877d0ada224a770c1790bf53b0620393bd030a5062758c56f09f218cc30c4e9f9c260afc4c147b783ca1eda6c5d04122b607ac8784a578052362a3eac7d514ad38f609b829b03c607ac82644b794862cbc25b4e2ba2fe42d41a0916c9c370c8c1938c9098374b94b1b4c13983619243278c12983730843228c1a99f71e743cc879b19f538468c786af22c9383680b86af1fe1295e52b8bf084a7) (ReplayFast.packedGroup 6 0xdee1a980350be20dec4b88dc117a22a641e287f5170e34446ae87310ebd2f463fa8a99171634546b78657084220344b992e307f60ff465494d917f125c601a835306f65e744b88b158fea5f6a4b8c7f512e228ee03d8cc892e35adc48483f70fe21fd431dcb8f0842346a1bdc0350be20dec6b087f7162a36b21bdd79d06a600d41bd863a8e0301ec6aa437b86f6308451d85670fee2edc4b88c8886f70f145c88d1d1afe35cc6ca83f9030a32c4191870086a70d4c3e3837b0aea19bc0d2938f151239845e8437b86a60dec64683ed1c4d37062f88dc09c4f17c401a8dc18fea5f62646c35307da0dec646803500f633863fa8cc98fe2354a443c8872fb532361a9837b15321fd401a916b2fb60f9c443d6dd120a1fc46768d7b195e1e7435b832112bd0dee1a980350be20dec364cd610fee0fb46d6437b86a60fb41bd80350c7701ec31d437b86a60fb41a9803515320f141f58d9507ce063c2fa85f10be6179c2c7874d0ea65b843978553213a308c6e0837b0786100436487a1191a221c9c291332d6e0c846644c8d8fee30b49d28c8886f737041f38c23213a1cbc88e83eb031e179c3b7831f075e1ebc1bf8e270f4244cc4508c8d244e0dec05c864319c228ea646d11d290e12243fb8c8c86f7146c11e823f026e02e41bd840b191231fc6358f22a267593c51d4e279b9e30ac6688e271b9537be1d782429b2b35fc6b992051bde300258ac3fb07fa004a1a9d79d162a0d4c3fa85f10fee36b21a9c03506a63652278cee30ac202d42784d959b2a1fd458a511d8c56481a646cdc71b9a1e1c6464d959b2a2c5431ac07b0c6942f62b080b51def52c43a84e359c7e1ca471489689b2b2c5401a8d949b831fdc6864d95878a17d42f885f30bce36541ff80b70b1e5b8417c826f078a308c51d96b7120a1fdc44d8d0d288a334a6cac3c50f22601c2c787530f5e15847b2458fb00e3b8c2b080b50ea213c4a5886230912146c6ca8dcd1b821e0c2c74d958f0e28ec646c5671dee5ada610c7f71a8d2fc625690c696333b8c3a64b15af3a2c5401a85f106a6255e58c97d886a717cc3e285750cde5b9c0c88a892dca074c4e583ff2d2e42f44ff89570bca0d4c5e8d4bf2e652c663f88d7127be0fdc484807b2d6e354a58ad79d2be600d42f883c51ae635fc6b0807b1aaa481470f872927e12b8620787e094ab0c9c1918c8c93d31ca470f4035806a1f0c2fa85f30e7e3954216874d0b921d4437d94bf0ac23b8cad7802307e20ce23cac1850f292756972887e93a7134c4a592ea913f4fec20f9751279a25ec406889f10fd252e394820e91d33f4c86a40358be217cc01a87530f4a23a2478c72b13a923a6180875307c20fc43a887192f42239644986bf092d00d61f083f507e25d9c2fa85f10be60f142b08a99103215d47ee863709e64c54321817f037606c428b848911d2125c012853f0f5e468c472877f08021fc43dd89d3006a23c45e28c2917ae2acc3ae87992e1523c616683a911764f34575897b101a333c96f8dc8806b2fbc64f81151a7e203401a92de91cb23944f4801311e218ac4a5917893d310045e8847291e332846978bf10c56239c6a048e9ac223b8a472d76719a630b46a38323059a0eac45d8dcd15d64b7a40cc07b07c20fd41f89767078a278440c87f115325d9c49488e52ece23a4478837f0a7e29d45998e15143523c6bb387af0efe29544788dbf198e370c58c8b1513d2307a52ac401083e1084239825116b923c64788af515f236946d48cbd13d2303a478c3f711e2242431285672d6e5a1c6c88c09196a365457089e9a6c62032474d76717de34e46918d2d18ae13a4b5b89072d8234fa472cee31b5e2b8c59489e715f62c6c4cb96dd0e6e13a44724819953201ec1f083f507e20f142f3881914aa10045e8847304a227a43a687af290e1dfc24480130c56163c6648c2111ce37022c7c62b0ace163c47488ed1202259cb5b8e3f1b2527a637d8ee313d226dc0098ae9163a1cb47174bd18a7e265c510841714f5295640c8a5522662f443d7853f13da2ba458e911d16012f463bf80130c5645e439682cd17a238d44b48cb719a2326c6645179841e2f1c5ec872913b544ce69d8d251a5e2fc488ec6471bdf1cb470f4a558dc61bec77189e91bde2954b7e899690335d9c6e38dad1b9e30b46a38d970e6613a4b5b8909103237324a5c62b129513c62788514a1f757aca2b8e0e89eb13d406848f791ee422a278c4f12ce5412e2ba96e4a06b1a5c8ef4fdd8aea13ccb724bcfacd22f3c8ac81eb213523de8a181eb11ed3bd60ff905686a7051c1a944c189823bd27d2cfa51fb9309e4939269184d3eb623c84bf09450d4e1a995a8920706144814b1f91a6128a3dbc7b7209607ac87d47b783ca078c81a46db8f6e1b6c58f81ef1f5942f656083f906d5181e0c28606966f040c59b50558aea4bca4fbc0b113ed38b689990549c37166c85e49038c4a240a3dbc17f0f6d326e3de96b29773195c5dc4abf9c362afa06fc33b1935031e06f80c6914f05944534b3782ae2cda67fc68d19fd2146153945a8cc3198442843ef87ce38b21c7c3ef071d431e3a0976c8a9308942a4458388d2160a729c77b1ca5208e0708822a0e3102c9c34ea187ea3a8273fc7251cfd3f4e86382e31fa5406e90e82e3203540ae8a1918703f64ac27eed0712056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c75a4495a6b64e6c28b82d505a21252142c2ff05f6266416882849e1f136c28b4ef38ade22ca772cee501ce036c8394ee5a36a037482e4ec3887a11c2736ccfd0bd233da720c7830f021e1465d4d9b89b613542434097812e29ba554cd831b3631ca04bc0970ac2157c554494b8e5a252a6cdcd9b19ee1f646d44aa98a7e11d2546c42115192a8e21e96f68fbb1f747208aa307b22aa2720c3cf07a210845a247dd8fba2e04546c42918ad1f76210978c812f025c00c876b0fba39043fa876b0eee1de43b88a8d10463b0c724c6ad1f45390677280969c4f47d47204de18c9e5fca68ad11523b216ec8f147ef8f7e1fba04bc7db012d186e30f861b09f21a1a1e4cc0f079234b2664cb81078e2da2537cde1257d246668a8a6e8ae34ccc7364097812e3adc2b84617872e3d92281c397072a365204bc919257e24646648097123215c430b8a15086e06440ed81d90a0603d40b9861f1dc657da04bc919199224645378919257e15c404b90950f221564343819103b6076407a812f1b833b8c3d647b38df61eca48cc5711d6e246468a4d958ac2157c04549199bc215c42ac89190d0d338615b86ee923306440ed81d92aaa370204bc571012e392448c81a50d0e29bc2b88097123239240d286871a29025e6ca8097199129be67086930d36478a04bc57109e615c404b819103b60764059861f0eda261c3d6952b0df24cfa21cc6530c9e352a04bcd95012e10e430bc4590882474204bc0971b2a15c430b86871de5185e27c874100da25f48f784390c2e1ab484b8a6f2559255e16880328c2f10e48f191d102122e1c2f48b88812f389c2b88eb90ade365404b8f35116606d49ad40978ae215bc75c88b30f8a1a1c30b938d05a210e404b81b512ae0bfc4cc82849c4f15c46ca8e271e6a13e4779cdd919c1389e2b786870e8201b47134a6f821229bc5c84eb98ade46bc30d4ea78d4e1a7c8e74e27916604c4a61874c9bc31a8c353869f23b9370626684350471365668a85710f8a3654b6886869b2b156471896089a2b1a3468a45718ae201ec5ca867f19c34b1435691e68ae333843e885709abb32a41ec8bf88ae315c403d867f1a2b1a7c35391e493bf0f4c616457193be15c46de460d8fea371a2b9c3f7121218322b8c6452389025e9a4813325e21dec2b9857103be4c8404b90f899c31a7c35391c699934a7435691c889e31be42784c8da1c649fc1a092109843418410191168d4b1a949584b1999123cec6a340f98ac203e258ad4810ea12ace34d903492af37844ab91be947b004424480b706ad28ee96f977d0695263e8ac969d2331255e6f090b92d4d227e75c82b3021e3fb2443d7291ca5208e8b5918e903343cc82181eb22b915463a085508563039c070900485570ac4a8782aa835713942708752806b06ac01a95170c8206aa3afc4bf104506ae40c85f30be200d438e85f5035628ecb74904b0ba257fc3af8aa503760d5a3afc0190e2a1ddc3bc87710ed607440e581bf03a61d3437d8265025a1d7c51e42658afe1d420d5c887006a1ddc0d583eb0ee21dac1f38265103200442fa85f10be6227c4ab805300a2015402b806f1b5e5c7c00b96b91dd23c3c7198ec31d023e5472d82a702ae07ac25f8f2c92af20640d588871632227e1f380350bea072c0df898f00e6014c028839d025a54744ce4887806a06ac38a93910032206435e85f1131e296c44387f5155506ae5598819006a255c72a85d1162a014400f802100de06acb5c889e962b2c5458cc0350bea17c42f98b1897a33e7c3578ec296331c54278874c962b255c72a85d11566206401a81cb037e263c028889f825a227c4ce4ab38ed2255e01a801910321c0401a80190e2a17d42f8874d0f564c44a8e8956931f17cc2f880352bfe1c5438e85f52f42158458c481987c200d4373871d103228ecb7480350be617c4aff871d087a3a9c2394819806a1dac37387af0df61b8c2fa85f10be620643e08e552f26100423385d10e2a1d442bf95ff07ea0fc485e835d0036262609689971312263cb7e89aa903317cc2f885f5006a1c74aff97a10ac2206251dc66f209525e631b8ee492e35e1c8e949138ace3bca443c3e719c21fd48b5888691ef5d441d282cd1685227e3fb89b28ebf1fd44ce47018fea1c023a1c7f113651c6604587018fe22b221a9c7f1113e286a01ac03506a61f0c39f87c11caa0ebc2e494bf0e990dee4e3925b08be46e201ac37b06a600d449f46c98646181a1bdc76906a70dec3a1803506a637042f88dad0c771fdc6b0435386f61d0c1a943eda5ca20321a9c3ed0fea0fb401a835306f618d431d94cd06f518ee32b87f11a3618ec1e28fdd2996173c0bf86dd1af620344b992e31566319a1f6c37b299a0fb22c7c7190ea10fb62c7803506a60dec1f6807b078a3f74a65864302fe1fdc1248d471b2e4c4c644458f806a0d4c1bd875f07db2e446bf862b1fba465431b94cb09e617441168439021223da1bdc353006a17d42f885f306f6163c36483ed1b811b261bd83ed0be617c42fa803506a60dec2c78b150be617c42fa803506a60dec2c786c90fea1fc451d96b7121225e49d98cec8d931fd431ac7f1171d163e36483c507da3c942f389710c961c041248635223a5adc48089130d62154c2c787528e0325c43258d7f0e02387c3948d7892e32e443afc7f7176d) (ReplayFast.packedGroup 6 0x458c35e83c90336063c7598ab720e621e452d8ab1154e171c5614043808609d625286a71c91010e3209533134a010c1cc839b2a661ddc3b584650f5a284498a85611b2a01ec4c68a0504ea5c6c7ce4043aa66010c4d2c50d03a91ace3568f628a97011475280e31bb9010e0e995331cb200443bb876b0f5a2844a9d9379058a399498a856100f6281407480170632010c7438db51d7603fca54404381d23e442a5876b0f5a0b1438a86bd0d821acc340867f03c21fac14f84311d9a2694021833b1eee3e82359c7150fd22e54359506b8d0210c433f4f77802212242308f7697cb176c0a749a58e3e548c5f2427580a204b443c8275047626927c8cf9100213de684a8af3287e510275fceaf02ca3d8a1e4c77926421c7c17b8af3212a51041e4906b08aa36d22d3ca8314620f3c564415b8b4e056a732c6c12a860fe4bdc4e599cb255ca6dac011091254fa68bcd171b6a3de20adcebf02b63992766c2af05523b327f1c3751fc5441e26683668a871cfc88393070a8548862c79748a20f1d0429d87509e4317a429348199e422062867cd951c612c16bd290cf05b5225613385d4863722c444a831a8b5b2c142d650a98d0a4154343502d8e7e2c52804c7c7077240222a1c7270a8642a2802c3752355206634193a30d0d14c63a087270a621d420f2c81903ca414c0fb910683cb07940f1902c9c2340147084ea98052007c01382d51d513e4625f84c91f21484ea94918ea3bf59648ef4f9d8f821a122f1c2ff1f3a03322a6d6f326b61532217c5e320a2177c02b8bdb1181068621781a10065419e8339220a41b319c3f88c68a2ab0bac378856d2b0a17c4b9f50e9806a1ec2814d029042a0684a868e02a053178c02b920c86df0dbc814913506ea48da705ce0b1d49425e9189284a107261c2f045d58baa4d4a379d29f210631aa2eac6f30545117682f86ad24ea4a0c8aa909721d249321b8c5d508b90dbe814837106de447a01dc03d0076484a918d09b24ee45648749250a41b177c828877b1cad47ae2b685e08d874a8490692970fc61b0a833c30320cd46de91b925f060a41fa89cc2af056a0aa48f542f385e61c9a524c033144e2922701c5e300ae380a828c76d0bbd0e760a2839c89eb13d4828505fa0be46ac88a91bf21d246da27ac51d0a424242240c2e304ed020e59584f50a26020c24050d785460a84014808101a113d6b5e84f50a25420684092608def17d42f9808a8deb1bd437b5081a4f644e484090e924713c7e78f90c5067a435a833c30720cd477ea2c85e0923f0d7c1e046658cca300226cc2c3050112d68ef891e88bb136425a4447a462111c22e926ca46b10c43e05221a44241ba536c08114d948c693f844b24b547d68fa8904a45b09cc39582ec8aaf1e7c2ab521d864e0de28f7c4e92efe3bfc48386a929b912ee85b84baa393355424e8d7c9beb47bc6bf46458ad219146fa4d3b9a764724681520b8ad2159c6ab466597ba10945de465f8cca197c32d8d4a8ccb19946a65207aa321eb2902d6571afd31fe63f8d03081635ca8fbcc611887104c2078c42a3eb1e8c47e44bba7a612ea8f7cc67084a33b2744c40b0e6a4e92730c72d1ce906960d28e611d11478e37194069b6b36d458c51e18e8a12ac8fb423f84823ccc11f4d1f8f22185c3d8492782da52e248fcd1f123e249a8efc409124d477699984b8a3a34dd463851c99d5631fa71ac6b51c69471e27493672efd47164ba89732db6257a44ec89d2cbd46f670a845d061946be11c853b0479468e1c083210816597a8cac7a3064e4fb24eac41f13aa254a8c8c87f25ca3c8a4e7c45d139d463e27985168b4749fc2d191449ccf1dec733459f8b3e5422577c04915dd168e1ba92468b331df42d185990a2d43a606e90e886170c1c1859228a30f1db43d74f6d9eda497a7a5d3e725c658ea6dbd1911b6e3d2a7eed49101113cee79d8fdd23a53a76821915f040e43b2741ce9d03c63a0a17ac08f05e945e61318dfea2c71dac3bb981f0021399e73383c2a2bb04c4099839c9cd739ac30f420d80de0832664cd691a260f3c6534b7796ee33241e583d516c541ce5a48b8f07b22d92159ce090566448a60ecc1d22b92f565ea913303f240ea802c6ad2009307660e9072a2bb30748f2869723b93db650c920b1eda401a820c0e3056a2072521c5510de2290a08cd4af076a0b6408c803297ab07f4899481d85ca20745ea4fb39f66037406c8fe49f6741040718fb29f332d1c7cc515781ee50c2849c04f0092424a79dcfdd1e7544ce846918903ee4512897d19922b207e4815511da55e455c0fc919687c748fc99b8516821304241f189271721137e26f8cc49f7b038c06e8fbca22f499484283052479444600f8023016e0b6ca4050f9a1f2079cbe250f9a31207c48274fdd9fba07b487f81f521ed42e63d3877c8e9f1c6c3a750738d521a4c8f0504383f6080488550358d524442811c0ff2be25a22802c6a922c53fb665e85e919853f760f381e322893efe3e284f9225e4e3221cc4391ad619346aa4b7796ca2e3c1e78b76968f2d1c1e683d917013e8e7a090229f3f0b4c17d4f3f9fe63cfc7df4ac5a11a45140f591d294ab29545624f95a0fe51448034f65850a11d2772cee5236a41748de911321d246a279dd16903f2445a796c55b0aba4cfa792c157049502b607080ac9e47)) (q (ReplayFast.packedGroup 6 0x25460088ea8926300448164819802220622a1c0110a8514c600885308b9700442e542f380220bca493c011124d16660088598923f004488848c180223efa457c011217114e60088538913f004444f487d80222c5243cc0112971207600890b48fd70044778475780221d5a3eec01114e11f5e0089678813f004404f477d80224cb23bcc0112c111dde0088e068ee30044ad8434f80220d3a1a8c01106a1176600885d88ed70044a5b475b8022376a089c01102251c9e00894c68e3f0044a4d45078022141a38ec011297d1c6600894808e2b004443e410b8022042a383c01126811b9e00887268d8300443be46bd80221f1c3c7897f14e25e2a359c32107b21bf234ec6b7279638e232ecd5f2dba354a23cc4790945196e8e2930a8c9b310c8fb842519d118fe015803109fa256a272cd4918ba379c6b043e387c613922e3c3dd1c111676690977e8a973dfc6b441a1aa1a0682272cdbd0cba371a269cba70cb62eaa1efcdf907be0b4c48f8474894b369c60896c118e911fe7a1826c88ab3e8c85f43e38cc65cea18cc319221207cc0f7903686334cec8f241ed9e760c6474e81ed21ed07f60fa8e9c83d307a40fe820103ea082481e41fd83d243e48b481fd20c107a61f181e91dea457a0f4c1e903e6411a1f1d0f923a50f5e3b787b087932e7c71f8ba086db2ad48ee4357acda0f8a1a9c17f17a90d0e735896282b718f40ad431983d2410a18bc44f20810bf6193975e85d31a3455940458be60112170c65126c109d61ef8f9e84cb3ecc174410d821a11fa0e7d78b2435070e3268930836b1c1c4a841738eda23020adc3331ca504b60738ff6822f113c7d740958cb23bfa022d05117b5010e3cf869c80372c7c401401982f615fa00bc53b2c71004600c801109121c7428b80170036010c00c9785008a01440298075038206bc7218aa51dc236bc2da8f691d363a047198e5b03ee17bc19d83430e2e3ba2021c017006a00640228075012a006a00cc01b002e01140e286230e3e1de43b580430fae06cc0e483c1132e006499c87172af255d451f8a25149a27144f88327082e1e04074c3d109a500663738017808a014402980730036004424487770e3e1de4360876b0f62459c00b978506ae28f40e381c1035e0a0c55283c11be636bc0748f691d363a04719825103ee3e6200bc0450ed61ec402b8f9100a6005c039801b00221c5438f87790d82072c0d981c503921f5c1e082fb05064c84074843f04a211a43f58019022e3d8c78e8ed71c9a39cc157858b115d045e03986c10506014c00b80511f321f747d28edd1d2237b4157881c81d31de402280730d820a0c0389322808b045c00d80e9008a05e43b587d726221eba08bc01b303a03dc38a817716ae1d32074c01b008a05e401a80e909c217ec02181c31c8503a66438045006a006c2728043012b070c7218ee0808b27e400d981d0ed63b9c3d840438396006e00d87790ed6045c074804306c61ebc36080448087006c074957d0022122408b8f1706ae03d402184e10fb61c7c3bc876b0f5e11d4aa182f7025a05d40da8cc507821d6c7bc83171d5e3ce47478efb002e0254739412d9c8655d45188caf1d662bcc4bc88231ed1045e00d80e90e3e607428682fb00861de4360876b0fae1ebc2b097b906c6045c0ba85a12e3e530a08bc77906c611d43b587d72afa1c7c17d9575146232bc5e68eb30c7a18dc0ea983107ae3294654817f0d36167200dc01b0022122408b81cd06ad045e021801b022e138401a8e43220217ec0b7801109120d5c0dd875b14d5045e00d8bd10d4e1a8c75e401b83a2010cc0e803509c203a438a871f0ef21dc43b587af2a3a1b8c00d87e90fd610040df8e6503a60d9c17c811702b618fc09683e12f264d444c48e62825b074c0df87150fd61dc41ff843126a2398c096899c822f14ec11b8d2a803703a4a8e876b0f5e010cc0e803509c20f1438a871d0ef21dc473283670df609d41f081170b0217e431982650036290c5ca817280375d9c00c86bd0c8619fc2ae801b06a6265a08bc1d3037e138400884890e3a1ddc2fd815b02de073cb7296bf172a045a13ac6410ed603a43d78043303a00d400c86fb1cca547427087150e3a1de43b882750b0217e4319826505c2290c32f817285c3006433f855d0e3109d60e981bf0032138400884890e3a1ddc2fd815b02de073cb7296bf0cbe045e7758ec71e8e39746fd8e83022d073e29d86370cfd05ce7a38eeb1f6a39720adc7710bf644040b78e6281d31b9c021d81b04ea010c0dc8275008654cc0e7955703a20bf438f8779078205cc008803d0ed61eb43eb82c5304e152c9bc831918723b3402682e107922d5c7968129020e03c40748f7902b604b47c8843f1e8a1152170c04d002200f4029805100ae056c0968f911e8a3a1c6ee82e106d911567058faa87932d5c0788a228633004401e8f631d1e3afc6f58ed71e3a3bec26482e3009a0db2021c04304e9011651e97b88087010c03b80452a661dac3d68ea514221b8c02181bd1bba36d48b1871f0d8206fc75782fb2e420b94bdc85610792274429f40458086011403bc1bf1e2501163b587ad2a661b8c0228043037a3964008803d0e3e1b040df82fb2f724de4359845507920e6cc138c391d9a39bc026831900ee3e449bb8fab2a92078418282e5234a37521e4c7792642) (q (ReplayFast.packedGroup 6 0x27f654987c114f627f4501842514c127f653d841325ea27f253dca2115a2102c53d4a9394362b242058a7493fb280c510840913f9182624f8ac30fe21f0459187b90f92146c038806f00ae014c0398075136e2884549825114a25b5c58e96f72e362a845bb864309d227b40bf82cf0dba1824396971d16712b0e24f87c100ae015402886dd1c2e02fc3f88ac32fc241a2591c7c90fee382a561ca21084629ea517c6b50d6e2c8a24fd761093d13d63fb8ac2893f39243f88e49301a39247038a2100ae1b7459c87b90b1e38c459687291cb627b41658e5d00ae014431e8a2f093e13d41288cfe9cbb009403a8b01092e144431b8b1d09d25c74b5b4e59953629444d94e499c0e5d8472497671cb22d0272dc3f505f60bdc38b8393303209440e4849e9cb35d9c50d80570dba2ccc2008653101a25dc9e487530dc6007453a4e53852229d2724d7612f3a38cc5644e079c92381cbb08ae89c9f395434087f72f262a9a726c7f7154d381ebce8e069c93014402b92209c871fdc719c7f51681382e56487f115a12ade58d87f7156d381e3f88ae29bf7267405f8a0296ef36bc517cc07145d2a4e12881912e352946028805304a210ac0c78238900b15b44024a4da0d2490428f9242929f008400f894e945f18f452d849f2f2e19fa515c49d166526e61898d8a92fb13e430c81b318a925463238efc91df1e8452844f589ea4ec242ad05903e607bc8194655864e22dc9cc464586462a4a20ec7a30c4e19121e3c78b2d51035606a89b9083a0f1c5268f79078a19544a88b768cab1954b74841d01aa1fd4515465581aa23bc7bd8655083a09244dc840703c20f1c5268f79078a28bc343873f12fa1df40bf8c3b059221549874a2f81aa26e4517841c99931cfc3be4a2f878e1fd472a8cd291df26e420e83c72d9e28ba20ec0d515923de41e286372c8e02dcb79877d05a2255c74580d5195e357c3c586431bf62ddc4dc832315921efc7bc83c518ce107447786710cda25f4664923f02fe159436e8eb52ce235ea477c9b901aa319c65783231456381c0bf91910f3223ba703cf7901aa2b241e2897c9bf703545648f79078a25460c8897c91831f144a888c09457329c66949b981aa327c68d8a2b137224fa65ad3012d7132ae04b8a31835a3bca515c7f5194d26e606a8e4f2d8a351a4bec63709e602dcb79897c8b4f19ccb6140d58fee03521abc6330cea26e206ac7f1144a28ac1e7873f1ef2169c3e286372d8a57ec05b932914621df42af8b7701aa33241ab8c491a1e255c05f8d110c56424424e8f06994f28946a383c71afd324e5128cd2945f28ac3fb8a2b0fea334a515ccaf192628bc5154a318c6e5aea517ca2f074e5b3c6544a2f945e32c439f8ca31ef20e9c65487c5195e28c431b96c52bf6591cbb4877d01aa329c91f8c3312ae02fc652862b21221b7424e8cac945f1fc46574a2b8fe25dda1d3ccaf00f6328c65a87d116ee324c6518a2b145e0e9c1238caa9bf34e9c0ee4cb589d2324c65786270f721fc43e68cb10ed2322c6538cab064e1e8c2b491f112911d8e3c785a10262481c2e14759993e32bc61d8c8f198632d49ba8cce8e0742dca4687ac879739541d4c07b0d010e9e0c2876312164f34484896b074e0f2c61943a7830a503c6fc92d3074e0ea438187590fa64fea6fcc40718650ea61d48f1297935e7465a43a9878a0ff41d49355059a2f226f9c3270f3a46426f6d1d5211e07ac8a44deb840207ec89a4de78f6e467a4bcc03512f106d63c585670f3a0c840da4ddd8d02395235ec6430d7a2e92690c1071a4205326edcf1902450836111820c9bab00d49804db586b6543a6d4c04d20c5260619f94ab1301366601a88fa9b0352d4a19409b81e214dc04d4d6189ae3e2a695c0350bf531fe0b695bc86d302441b4464d8c9a31fa690c5cd06a1196632f8d730cb235aa643c4e31989311e15c889081330264a3f4c438a6648fa617c6a322a52b769d381de95ab0cdc0c9919a950b18cc73d44958c7a1252531ce410fa5285e6d6880d1b5126be3d08c4283fb2b8c5538a6315ae2a145698ad50c5207f2330cb1315ba26bc50b8661022907c60f88449060e581241bcc2f106d310e39a829126e52e7e5d7862b173d30e635791128ed71dac56f4c2f8c4657ea613cbcf0fa238b260dc5332c052f9e1c88be697b71ee47304bd587b226fa5e8c76b02a122061e9963f110226fa5abc43b1cd1196eb178637215106d60da865a96431efc9b24b1f8aea272c59049d188760efa06ad30713a2035258ac78f0ada1b02295c2cd06460f342954af3859e1e7c14897be956b00d42374a3d849245a213ec33104f927ee61389fb14792ace7098982954b0e4cc0c49b9832226e2549c327185d255e55781951526255a538c79107264eac3d785f51dc528f625a8a3d184d255e16a895694d75ea468e49a58e6e13ea201c92b26d6155a0fec403134907b679d81fd03d9290e24e8094947f35646cf8d9919ea36048e88d2689ef13dcb498032947b311c2018c58944b5ddc68e83d51941288e0de83de84fb09f41b14a1186a207524fcc3e71c112276190889d198127c651387768d3b1e8c34e49d1813a1b9a4e2cc1b101926961e59698931b5b841e0498999d20a446304861827a33b21c5c2b510c20e2a4bcc7910f620d343eb496381e23d22008c0112011) (ReplayFast.packedGroup 6 0x7843f8817f0c86007c00889b315c606440c78b1b153613a450d8a7b0eba15ca0fed4cb03fa083600887df14b61a120fec01100a2014c11c86790cde1004010813915c62c6c1fb8c07121236bcb6e8afa82731fc400840bd8c7a4d22010d767003f007c3208021002101de32786491605011e02b86dc807728ac571402580ee5e12010c0210fbe5e14705402380ae014c3339159257a16ec96240218fea004200fc7010023015c008801f00421a7c34987931682301c36e8ea314b62c2c3cf8ae9061e127439991ef163900862f380210bfa1a7c3568a5b1caa1cfc40286e100ae015402986810c7a09548d58d150c1100863c9873f004218f402394cf155e18bc3be83571c021a7c35680250fee008a012c5e700ae014c5848a311a2900863c986e10bce0154029958f2f365ce458189a916262adc3568a0d14ce1e3c3e087b1027a0a442349102803f0044012801f00761e4c24f8559008e127c0088025003e00ec2ac87930d4e1cfc2c08357299e2abc317877d004218b457189b31536243448789451c022c243708b33093a261439f877d05922abc0bf862f00ae015402880530f821fe438a8401165210fc18f83ad041a22ec82d910f234e4f2405e813912b21b946d440219c021a9c37087f70e2a008427a8ab106ae1e4c02b80530f821c54010820d0506267424e910f027a298201dc6e1093e154c31387931666296c57185270075007e008849f003e0ce40084025802200940fe8339963a301c52d830faf2e1a1c31741fd8f26015c02880530dc207f45998b1b150e38041ab863315c62c244d9849d229a04f453a41fd8f26127c2ac863d0e7e1fdc02396c5299e2abc317877d00473804370805700a2014c3e087150042083414184f5133a2ac424e9091229a07ac8ec40218f82008401189fd04160ce2023cab72f26301c6ee40258022127c00f802500761b8424f85530f262ccc2938a5b15c500ee603878f1e1a2c22012c5fd093e009460387f715623954bc997a2804b127c2a98a5b1caa16d437085fd1c9e1a04293979309e9007e2a980570f262d042ac8c070dba3a8c5748527161500460128011093e015cbce801f16022d04721862b0dba15643dc8ea315a22cb4574803b008e145c8c784e70e4a2c7454a86470d9607f44f640478f7218ac05b89ed008e2c7432386cb09d207f648396c11c2d011e05b89ed00e201bc028805300e601d4af994cb299a26dc0dd81af15420f4489d403b9602015c5859101093a17a495c401faf3a127c3e186e10e7e1f0472a85590c86007c38c80b703fa0b24106828300762adc70086752202011c27a80570fee2ac4555849d0bd218ac95c4047a202015c5998afb15922c244d9849d0bd209248eb403b945e1ef4274803b16662bec59489e70e665dacb5b403b89d213d44a58c9b120e4b5c3fb8aaa803f127c2ac8e550f825e742a98517231e139c6d7803b003e10c455b80470507393457140478f82395410686e100aa011c4d98639159209248d540479caa190c02387f711ba2aac9c286ca808f1b8427a8e550c861ccc29487f71bf5007e1068021003e0a0c0238ac703ad011e3e18021003e01ccb8f87910f620d44be8804709090a0e0388021003e01d42fd8035008f3f140ed403ba31e36bc28b872509ce1b845178e550c861f04200807100de011c011807300ea5e4c2168a9506ba0a0c01d866102365c7c9d583f12182179c4cb831f061e2ca457189b3129e2c6a187c94b0d8e2b4c57689a1061e2822363c783122603a44eb466183ae119c0ee41fd8f86127ca77891e804b009403a84968023127c284849f0aa601c4037805700e601d40088b012f3a2d0472186dd03fa2b4459c8a51136e2884330864b0e6a15649e18ae883fb004455080570dba2cb4517872903fa198631b8b1c83fb2c0424f855915d2191c36589071c52385a008c49f0aa61b84bce8a0b0bfa296c3e080110ed25e4c21881fd0cc213d43fb8ab11e422aaa330cb3315f63c845844011893e5e7450585fd0a021f0c2868a5b0e7e1b9c1648e550c861f0420086e10c46011c00f80230d021e54008842d149a0b6c3a6826f1bfe1c5c37193ab154a0e4c3838997048a071418f86611fa21b1c4d98b2915c6253e1238a1a8d8f1b1c4d0899f135648bc36546c7951e25543e788bb15d6326c3638ada80235e7424f806f0a021f0c39f86e70f82395400882c90dc228bc038825b127e4e744a7894b0fee2a9c555899d1a62280a4a7c05100a626cc5648a1b1372279a3cace550bfa1a0416486430f82100402b8053078a00d41d88d3d17be253c4d98afb15c61e5454d494f929e2a3c3fb899c929f1fdc54140118022253a526c01f004653bc17f82da9417296c37087c30c46127c038806f00aa014403980750a1a1cfc3e08e550c6e14042008b0d16262c6c56b86e70e521e0455b82c92f2610b45338a0d1352253c5458327052202fc32a92eb207e3edc18b906493fb008400f802305b62a9419c46399436394c599460994ca282c1488b06893f381c24f8609149a27f431c8a93159118e63e0807100de015c028805300e601d478997850c72072c0df82390cd236ec4db4a938f8238ca526c49f0c1227f4bb38a752ece286c526805700460a44bd38b32949b015c02a8051149927f64fe9767143629d421184171cb129ee214841f1cb1)))) (q (q (ReplayFast.packedGroup 6 0xbfc983918322fa0dac82782f522e5198e6bf89e91aa918a63de88fe8c1718a4331860b064632da331d6771471129625286628fcf0fd43bbc2511ec912962528c751a5e32fc3948cf90c4e28a2252ccbf273a4bd46d68c110eee1b8c2918d8509d21ef43139397094a25a23bbc62706e113ae27584ed0ff51b36400956a8cc7198c6d6429985724bfc191880f100627343fe88732b22205c366829887d70facb214663a5ea4bdc00943719c4a4e5a135c321110106d633181b4813f39543f3809f0ce20dc469c409f9a461f9c39f87c3093a0dc469c96c70efa34cc47c8d2d0e2a2abc04f826b0eee0b6a47cc73b1caa190c2f485650e421b8c378895d02291f9e72a867b0cea5e6c24e8d391a4634cc66f8a99038604521b8ce55127e1f0439f87c32f260dc403d8d2286e32e0424e85fd0a360dc469696b72df6241a3dbc5e91a211d8e38c80870d8d1d7609987628b5f507408a449d85c2316424e87f118ad12761708c592ece1fd462442e185c201ec62542e185c2314424e8c4d2d6e241428d8e550b5e1a0454c8c4d18a61e1c1708c510ace045439f87c105c231443de8c3f086650743a88c310ac21d722d7c2e118a212746268e552d6e24149e786470cf62a6462785af0229127628d82e10f861f0472a879318ae0dc4bc9890c86e31e3c340856d0be20bac4bf88970fba10cc2f093ab06e10b86b6288f91caa1f043f3867118962d54b748c4f0f8630fc170813d189a1e3c38a8bd1044e27fc08a8703093a443c35386af022a1c0c24e914d2296443c308960f0f6d23e672a87c10fce19c46258b552dd23c2448782e1189a1e3c3ef42e1987e313c17088f915321d349e491e2921f315c486c7f71891237655a80350be61eac028950b0ea52306168910c8e8b1d1464e435fa8ea0d7c16180892d3d1e366fe83f68b9f092422991c08aaf4f3c2ab4135821604d224dc16b29a9101e1f3849a87fb1b743788791112e1ebc2e7808926020e5c76843fb87f63684486891d07e2244c1fd88c119e90feebb38d59121e5d9c6ac89131a4e23745ce84070f1a24741fe8c0d07f632e44788d9c87fb0ff448ec91d1ab25d9c489891d1ab233d4460879107261ebc1c88f8c923b3c4c48e4913923e244c78949459c621c2cb70491f9b421fc43fb8da3085a356248ec7f71b41244e63883e107ce0fac6ac8cb9181a33d4190838111023672487c7f51b4524363fb8d5891bb5e6c3b49767153239543e0906b147d230669388c11b4232e446e8c71280a22ec9e4873f0e9a1b8c00e8a991b3d237620b8c709183368c3f88da085630ac48dc80e31fe5227e62388b0910f0f344ea43a5864e0e92402c45b1fe1004600888c08ff3004465547df80222f9a3cfc0111509125600884948f2b004458f47778022255a3aec01114e113de00884f68e8700444f847338022290231fc0110c7d068600881a08e33004468f47178022433a385c0111dcd16b600885ac8deb004437a46f780221bda380c0111491069600881a48233004408c46e58022399a1a1c01106850ace00882b28dc3004479645038022140a363c0111b81185e0088616812f004404b467980223652333c011113d13c600884f08cc3004444346398022448a316c01114f918260088f72872300441c845eb802224722a7c0110a9d05ce00881728ae70044acc438780220e1a29fc0111dc514a600889ca89eb0044769449f80223b2a24dc0111d6d12160088ea086bb004474c43578022559a19cc0111d2d0cb60088e9485270044745428d802239fa141c0111cf908e600895d8841b004473d41fd802239e20adc0111c6d04e60088e5e8117004472b40778022289a03ac01102b501ce0088a3280e30044728406f8022391a02bc01112b50156008933e8067004401940538022022a028c0110a7d011e02392af0d564aaa023c6952f5900ee1f3803a8087010c3569034808730e48a8403b8e7e1d343a8807b09c61584008832f0f221f0c72a87c10eee347c3838e5f20d5008e10190fe804307bc82b401f8e7e1b9a008c021002200ec03b8047003e01440298021007600443ef804303c21a0c011842100e60e7c038807500de0d7489986db08d25d9c21f80550fe20614584904f0e1645cc87f917d22fe0cb41494043803e5d9c0238139008626ca023c0110076007cbb38dd68087007c1288011041a00ecbb3804700421f7c09c8b3314b619fc57196510802010a011c0110046007cbb3805714a21d0a02bcf810021008e0118011003e5d9c3f88a7480470084008801f2ece07f4008801f2ece011c01187f11665008e010803b00221f7c0f0868300a604f402a9125052228340088427101a25d49e78053004200ec3ef81e10d06015c09e914f0936127402a912505220a34028903b1c32179c2f58aef1fc2008401d80110fbe0784341801f2ece127c50d86270a1a008a01dca5b00220834327801f2ece011c01087df00ae0c3c31b910102722bec01d85e925764ae4353868704a2475a106c01f2ece008400881fd8fe22c22010c1fd0272007c008849f00422c6c0238c0716662bec6d787990ace156457192fd14f6286a0feca890272007c0fe802104a226cc1228011008e2ccc3cc820d0cd6532c571817f2bf2286a0fec1fd003e00443ef82390336064468580351d8508e600887df0042127c2ac81fd0d0a) (ReplayFast.packedGroup 6 0x3ab42db854e80030d947568f1b1ba619040008ef905523d5c29a85b7056a0abc79b8ed502da09846ff87eb10f116de02781e101ce017c35c86b7102a200c42f88d3094616d42db84cd1ed6392c11a8f4d08925f7229ac0370573142c6f442a988fa14d415c400185520002320c3650c823ab215cd5d30db2099c50386e6852b1aec35b829481573c6c1b28ead0102021415280ab05723dbc6438ef900021906261854f9eae11f4a32854e852b0a5418183051e9a08c470e42b983c20a94073805f09a2000477c82bd1e6e116c15c88d72b4900060f080e700be000470e82330a9f1a547b54001809a1aec35b8305052a21cc43b88031056000406040ab854a021404083651d5a136c78d86bb0d723bb40a493a71d1a009c07d8e4b0c8200e479b854f13263dbc77c84d1009a03340558e1d0cc7024c3fd436589b63c6c02f86bb0d7205ac742821101ee0a94746836526564e9c01380fb1c9600e43208f370a9e264c7b78ef909a201340668e1d01ba024c59e46419c96009c35b86b50c823dbc1618c871daa3be41a08867060a033470e46419c963a3415c8937106a50bc26fc5091ecd0d961088e8d054a05ac78d86bb0d6e086c10c8f4d1c3a03741838365105621dc46b82951df20af426f8f3705723dba31ac6ab1ec1182e264859284f31aec35a834104f10ae635b86b50572134437545938d721ad42c5849287ab1aac756437389c217ea0b3c5d31eae013c02f815d098a57720b2c0e71e3505863578f5c82bb1ae435b85b50ba63d5c26284a282af0aa478d406782de1ae435a84931f36132c7ae8f6f01ee14fa030c6991ed5017e02f8ead02ae39c40ae8e4b020e058c79b81651ec2019c0a98dd30d721adc35a84cd1a4251bc2da85810b4a3d5caea8f5080bf017c1088e7102aa06b4725405f80c2019c35c8e8d00be3cdc0b3815f02b23d847258e7111c64e9c2668f6b03c208642da85d31c3a3d5c032c5251b01017e74683d51c96055473881611ec203fc02f805d0d761ae42c98de901e6019449a87fb0126387410c837280cb1eac7b7806700ca17b635b86b50dd5164e74683d51c9605847b087ab1ede03fc02f805d00ce019435d86b90d6e1ad404887fd126e1baa1eac06100be01740a986bb0d7207046f4809107aa164c73881030ff6206c0544593838237a49d3810718f2078410c82511e9a38744798f1b1daa0b8c7a943d580c201941ad886b103e164a1adc6bb0d6a0cec1ad83d48b270704ae58de8894b07046f4448b835a3a321eac2791da90dce066802715bd0dae31a8b90868f4a4c89a820520fd0bd689982df85be07fc0fd903085bf411c10290f685334cd44c142718de20baa0d0c6f1292106762528da6830747fc59591ea83031624a3b411f86ea00d4af79460823b06740d0402580f65e7401284a50c4a308c08e811f196e365c9cb87290fa6302c1e7939d1a49047e2528625004a04742b38c230d6a060439487d3078a047c0c1939d016e1ddc40041838f7a2f644a08951031e0f54482411f89d24e5c08f82df120d060627484a50c4a159c35a87bd12a2241c48593cd030230b43958e7519110606669939d016e351c3f38d7f2b22322208ec56712c2240408e89511b2d04762b389611202047c08e818118164e74692872919e628a46374181aea6258208ec56712c2240408f83d90239047e4a88cb6823b258448096b70e52308c4b388ed1426258497f8901113625a436a8567196e2b9c139837111ce1234245811f0302046c08e81831a4a1fbc16694d90c160d1c91696f906e6024414c4183831e31bcb1f82cb1aaa48b412883e12d09060644d834b064233ca08fc11f0bda164a012c4a50c4a159c61185fd08220094bce82f5196e2b9c5cd8ae51b2e06140c181810e5234949ce8c0b07b24e5c139837111ce25a44b38961091a122c36a889b12021814388922d13de5be405482b7103e204c3ff811f04e10bd6bce84a50c4a00940bf85fd0822159c61186b50f7a13a47808907120a242444d896b05ea0dac3948e1f05be19041ea8bd88c834e7454a8aa30a570e44b7043d5878a2504a5785d517c627fca0e8c2a86d7241c4828c2311da284c1b542df87b2198a012c4a505be009461185fd08224f9448288ed1426241c35a852b16d6334c65b84e90c820f54331cbdb187919065298ca1048e30f2295c5fd08224f944838905113624244b582f5184623b450986b506d61ca43e99397079e0f547118b831a4a2a541648d3109390f562fe868508224e745a88c0b1ff22f1c50e80bf0d5e426c0d9906086d71ef46cb84e906d62edc59f8d47048e32221b5d39d185a5b0464442f58bfa104461182f506d638fc3318bb71b2e13a47608d47273a14aca228d0c86d720049ce836b13be35fa1b5d39707a90bd666987f719610b7e2fe8685082212948cc864105be4e7417a836b1003329c64942df8bfa104434291990c824f94483888b05be0dac1e28e23295e0a1c8b6852b10022dac65b8bd91962505461e480184e60f561ea8c008a576014669436b8bfa1044342919927ca24244b591831c7e198c0e58a3d176d0b7e2fe841127ca24244b5868505be460c1f0836a85bf1ad41e28e23295e175414389ff22e645b4c20872b04e60b7c5b58cd3196e34c461e436b9c4638fc6698d47176e14ac61642f5887e02dc7f48a9507ea)) (q (ReplayFast.packedGroup 6 0xf603086b90d6a12440358f5d09c200f4756817901ee014c15280691c96132c25f80671ede3d5c43a870b2b6a21a479b82791da900f60358f5d007a019600080651ce100f601e80011ce2012c02f86b501823cdc78d87ab01ce3dbc2658ce0818301a47258061000239c435c86b501823d9c2c6849315fe518479584cb1eae0dd42da8f6f15763be2060c0c108b63c6a060c6b90d6a01840608de90922132c7b780e100d2392c0008e7101fa017c66e80ad06760d0416e94df1da90306035850d1eb901ae03086b90d6a131c24840698d6a1ae403080691ede132c248406980c21ae435a849102ea1aec35a8069098e12fc7ae8f571e36006c756806701ee21d4ada88691daa09dc17184a480cb078c0f581ef1d1a3874b0f8f6a8037377c00d4061807a000473888cf1192232c461887b104e216c41e80611d5a019425e806900c6132426384cb097e3d847ae8f6f1eae3c6c0358e4b015603c407a8e1d1bd207ac70795bb060a146c9048ef880d720fc0008e7100961aec35c80fd00d61fec0f081eb011a251c70e40ab800239c435d86b702ea0e1c6628f37052e3be2035c0011ce255bc09097dd07021eac79b4065807a230c0328f61000239c4025805f00d601840b28eac80d701ac78d82b5056e3cdc3d58f6e80cb018475688c3107a000473880651c9603f42c5962480cb00f446480611d5a019474680611d5a06e43508f6680cb20fc0008e7100961aec35c8b370206229c2dd87fb1ed63d5c0468093012238746f4854501da0342030c8c9007a01840328f610b1601247254065919e21ec03388cd103e230c464803d000239c4025805f0d761ae40328f5d0156035c07780f300d63c6c70e8de902ae0ad4157959b011e3be479b8ed505ba1fec6da80fd1c9502ae0328f5d02f2233c43d80671192234c01e80011ce21ae435b80ab1eae56dc2508f6b0a36147c00a94291c3902ae46180011ce2012c02f8ed1054a01ac0758f1a80cb05e4467887b00ce01842c088c911a624440008e710d6e1ad407b84e100a63b8415285b50dd63eb47b78f570e1633140324067800239c435b84c9098e132c25f8f611eba3dbc7ab817901ee321c3858065ab6a3be479b88511da90186461883d000239c403094771c950186464803d00930004738804b0d761ae40e081ad1bd23a3404881030ff500560008e7100961aec35c821704423a3470e81030cc5000603080ab1ed60054725810700023d5ca378f610d1207147b3400180c2005472593a70432387426685b503c202ac7b582111d1a00047a886b9097e019406c84a4802b01841088e8d02d600047a8803d0d761ae407f80c103c2086470e804901261fec3fe88c91052182c7b080670b020054770837309ae3d74ad18f56802b00047a886b9007a01841088e8d01fe030410c8e1d00921aec04987fb1192182c7b0801511b61adc2da85d31f5a3d5a060c06104223a3407f80011ea2017c35b942b0b6a030446a8fad1eae174c7b0858b291e182a060c06104223a3407f80011ea200f435d86b91196182c7b085d300ce3d5c2c6804f1ece1ff404881c91bd102ae030816b00023d4435b821d17ca4e9ca158c031eae392c2da8f61098611e4aca859280c300047a8803d0d761ae4756806103c2030472580ab1ed608cc11a82291c3a3d34746804901b6024c07f884f0ff61ff442c88292fba1014ac040c180c23ab40008f510d6e13342da80ab1ed6174411982350452176c7b08e1d1e9a3a347ab84c908f2231c41583db1e3502ae34d8eac80c33ab49d38e4b00023d4435b80611ec2132434a858b0b263dac46488c311a620f4ad596251d1a03ec5938f310b6a11e47ab40619806006a000c0011eba01840558ead0d561a647b08c031ed502ae0558e8d00c24e9c7258f1b1ba650ac995802f005a009c08881671ede03040ae8f370c7221b4aa08839018d059e030942b0b6a05ac9d38e4b00723c6c0008f5d01d61ae435b86b5056e133c0b386e91ec224d434888d31ed6128c5f28f5682bb009c016802f1c96374c0608f370c720ad413c95411da9031eac58ed4818315e445740ab80c200047ae82112b1218d4756406180c23d840008f5d01563dac10e83d4815700047ae80610d223d82030c0ab00c23a32055c1e100023d7478d86b928e2043cbe590bb044a3daca378f4d0b6a38747ab83072b8e20c453b406181563ab40008f5d0182024c03040c181563ab40008f5d0182018670e823300c103060008f5d1e36017c34c81f11ed608d47a640ab83c200047ae8f1b0d761ae435b82110436087410c8e8d1e9a3dac70e84c1060e01240498f57018e51bc41480fb020e1ff401c8e4a80033c6c26d80011ec202ac7568e8504220a94746816903c2086c10c8f4d1c3a0c1c06e8093018220ac463886b10ee0a5477c82bd05760afc79b8ed51ede09e40ae84cd1c9505a610893a70a1614240ee40ab80023d8412280ab2b124e9c28581d481573c6c07380011ec205bc26d81e10156133479985fb1c963a342c0883a815700047b085d100371a6c7b5400189b63c6c02f83651d5a02ac0b48001274e392c154816d1e6e153c15a80e7009e130c00d88150b6a20e42f4815101f6589200dc6b90d6e130c00d42a9a74e014c77680f503a905a601c80371c9637a40b4826181ea014a000c0011ede134478d82b706ca) (q (ReplayFast.packedGroup 6 0x227468040df93e6073406f86c9022a027c44e894b1c3e335a06fc9f301be079408a889d19b5079616789d31b7e211460f41cd85c219143038c7b108a2f020abc9f3078a0fec0ab8345039a31cc24e8bbf059a2a3a0e6c1bb1296276c08a889d19b106ee57c809f1b4a091c6c1415787f6050c9158627113a33da01fc73f0e9a1bec3a885610df2014423a83f507e20a241e2867913921b8c54c83011caa5e4c2a1807b085a10fc8c58681291a1b9c31b857d13ee0b6c01881572ba206ec0e69315116a158c01f829b1b160a747b881e50b1a3ed47ba8de70d4e350c7d3403f8f821004bc9842d2ece08cc3dc894b1c82098c13b803f0646254c4ed92ff173e18ac5f68b4a807f2d845b38327007d09debc9842d00d301a45bc426396a62d6c17088f116850916353907484672ebc5b4809f11e22d3a113c3e108dd08763b787ae842f2dac3f88b6883e3345c58c40cf816e033a0f5c7910ec5078e3df91948327108c579401781e2005a041c415010504662b0811883030e4c142410f8762043a0b4c4ef0a7103ee19980fa82cf00c43a2416595aa0fba0b0c2ff0d85057617f8f6c82af484cb5a4083aaaa020a08cc0f30b3d04463de91c6821f0ee408c40fb8c7a1982076c2f305e103ae0c581930879039626e965b2a4903862fb85f900a5036e6e680251b8d03660128bb0819f01bc78792da8187084406140c797661fc45da40c3877a0cdc99540c19e3e19f2055d3a72bae4caa04cc099227a460c0fc9292813337ac8c0820721e9023e1038209205d01ae05b849480d32d8c3c187b9153204540478b7b00d65ba4034856716f9023e5b185650f061ee454c811500d201ae3f88b8280d31cfc3a68b6d093a1b8c6604067aad20752032c123269a5f72030c65f1aa9017e3d4876a8093146c32c403d84c60bbcbdc4037821e08948dd401b806a00562708ee08003005400d8e4b006e3d84034804900ca3ab401e8f670b1200046f481af01863a32000c0371ec2006c725803d1ece162400a804900ca3ab407b806100d2000473880fd00ce012c02f86bb0d721adc0c086cd1066023404788d31c3a251c03580ce807b005401e85091ea101860f08049800239c400d8e4b01fa00dc7b080690b2e21040008e710036392c41a80371ec200f47a880150302137a01bc01b002a00dc063803d1f0e3d4201bc0610092387401b8f57018e37a401e8f51002a0004738805f2bfa3ca42848e8d04423d9c1b48f6a80c300540248e1d006e3d5c0638de9000239c400d8e4b01fa019c02586bb0d721adc28d853b1ed616fc25388d511b61ff44238091129a3a340f091a48093000473880670036392c07e80c71bd2012c35c86bb011e1ffc40f95ea806f031c6f480011ce2006c72580fd00ce005401e8f5100961aec35c847d2b5a3dac01b95b90b6a012470e808f040a500a024c061007a3d4423e80c71bd20054ad68f6b006e56e42da85091ece0004738804903c207ec4b18e8c80c3031c0708de88093006c72580011ce22534420868f1d263ab4ae595fd1d1900de0008e710036392c07e8067002a012c28d85371c3a0364047820500c1006e01e8f51002a0ae478d803700c600f47a880c100ce005400d8f6f098a3d5c284847d1ece56b47b58099103601243478eac8133005405495eb0122387404c8e8c8037036c0608175007a3d4400a84db0d761ad4072882f0036014c05582c310ea3b54434848081cb00dc03180db007a3d4406085a500ce005426d80011ce2012c35d86b910f621bc05580f701e23ab470e8065011e039442c801b10561ffc07d965506b63cdc22d8f248037030400a80f71d5a006c7ab806501e2387401e8f511ba656ec7078525060a3dac77c88fb0b921c743d2822681cb005401e8f5109b6036c060887b015603c470e808f01ee3ab4032886f0b4a019c0008e7100961aec35c88270ff6383c07d83052caa3be41ad8e9e806f036c0608067007a3d4400a84db000239c4025805f0d721adc07288d310e63c6c0718811122203ac7b780ab01ee3ab400d8f57006e128a075c0db0bd9039606d8067000239c4025805f100603860718f1a81b700f47a880c10b4a3c6c15a82af1e6e2bf476a40c1802a00f47a88f61018e37a406084de818f005401e850b1ea103063508ead091601a40338015000239c402586bb0d72040c04887fd1082165c0f081fb03ee3dacb078e1c80d316d400a803d1ea2000473885b90b763dac6218f5680cf00f47a88535002900de2da88fa802b00540b08eac802b3d740008e7100961aec35c80691d1a040c00a8de9006e039404887fb1036572a00ac0150382392a00ac1c91ece000473880691d1a040c7ae804b00be1aec35c803900ce160409186cd106602340498e1d018203cc00a80cc81870004738804b00be1aec08180390d721b340498e1d024620cc469808d0d6e3cacac181e11ed65bbcaef806b8a36129c7ab4067807200f47a880671ec207247b384dd0ae60a9407980691d1a05e47ae80011ce2012c02f86b70d6a14140358ee120aa1f6c0a192db0dea53148e58f6f1e360c54a9840c18d163daa035c03d1ea203cc26e806b000239c4025805f0d76040c01c86b90d9a024c70e808d294a3caa035c5b51dc101a60d98f5d0d463d9a033c6a91eb9018635d86b9018500f635c86b500c200f47b084c90921) (ReplayFast.packedGroup 6 0x1cd41488e1501be0c344778311070a0e0c26280bb1db50a6618089ff0dba1bc4a7a88950baa4cf43da852f006200d4adc426999de0dfc70a8d7d038727fc39e88950ef902ae60287f70fe21e44055837f03860f141a6826919de007c1938e15033e35f46b986dd112e25e438a8d6084d30fc40e1c1bb01561e4460287f70fe233bc00f8301072e0e540e181a91c264d4c36e88970eb600c4014826909ae172c7a1915d0bf5070e180832706fe1ee44ff8d7d0d6e0a443d08e1501be1f341e886e32c5230043a68563069e1b5a055cc05073e10f43fb87f1038611bc677801f01560f44600829913fe35f406f86e312490a6644a8e13053102ae1cf87f1087a11bc3fb801f19de0c9c0cf8d730156470c34d86a70d5a1abc9499291251e4a3460186112c1e19a2055c46f304a02ac559836e83870f143c88c05059e06ec8748cef003e35ac0c9813d0f4635f446c9606831310f42374141882e0c9c3fb82cf0e6a53249cc8f55135e0a4400e8159056a0e3408189331156202c413883f10920c440a080dd2866070c0c44105a7ce0c8c39a82cf05221e8470a830d27120074477960706225d1415a8385020a03742de84c51eb511e601f8bdc88b7116cb7e428f8322570a12fc739059609cc39586b50f760c843ce84250fca1f844bb897512f62bac49093e711fa3bbca0492df08f65d142b584cb091e2324275828f04bd116e139872b0f120b341e68323117622e457586d511364b7c4f796f9137e0d2c26582b51399115613988d1113628ea227c3230e1d104e0128d7888131024209849c853b0a746fc44158c7a16aa1f7c0f700a50d4e0ec81db16625b4a185c0b705f10bd60c6966e83ff419c8db41578616055a011c35305ea008c82741fb83f607fc81c43eba0f64a14102913087c722b41c643dba18e55521eac7ab18390f2e3c8834d0d810d960db836487934b1435492c2871313cc3104387af3a34141c387f11a0d0e1e1c3803f19d50e1ebce87f71a090dc607a875101ea03a41978e3107822b640c78e4486d74b0c35791e680af0cbc99887910f8e0f04a57872500ae1b021b4c8611ad10d960dc809686170c2c836830320ed03d607a835f872e04bc70440f581ea1ecc33c435d9bc2358c3248d6a86b74a7c93b844f250904e609c86c0864b2ef45ee8c0117e61f645fe42f38cfe41ac3e040f5865e1e443e384e101ea0bcc99c932102f60b04029855d25de1eac36096e115b20f04722843b0fd21854383906a85e703d409982f302ea0c948b081ad01d20dcc3b883339caa10ea192c4e107720c92179c17509c22b64a8682d90e864b4207ac4e1065e063c19282f301ea093c0ea432582ea04cc19c85fa85e7185c99c400ba0be1a6c7f5925122b249dc84d82db00150bc60ba809684ef14fc3a9401f85e62e44178801f04ee0c1e3e1878f0b861f7444b83cb0c7a563c0c142f184ee1e4c00f8277171e1fc42f883cb1721007e00f82770c620daa13bc30704ee5b8c1b58277003f13cc183801f0c6e066c0384277860e09dc19282f1170e0c1c1928b8b0c4a5adc484896b06662e3c01d8b65272e4e745a44333a5ea0c1a192cb910fe24bd45c74277970e2e242f48b8b00f62e143408e5515322e4413b8b8c860f24fc5c882f38fe25e745c742f1ab1e2e1216fc5210a3a421a100c2df040e0824100902485c308241039038857f413410290fc805f00bc99542b9a562081484542399f3e0b4c15c82e12c8a0f0415f83eb05de08e215fc2d305c20f047cf81c1057e07249cf42bf85e20afc10d902905a60b841e0964506be590a178c2e105a60f047cf82b901e61dbc49e42ef82ee23ca11cc23904390b860d78f9e857f0afc7cf4239858608e215ccf9f05a60ae40d783c085b74564928837525090afe0d7832485731dbc7cf82d3035e1f7c1df42a985524a7a157c19b06b90aa6875833f25090a761088adc852f42fc7a0901d03de115200fc7c3003d011e02391cf239a474a14ac3e309a62eda142c41b138909e626a86f90ea509de3cd85270d46290a02bc60f00ad098e7ef90170b7640420b9c0f729ae05ca123c0450c2d08ce1fa846e81cf039c40241e5890e00ca0e6c1cd01ba40020e6d06f01c63eea0ddc39307e211d4237820b007e06ec21e832f0a560f020ddc3f10726611a0abd24724da0c14846414382864aac34992a882871aa434b92ae81d30f747c6403f807e0e4439040df864e0b3c39a8291003a3d54a64893303ee5d5a034c57b090d00fe39f87510ac21d3437c805108ea0f1437d867913921b8c54c807b1caa190c3e084012f2610b4bb383f107ea00fc33685f521d227cc3bf80df106e03a4034832311ee050c0f28b588287050c5b98b7116de252c70f4069af2610b4bb380691701050e45c88bd279a24244b683c90ace5adc9c48b9681d32d845b18b4516d20c9c07440df878a5d9c06f814302ae2f4c6638c9914aa30dc39682cb0c564baa0abc5670c4a06ec30381570c8906ee64a809f129638ba0abc2cf0b8a2a3c6474143946e0fec64b8a35196630d41238cba81bf0f14bb3843f01be1d940a183fb02ae48ac3138af50375055e1e29767087e0d140ab81bb18e5055e0cf8d2906e22fa20a1c7650ace050c0e681e5013e2fac1b88d348287159c3b28585298a18ac1c48dbe81bf27cc1e2815701be050c91586250c56))))) (q (q (q (ReplayFast.packedGroup 6 0x181ebce8d888c0b5e745cc4603af3a2d72300d79d16e517b6bce8d328bbb5e7464f45dbaf3a2a5a2ead79d17551746bce8d388b975e746d845c9af3a370a2e2d79d1b59170ebce8ba08b7b5e7463945bbaf3a35ea2dbd79d176d16aebce8c448b3f5e746784597af3a34322c9d79d17011626bce8bb28b0b5e7468d457daf3a354a2bcd79d18d915cebce8c888ad75e746dc4557af3a36f22a7d79d1ad11516bce8d468a875e746e7453baf3a35fa29cd79d1b2d14d6bce8c2c8a5f5e746c6452baf3a371a293d79d1ae10ffebce83fe8a4b5e746474521af3a334a28fd79d16d11476bce8cc28a375e746634505af3a2f5a27fd79d199d13bebce8cae89d75e745e244e7af3a307a26fd79d18311376bce8c0889a75e745a744d1af3a2fba267d79d18511326bce8dbe898f5e745d744c3af3a3202260d79d1b2112febce8cca897b5e7469f44a7af3a3722252d79d19ed128ebce8da489435e746af4495af3a32f2249d79d181d1246bce8d2c891f5e746c1448b8f6e344a243c0e30c010d0e03882d706860f0c27e84ff09030cdc0194223844650c223ec9fb02b911eebce89c11b7911e60f481ed03c2019e9d3806685e305c417843ef92863fe40f643e596d60f645a843d1af3a59821e7c4e9272e25a44b097c917b501e603c8732871b5e745f087f70fe211e45f1437d80ee164401982832e550d3ebce8a6b30510c960e281ad0c3d0c762f985f504b6014429f9186863714fc3a6430d864a2fda16fd79d191234344958dce859f5e743fb860c856f5e743fb87f5176d01ce3c8832f00e65eba14cc025199909a607f88eb0245085e3c4934e83c7155c4ba41a7a39235aa0cfc9fb086a2f0cbc191d283270c6c1c6418182de21e2088c5650f0e078a082c3e505be422429292a281bb25fc17582c522b9031e32893d8815702ac3fb839f018e03743e08747080210cc3b481050c4e04440d38ce31a9e1e8c2b48327286904463aa873b1c6a13a46758d6516420c9c3d185690f961bfa082c0ab1caa03741cf87c1086619d43b48747018e1fdc6748d631a9a3aac45d93c912562a646b740dd807e02aa063c0ab007e1f443e680ab0fee0e7c06387050e76085c0cf89050f8210ccbcd81a719c615a40f140c7818e1fdc06e86b5153235d206ec0dd279a031c3e887cf01561fdc167839f0f920414193818127ea007c3b4979b15323544088943a81bb031c3e887cd0f9e02ac3fb82cf073e242c10b80dd0326041206ec39f0d6a09a43e080dd1ad909a63868761277a2524302801f0c861da496e8d66842f0e7c384873b033e4ef44a4801f034f1da4bcd8d4a833f1f0472a8747086619d46a64193864e0f3c39f87c3059e0e7c3dc87c90e26139c0d3876703260dfc10b819f112a1b9a10bc563074e13a43c887471aa21bc410e9324834f1e8c72a87c108661da4bcd86751a9613a46b14193864e0e7c3dc876703260a2c0cf84e90e8e27fc6a8419f8f8227fc21996c51add064e20b8327059e0e7c1bc88a125c60eb430181818f82395454c84330cea35ba0a0c7c101bb5b1421940c787a20f3c05587f7059e0e7c35b8735020a0a443d080c7082e0c9c167880b11520c449b7837906fa037415a831c820b1f443e787f70f8239543a384330cea19ec6718ce90222339a063c9330e7e22dc00e40ab82820e7c06389fb0fee1fc45678acb19de02ac0f082cf0f723aac45d88b9279a222c9e4896d030235f439a82910f423854186801d11de0c44b0382b5098a03740ac86ef188e1e0445881050719060639e89ff112a35e471f86270efa35ca0a0c7f70fe2031c0a08a991af9050606387f10fee0e7c51283d118021e441e783c513f633bc05581e102821b8c52e86550e364e6a063ca990fe202ac06381bb073e2afc0c081930802105c12896f708e61f541bf819f12ce226c5ea8386832706ec3f880ab018e06043c2839f157e07843dc9751117622e49e6888b2792226c4b681a7032604140cfc19f0c4e18ac681979719f1067e71f838683270e7c3f881bb157e02ac0639751279a25b40c98e3f1b95064e313862b1b8a5e5c6d54181815607843fb87f1059e0e7c64889ad149e3344755873505221e840a08e15061a22ecb0382b711164f240ac831111de0e3406e889e818f0e7c0dd83c51282094405dc475016e0602055c7f1073e10f405580bb018e0f143e8894108de0604238952b03860724ab485dc818f0e7c3f880ab157e30143dc87c92ea222ec45c888b2792064c10b8b75136a1e140828a99018d064e05d8c05073e1fc40558abf04d210f40cf8d0303262a646e241939c2a037c0c9837f0dc636cc46e87b484d302ec602839f087a2a64134847108de05dc0d491b7285203bc028855b04ed09a61cf8c05017610f4134874d0ea21be42b08051053109a6134878f069e1d4c2b0855f00a211cc00d87b4869f1e9c14cc39108e509a638d82690e920a6423587ab16690a6613486f908e643a440c862f1dc2050a134c7530ac2157c028918721d22064b7841c388de0e641cd86dd0de211c43a9827907dd02ee1cf87f101562afc60287f70f92007c400819f1ae602ec0e182cf003e33bc9e388bb111630141cf843d1afa1cd414887a1246e0c44b0382a1017204dcc1297b681770b3c1cf880119de4f1c45d93c9111632c45678acb07fe0b7413482991afa) (ReplayFast.packedGroup 6 0x95421a416188ae024e2348179078a024c38388f30409024e234817904b60854bf682230f560f142c1840106fe08e421881a50efa56f439089ff2dc25ccc3e583c10e6a1e84148831f0ef60de445293e7279225d447784990bca154427187e5034d003e22686f30392058463581cd01263f3486d90c92186434400790de839b40bc88f8305224d024e0e6894d01fa2104749884b01264114132830522dd024eae5818701263eea226c7050d421bfc189911722ee449c868906f0bfe0554ba5415d8e0e10d44fd913521b24a240ae8f2b0b1a072494841ff8ab22cac70d85e48037006c07b95a70ba617341088e772fda18842a883bf13f61c1c0ff8c6b252511063c881eb0f5e138430b43d193f64a4a173c7f50d9108a611491e8855f26643834233807616da0d0c1a1089a08cc0d0844b236108ce22081a080970134025923718fe44d20d0c1a10466116492f423388c206868d98457238503a607a80e91c62458497081ad08d227e20abc9cf237e118492c4137890a134c1e88157080200ec2db86010f3a180c39c82cb03421f944bb8137046625920d0c03b087a16dc32182af0d3104de24284d302ae180c165803b0b6e1ce421e87bb026e0b9c26386b5124206841eec07b0c090686274849f0ba904de26383d100022bac24284d302ae068430182cb007610f409b81ab28121cac37187530a46158430280511bc6461c98f85d487a3055c01d8a688343147c0ab83f10f221f7c7c64157826e06841e8851f02ae1eac11343d187260f720abc3d10c1e00ec2db864f0342180419086030fb604dc3ce87390fca25d49f381ab0ea616242fc822706fe0e640288bfb0afe1574145868702ad16267c58ee108e50f4646e8136834304dc46e860303420dfc2c98601064e00ec2db841b0f3a183c327887f12ea4f9c5fd8233851627fc1e841a18b2600ec2db8601083604dc23783c5006a183c327823309a658dc9e6897b08e606ac4068ee10342162226ac401044d04de3ed86d10c021ed41c9851f064200ec2db877f0b12186c2e187e10baa0f1c307813723d2532a09bc6d10f5a04dc69e84d50ea50f1e3dd864f078e2bc230dc51f2bee00ec2db87990f760bac307864f101a25d40db85d50ad223f426341b78c6622cc30d81b70ff11b4637c81378c0200ec2db877f0b121cc43e887b50dc604dc30786d1101a25dc9e483d10da50d960d683648da3183c01d864f0b6d04de3da86e3130e00ec2db877f0b124eac368851f026e0c84a6486028fa31dfc2c4837f0726147c19087d10dc64e6430147d180a215843a9477f807616dc9d5851f0c02131c3bf85930836211424284d28eff1bc4300803b0b6e1eb43c785c30efe183c2b287d50fa11dfe3e984d30de200ec2db940b0c0a1cdc3ed86530efd1f6e300803b0b6e1f5621286028eff4eac28f86f10f5a131c1398601064200ec2db879d0f1e170c3da837f0efe1f443f2897712ea2bac44d92df0b0e0d223e9c6f10f5a1e3c2e1876f263610043e885672dda17523e8c6f10f5a131c35a93ab0a3e1804190803b0b6e1e743da837f0efe1eec46c96288f9f1e8c432403b807e24fc3e7803b0a3d1f3e216801f098e180c3008381064222049ce84d28f9b00fc49f46058c0a1f343f88b9a8f9b18143fb803f003d1f2e5fe8cad07b216ea15cc2b922851f26077842e86d733fc1b547b798265e6c271440f8f8e06046f786c08817102c2078bc68f6718cc75c43078be20c1a203c19b27c5015e20383e700ad1e4e04982688f0746fc80291148f0318ac31383fa81bb03746c343e983aa14340ec43a7874e32a215fc2e307d107ee4c781fb057d1c660158a0e82231ad40884087810e01fc2fa87188deb1bd43d743dd87ba11ba0ccc6712b2501d6557819900e917de1f383708b4b042421b91c28b431b743c785f10bee3d3cadc81330d7d14664f1852a89c739545ca40f389c603dc3c085a101e6169428c4781a602138a3bec6412092322a3bbc07b0cfd0c5e936918924fe0c5c80644e3838a070447d973702e20c6a16fc391043a2632130c55705be14e2102c6d705fe3514a95874d09c60982010c20500411dc63e3818f030208ea3b3c23102911d9637c86fb09e91d8e12782768ec303fc47596888eb719d433780968eb321546f647558f8a1f74337892688ff00a4016847e8c27184c2944747871a14d426f84cf0fb2137214ad79d05290da6bce836881b75e7406d409faf3a027a3a2d79d10010356bce80d4874f5e741d34743af3a1d6239ed79d142d1976bce865c8a975e742a54729af3a2a32390d79d24191c56bce8df48e275e749024711af3a3b7a387d79d1fd907c6bce81f08e1b5e745544709af3a39b2383d79d1ef11c16bce88228dff5e7491546efaf3a201a375d79d22d51ba6bce91048db35e745a346cdaf3a3212364d79d30511066bce84188d875e7471146bbaf3a5dc235cd79d2e5d1a86bce94c48d375e74a1c4699af3a279234ad79d12511a4ebce89e08d235e744e0468faf3a4fea344d79d27bd19f6bce93fc8cdb5e744d84669af3a292a331d79d1aed1986bce8b3e8cbf5e746e64659af3a2cea32ad79d14e51946bce8bfe8c8b5e746844641af3a33b231cd79d19bd18d6bce8d008c635e7467e462faf3a31f230ad79d18cd1846bce8c3a8c1f5e745d3460daf3a31da305d79d1a45)) (q (ReplayFast.packedGroup 6 0x13c1a192488013013400395551ffa016402d805d03c208948b9824b10b63a4c4414007809a002402c8007053246b2003c04d0012009c923819922e6001c0f3803700ca5e6c18a40659316105c4c8403783ce265414f979b00cd009e004804d00b208c402792490a8e001c3f4843c8013016401380091c265e6c01b80070012032403280cb00b208640278315254e474c29b92ab0102291435592ae810312bc2588283220d019602c804f057a06a4502831509564a9a01bc0090192016401b82bd0352478450240378012016410c8007006e013c0328315254e49fc90891d30a6e4aac040929308a20cf423683a681030744352406788122a7c2028a1e80cb002402c821903c2001c0cc831500b646248718c8d23a619a452987f31a310026003804f00124a9c01b8199231a0194ae4831480cb013c02c93a721ce001402d805d29d650ac94091db088a079c14f866d1346269c032899107420e8c3d186fc8013016400494eb15764d443da40098a8214dc02c92ed0ba6002401695d32a221ed2004c5410a6e4bb402c8149010a0a82003c00900b2019c013800708ce39da013c231010203340148027054627740a84081810201fc9a9802d0ecd001e02c8067046255a400487c70332013402792491ffa151c29b854105f2020403f9229000e11943ab4007809a45cc02c8007246605240168107219a0a0415f91f885031f1c40e89f905010be6026924b235a0164118804f2492033401394b30605019e1cf819900b2013414c8067248e45cc8d6829f089248a2033c19905ae019cae98522853f016c02e81e7053d0a6607782190531019e0278199231a0b5c1cf8066853f4d149d6824a80cf0164001805d009e4d4c1518e13010a0af4b6f9215250213340a790e703c20d043b040098332013402794af00ce14dc29e92492532002471383bc8013013c026924900b208c4ab493a71c26405487380092429019e02c829f1cee019a14fc05900ce09440778299abd24caa033c199295e1f1c1cf8059000601740268067077a0efc23c876f066e1c6c16c84f700661334493887902ce021414f90cd22e648cc91e833f0ec1019e02c823100cd06662a48058806f0be42f5819925ce016401b829909f2066497380592dea412c11282f92b920c7a1a1c5d30606492a18fc44308da2a044cd8421159d0a660cc80592dea0be402792a70a6e174c023419985f21f142fe80590006017402684cd05320784112862d289a06643b68927062a438c8c492471c263234811431593ea0c5452c841f14f10c564fa8425082e2a7a17cc05904620be414c43038d56493a17cc0590a924b9a14ccb270ee631520cec6930a32036c0ce82ef0ace009414c8e411a0e320c8d18dca85df104c28c42e98fea1fdc06d424784a210ac238422389de19441398662842b197c29a82730a41081600f81910a4d07fe174836a839b00d4025415d862e4a4a09dc00f08dd04d65d1862b0465049641283e2823b045427f83cd099d018e7ee82a08097003c12c81790a7e09dca48801480372ee45c9400f86fe05e400782ef01ee1384385805313260a9416081cd03c21ea41cc8617003603cc00a858106021f044a289ff124e047409a804b078a072c0d883ff1b6e0d0c372839f078616c418f848900c603f4092815d02761ddc78a901b1fa6112ca30815528ee1c841bb8839062a2244924413b81e607843bb813a82bb30944918bca827748a47cb90d4824b1934092912b21e21ddc2ff912c824b03f4225813b05c6049488c413b9fb20496181872081fb1994205838c80c73c440319129228e4484793913f0d9e61043f884ce80c73c5403190b32196434c8628fcf21c2439436782e30122131460b838d0276121a031c1e101fa3cac0aa9477106620e4424882100c6499c907900b10ba4612031c91b03c216fc0ae8063024a49bc431922282bb3e3c44881870122403a092cfbd01c60884806404bae1e249c4fd8707096e4a5486c9135200e497c0258125251504d600a858101e6071c0e481af0a1636dc1df89fb0e0e436489a928914324a2c07e81551bb50476177894501ee05e42708053058254ac0e382f88037003c0e687ed05de1c2c17580350b6a138407b861702f2014c1cc87a90582264c18089452e66081409a801b023a15dcb8786be823b078424b811d02b9073617780f702f2138402894d482c31fdc1a740938fe218ea007c09308d205e40b082232fda096c10a840f001e073489e8697226e138400a80530c2e5d1c72a952b05822f2c3db8c2504e6446a007c7ab0ea605e4234840f02c25fb4111804504b61bdc160820513265e2c12385b5042a07843d587a90126160c180876929ca1b7c09a81ff02ba1d341cf8741001d0736207846902f2058412d821504461eac049858301e6073417784e1002a264c2c097470862499484290dd230648f4a3b94792b4110c62918b94881f05e449d8161039611a40e3803504b6085411187ab0f52160c1778441002a2234b9983ff081e166c28b42ef8f561d4a173d4d50ea5069607b97108127024c234817902c2096c0d281cd086909963fb82e6839b11a40b082231ca906964a297ae82c31eac07b8752812711a4536816108d20f140bc825b05de024c0d282050fee10c43fa865f0a4247f429a416188d229b40b041a588d20bbc1e287070dae) (q (ReplayFast.packedGroup 6 0x117c03040918e7e1fa43e08675007e10ca030c2b50325009e030801e804707b4077800f006a009c00f81170045009e3f6802703da093c07785f309ea07840e481c5006a003c0bc85b5039a4a4c8c090d9226a401c0aa85ef012214fc060884d0576191c324836f0a4633ca0e7c3170a46480c3fb86950a72191c28c41cd83da093c0778251006a003c0bc81cf0a7e087449283bd0e0e52143a6411788de3742077c1ed040203ba04cc0530c2e0aba013c1ed004e007c12180992562045c1288af72f161f24382800f006a49fc2299292822f07b4013801f049a02648c492b10486073408b86a32555045e07990e3001e49fc8a280150afe1604a3b94611072168c41082bb24da484408b9293038e217480641cd81324ac434f92ae81df007c3e482428133009c00f809904865e2c0f680ef039a27dc06841cda18e5dd45f884a9092d02663e081ed004e007c12182510132592c0e681f90c4e19242ab41f99ac61fdc2e541cd839a07e487b41cd849a2e542dc82070a6e073434592a8840f16fc8c281f98bfe193c28c41cd81e6003c07781f8813307b4013801f048609440779143013209340e685b90b7e4ab4952800f01e607e626b8ee10f1e1bd46db41cd839a0d7432487f70aad073628c8d630fe6172a04cc63f0c3a073404c8438839b16e42df92ad2b724a9204cc7f708f5009e0f087c10132073401381f90403008c3e481ec83f304ec0f641cd83da02640fc911d0277073409d41f98d3e40aa04cc1e100c307b401180ef003e0184a6b81f9039607140e49431304a5f1c04c83d72672178c38341f9803e0184a6b80ef0f8207e488e869f225d07e6a6b9431028710bc10040619ba2018400f8143040e07e48c986a9232d01863e080ef00c2072cbe38109228a1a5c8a04061803e0184617912e80c31f0407796b9286226ec4c380608403190c4c38ba512fa006a030c643174a5c9400d4049809201820c4c3ff0e0e4a4a010c189004240c40f9910a8047080401142d3803e2e94341827584ea2b12168c1e1177632442118c3c857341748d48305236904662c781ab2d72046477042b783c2006c343818b04eb24bc610418b83c21a1c00d8ac482571e443b5406b8c7a02dc17d806b05a20b54a4f812b0b5a07740ef818b29ad082680c86ad1fe5080e90b86ad234107b60f6823d003d07d615c82e12136080c8ac408f868e023c89e8203210906deaa082fe831300840fa8209204d04d6325852a81b300fc0c44037a15e407c18290ac803f007c01f82d7056e007c06c803705ea2e0c0cd820d04ea07241ef4037806e0adc5b58b5107ca0b4c5d181351f26258497f82b716a2007c03d849f0cb62e0c0bf81b685a700dc15b801f0f3e0bc45c140d9803e0b4c1fa8037056e2eb431382d716d62dd4190878516a24e5c4b48aeb083a2ea45b58bb101b23104a0442d3806e0adc5d682d716d60b4c5a883e500022d7c01b8627272e25a439682cb1bc60f72169c2b705ae0bd45c182d30f8e2dd454c88e116be2ed414882f704721f1c169801f05ee09d401b82b7175a189c06c86bd1446494217bc5310d090bd615b803705e302ac5af42d78376007a15bc7f1006d04de1c987911f1a11bc4bf8136803f0adc00f42bf83362d5a038c19b0f8a18dc32d80710ef10ade3fb8036836f0b340db423389f2570a0dbc3230db20eaa01dc56f036d00de01d8037046500ee01d82b685431ef46a48d57241632946728d5b23ea5dfa14fc51b0a4e0e0431a4005800a0e3214cc78f036606b46c3804b0b590a0e70185e1095a1a12140c3e1033211c4237825904ae0e44007894503fa09dcb9995f70776366c0d44221842e088491a872084431fdc110427b9c625eba110c221042e1852110c7f5246a15ca10bc42b07c25c5a0f3c3c327720eec0d8891883530cd42404199832e4e0a0a4d12d22fa07dc83b413788d2012c3d840c7881a031a083c3f52eb103963e189308043081c01040e189c2039206fc04b1969033621180de81970f9c1af406989fa01a2001c0032125032635a821681670c9c3e740a7832218ccba395c30eb65d0c0ed82f50e4a13f409580b305ee00cc13d80e08137003c94740858f360c8cb804081a22a1a7c889404d809a38ea033c6b90fc901962e3843c80c73c8c1d682cd09d501763cd863080b70644b73974305e216ca02cce2d20fa0cfc14b404f865e0d8a026d70d0352018a023c221285100de00f87f1026d009e5d2861d003500268778fd505c643c2003ca99097100162138423178d000e00380091572000c013800700b208c410c82250012435ca4a8005062a0b5cbe68443006e0132002c009000e01641188219009e4a9c7be97cf0136011a001c059000e08941189555004e10fc00490d7292a384c0f0800300b60174125885b1d2600147f4916d014e0b8c8be400580b610fc02e824b10b63a4c42c8849000a000c0c3839f062a403490889d924d90136027918d254e0a7c1cf8314804f016400380090432013c8ed823123a6009c01b95551fe608948dc88df1c2652548d0831505c64bec4de89eb084a0e3201bc2311402237c52f9495084a2b3a013c05904323b2402791db0462002421f81a1088631fc0b68791069a176443c4009800e01640048219285100260268059235a009c11897870011009e02c80071e52250c02691ad00b2) (ReplayFast.packedGroup 6 0x4f24484801d12b25dfc2e441318fee1b3415c846124e645ec912920124e2400c078c2a70ebd03be07780f1093a04546888d1319aa100c68740f1a91a1b8c078813118b631942ce8c5e82630ae4056901301561bba077c48b01e20a842f48ce71ace385462f40818dc61ec40be917903a20bfc50a87072102122c04081a880ab1ba402a813101de1c1422e40ef81de1a7c0ab40ef9dca117c0774149922e24549e492e3074a3e0a08fce0d0d52098a089c6f113fe222415e87ae81cb27dc0eb80b503d603847c58b0501c9043e0e8812f09e20d62086c0eb0e7e1f0c08781330219043e0ea81d907d238c4283410d8e7e04bc086915b09e2043a086c12f0f22042c0f5837304ed042e3e1810b00ae1584980810d06a21ec2087c4410e9503f63c88057018200a419783e704161ec44a283c081ef4e74060832f07ce082cbd940f18a4e02ac63040cb81ee032a069c1cb2fed032e01480c128621ed400f80c1005250c412d816b1caa2e943e38f29273a034c07880fd02e2032c3a494df2982261c22388b30d42044c3f1887d0a1616440874113a73a1a840d8814906261bfa07ec35b036207ea078c029018239545d2825b01a63ca40b8816b0196054ca18801f01e21b8c378854b130e22cc3f882ee81e34e74b5088b30e0a07d41f5915921d607ec15583b313024a7a069ce5504b605ac068c1b30876009a062c1670e921ed2060c07b05e6395421d807b05e6007c06083ef0041030600f8943164e07a2016c24f001e00b205ccd5d0a4d027652389fe805301ec01482f306660bcc0149351003e02740608020813b00a49a882f3011f3fe40134049803e034c36d402b83da3d241694029a46a06ac0158b9505e600a4109802b0bf22e54179802906f6093c08f802d8a7e0872015c2f3031e05ec3d487ab001e06acb9987710bf6555431e81f70a2d00a60c7939d0f8e0124014817b0f521eac007819905e600ac0c0983f11e61dc411e85fb2aaa5ccc3f183af0b3100a69ce8029005719445fc838d01fa2fcc5fb8c010ad2189c69b4029a73a06640158029005a38f410e402d83562e54179818f0052087437d84f5047a08ec1d795550fc500a6179818f023e00a411d930101e218f40ff402b83561f1c0b7814d0bf6044ca48402983564e740cc802902de5f3c029853f029a1b7401680c48053047c0d582f3273a0664110818f073e08ecaaa80d1005600a404682d9013a12cc14383c10dba023c0e888fb0a2d023e11d9555172a02e40f08f8903ae188c047815911d1023e2c0819d0e721fc404786ef0a4e14b42be415984d23fa48b48e2b1e79047e0d58b9505e6081c9ce85e7033208840c781e1073e0934127821f2fda13d4770800f01e614fc13b85810f1e1bd4b708553078218f40e3811f1c260564114830d044e3f4c90c8fb5250905668be925b20ee435489681590f25047e5ca85e7212e089c08f822986261fdc3a3411fa4b64354896811f2451089e5ca9021061a08443f884ef0c82097c29342139dc20dea103c18f040e0f0a108c5190c4e14ea103c18f0f8e5b8471881ab0df61e9427a8181235e0bcc11e401d8c1a00742b54201887600820fcc4f90cd6412a0fbc1d7123236640ed41f38ace1924312878c83df088424e41cd8ef614a430f41b78cd63ac20d4c54f0bd212820ccc27b07ce03d20cbd6f50095064e3fb852107a614d20b4cc330c2a0f645de41678a021b9a0a1cfe31fa903ae39f8254804710d44fd802281d30fd423a4031806211fa061c57b0065023e3f8854e80ef03a4143406580ca0a04233846905bd01961088281076e11a40f0842d0f8e066c0d981af00ca1a141c887b5230e5ccc28b804b15221b02032c28108ce11a40f0842d035a019406180eb032e00cc0d7821304220ee43e38167054601dc3da804b0be618242568701058e05a42a6828680ef030c140842d01d6065c01981670546119c23481e1035a01940d7819b04220edc3e381b702861a0c03b871d011d050e061828108ce11a40f0842d035a019426c8197053206bc12c81b3033608441db87c70326050c025831d0e39064e3f1838d0d420b6a061c031035e06cc140846904220edc3e383910f6a5ccc8c3804b162a477c28b408f80ee0a0a002c3e1000a100423840058802089c2008251000a10b4235800f128a54341df83bb04521dec0cc819b03520a0c34140058802094400284d508d6030a002c401044e1004128801f085a11ac4a2823925c20efc10982d1032600141ec808e826b007c34c8134838b0e3421385348327064c2cb84230ae5038ebdc874e807300e4071882d090d064e21484270b55052e00f814b0372071436d4155891e17a4303413980f6015c72a8681070e04e43fb809f0c6a167c3de84e90b56055425296b7120e5b049ce838c82ab015c18341418de21b74299875282730e7c3e64119a2720282048d6671e7e07bc0f98fb080af00fc0a0819b00ae02444c39314810302ac5de8c632dfa30ca02bc03f1caa19d4338814100ae29b4a1880d30101045e1e58a108103395433a801f0122045c31b8080822f395433a85d7262901067f79053153a0102010c02104e9024639f874d19921f0472a87c30f4a02441d883b50271020614d86a705361a7c040905d03ee4592077c6a70d5a4a0a060d4d70231003685290a3203a427c00690a080c3)))) (q (q (ReplayFast.packedGroup 6 0x39606084368143002400f8bcf0db6246402c89c7086e066c05040e18012001c00f80cb03fe2464794805f26a21b6c7c28bcf0036007401c89c7032a038202fc0090602032c0ff800712323ca400f85f1006a03949d3812b00be28546ec8f2f0e0a426c1548ffa81cb2f3c79780388197001c06580e522ae126ca6b89ba81cb002406580070ea6163c762841101d617c40bc84f081970024003801b003e0394077915729aa535c2af80cb02e605c47948437021222cc9d0844709c903be2c780eb2a125ae2072c009000e006c07287530b1e1be479a8ee101d70f24351869f258103962af81732de10386004800d003e0544070862b0fe245646b5813d19dd0386004854f0afa14ec32081a9134902a6004800d0f220ba417787f10a4e19040da84ee814300243c782110fe22a641b486ef0976453a04ac0090352153c293857d0a761e6c04a4039801200343828625059d001e00496c30142038401c824d02f617d45ca800706f602a201cc0a101c200e42788d2b0ea65b842b08441273603940c78353005a0f02072c009086a27ec38380ad0d1a4a42054c0092d862e5401c87050151028600480391232093427887b50ea6140cb6180a1123200e412684f10f6a25143a9867905820c2c281824f01ae57dc07280ad0bbe086c0f340e580122a641b68919049a00e427887b52d861d4c281819d001a1fd437580a881af1dbc36340ad801202b201cc78f0072246405fc24d049e1b1a01cc0090f1e1604b6185f10bf2038401484e3017e158433c853f054a001c21a89fb00064acc95892a70d4e13148e9800f01e6027c93f85b121c6057c285900d0072062419d8447024d00e616e803924d902fe2fc876303fd02b621a89fb031102a600486dd257a029e0d387f10ddd02861749202813f461c00795f681270024c08408d811a2f3c0df86da811b06c40e581fa810b0fd4046808481231224b23408d84a2029a042c00907ea3b0c21e839102760bac01d40818012007c09a8185232101fe004801f0d0e062c7a4802680230644339801080db1d04036831a807f0f9c030815a801300fc004405785225f8a004c0570c7a03740044057810a00fc02b8e550cf6002202bc07f00ae04e43204057803e01fc02b893f0f8200240408061011a1ef4048870509421944331857d0c2a024cb47409180fe027c1c08090813f1ef42828bc9092a027c30840918f7a1f04200807f00ae024426e8505092613ac35083210832159c5bf965f09321b742674091812218442bc85bd09860c841e996b72cea26fa048c2490f7a02445e48495013f5f5c25f409389d25f52048c31306420f4c4408463098223144459414811b149c27384c90c5e0a7c135851a810b00fc0048769273a1f3203fc03f00fe020672a8677001101fe03f803f00121da449f407f807e00243b4801f0f82100472a864300ae1e049ce80611c821fdc03f8a99010235446518d4d17e6338c3d086b28103252c040894b0e7602fc04280b9195235bc5fc8d6d19d20fcc1908989059628b44428310810b1ee42b384e90d96387c48389050efa1f2c35b941d17b62f32040cc6102d2387a03fcd4907f632945fa83cf18b901862fb820b0671016600f8021282e07a2029d07d1f0a0ad471686db037a06e4158809100b20a5c1728124809b10f423940438d260fec28d852b0b961744273878b0d36021201bc01d006e11d4020c03f14d100f60098491092a124c25193630e7900de004843a803b1eac0bd83730ea5003604984a10fea1712004c7c10e7e100472a801d008203ac11a8237045e010c00481330bf218f40eb80b506350026bcd8e5507fa013498080890bce03ac91a81e10676190c39f87c3021a0f141fc810f01ca06ac3a687510c46059c28680530c2e1b8c2a982c9007a054c582808d001200343fb809f0c1a18c48de856a801b344c2a780ab18bd00267ac80370012018400690a680c303fcb4488391042572c7ed8fd708c23372006c00d214a3f0417190a08013002487690f321e2117c04040379eb201fc01b8121284e20e441080a902863f9a01bd0af216200dc03090aa80ff3d64081807f0142572c40f881b1d26210c424885b027e061c1d288bd10121ac4785934681433f247e18fcb1f8e0dd4096407f8242509c3b09023106620e441a83a50ad2209c410885b117a572c484880912a21ac4acf824b08c23ee2021ce55008208bc11a80eb2f36078400e8791067607ac44b87ad00fe035c38180a10ac202d42788e110086042c4e181210bde20e441095cb023d028600e81eb008203ac02ac5610c7a29ba020c01d01fa10ca00ec07b0e7e1d3472a80570d0208bc11b82350e7e10043a88a99291a1bec371804d1caa015c34080eb03c20bcc321873f0f86154c33c8153003a179c3d581750dd20fa431181670a1a14241e283ff007a0b247ac82dd00aa0104040825d015a3f247fa8fe506823462040c2b5071602840a486b08083010405681191ffd01560268fa91caa015c17986430fee027c3a18aad117a2024358845f08c249548fd8fff22ea495c078921e803b1bec33c81530ac2154c54c948d0df21b8c0268fa91caa015c34080eb03c20bcc321873f0f860154311863d02ce143428482c901020dfc8f983e9078a0ffc01e82dd01de04c43fb80571caa0bcc04f87430e12055455688bb117a) (ReplayFast.packedGroup 6 0x115404f88b91d56029a058c0a90f4616d43c483210d6a21949f694ed15d622e444c9409137e1b8c1bf87b5009611cc23a840107c2536404f40af81521e8c04487890642023439586b50bfa1ef42b4802529da0324184809511ea1e3c53f80a90f4616d40448321078a046412380a7003e052434e85c10131028e06b8006812f169c71084f30c6e15c2041c9dd013101fe058802500c1017e02c8387010628a402f406f908a132202ec79d00b901ae0028126808f192431c81ef09a212f412f85dc807300e402383f90c4604dc1c9827d1c0a02dc06789f700d60e3c8ce81dd09ea0aca035c3f9072609f470280cf026e02dc0378517111e1e44083835527361c8c3604039808e00e4034c3f90f2201aa023c0df017e188cb7587910376011cb7387d70aea012408481cd066214a40d680ed1d4d011e094811f2dd60fe403f8069012e0704460829306ae011c30f80a3018501a6094812f023e0fe407988fb0bf600740ed84d704fa02bc034803280ff13340c881ad02960124084930100fd037e05f812f00d902fe31196bb0c46037c1fc803105261e4409e8105017e025a09ec62301be047c3c887ad010e13c206fc3f900620a4c08f861301be03b40c8866f039a007499c40ed852604142fa8555016e145413f867881bf0fe40188293023e1f14339866b01be00740ef874101d9047e1fc813329a200c414984f3051e361c2fc806d020901360af811e808b153c3fa80a0805f05342934023825a1fd409840218d1204ac04f401b873609dc3a987ab04b229ba003c007004600bc60e8021003601140a2850d02e2066401695bd11e627fc58b96c30c7a055c3fa87f1027a088c101402d8f6a1bec33c4021803601340cc80070c4600b431e8a9900410136011802f02e10026004804c80870024021403d801200f2006c009001900ae004802a82f7002418741738012064a0b8c009033d05ae00481c4826b002409a416980120ada0b3c009057d01c6004807082c3002417b403b801200ea02dc00900b5057e004816082bb00243d9415b8012101a0acc0090429055e004819c82ab00241304153801216920a8c0090a31053e0048746829b00241674109801204220a5c00906c90526004829481b7002406d4025801200920a3c0090e89050e004865a827f0024761413d8012480a09dc0090e4104e60048d3a8263002438a412d80121c4a095c0090e21049e00481f0812f002404b412580124272090c0091729004e0048012823f0024364411980121b0a08bc0092825043e00493e2821b0024349410b801219f2082c0090d0d040e004866081ff002432f40fd80121962078c0091af90396004843c81c3002463440d7801219fa069c0090d0903460048d1c819700246b540b980123552058c0091b1d02b600485c4815300242cb40a7801215ca050c0090aad027e0048544813300242a14095801214ea047c0090a710236004853481170024295408980121482041c0091a8101860048d9280bf0024641405980123332029d0990d5a4182017c009005a00bc0148b9500462a6485b8009086a27ec9538971014d00be01a85f5005e02dcb79875105fe1d341618678805f00240118035005e0dc43c8800700360c0421a89fb1532014c360833100b25f3c02f9227031a0df42848c15020a09946aa87f10af9017e004801b004600b42f88035005e0dc421a80532e5a27ec18082252aaa045c0d0920302b901662f280830481014e2f885cd2dae158485e88930ea500be00385f1006a008c00d802f031e52bc54c828d00a61db43bd808a80a7014c0a397cf16620754058850f03c9014e11d80830bc900be01a80530e0e00ba029c0b72de62af4566402f801200b42f8803505d2480c21a83d0805b5b0c00d402380360934127827700360934127853f000e06cc011802f0f6a072c06b83bd001214fc0e481cb0abe19e42848099058211f2011c009005e006c126824f0a7e001c0e481b303960784270800f005a13d449283bd2d8618f404489fb0046051c10c946f0dba067400481cf02ba194c7ca402f8012006c126824f0a7e001cb70802f005a034c21a402f8012001c0e581c900360934127853f2dc20bec04f81b307121d4c10d85df01ae1ed45ca80d30a0602b2013c0090869008600482e905de1fc437780948037002400380210366006c0e5802f004e38c44e880488043001c31b80208093002421b4021805e007c024808f00410126003863d003630740178053182a06fc6ea804880a7002400d8c1d000e10443a987ab0c7a007c31185cf086e0024200939d0182018405c82ef07ee24243f8865c805f006c0038301005e30743938752805f18f40e487531dee1be401784968037001c00d805929ae00d42868053274e56240ea40538012016479494d70402007a022c04500a5016600d80070c4618dc31e85610abe014c02c80a9003d016645186c680a7414444b892c80370024003805301a20164029801b000e14247948009003e052c18c8759052e162c00640598c7a001a029c0090936006c00f800706023ca40a7816d0f6a18dc3a480c10cce10ec0f4401ba6a20024a6b84e11e520164003801b003e188c0468e2d00be17ec00e81530b9e014a02fc00929ae18cc07240078012001c00f80cb123207fc794805f003601649a88f8501c202843d597331e6a)) (q (ReplayFast.packedGroup 6 0x13fc1f682fc80430044000800500f60084348800503761254387851d1792149439b84fb003e085c2ee841b23da25d408884be804315d4b7894cb0cde007c03d8011000200140bf819b00420f141f883f517921774282967f279a25ec9d98524804319bc0cd8011027e01ec3378093004215d4008825704b206bc0fe829d04f21782010c011004219bca65819b006a04fc00780d8804315d4b784011800213bc3c887c5002215bc03a86c080230004277832d0b0a17f4002801102fe081432b86411be61852008c4a1000213bc19685850c6e001482a962f0a9e06a430a807b0c860ff43cd887f0afa078c2dd40018042004416e833b005203542c283ff000200c4250878b0c820b34002963710e24f342b1856512f63884b78854f003e19ac9d9857c8063008401485850676035400880050f1e18cc06e854f0c9e190414281130b7500a6010864100420c840cd8005299a2abc54c854f026212841e385ba8043008403880050042007c00887290052195431c970308b60e1a014c005003e1ca432b879d005222e44ba94d928461272014c005003e1ca432b802912e64b8ca6c93e71136234419080050f3a007c39482dd0f7612f413988fd28124b7c371803106fe00e42f693b7051600cc4ff811480731ed401a80d880670a4424e4031897a1e242ed80050f3a0c84ba2833b06f250441a4828b0bda161c4ff82eb007900a69f3889b064200143ce801f0e52195c16e833b101a00a41bc828b13fe04744df84a68053007c00286570e5220349d9879d2846226c46883210f760dfc1c283830052130c3c4827311fa502496f834b0996161c08086ed2a02048a014c2dd06760f141e6811d08ea182c0cb9600804f1e74443402180f6085c19d80050f765e5c31b95f31c4213cc54c870d00b61a4402e856300d6019c3c583c512ea25cc22785af0c71004601381910042004424295f3041e00a4bcb84928053137c2b28029071a00143dd830911ea068c03d8a99029e1aea014c0050ca6193c26e92e709bd004601380050ca20044003857d0cde153c320861515321f642dd40278042009c002801f0cae0cec010865102ce03542c289d50275009e24280271532133a013c38d0642007c0b580050cae20344ba93e7004e13ac1908e390522137cbf1837f015d009e002801f0cae05ac406897325c601c40a184d102fe018a010c0050f3a1e6454c8644800b00142428005273a00840a3809f012a02a404483810152029c54c8e1501310086002806901fe02b43c3800500520fe43c880310116159c010826d04ce2a6447040218152027c19387bf004202540538027148e027404c82912cbe114c91b4031800a00a40568021013e00e43c880a900620cc40538027148e027404c82910c6e4912018c0ff000a02443c380a9064e1efc1fc80390f221ad43eb80a10f4615942ca80b302364f2499c8031072e01b404e815480530cbc08b4005800a06ec002808d01fe1ad4054809500520dfc019808b00e602842b4804f013e2c3cb4188bb0f0e4f2405681330c7a01341b387750ef603ec9cf85590b420552026c0ff0d6a02a4046807301420254019808b0ad20014014837f009e027cb418787015a2c3c31e88bb0daa0b34026872b04de2b0417689ff014a0264b368c9b011d013e1f380f5009e02dc0c797af295e038a039c033011600a41bf8095000a02a403b809f065e059419c978107ce01cc0278e091bee02b400f8ac1037206b431282490f0501de0198095000a03fc04680a9161e0c9c45c88bd121201dc04d80ac80ef022c0868787010500ce014837f012a00143c8808d01fe02a4019801f02b6027c0268b0f117222f442b80770aea14a412487b1006a054cc12832506c101de00f80a901420444056815d02fe031a019c095000a023407f80a903221e54050832d013e2c3c45c8111155e02b2014c095000a03fc046872b0d6a02a403b80a1016202b43c385652d06027c0b2832d013e0f9c19780a10aca0254054810301fa04340458029016e07840c797af295e029c09682d92f7600cc2f489ff08ee026483882912cbe13b48b883290656213a05bc3e701ea0304087814903660ea407740b180ee001404680b1013e0cbcbc083e7072a1e5ca2596412a1a063c0cd80f6816302a405087a3012a2c3c09588bb1172222c9f3921d051627fc04c8e89014d01de0028077013715b42f880bc810702a4b5b8567011e4e24041407781fe02b43c38095000a1e4404680a9007e027c02687bf161e0c9c45c807712f200d404588970ace4e2404c4077807e008401392790a064a3435786a90136470a002c08d01fe02a40448321016201dc0508089011a03fc054800506fe25fc05680db0c6e533482a8a99013e04640bf80990f7e24e46f2810b117622e457588fd0b0e4b7a057d6f503f211d2002c077014203fc00282eb0ea602bc06d855d0ab65bd40fc805108e9001605480890642023437186f11be2026408c80052732029a057c08f00ee028417597330ea6036c93185750c6e533482a96f10abe158400f80e5045a0144053812720f101de0ac80ff00ee02bc04581730232127c04a407781fe02240548321011a01dc058c09507022204053407781fe0564057808b0112023405b80b10f7e027c1f0819b1db252bc03b40b78f1202a419085630aca02b4319878f0f3e) (q (ReplayFast.packedGroup 6 0x1b743718f0301e10026bcb800580f600043f880030012038400180290146002400080ab01a24e7401f80048017034405580e080131fdc00040058002000c0a88627000e028c3218005004a25fc17580dd0eba0b141ce9154800b018402c83cf041d000e00183990736001412c867904ed0016001839b07320044001839907360c0400286370065001610b800307320e6c00281bb001614fc05a8008801719e43a94009860219e43a9858f0a261be43d388e48007000c005800f08ea11cc00481d103a608dc11a80130f6a094c07c853e802700d431b8016801f09440e581b305be0362005c0030016007c00481cb00ca0362005c00304a211d40e8800b006a3074782802c801709442398401000611d40e981d1078a03a410b81e10c4600140dd83010002003c37d86f11296298c31b807b12c204844b792ff0016009c1048c1d018a05f4164823100a6514487d8b110e76004c09286290271002e37c81bf000a3754695816f0015003e31180012e66461cb1e894b14c601ec3a68a9912c20484397890112de4bfc67d801300fe1b2c09c400b842e09440dd83010c6e01ec5928a570e321c72001c00503760c04000800f00060e4437c86f108ea11cc48c83e1006a34ac3d2816f02ea12dc072970d03c2005400c822b0015006611d83db03ad0056b61878080071ed400d800500025ccc00791870c321e043da81ab0ea6005423a847307c22a6403d84b9024203940f08002801f2a6400787b50032006e01a88dd08ea094400f806501c900660078753000a1ed48c39733002a11cc01b88bf002f01ec06b400f83760c041c8847507c2003c00b96272aa229bc59784830e39005e007839108ea0f840748301006a29bc5038c1b169a1c7a007c39108e611d41f0800f006a420c11a80e4801f0e44239847507c206ec002800101d2003c00b80e503c208d47af80190c561fc40094019ae1a0e4423a83e1078a06ec72080e90df60a244a586e3087e0d1482f82ad14c61fc41228feb26ee25a4009805f091a1b12007c39108e600145378037072200142c78473046e488406b88bf11261442002c301000a17c4025863d001e0064718858f03fe0a3c29880d68033006c37d878f00321eba001c003087e0d1495e927723ce4a149638163098a039a00dc0050bf219e200cc021001e18f400285f1009617e40d583990f56006c028846500325ccc2ae823f051e035a010c63d000a17c402585f908ea0e64008c6790035003e31e80050be2012c2fc878f0602000400f876b001e1d4c008820d07c20ea423a8c27073215fa008c0e5001e1d4c00283010f1e1dac00f85f1009606ac239839900a200642ae8168801f00142f8804b0f56002623a804108e5001631e800504a25e5c3c7891914de002420a85a923fe57dc4c380d70df61b82004c00504a25e5c48c8a6f09b601ec06b80550e65001600280110075001631e8005123229bc06983a90aba01e2002c78f04ae096436340018002003c0118135000a01ec31e80d300120084075825704b2157c0fe4009800a1e3c011800f060218f454c807b0002034c7678bd1003e06ac02581ff0ac23ca4028802b0db611d41d9800880430014011800100f618f40698918800b003c01783e107ea0f140108023003e000400280310e52146c02184e70ba200d4037402f80420004011801f001e0c04017803100ca11d41cd8399006719e438b875302c20f52018c01f000a1ca401980310bba240c24a4033800a1ca431c8903094900c6002801f0e521e743f08321092202042de402f801e00840008023026a007c28d802f0ba2001431a879d003e039431781c3284617244ba897305223d2a017c0050c6a109c3ce80650c5e11d4a11837f12ea4f9cbf1828b052227fc2e44023801e06ec01140278cf23072011c00f00460014000807b0d2a1eec35c806b005e009c2828bc90a4a184427491ed12ee5b0425f4027801e00bc011800500f61ae4000869500d6085c21f8005008e1a3c01380310f3a19541c6845b29b100c635a80050fca25d44b993e712be1fbc971856929b2137c249838d04e2214c2674027800a0e1c1078027098500be007825107ea02ea011c005000201ec34a800f042e094429785d10e6e008428d86350f3a106c8f6897512e64f9c97194d909ce03a454c862f06fe015c2e440218376003e019802f0046003c00080050062149c27786410c921f8419084a113ba16ec406802112e900ce0198044805f008c0078001014600bc01c80dd12fe0bac3ae951902da455201cc00d000a0fdc31281f3121213a432e8bc915c2167a019c0010b6a01ec051400f801e17dc00287f5096a001400085270c92003c2fb858507ee242403d80a30afa1cdcb5b864123da12843ce832712ea04cc4bf93e729b64552010d3e710a5003e010800f05ce05dc0bc87b48053034c003400f80421e44127824d0d8e003c3d740218eca00040198021005204bc0bb89f9009100ce00f80010062008437180330de201f42dd86410b0a033430a4033836606bcb3640318fea0012014c1a504b5008600380a301a6021c127853e800300143fa8000803b57dc00e9186800300840008011836e5cf4319878f04e225fc2f88ecf0eaa060a000c01100421e7c00080050376147429280850bba193c28282cd02f6001420d8eb12f3208cc0a0801f02fe) (ReplayFast.packedGroup 1 0x6001c00087f70fe20014038800a800f000c00087f700f61fc405c80070c8600140c8866f0196002400685e90aca18dc9798097003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34973 : (runProg 6 (evenMask 217) (s34973,get4 s34973 0) p34973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5980 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h88 h91 h102 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z6819 u88 88),(R u1 Z4 1)⟩,⟨Z721,(R Z4203 u87 87),(R Z7507 u88 88),Z721⟩,⟨Z1553,Z5126,Z1553,Z1553⟩,⟨Z2306,Z6030,Z2306,Z2306⟩⟩,⟨⟨(R u68 Z169 68),Z3531,Z6996,(R u68 Z169 68)⟩,⟨Z911,Z4371,Z7715,Z911⟩,⟨(R u65 Z1698 65),(R (R Z5301 u87 87) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),Z6218,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3733,Z7188,(R u1 Z396 1)⟩,⟨Z1132,Z4588,Z1132,Z1132⟩,⟨(R u102 Z1952 102),(R Z5486 u91 91),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u53 Z2724 53),Z6416,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z612,Z3922,Z7353,Z612⟩,⟨Z1395,Z4977,Z1395,Z1395⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u57 Z2951 57),Z6604,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,Z6886,(R u65 Z25 65)⟩,⟨Z740,(R Z4252 u87 87),(R Z7568 u88 88),Z740⟩,⟨Z1569,Z5171,Z1569,Z1569⟩,⟨Z2347,Z6064,Z2347,Z2347⟩⟩,⟨⟨(R u65 Z219 65),Z3574,Z7039,(R u65 Z219 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4420,Z7766,(R (R Z968 u87 87) u91 91)⟩,⟨Z1788,Z5339,Z1788,Z1788⟩,⟨(R u48 Z2467 48),Z6298,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3778,Z7218,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z4674 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1986,Z5537,Z1986,Z1986⟩,⟨(R u117 Z2749 117),(R Z6458 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z639,Z4084,Z7408,Z639⟩,⟨Z1450,Z5019,Z1450,Z1450⟩,⟨Z2175,Z5766,Z2175,Z2175⟩,⟨(R u57 Z3014 57),Z6666,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R Z6920 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z756,Z4293,Z7598,Z756⟩,⟨(R u64 Z1610 64),(R (R Z5209 u87 87) u91 91),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6112,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩⟩,⟨⟨Z302,Z3601,Z7082,Z302⟩,⟨(R u68 Z1010 68),Z4450,Z7834,(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5382,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6332,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z515,Z3803,Z7259,Z515⟩,⟨Z1302,Z4732,Z1302,Z1302⟩,⟨Z2016,(R Z5576 u114 114),Z2016,Z2016⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6502,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 Z689 78),Z4126,Z7441,(R u78 Z689 78)⟩,⟨Z1498,(R Z5065 u87 87),Z1498,Z1498⟩,⟨Z2210,(R Z5827 u114 114),Z2210,Z2210⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6731,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3473,Z6943,(R u4 Z152 4)⟩,⟨(R u65 Z840 65),(R Z4320 u91 91),(R Z7647 u88 88),(R u65 Z840 65)⟩,⟨(R u64 Z1626 64),(R Z5239 u87 87),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2416,Z6162,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z345 4),Z3684,Z7138,(R u4 Z345 4)⟩,⟨Z1087,Z4547,Z1087,Z1087⟩,⟨(R u68 Z1862 68),(R Z5430 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2665 u123 123),Z6370,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,Z7299,(R u4 Z561 4)⟩,⟨Z1335,(R Z4937 u91 91),Z1335,Z1335⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5616,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u57 Z2926 57),Z6549,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z705,Z4170,Z7476,Z705⟩,⟨(R u78 Z1529 78),(R Z5100 u91 91),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2239 u123 123),Z5978,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3216 64),Z6761,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z6845,(R u1 Z11 1)⟩,⟨Z725,(R Z4216 u87 87),Z7518,Z725⟩,⟨Z1557,Z5146,Z1557,Z1557⟩,⟨Z2319,Z6038,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z173 68),Z3539,Z7003,(R u68 Z173 68)⟩,⟨(R Z916 u114 114),Z4388,Z7733,(R Z916 u114 114)⟩,⟨Z1712,(R Z5312 u87 87),Z1712,Z1712⟩,⟨(R u48 Z2455 48),Z6238,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u65 Z418 65),Z3739,Z7192,(R u65 Z418 65)⟩,⟨Z1139,Z4616,Z1139,Z1139⟩,⟨(R u102 Z1961 102),(R Z5501 u91 91),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2728 53),Z6426,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z621 u14 14),Z4052,Z7367,(R Z621 u14 14)⟩,⟨(R Z1418 u60 60),Z4982,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2149,Z5723,Z2149,Z2149⟩,⟨(R u57 Z2955 57),Z6618,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z6904,(R u65 Z29 65)⟩,⟨Z744,Z4260,(R Z7575 u88 88),Z744⟩,⟨Z1573,Z5185,Z1573,Z1573⟩,⟨Z2354,Z6074,Z2354,Z2354⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3579,Z7050,(R (R Z250 u14 14) u38 38)⟩,⟨(R u4 Z976 4),Z4429,Z7782,(R u4 Z976 4)⟩,⟨Z1796,Z5344,Z1796,Z1796⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6306,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3784,(R Z7229 u88 88),(R u78 Z472 78)⟩,⟨(R u57 Z1250 57),(R Z4688 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2001,(R Z5545 u114 114),Z2001,Z2001⟩,⟨(R u53 Z2758 53),(R Z6468 u88 88),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z645,Z4092,Z7418,Z645⟩,⟨Z1471,Z5028,Z1471,Z1471⟩,⟨Z2183,Z5781,Z2183,Z2183⟩,⟨(R u124 Z3094 124),Z6690,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3441,Z6924,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u48 Z768 48),Z4306,Z7615,(R u48 Z768 48)⟩,⟨Z1614,(R Z5222 u87 87),Z1614,Z1614⟩,⟨(R u48 Z2404 48),Z6126,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z316,Z3632,Z7097,Z316⟩,⟨Z1023,Z4464,Z1023,Z1023⟩,⟨(R u4 Z1833 4),Z5396,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2585,Z6340,Z2585,Z2585⟩⟩,⟨⟨(R Z540 u91 91),Z3823,Z7269,(R Z540 u91 91)⟩,⟨Z1312,Z4908,Z1312,Z1312⟩,⟨Z2023,Z5598,Z2023,Z2023⟩,⟨(R u120 Z2891 120),Z6524,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z693 78),Z4134,Z7449,(R u78 Z693 78)⟩,⟨Z1502,(R Z5073 u91 91),Z1502,Z1502⟩,⟨Z2216,(R Z5855 u114 114),Z2216,Z2216⟩,⟨Z3158,(R Z6736 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,Z6962,(R u4 Z157 4)⟩,⟨(R u65 Z851 65),(R (R Z4346 u91 91) u114 114),(R Z7655 u88 88),(R u65 Z851 65)⟩,⟨Z1638,(R Z5246 u87 87),Z1638,Z1638⟩,⟨Z2421,Z6184,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z352 4),Z3707,Z7158,(R u4 Z352 4)⟩,⟨Z1093,Z4552,Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R Z5435 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2689 u56 56),Z6386,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,Z7304,(R u68 Z574 68)⟩,⟨Z1339,Z4950,Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5623,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6554,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z709,Z4186,(R Z7489 u88 88),Z709⟩,⟨Z1533,Z5105,Z1533,Z1533⟩,⟨(R u48 Z2243 48),Z5989,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z6776,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z6863,(R u1 Z15 1)⟩,⟨Z732,(R (R Z4232 u87 87) u114 114),Z7536,Z732⟩,⟨Z1561,Z5156,Z1561,Z1561⟩,⟨Z2325,Z6050,Z2325,Z2325⟩⟩,⟨⟨(R u1 Z180 1),Z3546,Z7018,(R u1 Z180 1)⟩,⟨Z935,(R Z4400 u114 114),Z7737,Z935⟩,⟨(R Z1735 u38 38),(R Z5326 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u48 Z2459 48),Z6258,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3756,Z7196,(R u65 Z427 65)⟩,⟨Z1155,Z4629,Z1155,Z1155⟩,⟨(R (R u102 Z1971 102) u118 118),Z5511,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u53 Z2735 53),Z6438,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4063 u91 91),Z7384,(R u78 Z629 78)⟩,⟨Z1432,Z4990,Z1432,Z1432⟩,⟨Z2158,(R Z5741 u114 114),Z2158,Z2158⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6634,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,Z6908,(R u65 Z33 65)⟩,⟨Z748,Z4264,Z7580,Z748⟩,⟨Z1595,(R Z5194 u87 87),Z1595,Z1595⟩,⟨Z2380,Z6084,Z2380,Z2380⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3585,Z7057,(R u102 (R u78 Z263 78) 102)⟩,⟨(R u4 Z984 4),Z4436,Z7791,(R u4 Z984 4)⟩,⟨Z1808,Z5351,Z1808,Z1808⟩,⟨(R u48 Z2476 48),Z6312,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u78 Z479 78),Z3791,Z7244,(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),Z4702,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2005,Z5554,Z2005,Z2005⟩,⟨(R u53 Z2817 53),(R Z6478 u88 88),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4115,(R Z7424 u88 88),(R u78 Z681 78)⟩,⟨Z1475,(R Z5046 u114 114),Z1475,Z1475⟩,⟨Z2187,Z5794,Z2187,Z2187⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z6714,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3462,(R Z6934 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z787 78),Z4310,Z7627,(R u78 Z787 78)⟩,⟨Z1618,(R Z5227 u87 87),Z1618,Z1618⟩,⟨(R u48 Z2408 48),Z6138,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z330 u87 87),Z3641,(R Z7108 u88 88),(R Z330 u87 87)⟩,⟨(R u117 Z1056 117),Z4468,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2634,(R Z6354 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R Z545 u91 91),Z3837,Z7278,(R Z545 u91 91)⟩,⟨Z1317,Z4920,Z1317,Z1317⟩,⟨Z2029,Z5603,Z2029,Z2029⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),Z6537,(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z697 78),Z4152,Z7457,(R u78 Z697 78)⟩,⟨Z1509,Z5078,Z1509,Z1509⟩,⟨Z2222,Z5899,Z2222,Z2222⟩,⟨(R u64 Z3174 64),Z6740,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3496,(R Z6973 u88 88),(R u68 Z161 68)⟩,⟨Z869,(R Z4362 u91 91),(R Z7662 u88 88),Z869⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5269 u87 87),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2441,Z6193,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z367 68),Z3713,(R Z7176 u88 88),(R u68 Z367 68)⟩,⟨Z1108,Z4569,Z1108,Z1108⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5462 u91 91),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6402 u88 88),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z3881,Z7327,(R u68 Z583 68)⟩,⟨Z1347,(R Z4956 u91 91),Z1347,Z1347⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2939 121),Z6562,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,(R Z4192 u87 87),Z7493,Z713⟩,⟨(R u78 Z1538 78),Z5114,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u124 Z2271 124),Z5998,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6788,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z6875,(R u65 Z21 65)⟩,⟨Z736,(R Z4246 u87 87),Z7561,Z736⟩,⟨Z1565,Z5163,Z1565,Z1565⟩,⟨Z2342,Z6058,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z212 65),Z3563,Z7028,(R u65 Z212 65)⟩,⟨Z942,Z4414,Z7751,Z942⟩,⟨Z1765,Z5332,Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z6270,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z436,Z3762,Z7202,Z436⟩,⟨(R Z1205 u56 56),Z4643,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5516,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u117 Z2744 117),(R Z6452 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4069,Z7392,(R u78 Z634 78)⟩,⟨(R u124 Z1438 124),Z5010,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2163,Z5753,Z2163,Z2163⟩,⟨(R u57 Z3010 57),Z6644,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,Z6913,(R u4 (R u1 Z37 1) 4)⟩,⟨Z752,Z4280,Z7592,Z752⟩,⟨(R Z1603 u87 87),(R (R Z5202 u87 87) u114 114),(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R u78 Z2384 78),Z6094,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨Z281,Z3593,Z7071,Z281⟩,⟨(R u4 Z990 4),(R Z4445 u114 114),Z7823,(R u4 Z990 4)⟩,⟨Z1816,Z5374,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6320,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z500,Z3795,Z7252,Z500⟩,⟨(R Z1282 u91 91),Z4708,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2011,Z5564,Z2011,Z2011⟩,⟨(R u53 Z2821 53),Z6494,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z685 78),Z4120,(R Z7431 u88 88),(R u78 Z685 78)⟩,⟨Z1487,(R (R Z5058 u87 87) u91 91),Z1487,Z1487⟩,⟨Z2196,Z5809,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6719 u88 88),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3469,Z6938,(R u4 Z143 4)⟩,⟨(R u78 Z798 78),(R Z4315 u91 91),(R Z7639 u88 88),(R u78 Z798 78)⟩,⟨(R u64 Z1622 64),(R Z5234 u87 87),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2412,Z6150,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z335 4),Z3647,Z7128,(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),(R Z4530 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z5421 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z6363,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z554 4),Z3854,Z7287,(R u4 Z554 4)⟩,⟨Z1326,(R Z4929 u87 87),Z1326,Z1326⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5609,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u57 Z2918 57),Z6542,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4165 u114 114),Z7470,(R u78 Z701 78)⟩,⟨Z1518,Z5087,Z1518,Z1518⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R Z3207 u128 128),Z6751,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3503,Z6983,(R u68 Z165 68)⟩,⟨Z888,(R Z4367 u91 91),Z7688,Z888⟩,⟨(R u1 Z1663 1),(R Z5284 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2445,Z6202,Z2445,Z2445⟩⟩,⟨⟨(R Z384 u88 88),Z3721,Z7180,(R Z384 u88 88)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4583,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u117 Z1911 117),(R Z5472 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6409,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,(R Z7334 u88 88),(R u68 Z590 68)⟩,⟨Z1363,Z4969,Z1363,Z1363⟩,⟨(R u121 Z2125 121),(R Z5642 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6584,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z717,(R Z4198 u87 87),Z7498,Z717⟩,⟨(R u78 Z1543 78),Z5119,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u124 Z2284 124),Z6014,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6808,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R Z6824 u88 88),(R u1 Z8 1)⟩,⟨Z722,(R Z4204 u87 87),(R Z7508 u88 88),Z722⟩,⟨Z1554,Z5140,Z1554,Z1554⟩,⟨Z2313,Z6032,Z2313,Z2313⟩⟩,⟨⟨(R u68 Z170 68),Z3534,Z6997,(R u68 Z170 68)⟩,⟨(R Z913 u114 114),Z4372,Z7723,(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5302 u87 87) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u112 112),Z6222,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3735,Z7189,(R u1 Z398 1)⟩,⟨Z1134,Z4592,Z1134,Z1134⟩,⟨(R u102 Z1954 102),(R Z5487 u91 91),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z614,Z3954,Z7359,Z614⟩,⟨Z1396,Z4978,Z1396,Z1396⟩,⟨Z2138,Z5715,Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6606,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3378,Z6898,(R u65 Z26 65)⟩,⟨Z741,(R Z4254 u91 91),(R Z7569 u88 88),Z741⟩,⟨Z1570,(R Z5178 u114 114),Z1570,Z1570⟩,⟨Z2348,Z6066,Z2348,Z2348⟩⟩,⟨⟨Z225,Z3575,Z7040,Z225⟩,⟨(R (R Z969 u87 87) u91 91),Z4425,Z7776,(R (R Z969 u87 87) u91 91)⟩,⟨Z1789,Z5341,Z1789,Z1789⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6300,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z462 u14 14),Z3780,Z7220,(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z4676 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1990,Z5540,Z1990,Z1990⟩,⟨(R u117 Z2750 117),(R Z6460 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z640,Z4087,(R Z7411 u88 88),Z640⟩,⟨Z1459,Z5020,Z1459,Z1459⟩,⟨Z2176,Z5767,Z2176,Z2176⟩,⟨(R u57 Z3015 57),Z6674,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,Z6921,(R u68 (R u65 Z64 65) 68)⟩,⟨Z757,Z4294,Z7599,Z757⟩,⟨Z1611,(R (R Z5214 u87 87) u91 91),Z1611,Z1611⟩,⟨Z2401,Z6114,Z2401,Z2401⟩⟩,⟨⟨Z303,Z3613,Z7085,Z303⟩,⟨(R u68 Z1012 68),Z4452,Z7837,(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5388,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,Z6334,Z2576,Z2576⟩⟩,⟨⟨Z517,Z3806,Z7261,Z517⟩,⟨Z1305,(R Z4904 u87 87),Z1305,Z1305⟩,⟨Z2018,Z5579,Z2018,Z2018⟩,⟨(R u117 Z2843 117),Z6506,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4127,Z7444,(R u78 Z690 78)⟩,⟨Z1499,(R (R Z5067 u87 87) u114 114),Z1499,Z1499⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6733,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3477,Z6946,(R u4 Z154 4)⟩,⟨(R u65 Z843 65),(R Z4328 u91 91),(R Z7648 u88 88),(R u65 Z843 65)⟩,⟨Z1627,(R (R Z5241 u87 87) u114 114),Z1627,Z1627⟩,⟨Z2417,Z6170,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z346 4),Z3686,Z7142,(R u4 Z346 4)⟩,⟨Z1088,Z4548,Z1088,Z1088⟩,⟨(R u68 Z1863 68),(R Z5432 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z6374,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z563 4),Z3874,Z7301,(R u4 Z563 4)⟩,⟨Z1336,Z4938,Z1336,Z1336⟩,⟨Z2083,Z5617,Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z6550,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z706,Z4181,Z7479,Z706⟩,⟨Z1530,(R Z5101 u91 91),Z1530,Z1530⟩,⟨(R Z2240 u123 123),Z5980,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u64 Z3221 64),Z6766,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,Z6849,(R u1 Z12 1)⟩,⟨Z728,(R Z4220 u87 87),Z7522,Z728⟩,⟨Z1558,Z5147,Z1558,Z1558⟩,⟨Z2320,Z6042,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z174 68),Z3540,Z7005,(R u68 Z174 68)⟩,⟨Z917,Z4392,Z7734,Z917⟩,⟨Z1720,(R Z5314 u91 91),Z1720,Z1720⟩,⟨(R u48 Z2456 48),(R Z6246 u88 88),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z421 65),Z3741,Z7193,(R u65 Z421 65)⟩,⟨Z1146,Z4620,Z1146,Z1146⟩,⟨(R u102 Z1963 102),(R Z5502 u91 91),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2729 53),Z6430,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4055 u87 87),Z7368,(R u78 Z626 78)⟩,⟨(R Z1419 u60 60),Z4983,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2151,Z5724,Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z6620,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z6905 u88 88),(R u65 Z30 65)⟩,⟨Z745,Z4261,(R Z7576 u88 88),Z745⟩,⟨Z1582,Z5186,Z1582,Z1582⟩,⟨(R u48 Z2360 48),Z6076,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3581,Z7053,(R (R Z253 u14 14) u38 38)⟩,⟨(R u4 Z978 4),Z4432,Z7784,(R u4 Z978 4)⟩,⟨Z1797,(R Z5346 u114 114),Z1797,Z1797⟩,⟨(R u48 Z2472 48),Z6308,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u78 Z473 78),Z3786,(R Z7234 u88 88),(R u78 Z473 78)⟩,⟨(R u57 Z1251 57),(R Z4690 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2002,Z5546,Z2002,Z2002⟩,⟨(R u53 Z2760 53),(R Z6470 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z651,(R Z4100 u114 114),Z7419,Z651⟩,⟨Z1472,Z5034,Z1472,Z1472⟩,⟨Z2184,Z5782,Z2184,Z2184⟩,⟨(R u124 Z3098 124),Z6692,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3443,Z6925,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z779 u14 14),Z4307,Z7620,(R Z779 u14 14)⟩,⟨(R u64 Z1615 64),(R Z5224 u87 87),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2405 48),Z6129,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z322,Z3633,Z7098,Z322⟩,⟨(R u53 Z1027 53),Z4465,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R Z5406 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z6342,Z2613,Z2613⟩⟩,⟨⟨Z541,Z3830,Z7272,Z541⟩,⟨Z1313,Z4911,Z1313,Z1313⟩,⟨Z2024,Z5599,Z2024,Z2024⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6526,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4136,Z7450,(R u78 Z694 78)⟩,⟨Z1504,Z5074,Z1504,Z1504⟩,⟨Z2217,(R Z5856 u114 114),Z2217,Z2217⟩,⟨(R u64 Z3169 64),Z6737,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3491,Z6967,(R u4 Z158 4)⟩,⟨(R u65 Z854 65),(R (R Z4348 u91 91) u114 114),(R Z7656 u88 88),(R u65 Z854 65)⟩,⟨Z1644,(R Z5260 u87 87),Z1644,Z1644⟩,⟨Z2438,(R Z6186 u88 88),Z2438,Z2438⟩⟩,⟨⟨(R u4 Z353 4),Z3708,Z7167,(R u4 Z353 4)⟩,⟨Z1098,Z4556,Z1098,Z1098⟩,⟨(R u53 Z1888 53),(R (R Z5437 u91 91) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2690 u60 60),Z6390,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,(R Z7308 u88 88),(R u68 Z577 68)⟩,⟨Z1340,Z4951,Z1340,Z1340⟩,⟨(R u57 Z2102 57),Z5624,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z6557,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4187,Z7490,Z710⟩,⟨(R u78 Z1534 78),Z5107,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2249 48),Z5990,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6779,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,Z6864,(R u1 Z16 1)⟩,⟨Z733,(R Z4233 u87 87),Z7542,Z733⟩,⟨Z1562,Z5157,Z1562,Z1562⟩,⟨Z2332,Z6052,Z2332,Z2332⟩⟩,⟨⟨(R u1 Z186 1),Z3547,Z7019,(R u1 Z186 1)⟩,⟨Z938,Z4402,Z7738,Z938⟩,⟨Z1736,Z5327,Z1736,Z1736⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6260,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u65 Z428 65),Z3758,Z7197,(R u65 Z428 65)⟩,⟨Z1184,Z4632,Z1184,Z1184⟩,⟨(R (R u102 Z1973 102) u118 118),Z5512,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u53 Z2736 53),Z6440,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4064 u91 91),Z7385,(R u78 Z631 78)⟩,⟨(R u124 Z1433 124),Z5003,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2159,(R Z5742 u114 114),Z2159,Z2159⟩,⟨(R u121 Z2978 121),Z6636,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z6909,(R u65 Z34 65)⟩,⟨Z749,Z4270,Z7585,Z749⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5195 u87 87),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u78 Z2381 78),Z6086,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z268 78),Z3586,Z7059,(R u78 Z268 78)⟩,⟨(R u4 Z986 4),Z4437,Z7794,(R u4 Z986 4)⟩,⟨Z1813,Z5363,Z1813,Z1813⟩,⟨Z2507,Z6314,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z485 78),Z3792,Z7245,(R u78 Z485 78)⟩,⟨(R u121 Z1271 121),Z4704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2008,Z5557,Z2008,Z2008⟩,⟨(R u53 Z2818 53),(R Z6482 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4116,(R Z7425 u88 88),(R u78 Z682 78)⟩,⟨Z1476,Z5049,Z1476,Z1476⟩,⟨Z2188,Z5795,Z2188,Z2188⟩,⟨(R u124 (R Z3102 u123 123) 124),Z6715,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3463,Z6935,(R u68 (R u65 Z116 65) 68)⟩,⟨Z790,Z4311,(R Z7633 u88 88),Z790⟩,⟨(R u64 Z1619 64),(R (R Z5229 u87 87) u114 114),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2409 48),Z6142,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z332 u87 87),Z3642,(R Z7109 u88 88),(R Z332 u87 87)⟩,⟨(R u117 Z1058 117),Z4516,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z5417,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2635,Z6358,Z2635,Z2635⟩⟩,⟨⟨Z546,Z3839,Z7280,Z546⟩,⟨Z1319,(R Z4921 u87 87),Z1319,Z1319⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),Z6538,(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4154,Z7458,(R u78 Z698 78)⟩,⟨Z1511,Z5080,Z1511,Z1511⟩,⟨Z2224,Z5914,Z2224,Z2224⟩,⟨Z3183,Z6745,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3498,(R Z6977 u88 88),(R u68 Z162 68)⟩,⟨Z882,(R Z4363 u91 91),(R Z7668 u88 88),Z882⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z5275 u87 87),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2442,Z6194,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z371 68),Z3715,Z7177,(R u68 Z371 68)⟩,⟨Z1110,Z4572,Z1110,Z1110⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5463 u91 91),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u120 Z2699 120),(R Z6404 u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,Z7329,(R u68 Z586 68)⟩,⟨Z1348,(R Z4964 u91 91),Z1348,Z1348⟩,⟨(R u121 Z2119 121),Z5631,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),Z6570,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z714,(R (R Z4194 u87 87) u91 91),Z7494,Z714⟩,⟨Z1539,Z5116,Z1539,Z1539⟩,⟨(R u124 Z2276 124),Z6002,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u64 Z3268 64),Z6790,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z6881,(R u65 Z22 65)⟩,⟨Z737,(R Z4248 u87 87),Z7562,Z737⟩,⟨Z1566,Z5164,Z1566,Z1566⟩,⟨Z2344,Z6060,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z213 65),Z3566,Z7031,(R u65 Z213 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4416,Z7756,(R (R Z964 u87 87) u91 91)⟩,⟨Z1773,(R Z5334 u114 114),Z1773,Z1773⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6278,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z440,Z3763,Z7205,Z440⟩,⟨(R Z1207 u56 56),Z4644,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1977,Z5519,Z1977,Z1977⟩,⟨(R u117 Z2745 117),(R Z6453 u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4071,Z7398,(R u78 Z635 78)⟩,⟨(R u124 Z1439 124),Z5011,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨(R u57 Z3011 57),Z6646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z6914,(R u4 (R u1 Z38 1) 4)⟩,⟨Z753,(R Z4289 u114 114),Z7593,Z753⟩,⟨(R (R Z1604 u87 87) u91 91),(R Z5206 u87 87),(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u102 Z2391 102),Z6102,(R u102 Z2391 102),(R u102 Z2391 102)⟩⟩,⟨⟨Z289,Z3594,Z7076,Z289⟩,⟨(R u68 Z999 68),(R Z4446 u114 114),Z7824,(R u68 Z999 68)⟩,⟨Z1817,(R Z5376 u114 114),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6322,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z503,Z3797,Z7253,Z503⟩,⟨Z1288,Z4729,Z1288,Z1288⟩,⟨Z2012,Z5565,Z2012,Z2012⟩,⟨(R u53 Z2822 53),Z6496,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4122 u87 87),Z7434,(R u78 Z686 78)⟩,⟨Z1495,(R Z5059 u87 87),Z1495,Z1495⟩,⟨Z2198,Z5810,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6721,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3470,Z6939,(R u4 Z144 4)⟩,⟨(R Z809 u112 112),(R Z4316 u91 91),(R Z7640 u88 88),(R Z809 u112 112)⟩,⟨Z1623,(R Z5236 u87 87),Z1623,Z1623⟩,⟨Z2413,Z6154,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z339 4),Z3651,Z7129,(R u4 Z339 4)⟩,⟨(R Z1070 u87 87),(R Z4532 u114 114),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1857 68),(R Z5423 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z6364,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3861,(R Z7295 u88 88),(R u4 Z555 4)⟩,⟨Z1328,(R (R Z4931 u87 87) u114 114),Z1328,Z1328⟩,⟨(R u120 Z2062 120),(R Z5611 u114 114),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2920 57),Z6544,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4166 u114 114),Z7471,(R u78 Z702 78)⟩,⟨(R Z1526 u14 14),(R Z5088 u91 91),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2233,Z5966,Z2233,Z2233⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z6752 u88 88),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3505,Z6988,(R u68 Z166 68)⟩,⟨Z891,(R Z4368 u91 91),Z7692,Z891⟩,⟨(R u1 Z1677 1),(R (R Z5286 u87 87) u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2446,Z6206,Z2446,Z2446⟩⟩,⟨⟨Z387,Z3722,Z7181,Z387⟩,⟨(R (R Z1126 u88 88) u118 118),Z4584,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u117 Z1913 117),(R Z5476 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6410,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R Z7338 u88 88),(R u68 Z592 68)⟩,⟨Z1364,Z4970,Z1364,Z1364⟩,⟨(R u121 Z2126 121),Z5645,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z6590,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z718,(R Z4199 u87 87),(R Z7501 u88 88),Z718⟩,⟨(R u78 Z1545 78),(R Z5121 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2290 u112 112),Z6018,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R Z6826 u88 88),(R u1 Z9 1)⟩,⟨Z723,(R Z4212 u87 87),(R Z7509 u88 88),Z723⟩,⟨Z1555,(R Z5142 u114 114),Z1555,Z1555⟩,⟨Z2316,Z6034,Z2316,Z2316⟩⟩,⟨⟨(R u68 Z171 68),Z3536,Z6998,(R u68 Z171 68)⟩,⟨(R Z914 u114 114),Z4380,Z7727,(R Z914 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5305 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u112 112),Z6224,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u1 Z402 1),Z3737,(R Z7190 u88 88),(R u1 Z402 1)⟩,⟨Z1135,(R Z4600 u114 114),Z1135,Z1135⟩,⟨(R u102 Z1957 102),(R (R Z5497 u91 91) u114 114),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2726 53),Z6422,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z615,Z3966,Z7363,Z615⟩,⟨Z1397,Z4980,Z1397,Z1397⟩,⟨Z2143,Z5716,Z2143,Z2143⟩,⟨(R u57 Z2953 57),Z6610,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3380,Z6901,(R u65 Z27 65)⟩,⟨Z742,(R Z4256 u91 91),(R Z7573 u88 88),Z742⟩,⟨Z1571,(R Z5181 u114 114),Z1571,Z1571⟩,⟨(R u48 Z2349 48),Z6068,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z228,Z3577,(R Z7041 u88 88),Z228⟩,⟨Z970,Z4426,Z7778,Z970⟩,⟨Z1790,Z5342,Z1790,Z1790⟩,⟨(R u48 Z2469 48),(R Z6302 u88 88),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3782,Z7224,(R Z465 u14 14)⟩,⟨(R u57 Z1244 57),(R Z4685 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1995,Z5541,Z1995,Z1995⟩,⟨(R u117 Z2751 117),(R Z6462 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z641,Z4088,Z7412,Z641⟩,⟨Z1469,Z5021,Z1469,Z1469⟩,⟨Z2177,(R Z5777 u114 114),Z2177,Z2177⟩,⟨(R u124 Z3092 124),Z6678,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,Z6922,(R u68 (R u65 Z65 65) 68)⟩,⟨Z758,Z4296,Z7601,Z758⟩,⟨Z1612,(R (R Z5220 u87 87) u91 91),Z1612,Z1612⟩,⟨(R u48 Z2402 48),Z6118,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z304,Z3617,Z7086,Z304⟩,⟨(R u68 Z1016 68),Z4461,Z7843,(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),Z5389,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,Z6336,Z2581,Z2581⟩⟩,⟨⟨Z526,Z3808,Z7262,Z526⟩,⟨Z1309,Z4905,Z1309,Z1309⟩,⟨Z2021,Z5580,Z2021,Z2021⟩,⟨(R u117 Z2844 117),Z6518,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4128,Z7447,(R u78 Z691 78)⟩,⟨Z1500,(R Z5071 u87 87),Z1500,Z1500⟩,⟨Z2214,Z5831,Z2214,Z2214⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6734,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3486,(R Z6959 u88 88),(R u4 Z155 4)⟩,⟨(R u65 Z845 65),(R Z4336 u91 91),(R Z7649 u88 88),(R u65 Z845 65)⟩,⟨Z1633,(R Z5242 u87 87),Z1633,Z1633⟩,⟨Z2418,Z6174,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z347 4),Z3689,Z7143,(R u4 Z347 4)⟩,⟨Z1090,Z4549,Z1090,Z1090⟩,⟨(R u68 Z1864 68),(R Z5433 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2669,Z6378,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z564 4),Z3875,Z7302,(R u4 Z564 4)⟩,⟨Z1337,Z4939,Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R Z5619 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z6552,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z707,Z4182,Z7480,Z707⟩,⟨Z1531,Z5102,Z1531,Z1531⟩,⟨(R Z2241 u123 123),(R Z5982 u88 88),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3237,(R Z6767 u88 88),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,Z6853,(R u1 Z13 1)⟩,⟨Z729,(R Z4224 u87 87),Z7528,Z729⟩,⟨Z1559,Z5149,Z1559,Z1559⟩,⟨Z2321,Z6044,Z2321,Z2321⟩⟩,⟨⟨Z175,Z3543,Z7006,Z175⟩,⟨Z926,(R Z4397 u114 114),Z7735,Z926⟩,⟨Z1726,(R Z5319 u91 91),Z1726,Z1726⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6253,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3745,Z7194,(R u65 Z422 65)⟩,⟨Z1151,(R Z4626 u114 114),Z1151,Z1151⟩,⟨(R u102 Z1965 102),(R Z5508 u91 91),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2731 53),Z6432,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4056 u87 87),Z7380,(R u78 Z627 78)⟩,⟨(R Z1420 u60 60),Z4986,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2154,Z5730,Z2154,Z2154⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6622,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,Z6906,(R u65 Z31 65)⟩,⟨Z746,Z4262,Z7578,Z746⟩,⟨Z1583,Z5192,Z1583,Z1583⟩,⟨(R (R Z2373 u14 14) u38 38),Z6078,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3582,Z7055,(R (R Z254 u14 14) u38 38)⟩,⟨(R u4 Z980 4),Z4433,Z7787,(R u4 Z980 4)⟩,⟨Z1802,Z5347,Z1802,Z1802⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6309,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z476,Z3787,(R Z7235 u88 88),Z476⟩,⟨(R u57 Z1253 57),(R Z4692 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2003,Z5549,Z2003,Z2003⟩,⟨(R u53 Z2762 53),(R Z6474 u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z679 78),Z4101,Z7420,(R u78 Z679 78)⟩,⟨Z1473,Z5035,Z1473,Z1473⟩,⟨Z2185,Z5788,Z2185,Z2185⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z6694,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3445,Z6928,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z785 78),Z4308,Z7623,(R u78 Z785 78)⟩,⟨(R u64 Z1616 64),(R Z5225 u87 87),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2406 48),Z6130,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3635,Z7104,(R Z328 u87 87)⟩,⟨(R u53 Z1032 53),Z4466,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5407 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2622,Z6350,Z2622,Z2622⟩⟩,⟨⟨(R Z543 u91 91),Z3833,Z7274,(R Z543 u91 91)⟩,⟨Z1315,(R Z4915 u114 114),Z1315,Z1315⟩,⟨Z2026,Z5600,Z2026,Z2026⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),Z6533,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u78 Z695 78),Z4138,Z7455,(R u78 Z695 78)⟩,⟨Z1505,Z5075,Z1505,Z1505⟩,⟨Z2219,(R Z5862 u114 114),Z2219,Z2219⟩,⟨(R u64 Z3171 64),Z6738,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3493,Z6968,(R u68 Z159 68)⟩,⟨Z859,(R Z4349 u91 91),(R Z7657 u88 88),Z859⟩,⟨(R Z1653 u88 88),(R Z5266 u87 87),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2439,(R Z6188 u88 88),Z2439,Z2439⟩⟩,⟨⟨(R u68 Z361 68),Z3710,Z7173,(R u68 Z361 68)⟩,⟨Z1101,Z4560,Z1101,Z1101⟩,⟨(R u53 Z1891 53),(R Z5441 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6392,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,Z7317,(R u68 Z580 68)⟩,⟨Z1344,(R Z4952 u91 91),Z1344,Z1344⟩,⟨(R u121 Z2112 121),(R Z5626 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2933 121),Z6558,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z4188,Z7491,Z711⟩,⟨(R u78 Z1536 78),(R Z5109 u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2255 48),Z5994,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z6781 u88 88),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z6866,(R u1 Z18 1)⟩,⟨Z734,(R Z4234 u87 87),Z7549,Z734⟩,⟨Z1563,(R Z5159 u114 114),Z1563,Z1563⟩,⟨Z2334,(R Z6054 u88 88),Z2334,Z2334⟩⟩,⟨⟨(R u65 Z202 65),Z3548,Z7023,(R u65 Z202 65)⟩,⟨Z940,Z4404,Z7739,Z940⟩,⟨(R u102 Z1743 102),Z5329,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u48 Z2461 48),Z6262,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z430 65),Z3759,Z7198,(R u65 Z430 65)⟩,⟨Z1185,Z4641,Z1185,Z1185⟩,⟨(R (R u102 Z1974 102) u118 118),Z5513,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u117 Z2742 117),Z6442,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4067,Z7388,(R u78 Z632 78)⟩,⟨(R u124 Z1435 124),Z5004,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2161,Z5745,Z2161,Z2161⟩,⟨(R u121 Z2979 121),Z6638,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z6910,Z35⟩,⟨Z750,Z4273,Z7586,Z750⟩,⟨(R (R Z1601 u87 87) u91 91),(R Z5198 u87 87),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u102 Z2382 102),Z6090,(R u102 Z2382 102),(R u102 Z2382 102)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3589,Z7065,(R u102 (R u78 Z269 78) 102)⟩,⟨(R u4 Z987 4),Z4438,Z7819,(R u4 Z987 4)⟩,⟨Z1814,Z5371,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6316,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z490,Z3793,Z7248,Z490⟩,⟨(R u121 Z1279 121),Z4705,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2009,(R Z5560 u114 114),Z2009,Z2009⟩,⟨(R u53 Z2819 53),(R Z6484 u88 88),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4117,(R Z7429 u88 88),(R u78 Z683 78)⟩,⟨Z1484,Z5050,Z1484,Z1484⟩,⟨Z2189,(R Z5805 u114 114),Z2189,Z2189⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6716,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3464,Z6936,(R u68 (R u65 Z117 65) 68)⟩,⟨Z792,Z4312,(R Z7635 u88 88),Z792⟩,⟨Z1620,(R Z5230 u87 87),Z1620,Z1620⟩,⟨(R u48 Z2410 48),Z6144,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z333 u87 87),Z3644,(R Z7115 u88 88),(R Z333 u87 87)⟩,⟨(R u117 Z1059 117),Z4520,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R Z5418 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z6361,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z548 4),Z3840,Z7283,(R u4 Z548 4)⟩,⟨Z1322,(R Z4923 u87 87),Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z5607,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2916 57),Z6540,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4156,Z7465,(R u78 Z699 78)⟩,⟨Z1513,(R Z5082 u114 114),Z1513,Z1513⟩,⟨Z2226,Z5954,Z2226,Z2226⟩,⟨(R (R Z3205 u118 118) u128 128),Z6748,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3500,(R Z6978 u88 88),(R u68 Z163 68)⟩,⟨Z885,(R Z4364 u91 91),(R Z7678 u88 88),Z885⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z5276 u87 87),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2443,Z6196,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z373 68),Z3718,Z7178,(R u68 Z373 68)⟩,⟨Z1119,Z4581,Z1119,Z1119⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5465 u91 91),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u124 Z2700 124),Z6406,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R Z7332 u88 88),(R u68 Z587 68)⟩,⟨Z1349,(R Z4965 u91 91),Z1349,Z1349⟩,⟨(R u121 Z2121 121),(R Z5638 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),Z6574,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z715,(R (R Z4195 u87 87) u91 91),Z7495,Z715⟩,⟨(R u78 Z1540 78),Z5117,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u124 Z2278 124),Z6006,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u64 (R u48 Z3274 48) 64),(R Z6794 u88 88),(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z6884,(R u65 Z23 65)⟩,⟨Z738,(R Z4250 u87 87),Z7564,Z738⟩,⟨Z1567,(R Z5166 u114 114),Z1567,Z1567⟩,⟨Z2345,Z6061,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z214 65),Z3568,Z7037,(R u65 Z214 65)⟩,⟨(R Z966 u87 87),Z4418,Z7759,(R Z966 u87 87)⟩,⟨Z1782,Z5335,Z1782,Z1782⟩,⟨(R u48 Z2465 48),Z6282,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z450,Z3775,Z7206,Z450⟩,⟨(R Z1208 u56 56),Z4648,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1982,Z5520,Z1982,Z1982⟩,⟨(R u117 Z2747 117),(R Z6454 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z637,Z4072,(R Z7399 u88 88),Z637⟩,⟨(R Z1441 u91 91),Z5013,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨Z2169,(R Z5762 u114 114),Z2169,Z2169⟩,⟨(R u57 Z3012 57),Z6654,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,Z6917,(R u4 (R u1 Z39 1) 4)⟩,⟨Z754,(R Z4290 u114 114),Z7594,Z754⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5207 u87 87),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u102 (R u78 Z2392 78) 102),Z6106,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩⟩,⟨⟨Z290,Z3595,Z7077,Z290⟩,⟨(R u68 Z1004 68),(R Z4448 u114 114),Z7827,(R u68 Z1004 68)⟩,⟨Z1818,Z5380,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z512,Z3799,Z7254,Z512⟩,⟨Z1299,Z4730,Z1299,Z1299⟩,⟨Z2013,(R Z5572 u114 114),Z2013,Z2013⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6498,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4123 u87 87),Z7439,(R u78 Z687 78)⟩,⟨Z1496,(R Z5060 u87 87),Z1496,Z1496⟩,⟨Z2204,Z5816,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6722,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3471,Z6941,(R u4 Z145 4)⟩,⟨(R u1 Z814 1),(R Z4318 u91 91),(R Z7641 u88 88),(R u1 Z814 1)⟩,⟨(R u64 Z1624 64),(R Z5237 u87 87),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2414,Z6158,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z340 4),Z3682,Z7134,(R u4 Z340 4)⟩,⟨Z1076,Z4536,Z1076,Z1076⟩,⟨(R u68 Z1859 68),(R Z5426 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u123 123),Z6366,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,Z7296,(R u4 Z557 4)⟩,⟨Z1329,(R Z4935 u87 87),Z1329,Z1329⟩,⟨(R u120 Z2066 120),Z5612,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2921 57),Z6545,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4168 u114 114),Z7474,(R u78 Z703 78)⟩,⟨Z1527,(R Z5089 u91 91),Z1527,Z1527⟩,⟨(R Z2236 u123 123),Z5970,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3209 u118 118),Z6755,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3527,Z6989,(R u68 Z167 68)⟩,⟨Z895,Z4369,Z7701,Z895⟩,⟨(R u65 Z1689 65),(R Z5290 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2447,Z6210,Z2447,Z2447⟩⟩,⟨⟨(R u1 Z389 1),Z3726,Z7184,(R u1 Z389 1)⟩,⟨(R Z1127 u118 118),Z4585,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1914 117),(R Z5479 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z6412,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z595,Z3891,(R Z7340 u88 88),Z595⟩,⟨Z1367,Z4971,Z1367,Z1367⟩,⟨(R u121 Z2128 121),Z5646,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2945 121) u123 123),Z6592,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z719,(R Z4200 u87 87),(R Z7502 u88 88),Z719⟩,⟨(R u78 Z1546 78),Z5122,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2295,Z6020,Z2295,Z2295⟩,⟨Z3319,Z6815,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3335,Z6839,(R u1 Z10 1)⟩,⟨Z724,(R Z4214 u87 87),Z7513,Z724⟩,⟨Z1556,Z5143,Z1556,Z1556⟩,⟨Z2318,Z6036,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z172 68),Z3538,Z7002,(R u68 Z172 68)⟩,⟨(R Z915 u114 114),Z4384,Z7728,(R Z915 u114 114)⟩,⟨Z1706,(R Z5306 u87 87),Z1706,Z1706⟩,⟨(R Z2452 u112 112),Z6234,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3738,Z7191,(R u65 Z415 65)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R u102 Z1959 102),(R (R Z5498 u91 91) u114 114),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2727 53),Z6424,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z620 u14 14),Z4050,Z7366,(R Z620 u14 14)⟩,⟨Z1415,Z4981,Z1415,Z1415⟩,⟨Z2145,Z5717,Z2145,Z2145⟩,⟨(R u57 Z2954 57),Z6614,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,Z6902,(R u65 Z28 65)⟩,⟨Z743,Z4258,(R Z7574 u88 88),Z743⟩,⟨Z1572,(R Z5182 u114 114),Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z6070,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3578,Z7042,(R Z249 u14 14)⟩,⟨(R u4 Z973 4),Z4428,Z7779,(R u4 Z973 4)⟩,⟨Z1791,Z5343,Z1791,Z1791⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z6304 u88 88),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3783,(R Z7228 u88 88),(R Z466 u14 14)⟩,⟨(R u57 Z1248 57),(R Z4686 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1998,Z5543,Z1998,Z1998⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z6466 u88 88),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨Z644,Z4091,Z7416,Z644⟩,⟨Z1470,Z5027,Z1470,Z1470⟩,⟨Z2180,(R Z5778 u114 114),Z2180,Z2180⟩,⟨(R u124 Z3093 124),Z6682,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z88,Z3430,Z6923,Z88⟩,⟨(R u48 Z765 48),Z4305,Z7602,(R u48 Z765 48)⟩,⟨(R u64 Z1613 64),(R (R Z5221 u87 87) u91 91),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2403 48),(R Z6122 u88 88),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z306,Z3620,Z7092,Z306⟩,⟨(R Z1018 u88 88),Z4462,Z7849,(R Z1018 u88 88)⟩,⟨(R u4 Z1831 4),Z5395,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,Z6338,Z2582,Z2582⟩⟩,⟨⟨Z532,Z3809,Z7263,Z532⟩,⟨Z1310,Z4907,Z1310,Z1310⟩,⟨Z2022,Z5586,Z2022,Z2022⟩,⟨(R u117 Z2846 117),Z6522,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4130 u91 91),Z7448,(R u78 Z692 78)⟩,⟨Z1501,(R Z5072 u87 87),Z1501,Z1501⟩,⟨Z2215,Z5837,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6735,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,Z6961,(R u4 Z156 4)⟩,⟨(R u65 Z849 65),(R Z4340 u91 91),(R Z7653 u88 88),(R u65 Z849 65)⟩,⟨Z1635,(R Z5245 u87 87),Z1635,Z1635⟩,⟨Z2420,Z6182,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z351 4),Z3691,Z7155,(R u4 Z351 4)⟩,⟨Z1091,Z4551,Z1091,Z1091⟩,⟨Z1871,(R Z5434 u91 91),Z1871,Z1871⟩,⟨Z2670,Z6382,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z566 4),Z3876,Z7303,(R u4 Z566 4)⟩,⟨Z1338,Z4947,Z1338,Z1338⟩,⟨(R u57 Z2089 57),Z5620,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),Z6553,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z708,Z4184,Z7483,Z708⟩,⟨(R u78 Z1532 78),Z5104,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨Z3257,Z6768,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,Z6854,(R u1 Z14 1)⟩,⟨Z730,(R (R Z4230 u87 87) u114 114),Z7532,Z730⟩,⟨Z1560,Z5155,Z1560,Z1560⟩,⟨Z2322,Z6046,Z2322,Z2322⟩⟩,⟨⟨(R u1 Z176 1),Z3545,Z7013,(R u1 Z176 1)⟩,⟨Z928,(R Z4398 u114 114),Z7736,Z928⟩,⟨(R Z1734 u38 38),(R Z5325 u91 91),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u48 Z2458 48),Z6254,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u65 Z424 65),Z3747,Z7195,(R u65 Z424 65)⟩,⟨Z1153,(R Z4628 u114 114),Z1153,Z1153⟩,⟨(R u102 Z1968 102),Z5510,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2732 53),Z6434,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z628 78),Z4060,Z7383,(R u78 Z628 78)⟩,⟨Z1431,Z4989,Z1431,Z1431⟩,⟨Z2157,Z5731,Z2157,Z2157⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6630,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,Z6907,(R u65 Z32 65)⟩,⟨Z747,Z4263,Z7579,Z747⟩,⟨Z1589,(R (R Z5193 u87 87) u91 91),Z1589,Z1589⟩,⟨(R u102 Z2379 102),Z6082,(R u102 Z2379 102),(R u102 Z2379 102)⟩⟩,⟨⟨(R u78 Z262 78),Z3583,(R Z7056 u88 88),(R u78 Z262 78)⟩,⟨(R u4 Z982 4),Z4434,Z7788,(R u4 Z982 4)⟩,⟨Z1803,Z5350,Z1803,Z1803⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6310,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u78 Z478 78),Z3789,Z7238,(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),Z4701,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2004,Z5550,Z2004,Z2004⟩,⟨Z2806,(R Z6476 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z680 78),Z4104,(R Z7423 u88 88),(R u78 Z680 78)⟩,⟨Z1474,(R Z5045 u114 114),Z1474,Z1474⟩,⟨Z2186,(R Z5790 u114 114),Z2186,Z2186⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z6702,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3446,Z6929,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z786 78),Z4309,Z7624,(R u78 Z786 78)⟩,⟨Z1617,(R Z5226 u87 87),Z1617,Z1617⟩,⟨(R u48 Z2407 48),Z6132,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z329,Z3639,(R Z7107 u88 88),Z329⟩,⟨(R u53 Z1038 53),Z4467,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z5410,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z6351,Z2623,Z2623⟩⟩,⟨⟨(R Z544 u91 91),Z3835,Z7275,(R Z544 u91 91)⟩,⟨Z1316,Z4919,Z1316,Z1316⟩,⟨Z2027,(R Z5602 u114 114),Z2027,Z2027⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),Z6534,(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u78 Z696 78),Z4146,Z7456,(R u78 Z696 78)⟩,⟨Z1507,Z5077,Z1507,Z1507⟩,⟨Z2220,Z5868,Z2220,Z2220⟩,⟨(R u64 Z3173 64),Z6739,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3495,(R Z6972 u88 88),(R u68 Z160 68)⟩,⟨Z864,(R Z4352 u91 91),(R Z7658 u88 88),Z864⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5267 u87 87),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2440,Z6190,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z365 68),Z3712,Z7174,(R u68 Z365 68)⟩,⟨Z1107,(R Z4566 u114 114),Z1107,Z1107⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5442 u91 91),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6394,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z581 68),Z3880,Z7322,(R u68 Z581 68)⟩,⟨Z1346,(R Z4955 u91 91),Z1346,Z1346⟩,⟨(R u121 Z2115 121),Z5627,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2934 121),Z6561,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,(R Z4190 u87 87),Z7492,Z712⟩,⟨Z1537,Z5113,Z1537,Z1537⟩,⟨(R Z2266 u60 60),Z5996,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3263 u123 123),Z6782,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6869,(R u65 Z20 65)⟩,⟨Z735,(R Z4236 u87 87),Z7558,Z735⟩,⟨Z1564,Z5160,Z1564,Z1564⟩,⟨Z2336,(R Z6056 u88 88),Z2336,Z2336⟩⟩,⟨⟨(R u65 Z206 65),Z3550,Z7027,(R u65 Z206 65)⟩,⟨Z941,Z4413,Z7745,Z941⟩,⟨(R Z1762 u114 114),Z5330,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6266,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z3761,Z7199,(R u65 Z431 65)⟩,⟨Z1203,Z4642,Z1203,Z1203⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5515 u114 114),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u117 Z2743 117),(R Z6450 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4068,Z7389,(R u78 Z633 78)⟩,⟨(R u124 Z1436 124),Z5007,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2162,Z5752,Z2162,Z2162⟩,⟨(R u121 Z2982 121),Z6642,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,Z6912,(R u4 (R u1 Z36 1) 4)⟩,⟨Z751,Z4275,Z7588,Z751⟩,⟨(R Z1602 u91 91),(R Z5200 u87 87),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6092,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3591,(R Z7070 u88 88),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u4 Z989 4),Z4440,Z7820,(R u4 Z989 4)⟩,⟨Z1815,Z5372,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z493,Z3794,Z7251,Z493⟩,⟨(R u121 Z1280 121),Z4706,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2010,Z5561,Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6493,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4118,(R Z7430 u88 88),(R u78 Z684 78)⟩,⟨Z1485,Z5056,Z1485,Z1485⟩,⟨Z2194,(R Z5806 u114 114),Z2194,Z2194⟩,⟨Z3105,Z6718,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3465,Z6937,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z796 78),(R Z4314 u91 91),(R Z7636 u88 88),(R u78 Z796 78)⟩,⟨(R u64 Z1621 64),(R Z5233 u87 87),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2411 48),Z6146,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z334,Z3645,Z7119,Z334⟩,⟨(R u117 Z1067 117),Z4524,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R Z5420 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,Z6362,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z551 4),Z3841,Z7284,(R u4 Z551 4)⟩,⟨Z1325,(R Z4924 u87 87),Z1325,Z1325⟩,⟨(R (R Z2053 u38 38) u56 56),Z5608,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2917 57),Z6541,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4160,Z7469,(R u78 Z700 78)⟩,⟨Z1515,Z5086,Z1515,Z1515⟩,⟨Z2228,Z5958,Z2228,Z2228⟩,⟨(R (R Z3206 u118 118) u128 128),Z6749,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3501,(R Z6979 u88 88),(R u68 Z164 68)⟩,⟨Z887,(R Z4366 u91 91),(R Z7682 u88 88),Z887⟩,⟨Z1659,(R Z5283 u87 87),Z1659,Z1659⟩,⟨Z2444,Z6198,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z378 68),Z3719,Z7179,(R u68 Z378 68)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4582,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u117 Z1909 117),(R Z5471 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2701 124),Z6408,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,(R Z7333 u88 88),(R u68 Z589 68)⟩,⟨Z1358,Z4966,Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z5641 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z6582,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z716,(R (R Z4196 u87 87) u91 91),Z7497,Z716⟩,⟨(R u78 Z1542 78),Z5118,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u124 Z2282 124),Z6010,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u64 (R u48 Z3280 48) 64),Z6803,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z6885,(R u65 Z24 65)⟩,⟨Z739,(R Z4251 u87 87),(R Z7567 u88 88),Z739⟩,⟨Z1568,Z5170,Z1568,Z1568⟩,⟨Z2346,Z6062,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z218 65),Z3570,Z7038,(R u65 Z218 65)⟩,⟨(R Z967 u91 91),Z4419,Z7763,(R Z967 u91 91)⟩,⟨Z1787,Z5338,Z1787,Z1787⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6294,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z456,Z3776,Z7217,Z456⟩,⟨Z1235,(R Z4673 u114 114),Z1235,Z1235⟩,⟨Z1984,(R Z5536 u114 114),Z1984,Z1984⟩,⟨(R u117 Z2748 117),(R Z6456 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z638,Z4080,Z7404,Z638⟩,⟨Z1447,(R Z5015 u114 114),Z1447,Z1447⟩,⟨Z2173,Z5763,Z2173,Z2173⟩,⟨(R u57 Z3013 57),Z6658,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z6919,(R u68 (R u65 Z62 65) 68)⟩,⟨Z755,(R Z4292 u114 114),Z7597,Z755⟩,⟨Z1606,(R (R Z5208 u87 87) u91 91),Z1606,Z1606⟩,⟨(R u78 Z2393 78),Z6110,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z301,Z3596,Z7079,Z301⟩,⟨(R u68 Z1006 68),Z4449,Z7833,(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5381,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z514,Z3801,Z7258,Z514⟩,⟨Z1300,Z4731,Z1300,Z1300⟩,⟨Z2014,(R Z5575 u114 114),Z2014,Z2014⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6500,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4124 u87 87),Z7440,(R u78 Z688 78)⟩,⟨Z1497,(R Z5063 u87 87),Z1497,Z1497⟩,⟨Z2207,(R Z5826 u114 114),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6728,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3472,Z6942,(R u4 Z149 4)⟩,⟨Z833,(R Z4319 u91 91),(R Z7643 u88 88),Z833⟩,⟨(R u64 Z1625 64),(R Z5238 u87 87),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2415,Z6160,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z341 4),Z3683,Z7135,(R u4 Z341 4)⟩,⟨Z1081,Z4546,Z1081,Z1081⟩,⟨(R u68 Z1860 68),(R Z5429 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u123 123),Z6368,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,Z7298,(R u4 Z560 4)⟩,⟨Z1330,(R Z4936 u87 87),Z1330,Z1330⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5615,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u57 Z2922 57),Z6546,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4169,Z7475,(R u78 Z704 78)⟩,⟨Z1528,(R (R Z5096 u91 91) u114 114),Z1528,Z1528⟩,⟨(R Z2238 u123 123),Z5974,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3211,Z6758,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3530,Z6992,(R u68 Z168 68)⟩,⟨Z901,Z4370,Z7702,Z901⟩,⟨(R u65 Z1694 65),(R Z5291 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u112 112),Z6214,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3727,Z7185,(R u1 Z392 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4587,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u117 Z1917 117),(R Z5480 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),Z6414,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z599,(R Z3915 u91 91),Z7350,Z599⟩,⟨Z1394,Z4974,Z1394,Z1394⟩,⟨Z2131,Z5652,Z2131,Z2131⟩,⟨Z2946,Z6602,Z2946,Z2946⟩⟩,⟨⟨Z720,(R Z4202 u87 87),(R Z7503 u88 88),Z720⟩,⟨Z1548,Z5125,Z1548,Z1548⟩,⟨Z2299,Z6022,Z2299,Z2299⟩,⟨Z3321,(R Z6818 u88 88),Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34973 ok34973)
