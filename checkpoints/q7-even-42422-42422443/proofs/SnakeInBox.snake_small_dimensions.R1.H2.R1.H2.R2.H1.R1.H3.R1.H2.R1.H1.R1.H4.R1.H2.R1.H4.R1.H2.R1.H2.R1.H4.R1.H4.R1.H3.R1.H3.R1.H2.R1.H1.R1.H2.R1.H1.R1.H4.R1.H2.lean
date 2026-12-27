import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326269) (lf 90117) (lf 90117)) (node (lf 88521357582479) (lf 112162400469046) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224218816401005428890) (lf 7231799294908138962958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 128108474179749)) (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 15436021862) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125908377247941) (lf 5903651740395191353366) (lf 125908377247941) (lf 125908377247941)) (lf 16980484269)) (node (node (lf 10134659219) (lf 981886982274367546) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 1044959918186889238) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 828750298675085344) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575)) (node (node (lf 12416458905) (lf 9298113863140357341214) (lf 12416458905) (lf 12416458905)) (node (lf 6936804533563976614036) (lf 1044959920737026108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7231979464182001549372) (lf 119311441649815) (lf 119311441649815)) (lf 3244303))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 158331889238040) (lf 1035927977907241014) (lf 158331889238040) (lf 158331889238040)) (node (lf 1135011022429913260) (lf 6789140487533087719438) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 66527500755045)) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653543) (lf 9371927891819419615318) (lf 11879653543) (lf 11879653543)) (node (lf 14430036163) (lf 1153018271696814102) (lf 14430036163) (lf 14430036163)) (lf 974899)) (node (node (lf 117108257235091) (lf 1089656) (lf 117108257235091) (lf 117108257235091)) (node (lf 855780147877691534) (lf 1022421579755667488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6107603027) (lf 7231952429390097743908) (lf 6107603027) (lf 6107603027)) (lf 2072827)) (node (node (lf 14698111115) (lf 125355869110316) (lf 14698111115) (lf 14698111115)) (node (lf 105015777091735) (lf 1044959921408114758) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764505) (lf 107758448410692) (lf 119311441764505) (lf 119311441764505)) (lf 3195163))) (node (node (node (lf 122887) (lf 3539291) (lf 122887) (lf 122887)) (node (lf 1351717) (lf 9298140900131284402234) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 140747018469390) (lf 140200551866543) (lf 140200551866543)) (lf 892971)) (node (node (lf 9961448981879765196806) (lf 963864887183458348) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11611234443) (lf 1022399588314824718) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 972859989193064470) (lf 14564270279) (lf 14564270279)) (lf 2056371)) (node (node (lf 84023517546408279781031942) (lf 1035944471454072916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 1022420480646676518) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 828759094768107568) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544365527102)) (node (node (lf 12684894349) (lf 112161863598126) (lf 12684894349) (lf 12684894349)) (node (lf 31339772813353) (lf 6789095450437302304780) (lf 31339772813353) (lf 31339772813353)) (lf 8389353557) (lf 3162407))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 7010591491709087449108) (lf 14161600707) (lf 14161600707)) (lf 1663147)) (node (node (lf 3288473613) (lf 954862085975212084) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 1022408384810631188) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504387) (lf 1153022670011826202) (lf 14698504387) (lf 14698504387)) (lf 16980549845)) (node (node (lf 2214797335) (lf 100066161770526) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286613) (lf 101161714303032) (lf 33538930286613) (lf 33538930286613)) (node (lf 972894631594852500) (lf 8560136028093227171896) (lf 972894631594852500) (lf 972894631594852500)) (lf 3514795)) (node (node (lf 52229017165839) (lf 100067638165556) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 1153022669072302092) (lf 1531963) (lf 1531963)) (lf 2097312) (lf 3522869)))) (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 105014032031895) (lf 125356540198966) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860085) (lf 5903651735997144842254) (lf 68723570860085) (lf 68723570860085)) (lf 8707908163813707907236)) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 1384489) (lf 17046683768) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 7231817313704694988822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523735087)) (node (node (lf 12013723795) (lf 13691297868) (lf 12013723795) (lf 12013723795)) (node (lf 34637770711055) (lf 1130507970409906202) (lf 34637770711055) (lf 34637770711055)) (node (lf 13557612686) (lf 1153025968949411872) (lf 13557612686) (lf 13557612686)) (lf 16577781975)) (node (node (lf 50031738740763) (lf 9298194927933650157598) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857884217955877012) (lf 140754334220348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 1153029269363392572) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 112162668904506) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705591) (lf 828740402130911246) (lf 69823216705591) (lf 69823216705591)) (lf 108807751456828358694338600)) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 12416524453) (lf 1035947769116541018) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 828744801116946454) (lf 1646665) (lf 1646665)) (lf 111830139851395718072385586)) (node (node (lf 12147957909) (lf 17046741118) (lf 12147957909) (lf 12147957909)) (node (lf 1369121227842879504) (lf 124805307826208) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 1153025969217847332) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 102815008776331) (lf 139649520484396) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015642841239) (lf 5903597691702104670220) (lf 105015642841239) (lf 105015642841239)) (lf 14564368537) (lf 3178785))) (node (node (node (lf 1171591) (lf 3342685) (lf 1171591) (lf 1171591)) (node (lf 88255274414891845003001860) (lf 117661435084876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551833759) (lf 1153003977911222292) (lf 140200551833759) (lf 140200551833759)) (lf 811083)) (node (node (lf 11745239183) (lf 819750793317302277) (lf 11745239183) (lf 11745239183)) (node (lf 12550758563) (lf 1022408384407977998) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 7010483408616565243930) (lf 15638143177) (lf 15638143177)) (lf 9224480056518695862450)) (node (node (lf 118209782161559) (lf 1135024762768031830) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 1130506872374657072) (lf 12282405043) (lf 12282405043)) (node (lf 5973385237) (lf 1153024870511509552) (lf 5973385237) (lf 5973385237)) (lf 1153061709118619838)) (node (node (lf 103364831690892) (lf 125356003328046) (lf 103364831690892) (lf 103364831690892)) (node (lf 11511025036863824265240) (lf 1153009474932572172) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 191323345469516) (lf 3326247))) (node (node (node (lf 1187973) (lf 3309929) (lf 1187973) (lf 1187973)) (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 828743701605318676) (lf 55530505183301) (lf 55530505183301)) (lf 7315693613)) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 1022420479438716948) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 7231979445490303877146) (lf 42336231399437) (lf 42336231399437)) (lf 16443416757)) (node (node (lf 3825410069) (lf 112160789856286) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 855787289937690684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 855785090578890808) (lf 1761367) (lf 1761367)) (lf 3227913)) (node (node (lf 52228882915351) (lf 116560312827956) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 1153025967607234572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 811075) (lf 3178809)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (node (lf 720663361889681550) (lf 139650191573046) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 103916399665325) (lf 693632413309550606) (lf 103916399665325) (lf 103916399665325)) (lf 57731273252903)) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 7046766631) (lf 9298122900026426048596) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 6789122477532624715798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17181802728)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 1044959918455324698) (lf 105015240155303) (lf 105015240155303)) (node (lf 184723389907016) (lf 972865486751203360) (lf 184723389907016) (lf 184723389907016)) (lf 13872496543863466164312)) (node (node (lf 10404369013426501148682) (lf 100067101294636) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 31339772698647) (lf 1044959920871243838) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 140750105591868) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326229))) (node (node (node (lf 106501) (lf 3211609) (lf 106501) (lf 106501)) (node (lf 1319057) (lf 126456320278586) (lf 1319057) (lf 1319057)) (node (lf 34638307647519) (lf 1153022669206519822) (lf 34638307647519) (lf 34638307647519)) (lf 15638257833)) (node (node (lf 13758734477) (lf 1026907585385365534) (lf 13758734477) (lf 13758734477)) (node (lf 15637881001) (lf 1144052852273938552) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 1153024868766679062) (lf 7047028807) (lf 7047028807)) (lf 2007251)) (node (node (lf 1237015) (lf 981896877879017548) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 140752723378208) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 7231952430489609371686) (lf 14698602707) (lf 14698602707)) (lf 9445872513900345131196)) (node (node (lf 10805797013) (lf 9298140892434703007788) (lf 10805797013) (lf 10805797013)) (node (lf 135801968320663) (lf 6789068428839538032652) (lf 135801968320663) (lf 135801968320663)) (lf 6107586587) (lf 3293473))) (node (node (node (lf 204807) (lf 3342687) (lf 204807) (lf 204807)) (node (lf 125906229436579) (lf 13691191372) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196298398) (lf 693635712783958036) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1941731)) (node (node (lf 11745353871) (lf 1026916381478387758) (lf 11745353871) (lf 11745353871)) (node (lf 33538393350181) (lf 1022424877082640398) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 6789194537325686030362) (lf 6107521035) (lf 6107521035)) (lf 8121131093)) (node (node (lf 118209782210711) (lf 1144034161046044762) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 140754334122032) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1153030368069730352) (lf 119311307530437) (lf 119311307530437)) (lf 17249067261)) (node (node (lf 18144022454295) (lf 139649654702126) (lf 18144022454295) (lf 18144022454295)) (node (lf 101717107974313) (lf 1153011673955860492) (lf 101717107974313) (lf 101717107974313)) (lf 69825364451359) (lf 3457327))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 88859811120685952352403462) (lf 125358956118106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1153024868632461332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941733)) (node (node (lf 10805715085) (lf 918834388602028086) (lf 10805715085) (lf 10805715085)) (node (lf 103915460010125) (lf 124804502634516) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 1153025968546758682) (lf 5436448781) (lf 5436448781)) (lf 8121147495)) (node (node (lf 5973155865) (lf 125354929586206) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740181) (lf 103360737443900) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641470487) (lf 7969876246530466807864) (lf 52232641470487) (lf 52232641470487)) (lf 3178765)) (node (node (lf 34636696838159) (lf 126455917625396) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559963) (lf 140746884251660) (lf 105016045559963) (lf 105016045559963)) (lf 1859779) (lf 3309881)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 981884782378696758) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091067) (lf 7231844330904412749838) (lf 16980091067) (lf 16980091067)) (lf 1108013067185963206)) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606697) (lf 1135023662652391508) (lf 3825606697) (lf 3825606697)) (node (lf 13490512067) (lf 720658409120333846) (lf 13490512067) (lf 13490512067)) (lf 974965)) (node (node (lf 83418980840614172431630340) (lf 14630838362) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015105872015) (lf 1022418281220735008) (lf 105015105872015) (lf 105015105872015)) (node (lf 184723389874192) (lf 7231916400593078714404) (lf 184723389874192) (lf 184723389874192)) (lf 1024123)) (node (node (lf 14698143899) (lf 112161729380396) (lf 14698143899) (lf 14698143899)) (node (lf 93696104730989123407855638) (lf 1022435875822960708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 972881979425620030) (lf 66526426882121) (lf 66526426882121)) (lf 3277079))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 11476967587) (lf 9298077849736501100602) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309487) (lf 855762000834707470) (lf 105015911309487) (lf 105015911309487)) (lf 909421)) (node (node (lf 25840603750411) (lf 11543814188) (lf 25840603750411) (lf 25840603750411)) (node (lf 3959808043) (lf 1022424876948422668) (lf 3959808043) (lf 3959808043)) (node (lf 5973352521) (lf 1153025968278323222) (lf 5973352521) (lf 5973352521)) (lf 2023635)) (node (node (lf 84022336846697872777953286) (lf 1135019265209892940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 1022424878559035428) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 846767995719483430) (lf 14698569875) (lf 14698569875)) (lf 2089087)) (node (node (lf 12684845205) (lf 9297978763947629002798) (lf 12684845205) (lf 12684845205)) (node (lf 9076626847213796245654) (lf 7231799293808627335180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 137453651968154) (lf 3227941))) (node (node (node (lf 598033) (lf 3424613) (lf 598033) (lf 598033)) (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 7010501419716539875348) (lf 4765294659) (lf 4765294659)) (lf 1859787)) (node (node (lf 2214731791) (lf 12080685108) (lf 2214731791) (lf 2214731791)) (node (lf 90671650296583557193433100) (lf 1022399588717477908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 7010591495007622332442) (lf 13758980235) (lf 13758980235)) (lf 8389566517)) (node (node (lf 7896026205551489900678) (lf 1144052852743716988) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 1130507972423172152) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1153049059767681072) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 18144022421519) (lf 1026916380605972526) (lf 18144022421519) (lf 18144022421519)) (node (lf 101717040857240) (lf 7010591487311040937996) (lf 101717040857240) (lf 101717040857240)) (lf 17248755873) (lf 3260721))) (node (node (node (lf 1646745) (lf 3359091) (lf 1646745) (lf 1646745)) (node (lf 100617059360931) (lf 139652607492186) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377182403) (lf 882786897133862932) (lf 125908377182403) (lf 125908377182403)) (lf 16980484325)) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 846759199962005526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129756131049668) (lf 1153018272367902752) (lf 129756131049668) (lf 129756131049668)) (lf 8523800663)) (node (node (lf 14563877015) (lf 139648580960286) (lf 14563877015) (lf 14563877015)) (node (lf 101716973625493) (lf 1022435875286089788) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038389123694614) (lf 140749837041720) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293453)) (node (node (lf 86441664369572614550798358) (lf 8043744285419708792884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105015911211163) (lf 5682272792713718054926) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076773038304280644) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 105014166282391) (lf 116560447045686) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227823600260169882) (lf 675618014800035854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 134705543946405)) (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 138553901154406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 6789095455934860443670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906480301)) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 10403094675) (lf 10403094675)) (node (lf 34637904994343) (lf 1022405086678351898) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131000460) (lf 846764697184600096) (lf 129756131000460) (lf 129756131000460)) (lf 17114783975)) (node (node (lf 14563942553) (lf 963857189729648670) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759972) (lf 140750105632828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 855787289602146364) (lf 135804250415255) (lf 135804250415255)) (lf 3260687))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 158331889238032) (lf 1135007169977974838) (lf 158331889238032) (lf 158331889238032)) (node (lf 1564735) (lf 6789149494732342476814) (lf 1564735) (lf 1564735)) (lf 66527500755017)) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416524455) (lf 1135024762164019286) (lf 12416524455) (lf 12416524455)) (node (lf 15503777987) (lf 6936804516513626652694) (lf 15503777987) (lf 15503777987)) (lf 811091)) (node (node (lf 12147925139) (lf 16912523388) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 1130507970812559392) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1153022670682914852) (lf 6107619411) (lf 6107619411)) (lf 2089211)) (node (node (lf 14698373275) (lf 126455380754476) (lf 14698373275) (lf 14698373275)) (node (lf 135802505339063) (lf 15234482256) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384969) (lf 140750642348100) (lf 14564384969) (lf 14564384969)) (lf 3244315))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 9371972912422530613306) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 140747018584078) (lf 140200551866527) (lf 140200551866527)) (lf 909411)) (node (node (lf 96216999387275) (lf 981879285692973100) (lf 96216999387275) (lf 96216999387275)) (node (lf 11745452195) (lf 1022401787338113038) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 140747555454998) (lf 15638012103) (lf 15638012103)) (lf 1859795)) (node (node (lf 118207768879251) (lf 116557159006292) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 1022424878693253158) (lf 3959873587) (lf 3959873587)) (node (lf 5704933445) (lf 1153022671488221232) (lf 5704933445) (lf 5704933445)) (lf 115457101795695841518534718)) (node (node (lf 12684796045) (lf 116559910174766) (lf 12684796045) (lf 12684796045)) (node (lf 66524279136309) (lf 6789122472035066576908) (lf 66524279136309) (lf 66524279136309)) (lf 8389353549) (lf 3211559))) (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 139652204838996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 7231952420594004721684) (lf 14161633475) (lf 14161633475)) (lf 1126029664382959786)) (node (node (lf 5435957261) (lf 963869285229969460) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 1022413882368851988) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 7010609509406131847194) (lf 14698504331) (lf 14698504331)) (lf 16980549813)) (node (node (lf 3825410071) (lf 819742001653530654) (lf 3825410071) (lf 3825410071)) (node (lf 31339638464533) (lf 1044959920468590648) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070630109332) (lf 1153024871048380472) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3383707)) (node (node (lf 52231030448159) (lf 819754096281436212) (lf 52231030448159) (lf 52231030448159)) (node (lf 34638576115739) (lf 7010609501709550452748) (lf 34638576115739) (lf 34638576115739)) (lf 17181638816) (lf 3359031)))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 126456051843126) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 6789095451536813932558) (lf 68723570860077) (lf 68723570860077)) (lf 9003056068993060733092)) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 2751782949) (lf 139654889193596) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167501956) (lf 693636811356061718) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 17248919785)) (node (node (lf 14161207443) (lf 13690830855) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 1022424877887946778) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1654926) (lf 882793493264105504) (lf 1654926) (lf 1654926)) (lf 16577781943)) (node (node (lf 50031738707987) (lf 9372080983420424912926) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424645268) (lf 1022424880303865918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 1153030368875036732) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 1319071) (lf 116560715481146) (lf 1319071) (lf 1319071)) (node (lf 34638576082975) (lf 7969822180245194080270) (lf 34638576082975) (lf 34638576082975)) (lf 15638257893)) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 15637749925) (lf 1135026961187274842) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 1153022669743390742) (lf 4899528773) (lf 4899528773)) (lf 2023669)) (node (node (lf 14295441557) (lf 17046683655) (lf 14295441557) (lf 14295441557)) (node (lf 1369121227842846736) (lf 1022435873407041568) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698586323) (lf 90166262366244) (lf 14698586323) (lf 14698586323)) (lf 8389500989)) (node (node (lf 120407194820747) (lf 9298113870836938735660) (lf 120407194820747) (lf 120407194820747)) (node (lf 100617327796375) (lf 6789041407241773760524) (lf 100617327796375) (lf 100617327796375)) (lf 977398781112287384) (lf 3211553))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 119860458373196) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551768223) (lf 6789095454835348815892) (lf 140200551768223) (lf 140200551768223)) (lf 811051)) (node (node (lf 96217938911371) (lf 837765197128482862) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550758539) (lf 1022418280012775438) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 7231844337501482516506) (lf 1663051) (lf 1663051)) (lf 2007157)) (node (node (lf 100615985488019) (lf 1144031962022789206) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 1022424879364341808) (lf 12550840499) (lf 12550840499)) (node (lf 48933972254741) (lf 855780692532379696) (lf 48933972254741) (lf 48933972254741)) (lf 140754603163838)) (node (node (lf 103364428988556) (lf 126455514972206) (lf 103364428988556) (lf 103364428988556)) (node (lf 94300641405253634983526424) (lf 6493992581253686394892) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 191323345420364) (lf 3375405))) (node (node (node (lf 1253509) (lf 3342697) (lf 1253509) (lf 1253509)) (node (lf 88859811084653856798556166) (lf 14362280022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 8560117993903508357140) (lf 55531042086981) (lf 55531042086981)) (lf 8389501005)) (node (node (lf 9731956877) (lf 837769595174993974) (lf 9731956877) (lf 9731956877)) (node (lf 130304007577765) (lf 1022424877485293588) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996941) (lf 855768596964950042) (lf 5167996941) (lf 5167996941)) (lf 1135041811574325428)) (node (node (lf 5972893717) (lf 116558836432926) (lf 5972893717) (lf 5972893717)) (node (lf 93091568007182266614972436) (lf 882808887701962812) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 8560145035292481929272) (lf 48934106587159) (lf 48934106587159)) (lf 3260681)) (node (node (lf 34636696870927) (lf 117659824472116) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 882782499087351820) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 811043) (lf 3211577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 918834387595395126) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685107381) (lf 693632414249074702) (lf 12685107381) (lf 12685107381)) (lf 108203214782563847118798918)) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 3288670245) (lf 981901275053113428) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 6936696430122569564182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15839592624)) (node (node (lf 1220629) (lf 14630469637) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 1022407286104293408) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513254010118275088) (lf 140748226543648) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 13872496543863466164280)) (node (node (lf 10671579283) (lf 819749698234925100) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680279) (lf 140754334236734) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108003719927611542) (lf 1153049060572987452) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391))) (node (node (node (lf 172037) (lf 3227993) (lf 172037) (lf 172037)) (node (lf 1335331) (lf 12483231802) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 7010609502809062080526) (lf 69823216672815) (lf 69823216672815)) (lf 15638241481)) (node (node (lf 7527046280383705464964) (lf 783720902088310828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 138001326563388) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 855766397941694486) (lf 5436416069) (lf 5436416069)) (lf 2007219)) (node (node (lf 47830836387863) (lf 1026932874152804428) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 1022418281489170468) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 828753597209968678) (lf 14430134467) (lf 14430134467)) (lf 1153060609606975676)) (node (node (lf 10805797005) (lf 98967723868206) (lf 10805797005) (lf 10805797005)) (node (lf 7010591510958326464662) (lf 666609716973174796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825607806998102042) (lf 3326241))) (node (node (node (lf 204805) (lf 3514795) (lf 204805) (lf 204805)) (node (lf 99517413531813) (lf 138552156323916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196232862) (lf 720657310548230164) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 2056429)) (node (node (lf 6420178585566483398790) (lf 95666438078510) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 1022425976594284558) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 7010555466210603302938) (lf 1679563) (lf 1679563)) (lf 8121131061)) (node (node (lf 6715326495144419672198) (lf 1035953267547095140) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 846777891659677752) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 140749300170800) (lf 119311307530389) (lf 119311307530389)) (lf 2105599)) (node (node (lf 18144022454287) (lf 9298113871936450363438) (lf 18144022454287) (lf 18144022454287)) (node (lf 101717107974297) (lf 6789194529629104635916) (lf 101717107974297) (lf 101717107974297)) (lf 69825364418591) (lf 3178801))) (node (node (node (lf 1384593) (lf 3539307) (lf 1384593) (lf 1384593)) (node (lf 100616656707747) (lf 126458467762266) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681115943859833552900) (lf 855765298430066708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2072813)) (node (node (lf 11879456909) (lf 954863185486839862) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 1044959918052671508) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 972862188216320026) (lf 5167947789) (lf 5167947789)) (lf 8121147479)) (node (node (lf 10268893333) (lf 126454441230366) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 124807186874428) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 882806688343162936) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 52228882882575) (lf 12080578612) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399648939) (lf 140746884366348) (lf 103916399648939) (lf 103916399648939)) (lf 1859747) (lf 3326265)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 9298140897932261146678) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 720654011073822734) (lf 12685058221) (lf 12685058221)) (lf 1108013067185963174)) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 9372081013107238862932) (lf 7046832169) (lf 7046832169)) (node (lf 14430052551) (lf 720658410059857942) (lf 14430052551) (lf 14430052551)) (lf 958515)) (node (node (lf 10182981059645083369476) (lf 15301910628) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855780697969082534) (lf 846764697520144416) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1513254010118275088) (lf 1153018272636338212) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1040507)) (node (node (lf 12550627475) (lf 116559775957036) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091763) (lf 124807723860036) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691760790363645214744) (lf 1153040264614051902) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293463))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 12013838499) (lf 9298113878533520130106) (lf 12013838499) (lf 12013838499)) (node (lf 105015911309471) (lf 1153025967741452302) (lf 105015911309471) (lf 105015911309471)) (lf 893027)) (node (node (lf 81604190059559036492267526) (lf 11543830572) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11745468587) (lf 1044959917515800588) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 882787995705966614) (lf 7047094345) (lf 7047094345)) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 1144026464464650316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 1044959919126413348) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 8560136018197622521894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14093884496544902529118)) (node (node (lf 12684845197) (lf 102266258800686) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651826838) (lf 675616915288408076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1126020317460381850) (lf 3260709))) (node (node (node (lf 335897) (lf 3457381) (lf 335897) (lf 335897)) (node (lf 6641602578041397330052) (lf 125358553464916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 1153011674492731412) (lf 13356277955) (lf 13356277955)) (lf 1859755)) (node (node (lf 3288473615) (lf 12080021511) (lf 3288473615) (lf 3288473615)) (node (lf 90673421238059478307651620) (lf 1022401787740766228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 828746999200677914) (lf 1663171) (lf 1663171)) (lf 7852564533)) (node (node (lf 7896026205551422750854) (lf 94568603549726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 882806688678707256) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 7010609525898806263864) (lf 134704738771093) (lf 134704738771093)) (lf 3260675)) (node (node (lf 34636831121431) (lf 9371972905825460846638) (lf 34636831121431) (lf 34636831121431)) (node (lf 833265998702641304) (lf 7231952416195958210572) (lf 833265998702641304) (lf 833265998702641304)) (lf 2097368) (lf 3309873))) (node (node (node (lf 1646761) (lf 3391859) (lf 1646761) (lf 1646761)) (node (lf 127005338427555) (lf 15301804132) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747322053) (lf 972858889278717972) (lf 117111747322053) (lf 117111747322053)) (lf 15906676941)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 1022424877619511318) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713499443340) (lf 6936804522011184791584) (lf 112713499443340) (lf 112713499443340)) (lf 8523800631)) (node (node (lf 10805780629) (lf 8043699237328807100446) (lf 10805780629) (lf 10805780629)) (node (lf 134702591025317) (lf 1130522266342981692) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 972878680890736696) (lf 119311441748167) (lf 119311441748167)) (lf 3326221)) (node (node (lf 86441664369572614550798350) (lf 9371927873127721943092) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227824150620029098) (lf 5903633721598635327502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 107598678076773038304280612) (lf 3473723))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 105014166282383) (lf 117659958689846) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 675618015739559950) (lf 1548349) (lf 1548349)) (lf 9003074085041039229124)) (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 8486322021408760414342) (lf 139653412798566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 6936669408524805292054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523735143)) (node (node (lf 12013707411) (lf 1144016568860000314) (lf 12013707411) (lf 12013707411)) (node (lf 26941189316623) (lf 1130491477735243802) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 1153024869437767712) (lf 13624729743) (lf 13624729743)) (lf 17114783959)) (node (node (lf 14564139161) (lf 9298122870339612098590) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424759956) (lf 140752723607612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 8560145037491505184828) (lf 118211661586583) (lf 118211661586583)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3260753) (lf 1597579) (lf 1597579)) (node (lf 1297054836638023696) (lf 1144014369366933558) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638576148527) (lf 1153018271159943182) (lf 34638576148527) (lf 34638576148527)) (lf 66527500738633)) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15637749927) (lf 9372081014206750490710) (lf 15637749927) (lf 15637749927)) (node (lf 15503909063) (lf 7010591492808599076886) (lf 15503909063) (lf 15503909063)) (lf 811059)) (node (node (lf 14295408787) (lf 16912539772) (lf 14295408787) (lf 14295408787)) (node (lf 11215841098488869093392) (lf 1022424878290599968) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 7010609514903689986084) (lf 5839151171) (lf 5839151171)) (lf 2056411)) (node (node (lf 102815008776339) (lf 11543707692) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 127558583386192) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 140750642462788) (lf 14564384921) (lf 14564384921)) (lf 3277083))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 9372080998813587701818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015642808479) (lf 7010438369321756573716) (lf 105015642808479) (lf 105015642808479)) (lf 909387)) (node (node (lf 96217938927759) (lf 1026915281966759980) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550791339) (lf 1022405085873045518) (lf 12550791339) (lf 12550791339)) (node (lf 14564270277) (lf 6789122479731647971354) (lf 14564270277) (lf 14564270277)) (lf 1859763)) (node (node (lf 100615985504407) (lf 1144030862511161428) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 124805710479398) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 7010609521500759752752) (lf 46734814781461) (lf 46734814781461)) (lf 141304358953151)) (node (node (lf 87971266199692) (lf 117659421818926) (lf 87971266199692) (lf 87971266199692)) (node (lf 66524279119913) (lf 7231844329804901122060) (lf 66524279119913) (lf 66524279119913)) (lf 8389304397) (lf 3227943))) (node (node (node (lf 1253511) (lf 3211625) (lf 1253511) (lf 1253511)) (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 828743700665794580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8389501029)) (node (node (lf 3288604689) (lf 981883683739484212) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 1022418280415428628) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 846761398649716762) (lf 1679437) (lf 1679437)) (lf 16443547861)) (node (node (lf 5972893719) (lf 102265185058846) (lf 5972893719) (lf 5972893719)) (node (lf 33538661720085) (lf 140749837197368) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098995421161226388) (lf 855785089639366712) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 17044242358287) (lf 102266661453876) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 1153024868095590412) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 827491) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3260741) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 12214796342) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810925) (lf 7010456380421731205134) (lf 68723570810925) (lf 68723570810925)) (lf 9003074083391570215076)) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 3288670247) (lf 9298140910026889052236) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 693636812295585814) (lf 1630279) (lf 1630279)) (lf 17248919729)) (node (node (lf 12013756563) (lf 13691314252) (lf 12013756563) (lf 12013756563)) (node (lf 97318524510375) (lf 124804905173018) (lf 97318524510375) (lf 97318524510375)) (node (lf 1622158) (lf 1153029267484344352) (lf 1622158) (lf 1622158)) (lf 16577650871)) (node (node (lf 10404368998033136959498) (lf 95669054717996) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1499191) (lf 124807321092158) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 140750105477180) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 117660227125306) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705583) (lf 828740403070435342) (lf 69823216705583) (lf 69823216705583)) (lf 128108608659625)) (node (node (lf 11611021453) (lf 95666437472263) (lf 11611021453) (lf 11611021453)) (node (lf 12416589993) (lf 9372081016405773746266) (lf 12416589993) (lf 12416589993)) (node (lf 5436416071) (lf 7010609507207108591638) (lf 5436416071) (lf 5436416071)) (lf 2056437)) (node (node (lf 14295670933) (lf 17046757502) (lf 14295670933) (lf 14295670933)) (node (lf 97318524526761) (lf 137999447474208) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916739) (lf 1153018272770555942) (lf 14295916739) (lf 14295916739)) (lf 14020088513050675347516)) (node (node (lf 120409073901723) (lf 8043744281021662281772) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 639588118269378572) (lf 105015642742935) (lf 105015642742935)) (lf 6376087635) (lf 3244321))) (node (node (node (lf 1368199) (lf 3244383) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 125358016593996) (lf 99517413499043) (lf 99517413499043)) (node (lf 860289795624386718) (lf 7010456383720266088468) (lf 860289795624386718) (lf 860289795624386718)) (lf 614443)) (node (node (lf 10671480971) (lf 11678031918) (lf 10671480971) (lf 10671480971)) (node (lf 6862972516324592599178) (lf 846754801915494414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 720660608143589402) (lf 6107537483) (lf 6107537483)) (lf 8389599349)) (node (node (lf 118208171532435) (lf 1026940570734198874) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 124806381568048) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 1153025970023153712) (lf 5704818709) (lf 5704818709)) (lf 140204511772862)) (node (node (lf 103364831641740) (lf 11677925422) (lf 103364831641740) (lf 103364831641740)) (node (lf 11511308765289750265880) (lf 6789140486433576091660) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 69825364451415) (lf 3457325))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 88859811120682653817520134) (lf 138552827412566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 1153022669609173012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8389500973)) (node (node (lf 10805715087) (lf 12214902838) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511117) (lf 1022425976996937748) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 7969849208440028119066) (lf 5436448837) (lf 5436448837)) (lf 2023543)) (node (node (lf 3825475609) (lf 117658348077086) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 1022424880169648188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1153025970560024632) (lf 52232775721031) (lf 52232775721031)) (lf 3293449)) (node (node (lf 52228882915343) (lf 119858847760436) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 1153029266142167052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1876195) (lf 3227961)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 855771900802187406) (lf 9298113876334496874550) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100906021045) (lf 6789122473134578204686) (lf 139100906021045) (lf 139100906021045)) (lf 108203214782563847118798886)) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 3825541157) (lf 9298140914424935563348) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504451858438) (lf 7010483406417541988374) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 17181802672)) (node (node (lf 10182836929063844724740) (lf 14630821978) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015240155279) (lf 1022408385615937568) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010118275088) (lf 6789149506826970382372) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 13872496543863466033208)) (node (node (lf 10671579275) (lf 102266124582956) (lf 10671579275) (lf 10671579275)) (node (lf 34638307581975) (lf 1022425980218163268) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 104459913527358) (lf 1777753) (lf 1777753)) (lf 3211543))) (node (node (node (lf 303109) (lf 3277145) (lf 303109) (lf 303109)) (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672799) (lf 846754801579950094) (lf 69823216672799) (lf 69823216672799)) (lf 15638241449)) (node (node (lf 1171471) (lf 810742499852582956) (lf 1171471) (lf 1171471)) (node (lf 3154485291) (lf 1022405085738827788) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 7969849206241004863510) (lf 5973286981) (lf 5973286981)) (lf 2056439)) (node (node (lf 47830836371475) (lf 1035940073407561804) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702673) (lf 846766896543399972) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 8560118003799113007142) (lf 14430134419) (lf 14430134419)) (lf 1153060609606910140)) (node (node (lf 12684894363) (lf 100067235512366) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651925158) (lf 6789077436038792790028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 137453652033738) (lf 3178789))) (node (node (node (lf 204817) (lf 3375461) (lf 204817) (lf 204817)) (node (lf 125905692598437) (lf 139651667968076) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019320927797406) (lf 1153009475469443092) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1941707)) (node (node (lf 1187857) (lf 1144009971790233646) (lf 1187857) (lf 1187857)) (node (lf 33538393350157) (lf 124804099866638) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1153018271965249562) (lf 13758980291) (lf 13758980291)) (lf 8389566565)) (node (node (lf 7895918115861830975622) (lf 125353252028516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 1022420481854636088) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1153040263674527792) (lf 117112149942421) (lf 117112149942421)) (lf 2105597)) (node (node (lf 34636831121435) (lf 963865985822670894) (lf 34636831121435) (lf 34636831121435)) (node (lf 833265998702641304) (lf 1153018271025725452) (lf 833265998702641304) (lf 833265998702641304)) (lf 1576312102422495262) (lf 3211569))) (node (node (node (lf 1646737) (lf 3285391) (lf 1646737) (lf 1646737)) (node (lf 100617059377319) (lf 14630715482) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289283) (lf 855765299369590804) (lf 117111747289283) (lf 117111747289283)) (lf 1941709)) (node (node (lf 11879587985) (lf 981884783251111990) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1022401787874983958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 140747823890458) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 10805780631) (lf 10604183582) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447589) (lf 138001326407740) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1153029269094957112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 52231030431767) (lf 138550545711156) (lf 52231030431767) (lf 52231030431767)) (node (lf 103916399648923) (lf 6789068429939049660430) (lf 103916399648923) (lf 103916399648923)) (lf 1876069) (lf 3359035)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1297054836638023696) (lf 8486529194683838267446) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091061) (lf 720654012013346830) (lf 16980091061) (lf 16980091061)) (lf 1108012517094375590)) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7046897705) (lf 8412697199984778100822) (lf 7046897705) (lf 7046897705)) (node (lf 15503794375) (lf 1153009475603660822) (lf 15503794375) (lf 15503794375)) (lf 974947)) (node (node (lf 10182981059645284720644) (lf 15301927012) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 792729753094504590) (lf 1022420480244023328) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728595) (lf 6936804524210208047140) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 14698111123) (lf 117659287601196) (lf 14698111123) (lf 14698111123)) (node (lf 101717107957911) (lf 1044959921273897028) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 140750239809598) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3326231))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 11476983971) (lf 9371900854828492554298) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866551) (lf 1153029266276384782) (lf 140200551866551) (lf 140200551866551)) (lf 1007725)) (node (node (lf 9961376916589078724614) (lf 918828890909671468) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611234467) (lf 140752723214348) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 1153029266813255702) (lf 7047159881) (lf 7047159881)) (lf 2056419)) (node (node (lf 84023517546404981246148614) (lf 963886877416013908) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 140752723410980) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1153024869840420902) (lf 1744981) (lf 1744981)) (lf 14093884496544902529086)) (node (node (lf 10805747853) (lf 8412553062806469427246) (lf 10805747853) (lf 10805747853)) (node (lf 9076653868811560468630) (lf 675616916227932172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1126020317460381850) (lf 3309861))) (node (node (node (lf 598041) (lf 3539301) (lf 598041) (lf 598041)) (node (lf 8412490009117514285188) (lf 126458065109076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 6789149498030877360148) (lf 13624713411) (lf 13624713411)) (lf 2056395)) (node (node (lf 5435957263) (lf 12080701492) (lf 5435957263) (lf 5435957263)) (node (lf 90673421238059478307651596) (lf 1022405086275698708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794251) (lf 828747000140202010) (lf 1794251) (lf 1794251)) (lf 7852433461)) (node (node (lf 1253401) (lf 95668115193886) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 1022424879901212728) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 846777890384609336) (lf 134704470204565) (lf 134704470204565)) (lf 3326211)) (node (node (lf 52229017165847) (lf 1135002771931463726) (lf 52229017165847) (lf 52229017165847)) (node (lf 101717040758936) (lf 828739302619283468) (lf 101717040758936) (lf 101717040758936)) (lf 1769632) (lf 3375413))) (node (node (node (lf 7379454317793767374980) (lf 3424627) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 127005875298467) (lf 138553766936676) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840344261) (lf 81370169344020) (lf 125907840344261) (lf 125907840344261)) (lf 15906676909)) (node (node (lf 1812111379) (lf 954865384510095418) (lf 1812111379) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 1022425977131155478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 7010591498306157215776) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798679)) (node (node (lf 12416393365) (lf 9298077834343338311710) (lf 12416393365) (lf 12416393365)) (node (lf 134702591025301) (lf 103360737558588) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1044936275599802424) (lf 119311441748119) (lf 119311441748119)) (lf 3162383)) (node (node (lf 88521357615255) (lf 102266795671606) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227824150620029082) (lf 6789077437138304417806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076771388835266596) (lf 3506491))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 87421577519247) (lf 119858981978166) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 1153003977508569102) (lf 33539064504365) (lf 33539064504365)) (lf 9003074085041039229092)) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 16912449656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 7010456384819777716246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927727)) (node (node (lf 10403111059) (lf 13690830853) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 846761398985261082) (lf 34637904994319) (lf 34637904994319)) (node (lf 1654982) (lf 855771896439357472) (lf 1654982) (lf 1654982)) (lf 17114783927)) (node (node (lf 1269787) (lf 9298140884738121613342) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 140750105829436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1153025970828460092) (lf 135804116066455) (lf 135804116066455)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 158331889188880) (lf 9372080996614564446262) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148511) (lf 6936804512115580141582) (lf 34638576148511) (lf 34638576148511)) (lf 13282128667113555558440)) (node (node (lf 9731940491) (lf 3473791) (lf 9731940491) (lf 9731940491)) (node (lf 11879653541) (lf 1026940569861783642) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 828744800177422358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 679987)) (node (node (lf 117110136283283) (lf 17046683653) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215841098488869093392) (lf 1022425977802244128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 1153024869706203172) (lf 6107586627) (lf 6107586627)) (lf 2056379)) (node (node (lf 120407194820755) (lf 138550008840236) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802102669463) (lf 1044959922616074328) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 17180639312) (lf 14564368585) (lf 14564368585)) (lf 3490079))) (node (node (node (lf 581639) (lf 3244381) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 116561923440716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833775) (lf 675621314274443284) (lf 140200551833775) (lf 140200551833775)) (lf 909355)) (node (node (lf 10671497359) (lf 810743599364210734) (lf 10671497359) (lf 10671497359)) (node (lf 11745452171) (lf 1022407284896333838) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 6936696432321592819738) (lf 15638012101) (lf 15638012101)) (lf 1728691)) (node (node (lf 118208171548823) (lf 1026938371710943318) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 846773493613166640) (lf 3959840787) (lf 3959840787)) (node (lf 5973385285) (lf 846773493277622320) (lf 5973385285) (lf 5973385285)) (lf 140754603163894)) (node (node (lf 103364831690900) (lf 119858445107246) (lf 103364831690900) (lf 103364831690900)) (node (lf 66524279119897) (lf 720652911562194956) (lf 66524279119897) (lf 66524279119897)) (lf 191321063718988) (lf 3309863))) (node (node (node (lf 1384583) (lf 3260777) (lf 1384583) (lf 1384583)) (node (lf 56628540203047) (lf 125358687682646) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 7969822183543728963604) (lf 1613893) (lf 1613893)) (lf 7315693645)) (node (node (lf 5436088337) (lf 1026919680013271092) (lf 5436088337) (lf 5436088337)) (node (lf 103915728511141) (lf 846758100450377748) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996997) (lf 1153024869035114522) (lf 5167996997) (lf 5167996997)) (lf 16443547829)) (node (node (lf 2214797333) (lf 837756400163045406) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 140754334187576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070629994644) (lf 7969849224932702535736) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211529)) (node (node (lf 34636696870935) (lf 112162266251316) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 855760901323079692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 843875) (lf 3473719)))) (node (node (node (node (lf 548875) (lf 3293509) (lf 548875) (lf 548875)) (node (lf 7010483411371519295630) (lf 138550679928886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1423205656064114740) (lf 7231817309306648477710) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 1892455)) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 3825541159) (lf 9371927886321861476428) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 1153006177068728342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 17248886961)) (node (node (lf 14161240211) (lf 14228168788) (lf 14161240211) (lf 14161240211)) (node (lf 97318524510351) (lf 137999044821018) (lf 97318524510351) (lf 97318524510351)) (node (lf 13557612686) (lf 140748226428960) (lf 13557612686) (lf 13557612686)) (lf 66527500640313)) (node (node (lf 10404369013426501148690) (lf 98967589650476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638441930791) (lf 138001460740158) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1153040264479834172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293461))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 1319065) (lf 119859250413626) (lf 1319065) (lf 1319065)) (node (lf 69823216705567) (lf 8560117990604973473806) (lf 69823216705567) (lf 69823216705567)) (lf 15638257865)) (node (node (lf 13758505101) (lf 10604290078) (lf 13758505101) (lf 13758505101)) (node (lf 15637815465) (lf 1135033558257041510) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 846759199626461206) (lf 5973286983) (lf 5973286983)) (lf 2007267)) (node (node (lf 7822230218758660702340) (lf 963882479369502796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526737) (lf 1044959918857977888) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 7010591501604692099110) (lf 14295916691) (lf 14295916691)) (lf 1153060609606975724)) (node (node (lf 8043618172539877081226) (lf 981879284820557868) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322647) (lf 6051198665889813790732) (lf 135802505322647) (lf 135802505322647)) (lf 6376087579) (lf 3277089))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 126457528238156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019321196298414) (lf 693635711844433940) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 109412288176133264657432618)) (node (node (lf 11745222795) (lf 954858787440328750) (lf 11745222795) (lf 11745222795)) (node (lf 1417261) (lf 1022420479036063758) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 720660609083113498) (lf 6107521091) (lf 6107521091)) (lf 8121131109)) (node (node (lf 118209782145171) (lf 119855693889626) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 140752723509296) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 1153029268558086192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17249067261)) (node (node (lf 1302559) (lf 138550143057966) (lf 1302559) (lf 1302559)) (node (lf 11511308765289616048152) (lf 738667311011233804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 52232909938719) (lf 3522861))) (node (node (node (lf 1646725) (lf 3391851) (lf 1646725) (lf 1646725)) (node (lf 88859811120685952419553286) (lf 139652339056726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 7010609506107596963860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005)) (node (node (lf 11879456911) (lf 918834388467810358) (lf 11879456911) (lf 11879456911)) (node (lf 130304007577741) (lf 124804502519828) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 855768597904474138) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079)) (node (node (lf 5972959257) (lf 119857371365406) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 891816086956720188) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 882806687403638840) (lf 52232775720983) (lf 52232775720983)) (lf 3326217)) (node (node (lf 52231030431771) (lf 125356405981236) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559979) (lf 76972122832908) (lf 105016045559979) (lf 105016045559979)) (lf 1892579) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 855771900802154638) (lf 963870383869182006) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12685107373) (lf 7010483402019495477262) (lf 12685107373) (lf 12685107373)) (lf 128108608413863)) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 7046766629) (lf 9298194957620464107604) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 7231844335302459260950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17181769904)) (node (node (lf 10182981044251920580612) (lf 14630469639) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015105904783) (lf 1022413883174158368) (lf 105015105904783) (lf 105015105904783)) (node (lf 184723389906960) (lf 6789194542823244169252) (lf 184723389906960) (lf 184723389906960)) (lf 113643491687329514818043960)) (node (node (lf 12550660251) (lf 9297996777246626889772) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855654) (lf 124807723745348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882133) (lf 140750239694910) (lf 66526426882133) (lf 66526426882133)) (lf 3227927))) (node (node (node (lf 565253) (lf 3293529) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 1153024868229808142) (lf 69823216607263) (lf 69823216607263)) (lf 1049465172316979368)) (node (node (lf 25840603766799) (lf 837764097616855084) (lf 25840603766799) (lf 25840603766799)) (node (lf 3959791659) (lf 846753702403866636) (lf 3959791659) (lf 3959791659)) (node (lf 7047028805) (lf 855766398881218582) (lf 7047028805) (lf 7047028805)) (lf 2023651)) (node (node (lf 47832447049751) (lf 112159112495180) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686313) (lf 1022420480512458788) (lf 11879686313) (lf 11879686313)) (node (lf 14698569923) (lf 1153022670817132582) (lf 14698569923) (lf 14698569923)) (lf 1139548161054703804)) (node (node (lf 10403094669) (lf 8412535048407959912494) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651925142) (lf 7010438364923710062604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 137453652033690) (lf 3195173))) (node (node (node (lf 335889) (lf 3391845) (lf 335889) (lf 335889)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 6493992585651732906004) (lf 1597507) (lf 1597507)) (lf 1941675)) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 33538124849165) (lf 140752723230734) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 6936804518712649908250) (lf 14698520779) (lf 14698520779)) (lf 8389566549)) (node (node (lf 7896026202252887867526) (lf 1144040758115811430) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 1130506872911527992) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771141) (lf 140749300285488) (lf 134704738771141) (lf 134704738771141)) (lf 3162371)) (node (node (lf 52229017165851) (lf 981880384332185646) (lf 52229017165851) (lf 52229017165851)) (node (lf 101717040857256) (lf 6936804511016068513804) (lf 101717040857256) (lf 101717040857256)) (lf 1576329145188302878) (lf 3244337))) (node (node (node (lf 1384601) (lf 3482023) (lf 1384601) (lf 1384601)) (node (lf 127005875314855) (lf 138553095848026) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 1153025968144105492) (lf 125907840311491) (lf 125907840311491)) (lf 1941677)) (node (node (lf 792721505079378060) (lf 1026920779524898870) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8707709976289488486564) (lf 1022405086409916438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 6789194540624220913696) (lf 130305886822541) (lf 130305886822541)) (lf 8523800679)) (node (node (lf 12416393367) (lf 138549069316126) (lf 12416393367) (lf 12416393367)) (node (lf 103916265447573) (lf 972880880249536572) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 101161378644024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 52231030431759) (lf 139650057355316) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015911276699) (lf 1153002877996924942) (lf 105015911276699) (lf 105015911276699)) (lf 57731139018789) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 1297054836638023696) (lf 1026920778652483638) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091053) (lf 1153009475066789902) (lf 16980091053) (lf 16980091053)) (lf 1908841)) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11342766245) (lf 9298140915524447191126) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 6789194535126662774806) (lf 127008023060679) (lf 127008023060679)) (lf 974931)) (node (node (lf 10268876947) (lf 15436128358) (lf 10268876947) (lf 10268876947)) (node (lf 855780697969082510) (lf 1130506871300915232) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5839167571) (lf 7010591500505180471332) (lf 5839167571) (lf 5839167571)) (lf 1007675)) (node (node (lf 12550627467) (lf 119858310889516) (lf 12550627467) (lf 12550627467)) (node (lf 105015777091751) (lf 140752723673156) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 8560181070686570725444) (lf 14564384981) (lf 14564384981)) (lf 3162395))) (node (node (node (lf 1613957) (lf 3490139) (lf 1613957) (lf 1613957)) (node (lf 8338730055520019054755) (lf 981886981401952314) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 78071634460686) (lf 105015911243935) (lf 105015911243935)) (lf 893003)) (node (node (lf 9961448974183116652550) (lf 954857687928700972) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550774955) (lf 1022398488803180558) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 140747555340310) (lf 13490512069) (lf 13490512069)) (lf 2056403)) (node (node (lf 84023517546408279848181766) (lf 1026937272199315540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 846767996055027750) (lf 3691421747) (lf 3691421747)) (node (lf 5973385299) (lf 7969822198936891752496) (lf 5973385299) (lf 5973385299)) (lf 14093884496544902398014)) (node (node (lf 12684894357) (lf 9297996778346138517550) (lf 12684894357) (lf 12684894357)) (node (lf 1515577) (lf 1153003977374351372) (lf 1515577) (lf 1515577)) (lf 6107603021) (lf 3326245))) (node (node (node (lf 598057) (lf 3359079) (lf 598057) (lf 598057)) (node (lf 8412526037914533249156) (lf 14228062292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 1153018271562596372) (lf 14161584323) (lf 14161584323)) (lf 2056363)) (node (node (lf 2214731789) (lf 918833288956182580) (lf 2214731789) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 1022407285298987028) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 8560117997202043240474) (lf 1663115) (lf 1663115)) (lf 16980549861)) (node (node (lf 1677910037) (lf 98966650126366) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286629) (lf 124806918438968) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070630109380) (lf 846777891324133432) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3416479)) (node (node (lf 34636831121423) (lf 9372080992216517935150) (lf 34636831121423) (lf 34636831121423)) (node (lf 101716906541208) (lf 828739303558807564) (lf 101716906541208) (lf 101716906541208)) (lf 17181638816) (lf 3424565))) (node (node (node (lf 1138699) (lf 3473779) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 139653278580836) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 140747421237268) (lf 125908377215173) (lf 125908377215173)) (lf 16980484301)) (node (node (lf 1812127763) (lf 963872583764852794) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 124804636737558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049612) (lf 828750297735561248) (lf 129756131049612) (lf 129756131049612)) (lf 7986798647)) (node (node (lf 14563877013) (lf 9371864810638310735902) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 1044938474623098940) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 140749837156408) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 88521357615247) (lf 837769594302578742) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150619963546) (lf 7010438366023221690382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 134705812644005) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p28029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325e025804d0779306660c8c9703ca332a3b1c7190ec53bfe6d888549df3179c34386ff1df13bf636a8efb85723bde2168ef69a53090c6944ef984ce185277bc689113f1c6444f4ef58daa1994396c7190e593bce15f82f88f9b21dc3e64e21807200fc2814dc1877e0e02697c2671a5d361615c8dc09b030994191830a8e9310f43a4489f8e5a388444f45f79b0a17dc6c047f58b9a1cea3b1c7630fe93bc628089088af715ec3644eef8e3e0ae421283e49dcb00e401e8ee49ddb00ec01e834b08260e22775c039007a0cc415d82f890fb222c28e887c9bd337a43544ecf9d9e0182772c2bf1dc934d6034806d0675345601e803f1a2a34d42fb8d309dd314ac2b24ee786a20ed2772c41705f9216e43b885a8efb0104447877d01793b8e3918727062a114a770c9651dbf10d44fe46138d0a184a76ec82510ea1eba3b4c8830ed201823d9c827043e200c3d94ead8a323ab4030495d92ba10b44b24edb8daa19942f28387070a090420285fb0e5a3b6642c888b11313b5e18882829dab20bc3c9c88f0f253ace0c08eb290f7225c43d86a89da73b4c4ca8409131d3b4e205840d13c91dae3b580609d7b087c75e87969da320c43c4c8910f11167625a859c9d9f3adc3b34ecd8f5a089a765c0fb02751dce0bc8152832306443b94ec9951610b44e747e591161f92763c6db1d8b222c43ec87d0d5120ce44188329d871ea4760c88f0ef93afe4198ebd91061eb275dca350852283a75cc8211d6f22443b94eb583063ace07a807c9d63013c28448b58816102445a4eaf815a0bea3b5c76b022e21d43c64ead8ed2220c41147b991061ee2755c18500f93aa633689a09d4f0adc20583e88fff0fa43ff85b28acf0ef41da810702ee05522b0c5610d62159a752c46108b6157a751c1971b77105c6dd4ea186b20d5c71e47ff8ffe20144204e9f8e3e10a473046e18e421b82416c88b10593a7640287fe9d371f9c430c87710c1389e38f84291c4d3a6638f8343084e0f9244fc89f0fea1cf638d873d0d420f9274bcde711253a5636286629d271bdc342873a9d23196436185ba9d1f11d40164e8d855a0f7a745c4d309f138fe263807c9b5f187c3484dad8e4e36b42008daf06ae0d6471f4ddf8e4e1ccc39a86b31bbd3a263d4879f911e1e7a743c7af1c37386c0304dad8e4e198416482cb1b593a163d687ed91061fb23f8c84f0fe13a0e29185769cdb167c7364e818c2e18da73fc6750d2121c6438864e9cfb19dc73dc4dd0cc539e63828746912b1c9c2db86c708051d7e3af88949cef0d4471747638ec6224c3964e75858a198a739c4d31ce303442854e6f890213e272ec1971cb939b6294858c9cd71acc36385629cd31c9c162844107f61aec3a64e658d063992733c5950ac5399605882fa9073228441c47418e361d02731c4a51b55398637d873e9cbf041c0ad4e5d8e4e0d4421d83fc9cb714b4297802c9cb31c9c221874c9caf031c19d4e55855e0cea2c8c70d02a20ef22c5c5910d72162a729c6890e361bec219873c9ca3137c26d802c9c9f1c6c37b86850e7939362f784a50e121872725c59f0bb938d62698e349c931d3c3a44e478bde17cc1414e4587b21cea436c76310da193a41fc64f1126228443647618ec220fa721c5a900f9390644b883a9c7f138c270802c9c7b136426a802c9bc7378c41d4e3b8d92025c231810f005938e62f885f3005938de33f87349c6b1a0c7004e338e361cf2718c2c5063d38be3868151076d38b6710889e9c571b1c2c94e2981620bf2713c34307c91cee38d873a8dc31b843974e25830a0f7a711c8391c43228444947d190ee1f4270fc101025d38761e680610fde386e43a876a9c3300f414f823704bd0e2e1d083d487030e04359838a9c2f01341508311050138563c4819191221eaa0c7c1910016063a709c34b07f538460a9870d02a9383e1a483b69b571c2c6d54e0d807605f403e4df78c2e130c6fb4e0b8bde198a704c23704ba096c37383849c0f08dc12e47f788161fda702cb27095a2ca2701c4bf09f1380639382bf0cc537fe26986628003003c000854d08d937de0268df69bfb0134151807c9bf70a641e44df989ae198a6fbc2850056129a6fac04f098601f26f9c1bd03820e223dbc8910f6d37be0268dee9be30a7c0268237050937be142801900f937b600780050002018424787651027223c4094deb8c76190435483e51bd321f444587f89b9714ac0d5c7251b95069e0d381ab0059379e45087f49bcb1c6c1a186fb07da371c39e4de38ebe228a6f0c151043136fe2f286db0cd236fa6efc65707f537760a8858c9bb70d2c1c446058bda18126ecc70d0d91375e19182dc9bab1c9426b85ba9ba704b40e34dd183120fb26e7c4770059373639285311b9713742da45bd8e4a16f26e4c5ed090218326e1c6d90cda10343964dbd8e3637223fbc71b1b861d8c4498dbd0fee1d7c4518dc98e7e1d0434c86390e5936f61f3869b1b79371e4518dc5912e1fda6e1c71b0fea227c1f386a10e7d37061a083e49b7f090c2fe4dbd87d219043964dbb857e0ffa6dcc77d111e207a6dbc35108a916f626e85310b7921be38d8689056a1cf41ecc64f1146225c43743d787b201dc1eb4db58d9a19ac3964db386860faa6d8c8a1113d36be2dd86c7080136b62dd85370a7200b26d5c5ef04fe18726d4c7070e99) (q (ReplayFast.packedGroup 6 0x1d2638387489f571ba43644f9f90821d8474e88a91f3d3ea638484a50c313e9e12186db0bf53e9621a88669f4719341f64fa1886e1cfa7cfc42f0e821cfc32386a107d93e7621b8f9c90f3102443c4f9d8d121d027cdc6f11d893e6621582b911053e5e15d82fa9f2b0aec3314f9381be02927c8c18907d53e3e220874c9f1b09641c44f8b8826384a7c4c4131ef93da60968f689f0f39443314ea78dce3a9a7c2c259070115de09b85970aed3e0e0b981529f0309643034f7f8e12186a74dce9b072d3df61a583fc9ef70b2c1ff4f798ece224a743ce8704393dde3b487809eeb05e40ac4e3b86ce1f8435447458e8a38ec7004f73834611427b8c6430e753dbe374812d0ac53db62b185610dca12127b5c5290ac53da637483849ecf06041ee4f6588ea157a7b1c34b07093c7620b8f1c9ec305d40a94f2d8a3e3cb27afc2590cfa18326d6c1a31b593d7626b8f409eb70adc1a083ea9eb3107c39b4f5787e211427aac401058a11527a9c2bf1c253d461648f4f8596396a7a6c12d0ac13d2e12682f69e93135c2da4f47894a141a7a2c45f09053d0e38187469e831a0c05884fe9e7f20144114f3d8c3e123430c4f3b8c3e3ce62ca87109e6f38b43964e8f825a0d3474785649e6b14a42af4f33854a0a02798c1071c213cbe236881100c13cb62cb85749e5719e436f872e88fb19ec23e86049e5321ec4514f27877e0e0a792c08f01a53c8e3af88869e43041c0bb81529e3f1b3c31087129e3b0afc2004f1b8826100278ac2ad07a93b6e3b287c704d13b5e14887689d970b141fd4eb38eca1f6c1954ea784b20e0a737c4810abd398601280d29c931a9c3bf4e29827a1e4c3ad4e098dca18126f5c4d30cf639ba6f2c4d30a0d377633d86e5090218126e8c67f0e5d36ce60f81db180d36161538262914314c42da489785720fb209ac45b094d04ce09981350eae1d6a448c5970e21223e38c8eda8fff1c7c3ff488b80923c522b3cc970acd222601e8e088c7b18f46f548838e3e3742440c4291bc921fe3868ddc8e931c8c3a448798e3e361243bc0431d95184e2f3861290eb013476b4873855a3aca438c71f1d4d0e2e0bb838a90d71a0c71448698e463922433c71b1cc117e62f285f8822b00cc08a4247806a091a124c0350491091601a824488e700dc239446f806e11ba236c03708d911c601b8470814300c405040a38062028a04ec0310139027e018809e814b00c4052413d808604f209dc043027505060218140827f010c09f4139808604e208cc033023102ee02080ba817f010405f40bd808202f2060c041018109ae022826a84db01141364269808a09a2138c04504e10476019811c84df0114137411b8066046a08bc033022d217e38f8db28923011c2484493808e124a247c047091d125e0238496892b011c24a473f8e361cfa30ac5e70c29215e44b88568ecf22843b348539142217a415c8a110551f8e45087e28eb321d43ac480d90ea20323ddc8750f751dde43a8776904b21d443347d990ea1f623c1c8750f05206643a8824902f21d440c480b9106202a3e2c8830f891e5e44187968f17220c3c548059106205a3f0c8050fc11f3e40287ce8f4f214c3d3485990ee21c2428c88b11111f7e44587de9053222c414484f91162162401c80310a1212640188489023200c408484b900621aa413c803104d2076401881c908b213c43447db909e1f6a3e3c84f0f8d1ef642787bc8d4f2244353483b91222112404c89110111e8644887a08eaf223c3ab47c1911e212a3b7c88f0f811aa644086a88edb21fc354476790f21aa2327c8730c9d01863b780608ecb1db4030475d8ece01823adc76500c1004e3ae80128eb31d6c00946a78eb2004a1f4c2410bf90f9e2e8842f03120f9c353871b07d2193435086470e86228c44b883b0b650f9638f83e487db1c7c1f643e78e3e0f9a1f5c71f07d536d638c8db48e871c6c3a145b38e3a16ca2fdc5e50bf517f62f285fc8ee7012c3b94f198cea1a52710c6751c4136ee3938dba9d471c9c7514e798e4639e2708c04b1c21387e01d8e1e9cbf012c72f4e378e4238da709c7271c25381e14f8e069bef0a946fb4281809a0a02141c04d05050a160268284850f013414344a7809e129a3a5c7230e951d1e39187468e9b1c8c3a64da98e4636a212ec03d04b916e639285b88b6f1c942db44038e4e100a2dac7250b6916ee39285ba8e671c84399423f8be608fa232c5f108c918762f7861c82ab012c0aa41578096055a0adc04b02b50566025815881a7012406940b3807202ca097c03b025d054e02581528c0f17b4303460b8bda182a30dc5ef0c3518662f7861884b700f412d4263807a098a12fc03d04bd098601e8260890b00fc2424483807e120a244c03f0911121e01f8486891700fc24543fb8e4e0fea1fec72707f90ffe39383fe88031c9c2004dc38e32370a304c5ed0c1118362f6860c8e6f1c8439b47358e421cd2398c7210e611cbe390872e9e0f1c647834eeb8cee3baa748c7251d21391e0268e4697a30b541688bd08eaf1d5c0094f179046146a78ac0d30122024e04986629e27129c2f884610d913c46299853500593c3e32d8659013238e2786c1cd038e02240594f0b8cd2090c16d4f0986a210ec2c84f078e3a1c6c5564f05809e162a781c2bf082e06cc17d4f01819a0262665c4d30a15) (ReplayFast.packedGroup 6 0x2ccc51b8a111dc3109c4bc4b339dc210a4217896095d32ba45998b5506ca2b9287dc0d915a943e617e8ff505f53d6634086af1eb143de0af90e781f604e25d2d0e7173a12cc5d24fd586ca3f5287ac78d022d43ce07590f1810e034a877c03d00720bf2875c65b0d8a17b42f986af05f60bdc86490eaa1db020c04e4ff58bda17cc7fa50eb870a097a574d0eb15d20d7c56f50eb86c20d8c59b4feb87ae3fac1ee50e9806e00d459c50e7897612dc5cb50e58ed21d743ba90138f12404a871c033006e2baa870c379219d2b2602280411591437e039807107bd437603c807b07bd3b5609d8ed50b3506460c8821ea1b717b42f782b10c6e01e41ef50cf8bda17cc86750d982c204ea86bc4c90c6d4356063850aa1a31adc36290d0a1a717b42f982ab04bd0c9e1828326a19300ec8644b6396762bcc1b18b62a1a3053c1dc50cf8552097a866cb1916260d8c56e50cb85620f52864c103011238e2863c74f0e8d4316211874ca1871b7c39b41a1834206740164f818dce3e02740c4c31d0143063b287f11bf542fe33e8604a17b05e42c081569d030a9474050bb88b6121a85cc80d106942de0bc8581216b13042d550b389ba142a858c5850b0e1b22857c7ad044942b615182849c3f05cc70f50ab846e096a854c3510e160eda853c35705920fea799c61d1e661862852c60d05561812851c6570c6a1a4a850c67b08ee183284fc0ed1e49427626b85b8a13711d427c50998a4616ca84bc43d1b510606158818107bd417e82f88849e4f19943108f268f4b1e0c3d24fab8a523eaa84acf370e75424e0ba8154a1230cfc3808766a11f129438485888feb1be43fa4ecd8ed23b32846c5ef1bfd422e23385f89ffb0af41608ffca1133a744558e329b931b946e45087835a16da842c4dd0a0d420e153833aa10305442c5507f81c20c9404e8eb70fa941f6719864707c915063ef88511d8a0da42a08714a0f70d441fd50798c561a427ebcfd71c6541de1558262a0eb131c2455073867e1d9a838c4c7090941be1a486c8a0db0adc1f2506b846e0a027a7c6c720923d3c200506989ae13842424f27914e229442d88510bf61c4c1208f26a0cf096433e82f690af215c4435065869e048c1c2506385fe0bec12682c1005941862958f6ea0bf36c439d505d8db2102439643e988ce0fa27c0c67d1f01416e0aa844902ad416610183a90ee5050e013802102863f8282bc10b02121b2282ac48f20a720743c25051858609ec18d504f804e008c076820102ea034c13c8152a09b40dc3ad504b82f216040aa45038a06195427d451581ce1452824c35705921002823c115208b0f243f8878ea08712ac22c8117204611b2820c61104d540fe011802b090a02cc372903d849e40ee33e86069e2f039c78b5039890e120c33d8dfea06f1e4c3b7813904d2073c18080d2a06b00c4071875aa067195c33084fea06306040768e3ea05f0de4097502d8ce218da80dc6e70c191e7640e879c864f1d943ed83268f6b406c3da502ba046045a814c52b204f06642db50258d561ae42b1502390221e423bec0850ef938ae38681511c561642810c70b04fe186a1ddc6e30e6d0ece1dd86bb0765407e2a885570d91407626984fe8edb21843b6501b8ede09aa7f4c0eb1fd140663008486821b0434364501781f6045a80ac5ff04bd1de602e805900be09143de878f0ef2404e08a800b013940461d3839d0d91403e7dc8116a01b03f408b500b90ee40263ca8789022d401e005809ea00b0924801c26d0ede1ed2800c7bd0f1d1e8e04087a29fff3adc3bf4fc1822a3f0409d4ffd869e00b205fc081017d1e8e05e8ffd0efd1e5e07f818d02761e5c3d14ffd9d6e027a7fdc18d0f3e1dc239ec6c50d6e0ee2352c71f0d3a21643fd88a70e791a7634e86a51ff338cc7fbcdc707c93fd6153825e9fe71ba4096838507123fc6154825c9c7f00fc71f4fef8e4e1c847f6ced313ea269c2038a349fd3021c0594fe589a63d027e4c8510e250816269850b0cea141c102869305623f2427f80eb1bea06042ee4fcf8ece22127e3ced90bf11a8635083e4840b134c28586751f8e08147f24fcd82fa0ddc1ef4517810a02f2288c51100b2145a7e3c4d30cea17bc2f68fe90d6e17bc2f9867509a63f2434982ad1f9e3f1c0248fcb019a08342838fe1026a3f327e3c6750d263f3c2f786b709a614247018fc69f9f37942698fcf0a153fae0be83889f9f1adc35e85ef09a603bc18a8fcf01a604d404384fc9fd30ac431b84c709f13f9e2a481169fcb03bc18a8ee311151ece1d081588a2b1ecc28a4fe38cda1b5c3964205840a1772401c8030f393f86788858c9fbf1aec7eec6c70b193f6e088802c9fa313e409ac4bf02693f3e156804f09a63f24250849b00fa05dc2c686b10d8e1b0c2948fcf1fa2121c27e4fd98dee393c78f8fd790a222927eac23504893f4e174825c9fa3198c28582e51f953f3e02785ed0c0e198c36482390a1602447884fcd816213f27e5c31501de0cea7e4c03f007213f27e3c5f10d86129c285820d0b193a5639382c51d2a10026ecc72706a237627dbc3511f6d3f160ba81589f8709f430e4fc18f121e527dfc6890e853ef63ef83689f770b147c545778a3e15da7dcc7770f193ede21c82c508053ed6377873e9f6709fc1de4fb1820e05527d7c33f07313eb615f841707f5))) (q (q (ReplayFast.packedGroup 6 0x3c241518282a43705e40aa4fb38e163eca8f7d1ef0b69118e231853aa43306b444ac8950cc216e290bd20d00f6131c12d860686fb13c41be52158e3a148443d521387ba0e1a908c1972415483e06882149b9f09446e7520d8c1a429412d520b86a210ec2015209858a10fc20147e78cee1a52185c267072e0c2c3e887e69b031a4c6c0861a9e970af47a5520782ee0552902c27f0e1640841da861f077e1c4a901c10102a94806058822b039147fe1618279047d47f633286d50bf521ae33b80b110d613fc1268e3ca3f714dc0d085b70b7214e4271802ca3f309f411f45378a6e47de27085b4a3eb135c05886830a0147ce01e806d007601ac1ee83809fd73fac1c151f1849a08fa8f7c6c30cc547b622a844f23d7065c8f4c34b1e390fa605890330a060fa443551e78246071a8f2d1e50d8e16d28f2c5b90b6a1ac429b8383049a06828f1c72d1d2e3a628f0c677057e0bda74dc2671d36188477c51df85760cc433b831b1c320bda8dcc66508121b641a08ef51e6e224c32391b8a3bb0aec8edc6770cc51ffe2e881890e821cfc32386450d3e1ffa716c72d1c5a3e928eccdc31c5a3e728ebc67709ba38028eac5311e91474e1a88400913b370c78587cf11393cde79b8e32a3a3417474b8878a0db0d04203906ca39f0f0c37a87128267010c099516586a245928e0c5ef1f0d450638d91c0a15f077c857510f852a443a89ac16122810df6071913482fb05f41be50eb8ca243aa70ac1671c29411e0b490469e27013c78950898df64222850c41b2141439e07f90e6a2df03748b751898dde46220a1c06b02851a76321869c8aef1c042bb4889853e22228e1c3432385123e257848e85c305a417051cd81ba145a893c0dd224d028606e80a09fab0a2c7ea51cb82ce045a818c2b12061410614890409e3f1bc478f51b582f246d22aec2ab0ab9097e155825e877710741dd50158556405289dc173227544a62639128a2c30a948b051c98e0a3e3a87cc65121f140be0be902ea0b3042482c50798ce241e27e1c70b1f8502fe06b80be9fa70a9c7e947b382ee1eca43bc15f10ed184e37b861290eb0a8443a46e18eaa1b82835c29f20d542ee25f90ba889311246d451c78e061d327afc6e71ebd381e01e8e06a38b034419050898852422471351c3856e10a41f251c18bce0f6472751bf83b2077461651bd887a41ea8d3c34f234d3a8671e8ea103361002768c16b1da146ee1988f96a373379c1f2447d8c6611f2850c6e704b221ac85082c1057a00b41a78123071118e631c86411ff13aae1568eaaa36f0a9c12d51b58b06055a8d9c4b901d21d6a305c6e50c15459621c8f1d0675157626391648aab15542ae86c8891f15b424751b18d2646be32a850a84bf180412f4fe781fa05ac7f351ad8cee1a4a004c03710161da4004846ca35703bc79247b18f7a1ec200fc01f09091f663ec87ae812f025c04a8662a3531b948bf51a7869a00b28d2c02b04b9468e26986750cc54686259854709da42e4236519f869a0d3c728519d9e3a38048cdc19f033638e28ccc67509a6332c8cbd113232b03bc44550af81b242ba370c6730dc1464e21d8f88a18719e48615191849e08fa27dc4fb09fe19ec85d4ecb86a23b2a8c7c5f10bda121a8c6c7a71151462e33a82af1c7e13e28c4c6cd2129461e15c8880a01303ec804513d896644f280bc15f202d44d689a9132a30b05dc1d08152a30714346659150a303120c8a8845d0a0d45fe3388606a2fb186c253410d821e04328bdc4f122f302048bc4dc98cf637228bcc0d7013d45de33d8606a2eb11648a551738b5e17523bec77d0f5106460c8809ea2e3130403e516f83d602f28b6c81d00c10bfe08a878f0fe20f3a17ac2f50cae0bfa8b5c5690b551e763ce8492a2d31e6440b848ea2cf060c88e51658c0218da85cd0b90b35458e249911908e136e66dc8518a2c3185c142515f830a0f728aec185226d456e2638486a2b3130c25350bf84b642fc12f5157898a16aa8aac18522a713242d544578052115c0aa8569091d454622d84bf0905453e041809ea29b1c143a65135904620844028eb7226a452e256848ea1cf05840e88ebd02751e8e06b84f30f4540260af900921cd45260fe8fb0a28f415c0aa514587520ebc36451438f56089a8a0c0fb1c2944fe103911ea27b11642b9848ea2770404106815487370e8c1cd86c89d830aac6fa47858f0a3b0441387a90a26017410f51398a5616da89bc2b107bd44d6007809e86f7005400e807c86df0dec1b786c8a26712b428950139d6e404a898c4f3013d44be22e8484a25b0ac431b437d825e0dc41be86c8a257059c806408d8116023433151298c021212893c1e10179449607380dd182940662639018a2470c2405d50ab853e42aa70bc3ad1c2d1dae019876aa243082c79240a1810213bc050511f82f23ec288ec03901e201f288dc4ab08b2123c23691199012205288bc6cd0e5944563388690a2270c3c331504381fa153482142e181fa0d8c08a42d985b219041704ebf843e3afc2cd51118bfe3862887c7f1079144360b080ff03a23af409c510b81fa05ac2a48ed1822e3b442cd5109820e1dca883c28b046a0922882c2b10552181a805c15f01f607a48054e15843e385408b5103806e12d470d5101810a02ea87fc08f1c7143e632d90f8a1fb012c026873c9667) (ReplayFast.packedGroup 6 0x167c7b747619d3a22ac3fe87610a4617343a192fb8c8a16ca97cc41b134d2f666b284f117b115de9778577080a2984979c6f50d9a0baa2b5c6d30ad51ed611a87b504914bc629492f0a5df4bbc369857725e54bde33992f58eaa1a52979c41d0dc227a2978c59f211d4bbe37092ee848f1f1c3de826b1e3e091a977c56b083a15dc4f452ab8e2a18e60898e668ad7101437a842906864ab495588510fca1f7c2bb83c3239e0da438a839901f612f42b58ed08aef15dc20286d10c721bd41a18429255a148453b851d035515de20e86d1080a10a437a8343255a15dc290851f13da37344f54e27894a164a31cc6f505d70d0c21486390e5a389c93c42e385c60bac331476d8bce1db477c449f8c5e1c2424f8618a30f1a248c34223886a088a055c0ab032a0722976c0ab09b213fa974c67b1c7a4ba401644e38dea0f0c19f84e2a5d705cc0ab52e988ee13e27d7c3c31f5d4b9e15f833aa45719c4373922a9d333a6483652e589ae4ae62da86b90e8d3a6693387f88a730f0c38f85390c8218ec95c8e98a5c719cc39a4e7b8e4a39ea93cc6391e6d389e44986471bce389a3f1c72708021b148d1464d8b9e1932271c7e32445088e11185d3105a138a29cc7190da20f0c204905d23c62264325927882b7056c72f8538a5c31f7c1b352678dea0f0c933528780ea4a1a232c4a108c93ef67de8898a5b710cc9584577878610a41a186ef0e3e4aac34e92788447174c2bb42218442015411148838e324b6a29fc53f1d8906660cc8882a5bf0aec83352bf856e102c95f8e9707c94b761ac83fc9bbf10646ef48838e12129484791090b2521062e8864d884e0d0c38f8521031221042d9864d0c9237a444152db9b8641ce83988929083109c1a1818910813d66368851f1eb14b663858618a5af10dc71952d5885e41b2969c3410dde3fe6216868905723fe239bc4190e6d4b467388661063d4b3e6f38854a4bf062438f8f9910821fe492f85b28e631b8c20e8730a59b034410b52cb8d124622964c6710c094b1e6d88de720f94b1633b82faa58718847d34ef788160adc3368ef6a58310b495850c186820ae41f54f3d853243022bac6f30b2e147c41688510aea3cf444852bf88163f8a7bcc3411ef24172931c1c7039a02240d7486786a6498a271c8a510cd138633084e109c643bc016474f8ce61d3c39752bd84820d9a915d24d24551cde95e86b30e6d373e0d18dcea57b4af43588736a57b068c20086610b754aee01e803b07114ae693c87f8a40705cc90152b7894a1c2479952b588061aec3a647378ce61cda959c62b1f5137862228de0a0eb41d434852ad8e364ab2958c6891c654abe385861a9c1f111470752ab8ff24aaa956c69d0d523b1474e92ab914a41f292cce4f24b2228a34ec64b0d394aa62098ecaa327065c8c952a785420cea8ccd1991e314a962a08898a547106439a52a19b2230dc0f98cb0a53f18ac3494e598e0a3962928d29d24a2332a732c41b1cc94a7633a901c89fb134c27e4e6586620aec73250738dea41ca7cac34902520f4c1c24f598de63f3c44846818d023d647ca448b898a122a926c03f007a1832915d22b24994a6e076888a9d47110c751444b88961d326eac1f31905319e8848c668a7314e46ea52998e22151c2fc5297829e14d408852958c5640827cdc5e71f354a4e04d81c8a52318ac7c0528f8d7e1b0c8d1528d8f16208a945c19708a94a260bb8e8ca50f01cc31b5285832e3e22941c1990b713c6e1a58f1a835b06b490552818976144a93fc43f07fd49f6026804f0c391ec63d88248a4f7061c93252798dea0cfc2a0527781a2143293ac1a323d13ae675c8512a4e704d42834dad882636b2933c33f24cd3b0e761821e8323020c06f8190a4e3208c405846ea4bb179c92e51ff86a647fa2dcc4dd0b7111f6373847ca4df119c04d8502a4db1c2c6c0526b8cd217e2934c41b016240cc73252678da21f7c42883690a921c52932c1510425498e1aa802c91231b4444851ef89ba47ec16191eea4471b4491152598da249625eec4870a050eee33f83ba91231bcc4484bdb97ba13b45ed41a7a13a14dc0d352618332427292fc6491d89497637e8ec4a4b709941df83b4a4b3179c3789214a3e30d348f85257820604ba420c71f107a21047628e9d0c960fb22a0c6d10a81495626284829e2f1da478b523d815207226b8c41b045e04a491e4c639ae2318a8f8c2bd23e1494e32a866105f936a60d781030399111e2238da8a4a302bc05580d2a49b406c9268606a49f3d7c7c0924d898e120a925c029035d043608681ae9f1b1b9c7c652498caa1a4a6fcc6751bf1491e0bb9136a48b01dc038833aa48703cc0595241836e0bf291fc2ad067546fe08391849ae315242a68d7098cf46fc91f4c6398c6151c633523f9a0232440f98c14a37f46fc65481e117f948f605881cca477331468081e919213d4e2088f52a47301cc03883dca46f35040ee8c9ea46b0b141ff4dcf8b6e16e43638661080113de3738dce89eb13d427b8662817f3ffc05f47e387321f8c44252338ece2152918c2ad07b948be1288382a45b07340798f0c9b9f19ec3028dcf0c0d48ae128802c9d9710e47655217a41a485c241522988ba120a7aacf5507f9489e0309225904e144a911c6f30b2e1c52910c61f243f0904303521d82fe04ba717c3511c5e)) (q (ReplayFast.packedGroup 6 0x14841e18b65048638ea2d6c18b083e10744fb8e99135115ae33b83310d29136607d8fc0831713640c5453f8e12389a0c5c6f503164b6c29f856b0b5a4bcc98184090b82267c4e389ed1cca199e2e28a4a8b5b15ac29f86d108521bd40c592db1c9e3a7c53b8a83139e21042e685ad12ed15ae29f86d1031610a437a8e330c8e15aa29fc53f03163a7c1f087fb0cce4bcc9818ed31336267c2e687fd1339199e3fd818b1d3e10a437a92db1c9e199c37a818b1d3e10a496d8e4f14ee2a0c4e785cd131216b62d68a6c8ff7062c21486f51c66191c3fd86cd0ad51fee6e58a608ccf2a5c54a89d30b9a174454889810b5b129493b454390ae199a29fc4290316393c2a1853e8ad716e426e818710f9150e36686cf0da62a0c53e929113e914fe0c584290dea4b6c2b5853f0a8624444878a5b14c2270c8dc86771fca0cc44f48a471e96170c8fd8a588a8710a437a818b1c66190c96d8e9f0ad60d0c38f8dcb1fca150c3fd87f910b63b142d68677138e29c452582bb06620bdc34982411d39150e214818b1c9e1bd471986770c8e4b6c2b5834320fa0fb40c3854314ee246453989c708120aec19889ed05ee0bec3498dd3055618bc117911c8a7f10a437a818b25b6393c29f8a5d138618ac302c331235914fe21486f5031638cc321864725b6393c74f83430e3e372c29f854307da1fe42d68ec48a87062c2d78e9e8a7f19f453989c706624a7a27bc33125bd062e0c584d98ad6091e33987550e69088e35881aa831715ac37a834307c2062c9799303048e3b4c26c899b0b8217144cf899923aa49844ce822312b5136636688a510a21c7c0968605134213644cf85c3133212046ee8f3b0ac1136609686e9117222ec36688a510a214ac83085650b2a131423c8715077e0e042d4825704a201f40d082311ba5091e123818b0d9a229c42d856b09b2247427b85c30b82291c4178a5a89ef247436688a710b615ac27b8a7114b219942e283e9149513de7ae853f077e247436688a710b622942b586f506861c7c6e08a4d148e17943328ec50a86147c2fe8a49048213dc1c04dc18e4a1b341a186f5114a229c38f866b0b8a24444878a5b0bca3b1428e867725c247bc4e1453f923a1b3445288510fca10a437a83430e3e0e5c38a826523e237045268a470bca14fa6e0c5c51222243c8fd491d8d9a229442886f50dce19f47c0924d0c3e1c4c1df891d1b82170c2e089112142291a48ec56b12393706373867d249a296448c85c52142292a48ecea70d8e47dc7a4924e89b3091c0c592f3081227a42e085c513da3d744f3424783161b344518dc5114a15ac21486f506861c7c12384d90b8624740968605149a02c40e5818707da192c3fe8ec50a46299a48ec6cd0b86091c9798409114e216c2b589ef13ce20be33283e889b3062c12386cd114a21442b586f506861c7c26c86e9025a1814538891b123a14ac83085650b2a131438a9069077e4792302c6cd0cca370226cc18b048e4bcc20488a70ad61ce41f0838d13de27b42f286650a564b844d991df204e1142123d2f308121b3445288510ad61bd4372867d249a091c1df882f11ba18142e189e71b9212040589309049e140426c8e5a8c0b15ac37a92f30812091c1df8605105f04b47c246059b9627b227bc5bd114206dc92942478dca19f492686cd114a214438a87130b2a187c7c086071bba181446e824f13ce11e42e189ed0a5606842b192ab0b75062e123882f031648bc4528851114615ac21486f50686248c4928a6d14c2148c2e688910da2210490a85bf0732187c4bb85e514a6061c1158a7d038e02ac09184f69f33116c242482f848e062c91788a30ad610a41a18a6d0a4617341cc81870312374c1158976873337147208fa2848f0e341eb818b245e229437a83430e3e29b44fa85230b9a0f0c3698b611d89062e0c5922f06861bd421488a314c21b4492c9215150617949598a7c831715a4917853d03161ff44fa418b9146371445288510fca1f7c21486f506860f0c369906d239e0e641cb8715097a0a440b2859b106e20bc41887930f12405c1b58247230e3e640c5813aa45f29dc98588a51b9621442b586f506861c7c491892514da298436892230a3e088c1df83c31d8a25dc4fa85e523f6409c53e834d0d6248ba985cdcd14ed41fe16a907ea5570494270521f8dca487c29586e50fbe2144955836a9b831ba409685e5114e229442d88511d8a14747b785650b2a119c6e0508b8d2613e430f908aa3eb12048fa53098dca3774240861f1e72157a6e0c5fd0e2a09046e04ed582ca3b52721c6e50aca158c23f8e42a60f158c2b285a709093e8e7d185b2a60b08dc12f498988523a7c72785cd0ba226149788988a5c34b8426585b4a607102c97952e18e3e1a2415c88588e671b8c39944078d9e0d0c1e1824320da101c97087f891031b4c8e7486f899a21ba43ec42906861c7c1f688810b6a1fe4321887ca60308bc26e8dcd0a0e176c6e590b4a5ff4be42d552fd898a159297cc4c91cfd4bbe7f4924309be142a8e1c4670ac93a7630f86678d9e199c2fd48ab8b3e176a3ffd2f913e9091e11a82468aef0f9c6e387fe8ad715ac97e85771b96101497992ef07c20b3c8e184211d3a22ac74f87fd25fd2a7e2e98a9ea5ff29dc2e68a6ca5fb101497992ef25f115ae20292f30ad64bbc4fa47fd8a52) (ReplayFast.packedGroup 6 0x4bb4240847b015e29fc3f086932116187c42a885b10a622342fc47e1935224b449483230fc2274491f82b50d5227dc206889c8fc319d426982c51b820ccc94786af1c7201f409285a90ac51cd60d185b88e533eb49458f1c8d53104c09686e91ec517e6388859509ee28dc44089f70826134c393892d125217e41628e952336198a2fcc88113ee13dc51b8727125a24a41c689d11df22a1484682c9256e29bc4488a631ea23dba28ec09b1bad13de0c584f71c761b344e8851d0bf226a4336840b10821cb228ec42502b6062c53186cd06861bd46ee89f7105e47443fc86650c7a19ac4288a7f0a3a4c2452a45f989ee062c496892902b6298c71d86cd071a1bd4374812d0836193453f85f9077e0e041c282410d8e1aa48fe885b111a399c38846a994c624a4496864d14fe18843548a848bf338ec0c5815b14c624a4496864d14fe19942f2812d0dd213dc4e884250d9a0e341a1871f0dea3a6c54286a90e262234443885b10f617e428e91c28d53298c494892d083604b4374861f235a0cdc19c86a924623d9c03c841b025a1ba42d48d71039a158c2b080a9207e396a354c381070a41ac35d861a8c9b106c0968f5f123a3e3423c8ffc89ef062c1f0838d1c761ca436684f707ae19346ee89f70d5210844d48b530cda0adc6e1888323c6224c28e89791bce409c48c885e8d53062c27b89f71c763774326815b14c61b341a1871f0dea19dc39a8a6f0fc21b9471386a90a4629e48fa8a551b6a2264428921f0c3e2202713c5e70c762a14396862b1132389c30347e183161cd453784f713ee38ec6ee815b14c61c7c53f87e10a46372c53c4735831613dc4fb8e3b1bba19340ad8a63068639d453f86e50a521b342cf87350ac629540898fbd1b6939d60c584f713ee38ec6ee864d1dea226442888811e3e187c7d48a848fc31b342f290731de913de0c5815b14c638ec36683430e3e1bd4374812d1cea29bc27b8e8f135219b415b872d23c6226c44c889312f21f346f3885f030e3a6428e87e09d331d9c7cd85e5150a29fc31586710c0e090416f809b04560712747c41b1cde3a3a27bc405081613dc4d48e8f925224b433b83311e960aec17d80a91cb6399452a812d0dd2170c983853714f139d60ad818b0ffa298a737c2bb0662106c8334e3b8316056c53186e1151537e626688588fc3148c2db8a788d531b4c354887b0fc2221c6fc4e278fbe4af26fcc36724421c4a6eec40913ed37467918ef48aef10bc2bb47b585161ed26e4c669258537063938e7496cb1c946fc4143810a45ba032c06502852d86338929e8d031c843404a9786a647e254ac6691f4d1d4602490308e631d443984a91808a41323a2c7270e89262636a8f2693031acc747491d8cfa106c0968f5f04b20bf47c684790152469a2a1c6210a863c7a48cc5b114f124363158ddc90d319d4058833105760be4281855d23591cd6294859f1cdd1cc6398872f0d561d1a398c65525711b46211874a89ef1014204840b13ee13dc4d4464d878627da2d6c4ff0a0613548ad8e7e8a7319d4348918b0d29138e2f085db045e4bfa213c2ab0701101e2f085db25f23ad20adc5ad0a72147c203842702b61b4437a83430e3e0e341eb84e313ce17144fa45ad884e3cac29c851f084e056c36886f506861c7c1c683d70b5a138c4f785e51eb2188448c45398e62101c29c85c5149114e6398815b084e101c4f583c3071a14f41eb8a4914da16fc7958a6514ce11ac29b84891ae9101e203851f0da21bd41a1871f0a721cd429c85c10b5a109c0ad92e513d914e6203851f084e056c36886f506861c7c1c685390786488c443887b07ae2d9229cc407084e056c1a1871f13ea3cac4f785e50c9a3d62203c15b0e62101c2e089eb081214e4532926112d9101e2d6842702b61cc44f58a6d1c6e3cac6e8841f14ce1aac4ce8407084621a239ac3c32446221c3af887b0c7641722d6c42702b61cc4368818b0dea0d0c38f838d07ae29bc4fb851f09c70f0c9118b651f9d109e3a9815b09c61cc40c58a5514de27dc2df842714f24a0c4bc44e38ea616b2213c427026e138a2d6c15b0e621b440c586f506861c7c1c68a6f07ae27dc28f83c32446221c6e2875f10f61794325863b14fe41745458b61218610142d683eb24c216bc53c464d8c3e39fa0adc15b0e620d0c32687350b8a170429e871f123a24244868a4b149247ec0158023004e3d0c52785e71eb218849158a4c923b4b942e0871f14ca39fc30f8f590bca179c538907914e5193639a873302b61cc429e83430e3e248c4928a6d0c9a29dc8fd8f430a6e008c0138a830bce3d6430f862114fa39fc915464d8e6229b436886f50c9a22ee11585e08e6b1d4c0ad464d8c9a25da0adc8bb0e62062c39a85c5123a0f841c68a6f14aa49844bc845102b6109c09b8cb88e6b22ec39987349177062c48e83430eaa2a2c2e28a5509ae49847a08979117626a248ec18b077729e42e085bf15160eec52a49199e8627c23a7c74f0d56431a399c41d0e6519e633c924c9177109c95f487d8c5618222d6c18b1dc216b242bc0d10a1d1cc66e687308b5b10142d648419d2e20ba398c7310ff71d4c73c473183161cc453c818b0ff520be1a18eee8ff71704545473583162a2a398c6d103161bd41a1871f071a19cc3aa87311e561cd4202841f14f227dc4d483d714fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1abc7db81b92336388401f8959127615942e2894495930dfc2f785f31f022b24150828306622b3c5a08b55836a3eda5a0c6c50d5e10840df8386959f3e0456485ef0be60a8414183312426385c1bf921f0cb61b14357838320f62a2c7698b810d1e2e12564cf81242603d41bf90fd243e1adc32c865b0d8a19441da820320d243445648453067643bc8ce4ac98d5e0dfc3628f810d6e0ed490f90fd2426080c0ba906921a20e0c07a838d06020cc48ea8ecb125201f487584a915922e0459b8b5516822b3c5b984c9006a0a5411a826901ba2de43b781710eb54346909820301ea43f436286af038206fc0da838722ca10842298eeb23bd41a632d86c500da0ccc15784532336100478d81bf16c72d8c4fb4f818ca21a54328837f0cb63e0417b90fd0d6e1964362924f20d20ed41dc820323721a6c036807322b2434471c850b019e3c942008452a2b319642f785f122b2141a8dcc6590ca201d426184c7239e13e484992030042041c05981caa0d3196492785ed20d143ae7698a8aa0d33a042834f818cb21b0c2f686510be21abc0e081bf09fe4c1c54588759f02298a1bfc37f1fea434c927437f807a43f435b86590d8a17b432885f306fe484c153825d0662391c1da887502a2478a1bfc37f21fa17b42f785f3249e157483482ab21d61a6c26486590d861abc2af85bb23710dfe90f837f2499493e3288692a49b1b142f686af14fe223c545513b8bde17c42c084a690eb17bc2f98875242643f435b86c50bda1abc7fa82e71fa60e140809203227638cc787522f8ab247d2910d0fd0d6e1b14198833705da391c8ef83b4a43f17b453f85ef150a18845445215a3361002909c6b70d8a17bc2f983b710ea1cf2900c20d08a547e60de81b11e1d477e35b865b0d8a194417c91f706620cdc1dc845323be052c1068f0ea3ef196c32882f906620cdc7234e91806a0a5476641a18be617c40d04b4f868210241b34b3d93ee090c59d4abd967a2d3c1698abc8343068474851f5898a463a8f2d18f1739478e8ce8452a3bf1adc36285ef0be60a0c1da8e3308a5475635b86c5062a0c4c1da51cf8d6e1b0c2ec858885cf17b42f982e723770a9c12e51b98776298a8c5c6590d8a19448ce50ff820e43fa8c3c5810a0d45be2f6916ea2e3059c10e453f9cee14fa0d4c2cb0352482a8b7c5290dca37627e4c0f5247d3c267e488989cef01ac784843b1cee0a8c8c983de992f131c8c0453f88761c341a88c97032e482429f5141809e012426985089caf39c472b51198982141a760c03d1d8138be08c8011049114fe0a8843b2416419c1658e2f1e2214fa724ce490179244626785b2921f243c488807ca18f05943cb50c3872209b27c1c1011f0542860279170a06703cc819508d841244220ccc53103314206291925ca0fb05b4766507388160adc2168ff78d121a623b0c6f90ec13dee34282b70cde4502719c3b504120ee244fd11909251d0e0698f251ef50e662e685230ec20e641f688a30c8e1d0a287c6f90ba61d0a066c4df019a143a41fc5e50cca20fc77a47638ec60faa34dc5ef0bda18da34cc89f0d321a6c7fb46999c661a6444f506b8df641f2834c2ab04b9419e1ab82c9080541861118389070a0aa47b3504d9b6220e429185cd25f61fd281fc6f9212934be2188d2ea06302240165027a0923fca7fec223007a00ec1c34fcf832e3c6a508c22320ca048c7f88dda8bf317e45084fc1844601b401e803b00d6484a73dce7b14153ef633a84f89f5b148c0c485b290e3102c4388fa79d2e3bd27d1c40b13513e1633b91ba89af19d426b84f89f03171452a4f2d8cc213e2522c6f31e59289e522815b144d3d760778313254d3cce2e08a4a8c2718843094ebd885a10cc4fe46e9888a034411582168dcf1a2496b46e385be038416d42238dce1b8c3748f5d14a629841118f32827f058475e813e9ebb088c7c046678cce3d727c0c6670dd23d765238f598b86296279dca531e6716fc53b46678b82199a793cedd0a313be633286ef0c423a4c45388a510b6214494c4eef8942141a742c16d044e3a141e44ee188ce3ace33a8e8a9d5f108c21b8fbb13853a9e73f929d1e323f940798e549433170450c42eb88160baa373c6e70dd23a7e26986750a0e42ec74547418a7e12947a38fc3029e3942350c7410e7e191c3504e9d8cc21414190486b81624804819819310d517de2fb8d249d371eec3f74e9989463cca365c6fb05d5185644c88511136218437886cb0d661aac30a925b0e253a563a987469d1f19d46e04e7b82b628c273ac0ed01a5399e98085e093ff10d44ff4e239c4616ca71dc5071c5713042534e279d660a6414d87129baf19dc757410d812e04326b8c08f035d310e0958560923b310c0ec8cc292331ae40d546078dca181a44ec2c31cf5220e0a8870d01a211146f082171106227413c827512323f84840858d012a126c363831f10e60eda48cc18300fa1304286489d888a38ac2c891c509420b1c433488381a203d4968487f8b3e14a443f430d854208f4186828090f7020405d485f898a00fc02480ef1d55214e2338560908319d434945f989ee28dc2fc8a8b0eaa1064971482f858a065c93f45f989ee28dc39a8a790b8629547f285f88fc304b437483888bf326a433684f7146e1cd453c85c314aa134c2e08a630d9a1bd433a84f9253a) (ReplayFast.packedGroup 6 0x38e44788b81051e0994022865b1f061fa44648b3b064226d259dc08704022ae406f8b2491933e0c0e7804b0076040471c807f051e011459d80cb040223247438b2496772e2c13280450cb62b441908b3b11923dda3f4c1cf009617b42f9820d040608245688f0f164a2c2c06c8fd30fd123c65c082ff00760a3c02286590cb617b42f9838d07220e3c57d8b8b009604047c18e391682073c106820901322c945688b0b1fa605b41e787e9a20243a47bb4003972e0efc36285ed0be61abc478835b0006039c0718b2515723f4c0e0838285ff0efc5c287e907222bec17f84a9096e0eec5ce42ff85fe2e7a1e7c0d901be2b4455c820d062a021c06a80d285ff0bfc59283bf170a1fa41c78b8b15d62ce41b186c50d5e0e1c0b490e3051e01142f685ef136627bc4f8831515a2036470d87ef079e1a3c3108b9c896f12a425b84b1172344ec5ca42ff877e2e143f48aeb16720d8c0b4828f168203e45bc82fe970b1b1435782e7070a3fd23f4caeb02d20a3c59c823506c609a43b787e9079123c61478ff5167208d4134876f0fd22e145928a1d11e22bac0b483c891e33fd459c8b85164a2874147823504d21dbc3f488f117222bec0b18b7907952e4636186af2406387c2cf855e91e33fd45c28b25077e2e44080820111e12e467fa8b39170a2c9450e828f046a09a43b787e915f6058c1e44b85972e039c0b68b39046a43a4147804504d21dbc3ad8b8196e62e9250ec35b1fea2ce41b18a1c96f32dcc5ce870f16232e642ec8b9e91e32e5c32c8651037a2c4455c84ff21fa13c44784003972e0a3c02283cb0fd21fbc3b78269000608d470d8b39174a12b401e82a71bea2e525a0c38d07220e3c57d8b8b02ea080c0a94a1d86be2bac0df8b6c8faf0c5487847d381c62ae431280dd15a1189632c86510c4713e47f4413982720efc13281310e7a0e44147804507920f343eb8b3921d208d41b1835f04d22bac5b6876f0f8e1f4c31180df03862ae2311c5ed0bde1d942548b41173a188c3128a1c96830eec1958b4a82730e443f487930ede2d04008813903ba2e6a3ebc391051e01142f685f307920f341ad8ff504c2434c5a582cf173a039419287d70f8a2d0413780030c461da25b9c68f173d2d8e1bb82cf01392d06147839104d12cf60ca8e38850f17bc2f9830106120a1a59dc5ef0be602ec8918301050f0a1c5a14b3794e2090c4cf4b11807647e2580c91b152a22e2579c1d915852b3e0e881d315810a162f785f305420a12564c03b0be617c4047810300592a6e2f785f3054a0a12513ca27153512de25b84bd17312aee2f785f32159256632c865109f1048e09185f892a3194432d90ef00fa0ce48d645f98bf22a22496c65b0d8a4852474c7cf05bd221e54a8875a59e41b21ddc2af0d350dde2f685f3237506e655c84f1172d048e09181b90ca24bd20dcc1230eaa06e417cc6510d2106e609186510d5e1a3c3974123951617b42f781b902460ac432c86c30ca21abc31b837f0992157c27c887482472a2c17c81b9243e17b453f89a90246433c59e41238bde2a142f68a7f05f2048c0dc83bf0d8a17cc35783d1151209741c48f1f080a374217cc6590d8a19444968929233a048c0dc83bf243e1b142f685ef0d5e29fc54282f915123c7c446888710b61d7c8fe8ef5048210141c442f9946e487c6ee8b8106ee2c440dd82f886ef487c51b8ddd17020ddc59781c105f10dde90f812315e603f40c38b810372433c494892d059e0e340b3837712f2254458088e9201204e41dd85c50f2a2aec75b8f9292a324a449686590cb617cc2f8814b005a02a4780437783aa07445c883a11601048e4a881b90246487c1bb90cf167617b453f89f7048626a4496803b231525460dc812306ee070c17c4123a43e196c3628b81024625440db840112af2a2c6ee8a3692a3487c0dc90cf16762e0432d865112a1048e90f8b810372196c328837915162cec091895195760bf416b89a8824724b401d865b0d8a17cc2f890c9080228dc20589a9024602a4016437f8bda17bc158837e877703cc17681bb08423edc91f437f898e18da17cc1b9243e0e3435b865b0d8a194486790db21ba0dfc17e82f923ee0ab474683311f9a06140bb8af3174e0ef45808453039e402429e854b23c90dfe2108a8b1da62e020dcc37f21fa1b14357892903720e1c0968a6303420eea4a5c2a5050523a6361865b0d8a19442f985f105f2070c05481bb1fb506e6545892906fe06e487e865b0ca223a417c80b114aa0684482c5c314f123a64fb8a8b0bda29fc90f89a9152a235642788991b8506e61bf90fd0cb61b142f686510d5e484c0dc838314fe2a2c49489f715d2040471c88d5166e090c4d480a905f923564fb89290cb21b143288ddd081a28dc8ce89a8837306e420b86c50d6e06e41bf82ed23ee0ed421183312426196436185ef2442114c7fe895911d2255c46a890502a21c6436c8879068216d44a587f9210225420dcd21306fe43f435b86c50d5e2b242108ffd070e06e409181c31e1e47547ae920107692b265678d3524262b241bf90fd243e196c36284131682100c9058b6306763f2c0798f0f020207125b1c6c30bda17c4357807b055e2d8c70f81c30202480c29e8abb0ad24a742428b9d0abe13cc825911b17412d0687e86b70d8a0fc48cd83b500d24a9a567d0fd0d86)) (q (ReplayFast.packedGroup 6 0x2b44020875d1d6e0c0c3c6804b0be617c401e824506b6045407c80fd005a2c2c0448287957206e48bc42458176044c5c28b4b00822d740b480330bda17cc70c826116860b3c1934011972e000c181878d04d2012c05d8b5d02d200cc2f685f306262d2c0088b39007a43fc58580fd022a0d6c1b08e1921a609845b68b43173a0b3c178828715723adc091401186061e341898b4b172e000c134804b01762d740b4803306c60b8408a8b0b000e004487f875d00721edc55c82d304890c4e02580bb16ba05a40898b8516720d8c1708115161603e487f820700d646ac8ea8152800702ec5ae816901aa03a406e80e301ce2d2c5688ab9164a000c043820116860c4c0694303972e1eec18180e901ba09bc5a58ad116860ca615083131c8d0c0e0198b9704d202ec5ae81691c3601145a1800701762d742f683031c322ce41b188da8607044c36285ef0d5e0d6c1c39047071a37c2134c4a9097212b45c88b9882730b4c091c08301c2027206dc315224102ee05d8b4b02462d0c019804501b61edc137828d02722c940b38b9704d23ab217fc4f1014904e605d8b4b01b61edc0918b4304de1e2475b8139157206cc5858fe7162104e604d81390372029209cc5ed0be60b3c1698ff1167102ee06d87b702462d0c1378eb702722b4405d8ab901020bfc592809d059e0ddc1818b3885ff04e456880bb1572020406d87b702462d0c137804504d23adc019816716c62ce414587690f0202f40ef8b8b039e0bfc0e98afb237e2c2a05dc13915a20ab406d87b702462d0c137804504d200cc2f685f31fa603cc59c828b06520bb40dd833b16160c0404281c1164a059c0e987690f0202ea194c5f30bda3f4c59c8139055a048c5a180db0f6e1e24089865b0d8a1abc5b6838906ca3f54167832901122c2c07e811502ce057c5928afb1f920e2c19043298cb2194427c92428273036c3db8123168609bc3c4804906522ce409c8b2502ce0dd401c80871c7203e425b8b6d0c470d9408a44b78cb21944176862286eb048c5a180db0f6e09bc194826902722c940b38eb715720dd416781b91f250dd659c828b01de0ab419d8fcb06022e2c3f4838d072a2bec195c17724610ca602482ad01b63adc2f685f3007a433c12e8fd306b60b3c55c901321da057c58590ff15f504e606d87b702462d0c59c813915720c0e1818b6d05ae3f52181cab901b61edc0918b4304de3adc0da8b0b0372453a09cc1c10c4a04e45b6426f972e17b42f980e901ba038c0738b4b15a22ae459281c11fa618945b68b3902730b3c7ea412384d22e5c1518e47024603a406e8b4b06262b42091c12315760e9457d80fb02be04e41c680330e7a38a2091c2a31c8e0c0455d839f17160e9457d81230f361e643ed878304de2d2c1898ad103e20302137c2a31c8e0c042f685f305262ce412e82cf0651036e3ca80db02472aec1d2839f071a2bec5c590f703ea2e6a06dc0331686011409180db15f6057c47882690eba2e5c07480e716962c941568f6684d312a42f685ef0605036e06d82691695036e0bb812304de2e2c32d832301b60c74106815906562d0c146804500660dd45cc816b0eba12e45cb43758cb2461a195c0e9172d036e1378b8b0656035407080e501b62ae45928ad1010e080c069432b96860a341378b8b02462d0c02280330bda17bc195875d09522322195c65b02ce05ac5928b99040644242268f1b07ad0c0e8968ba484df05dc0918b4304de0c0c9188b4a84df2d0c3ea826916960a345cb80e9065509a60bb923102472d0c02287c30f5600cc35b85ed0ca217cc1c687d300960e840bb874d0246264c5ce84b7052209bc3088b95141609a411a8b39219e0aa412e837512a213045cb869317323f4c0b58ab901c61d72505cb8b0d6e1d34091865b0d8a0c041848303086e10b45688b4b01de282c2018a1d840e3c92505cb9712ca0804592816713c7039c10f426f971617bc137826d060610b411a8b4b14622ce47fa8f5306ed264e32c85ed0bde44b4261850691e30a341488b4b16e62e72464c4b7225a2e723e9c38d0f2a2bec0af80fb027a1cf65cd83cf8ad217bc2f8856f0ae62e647158b9485ff0bfc56880ef062a448458581e917350bfe0f98b9a850f0114148875c827301140218b43074a2bea001c003060204e41c68391071e2bec5c58175050e05643fd845482732de409c4287840608045c5828715a104e609c873d05fe099409c8b73173a2ce411a90e9051e0efc02286b70d8a0ee425b8b97143a0f2c1e787ef059e1f4c70d42ff96720efc36285ed0d5e287c17f83371326090c4f181bf07051cf609c8b39046a03d40018301051e0cec1678a1d079f0f2c74d824485ff2ce41df86c50d5e2bac1c3836313c504e614780450bda17cc7e98ff515720d6c1e587ef173e00c43478b97174a038c70d4003973e000c0b68171164a17645cc40038d1e2e7447882ff077e09942f685ef079e2bec39e88c901aa04e4592817b1412282c3108002919323c45c0828f008a17b42f987e906ee3f4c1678ab900621d743ad8eb70ede09a4006809c8fd3011446443cf91e22e0417f803b051e011402581011c7201fc1e787e911932ce487482351db51fa62f685f31fa62ae40188ecf16c50f3e13286c50d6e0efc3f483b505fe05cc47880d5079e2c945bc80028fd3012c17f803b0202) (ReplayFast.packedGroup 6 0x47d429e80110242039c5778b0d22561e4442485c70b5e2e8a090c1270376000c173922f06061394008828715de2b6c0908abf03a61e1400881d30a2d04862f985ed1fa6000c173922f050e2b7c57781270376048418184e5098a004401f86c30d8a0124043832910be38e45708ae502220114145816d22762bb42568f16850f049c0dd800305ce1314917803f0cb21b0c36282870092021c3128e38850f049c0dd80f30be617b47e9800305ce47d429e84c5002200fc1438eab064a0dfc1c78af500060b9c2628659227614221c7c0fd03a638521bfc01102ce000c17391f50a7a13145658ac315aa2b1c560829522762b4c02384ad06fd0c9600182e723ea14f40088131071d0a1e008816700060b9c8fa853d0096013c1438325071f03ec70a8acf15e50c9600182e7245e0c0c272801115fa2b0457a84ad0649049e079800305ce131401f8659024e217c7588eaa850f0044143800305ce47d429e8ad515fe0e2e0ec9134850b12b470d412780060b9c8fa853d024e00440b385f30bda3f4c9178ae9023a1e243d5878f0fe203cc142805701ce0a1c5af8087065208841e48b45039e0e3c069831517190a1600182e723ea14f4093801102ce17cc2f68fd3245e2ba408e87892285049e00182e7245e17cc2f68fd3024203cc2628011007e2bbc0738127009605e489d8eab00fa2bb45728289008e12b483e41278022000c173922f15de039c2f985ed1fa62b7c56c812724262ba45728285052a2b841c88e84824f00440b0800305ce48bc57780f306061394262803f10be3aac55f804f03b22bb4256812681b703bc06d437f81fa1daa1bbc2b11c7d0c960e9851485f3089c3ec8324841f0c841d2820e85cf004410d85dc850f039c87d41278a2a2bba090c033006a2b7a08cc6590a0d004600182f900220464122924f0bb2048426c81bf009203b40de81270ca200fc32c85ed0be617c403d833b09fe122409280cf0059049e32c86c30bda19442f890f91ede13fc24441218bb2196436185ed0d5e158c85d850682330be400885d9000616ec008c2f906ee000c56280110d1e0dfc0018377158a048400884c70d362c6458b8299165203a456e8169006617c42f6915b0a7a131c2428049007e196432885f3054a0aac58a8b13219a01140938b2b09fe021c01680f902321e343c78e1b221e38141c8913b15ed049e2ca8286824317b42f88011098e12148ad8049007e196432885f3245e2cac59484ff097203ac043802d01f20404090812715ee38fc869816505120ac415282af16262c6458a8b17006a0e4411a80e915210046008922f0bb900465978b2909762b741738ab501c6493c008816902d62c6442f8b2a802300445898329162a08d40228b2f052e00d401f85ed0be21d7475b8789072a2c0c8a7838b20190e561948b1501de01242f985f1011e43fc0168af701f22a441ca80db16410e2e29e84e509110b9e56e865105ce05a40b58b191656217c34942e7809217c42f9803f010e00b407c8add16522cbc0088b13052e1b0c2f686af0e7a03a458b8329162a08d41c58301062a188c3a681150f0e1dbc82082e7164d1d361ad92892199188e5908b1306522c5411a80f9010e03ac56e86c30d8a2bdc0888395037640dc58e87870c450e2e02485f10be600fc043802d01d61b0c36280d30e9a0e2c088474d8cb217bc0a692728e7b1cf402485f10be600fc043802d01f22b745978b290976004458982970bda1e0c3a684888f072cbc0088b13052e00d459484bb0e7a1da441184e525011d3629e876a8e7b1b0c2f686af008e010c5938af705cf12fc85d913b0ac50046328873d00222e1434940118bda17cc008924f1fa60b9c0e4473d8bda17cc15490e104ba19647a0830285f30ddc17c8b308cb70ac470642f980060be4262922f060600fc32c865109fe196436186c50be617c456b8049010e00b40d98625822244ec28342f980060be42ddc4c709b3196436185ed0ca217c435784d88a03080490143bb8ca20eec34a44d9a31e12142b181bd09fd12de0af84d8879f19a42058efc8717064c59e4377816a09121bac77701390c9e1019184862716bc2b9879686071b0c2f685f10d5e122424284c50ac50bc60ba9148850f1b0c2f685f10d5e158c8ad42699ffe0272001c003048b196428541b98f4a0632001cb9b172e000c0738244800706e457d83cf0092000c5758ac91616439c122c245164906e65cb804900062bac134803b020238e403f8087157206e4071809f0ef6209c8998b95098244ea137ceb922f109a62ee824580062bac32c86c30ca206f40d885bb0a022c2c0dc8b9b0b5e292a09eca8d147206244be40bb82c2087a008c0491591000e00180bb16ba044c14c829516962e1459c4003972e02ec5ae816900062bec07d813d1572091408a878d00221eec074826f16962d0c9098284848b02ec5ae85ed0be60d6c1b1836116722db41788260827b000c57d80fb172e02ec5ae8169022619440718011022a0d6c1b18b39170a434c349401181f6010c5cb80bb16ba05a401985ef0be21e1c3c687931c3612a45d284ad172a129c2b4813d071a0e4454d8b4280072e5c05d8b5d02d200cc025826906061e34001801115a201043ae8eb7048a2ce41b182e1022a2c2c07c82870be617c401c9030848b2e5c001803304d202ec5ae81690022))) (q (q (ReplayFast.packedGroup 6 0xb6e72988f70d12425437388b11cee0da4374406380c6103446c4063856a1a2427e85410e363bd441f889b099a216c03184e91b7e23846e588e480c73bd444d87cd09fa0ad433582df04862362017c4fd0cd600bc16d88b700c6240a16dc8b51df5018e2f286890cd61c6c15a86df1dee226c46b885b0f9a216420682431b7e13a416f402f89fa19ac098802f115a231c45988d1119620ac2068dc304860adc17583411136226442d87cd0fbe21446df8a9505b61b8c5a7836d08d20a740b48e271c39006e09888cd035a13f4272801b088e19ac3448063118a240c15a840b0d31018e2a081ad09fa139400d844700c622e436a85e5044619ac77b83cf080a188c47587d30df610cc4378900879f1b5477b82b50d12088c38d883f099a1f4c48040638262233c45f893f079e23f200dc063002e005400d878324551e5e3778714835b00ec01e81ad04461e5c2088dda8f2f06b43cb88f9007e3d7c27e866b0262246c77e88cc8f2f10143cd41ad89fa19ac0d685bb0f2e474446c4875a1de0afc47c47978f2e23e242fc6d50db21f6a415c1310dde234a0d6c4fd026206b421688cc835b19dc09881ad1dca232a0d6c433086e23e415f88ed115e06b42e189148fd30ae47fb4699885a1a623edc8e10f06239a3eac6710e991e5e33b8ee48f0b10b443c474d807a00fc43e45bb826223322a0c5c509fb3884484444784463bb21edc33f08950bae37d82ea87273b646df43698a56421a098c74d0262111c1c989210d9a01ac0348039007e01b403783690b763be41ed861f2042140c2e2893487b7111c1c9892106d21bbc3f4889910a2226c42d81310d9a13f493585470e210da61b48393007200fc2e2850311dd0da6223892103161e5c1c98921088e1bbc09885e50e3613f446c8dc3081a0f0c19f92a4826313f4223839312421b3437781310e3601ac01f806d0fb620ac44c88510faa0f6c2a0893f11ee239c1e1840d06d21c522a0c03d007e1e143ec43698fbe0f0c19f854106d2152c5ad478590562264428839312421b3422386ef0c3e1c4c3ed878511b21f563ed8921026200f401f87d510be19c480d485f927e23dc0ad890290570e4c27e866d12421b3439684050f360e4c27e8dc311b11f6e223806b00d201b403785bb0fd2224c6d88e930fb64a5448f47db92421fa43ed861f11322144098893f12a6224473189468fd30e4c27e866d12421b3439684051d96188c36f47db807a00fc81089530fb319c430444fd9dd622e21c9c923072613f44844393924619e448d839312411e5e3ea88f887273bac45c874d00da01ac1c983dd007600f43cb841d07011e5e235806d00d60f7446c803d007e090c6908785878623b23a6c1310e990e4e098874d00da01ac034806f0b7600e401f83930a9a2fac2788da0872700ec01c803f18f213cc5d9413182620e4a36fcdc30e5a102c46b41318dc204c42e189228727372c48a4131807200fc0988503126d04c60988e210f0624ca098c039007e140c36785e5088e1bbc3c285950b3e04c444288930e2a0efc77586e1117a24e46e1879711bd04c649784470e3636c44158dcb12621b7c2918e830e7e3a4c3b38131084624d419e83931f6623ba3eac34b1f811e1601d803f0ac109fe1628fb706a2398c13f870b238a159a3c1c03d007e1b94338860c89fb00e401f867f09f9112e2f28ec6888f111c4948785115e1e0c22547d3807600fc77447858f0600ec01f8561039e00e400b80150f0a1f4c0e28dcb035d1f4e2ec87468f9707b40f28c9a8f4b30740f48bfa8f3b13bc8bc479b8c4647ca3cbc03b007e088c7fe878f8d8e15923c2cf8f0f0700ec01f873d8d561ae42b244479252248439e874d11f2056c22388ec8e7b1cf43a6c06f00d601b4034890e8e7b1d3420c89230e9a24a422082c5256a105c20284411f761cf40d185c111ea23944a788c324ce22647f1474d9cd224a239ec70706a23b2c7db844100d6005c0368413032e0f7c1db91c902a909a604080d704d221ea374c9470b9a253236fc92f0b9a24c234dc5e510da1f2c78545f38456084a2ddc5bb0be61a060a886e88be716ec26c807d0be6006c25392768be711146d5827f1d3a39c22ddc4d900fa22bc2dd84dd11421a6c2dd84d900fa1b7c34085f28d37136403e8e21088e24ec2e9873d125d1a062e984dd0e6a23fc2178681118217144a48679128e11ac34d88e310ea36fa340c6810b8a252239ecdcd0b751b7e22384d900fa16ec26e8dcb128a174c450893c8cf31b7c33c469b883a188a312c42f0682102493c462384460d2495d45f3888e24a22ddc4d900fa111c48a89290ba222ba26cc04f009214321cac4bf1f310dfe0d2835924110c9680082e086072744173c42f13750a1e70f85530ab61b2211ac7070e8d04863ce887680cf08d402c80570f8e1ef4422826d220e0f0c314401180aa01648b4813a80071944090869300060b9c26285ed0bde18dc0338011050e059c090800305ce48bc18184e5064a1eb44118511169a0ca60728226864b1e2c328800305ce48bc181865909fe0044143816723ea14f401f850b010e38e407c8116850f048400182e7245e0c0c27284c500222b8c072811922762bc456c81dd02c22bbc1128edd0a210486328800305ce48bc1818659024213fa093cfb9229d048609381bb00060b9c917830309ca) (ReplayFast.packedGroup 6 0x22f604680b284ef09dc31892ae91730abc150861a8e831c2c93e874084b310448f482bf06963e3433e825924811c7638e8df8916f02c49298f40916b1a143fa43d585520f52459ca290812279a091c0e1051a3b3c09141a19faa0d943dd878d002d005600a81a0916300548504741802a1d02435c01510d5101e00a84068c9b005432648af802a390a456c0151f0d223e00a92e890cf005443341a7802a069a441c0151b5921f600a922c90f700548f74879802a47ea43ac0151d4121ce00a919e90df00548d3486d802a3aaa42fc01520c5217600a8f5090b300547a74857802a470241fc0151fc120ae00a8f108fd300544c04745802a1d123efc0151e191f6e00a8eb48fb3005443947d5802a39423e9c0151c791f3e00a8e5a89fb00546fe4321802a37d2016c015005901f600a807c863f2f941698d26845b1b0c8e18002828f0054360835906ae0afc7c340c1802a03044418e7101a2198418f83210a1a0ccc19a849b1bde08b40a3821687470054208892d1ea60d2c3938223025a13f4354801b0ac61b2415483a322bd1e6e6d981f103be3272142c047050900be38c802e8f07037c05d43998df20e623b6c02714210536071814c85cf10dc173443989a6435200bc15f002d00f626f803c8033130400c427f887209fa293c5271221119629984648e9b035c43d474986aa4a5a375c2231f291ba61118f628dc7088c832438384460e0a1c4c22307110e1611183848dbf088c37546d783fe427a34dc22320291a6635686af0d621aac2ad817c8cf319d4845464f84462622311c42b24bd16b633a85ac8c3b463c81c46158446223a307c2231be5138632a84e08c131d4c45d4115802a13241578eb4802f03ec08a400989de00243ba809f000a003c00b45ff8b7617d630b8f128b77088c888428581ce0a122a2c97712ca102c4ad45418ebe37141a0905d0c820f9227ec01523d21044111812d033e376c1268e5a89d70ef41da810b240d13a65dc84f11975139e0ef81db180911a623485e28903131c240863688d306f42b044478006119c4ac443d89ee25d2212ce7f1e320abc33a84d3253a13e40798467000638d46e0833a883b0ea4364438784460e1a20cc3a107ad10561a4870d1f550fb60e8813a871f03641c743df82d20d8c1e443dd88b212ac23843698d920dbc80a85ff1f8644b216bc03101c61d920a9c4b3006e039c0b6875c829b13c416b80a48263078410f40cd8ab205fc8ab40c1802a1c24252861d10ae033413d8e511e2205342c940998dde1bdc554406f8d9a1b5c549406d896612ec6cf406b84460d3c1c44069836a05d408381fd02a60bc484f808f1d9637340d7403f82ca04ea01ec2c7019e026201dc439058a0c6a01cc0dd018100662c090bd0052129a00bc03709de12cc79740158032005c09888cd11f200547fe833d069200e421288ec802b0054494806d00d60f7438380151d2a24a201cc0170f36101400c88f90262233415c836900723e9c1f24039802e00f401f80392036246a01cc67112350066223801791b20054494806d00d60f7c0988069002e006401e803f00de0da438c86d9119a248420a861f0072246c3c186710faa18344878283123e1aac359803b11da0ee41da87fb20b500ee378803b007e0cfc1e1876d04ce34c42a28c5c8073248420a861f00da01bc2fa8637083223e41f6868f0d1600e445c88d5160100e601c803d1de50fb620a861f0e920fb44768ef51e46220220cc70308d1105620a843d11f1105620e891b09ce04c400c806d082a247c30d90970501105609888cd003201b4307828308321052273c131119a006403687030e0e0a0c48f841591da0f0c20a443d82622334273870711da109421e44e7883a246c234c6650262233486291d0887b04c44668879081210747d3891a883b00f401f87d888331c1c21e8ee686d30da4491441584ce34521f6c46908390f3e6a48bd505ae346a1b6c35107790da600a874f12510bae68b82d717a5006e1118dda802b006c491836905d601ac01d8039007a01b400a840505a20b543cd8baf11b20f7c1b08bcc802b1d541758679123619a4339872106d20c8c2dd82b5059e1a240988039002a006401e8abd06da23643cd8415059a23e421686a50996198a1b6c67912360bac01e82431a4e0db420c88f886db16ec1e786ef12410da6175836d080a0da433c879b07da0b3c098806b007600f40368d3512360f7c1218d1706c2315a234c03b007a0d7c1b08c5a883b00ec01e8d2306ca31b21f6c36d080a1e6c46c436d80360db449143cf86823fe21b6c36d0b760bac15a86890e3619cc33c82cf026200e401e803f1a6a236448d866904861a6c5e58d19099613a4778436d86d210743cd42eb80360bac491867306da21d445c436d8b760ae421682eb0f3600ec01c88d912420d0437792b1114637141f6818703950bae00d82eb12450da600d892285d7107c45c42db8812018a0d6c6ef1e6d018e21687e8805f103433585e5048600bc6df84e709e623a4327402f881a19ac42a885d10da1f3c27582de803713f43358541026200f401f81ad0036217c01785f50f0619c4304874d0fb6250c46788bf0c1a187c4a0840d1b861bbc3448f37084610cc30a88f2805f16ec0d688b9035a006c2a0885f005e13f433580630fb624fc2068dc3112636c416d86ef12a9)) (q (ReplayFast.packedGroup 6 0x13bc43d4b3184fa00b21f9c35907e622b2597c333066a01f2591c34d069e0b344564b15866e0ce403e4b0f885e28d2586d2490a0d1bde38d86f71e523a4a250c4a11bc92c167498a72957b19944d0492989a6444c66548f389fe13545ee4121895a04820a1c4ad02851f2e22c84ab09251e963e587a511e6077455e413b8f521eac3c98eb7200e04ea181c303165a2c140f78b22923b2c3458a891c8cff19fc28141478d8a051a098c0d902610026071800889d71b1c275487b895a21ea17fc0e305fd1f2e0c387ca858f199416343ed82de0fb21efc29507bd1db6209876c89b70aac494446589b611923a2c3f70e89193e378864e8fd31b1c3f4487b81c609ba312c6d90c4921d6392887a90e7198443a442b9a9a33540f78d5686070c0c0eb81e316110c0e5c781d5161d091628682450a16013c43942e786060b9c2158a368af713148c042458a1a09142bd48cd810a2332093d00d09e2038c0934ac78cc22b1a33fcf2b098a19fc2454b2b8bb20712594c46700060c5c27a462d872a18b409a4b279fd20722592c16d02c232a2581cbdb09e213cc6b74ad795ae2fac2768bee95af13c42798da0921f2c0c487425584aa2b5a197d1d308a90cb6197832d00f92c8606e80d717dd2c7607380d9187d2c661a68382962f271c2e189ce962b07840ee8c06962703740748c249623140c09a8de4961b327468981f3183d2c2e07080e31aa523964728cbc960713c42768bc4960324e418f899895ff0e54897850894232844687467f8a0619fc79584ff09aa121a579caf3038d1a0e34182fa95e70714058842093032bcc57f81d313012bfe60881d118052bf61478d3a8c47148c3114afb8cce3cec5304abf98322afc0e981d118012bde62f854d1a9d2bd6744818c95e7326460d81e519992bc64f289e913c2056c4f94aef8412447a576c089016523a60218e8687030e14474838095d721bc1c24ae99cf62972572c10125d501de03d807695c701d403885aa80ef01dc2d54ae182f2254256fc2af12050bbe17282ef0cc52b7636c89f295b32b644d24adb885e3b7a56cc99109ee265256bc6e520752b56206899895a72784206899095a3059c0b68c64959f071417681c69587008c5614acb8faa141a564c02524952aee28684c115752b1e11f87d4958b1984283422d8d5e08b23c7c6b30f1d2b0e01381ae8a5714bc29592629583195c7964abf981e07646444abd83c22fe255dc50b0ed3143426d84a680db039c10f87ad0f5e1da4142806c957307440ed81dd19dd0be665481d71905039607282f8956b03f470a4aa386c6253a54dc0ad00f91e0e0ee87829527025c0164a918f6e0922026c04d054201f21fac3f50841025604a81ae8f371e6c61d8d0903b232e2546c081224d28e6259847092070124481437b86f602ca00fc56511ae007c03e431383d20c4a511c2a7055a0e0206fc0df1446038c06e8ba894472f1c06b8c1a81bf037c07380d91759287e2d785c6942331040ec8cbe81d70124075807c94170a9c156838692fb04b44be8f68932708bc118807c919f233c2fc431d814e03da163cef50daa3f1a049c2c701260c724c4c04f097e01f24c0c1d9191525f61548388814b0b540524955809a2552134c30704d11186230856492ab21bc01682370711254e16989a092a3041c0ab4095812a0c724a7c169208a04724a6c4e50a7a454225bc8770f2a12dc3d08409031d252632e850a928f13b4821441d850e088c20e494584460dcc364494385d2490a4a0cd37051a350a49fc36106ca347a49ed02307b924ee0b68e9091eb05e445842678786099c47a441d8afa10723e5c7a50f9607440eb8c048f4b24ec3e587a49277302464081f3199d24e649c84f109da2fb249ccda309e62fc21e7c54d197900262598008863f0f3c5e8831e926f11d401645ed857617b433e86628687379c6d88343085241aa421c66d20e5000627684b301c6144c411882110163adc000913088db171c423884310161e7c236800f0319096e11c825a926b1acc363855e926725b44bc85cd12dd24c6010814b01a5050e0a19053092124be0b483631c5d24b601990e4925318048d29128924705bc75f4921896649c4289491f846e013426386011c0e0b8c3e9912e9237415c84949158e323de23e5c1d30f952446152823e921f342c2798bc692132f7c2778d76920703bc03e48ff8c0241da47ec8fd11fe24041b184f118f924062788d7691ff13c469548fd97662f7c1b18bce91f30134152807c84c308ec13048f783ea323a47ac6fb072d23ce64681d9182523c6337871c91df111c8cc48ed84561772365c6d908121b2a475cd251ab60d8c63748e9869a097246dc6c90abe119c001484f91b63dba0d2c359034a0ff22fdc6cf109e21442fd871304820efc1c148e787861bd438a48e5997e13bc5df48e3979234342778d0e91c30aac158838691bf39c422286610faa09e48e248db8826216246cc0a90395235e97e856291ab170c52348d3857a4642468c70d0e1604d23a0c4c708be121a2a0c40120921b141ac88ac8a6310242a041998a6216f43a08198919f3af44da84291375233607f81e50319232e026823710f123261a4838287db03fc2b783ec8e9b035c761874c918f10b47df48c5854e0e0a461caa313ba398c51148c1a176379245fc113077e0e12094c129070d) (ReplayFast.packedGroup 6 0x290662b89c2926728bc205899e8d7b290449946b78d7a1ada5e3c66d178d31be7d18a3698bb132432a9118948315045208a7895571744520c5d314c91a9635983b48a8317442e78a6e83ab07543528540943710244f6415b94362aac0ad8a4095d3088c7f54a8195d22a024c2c6771309316e92291bb24620e0a62cc671174e1a424ffc7d51dde00b24b3cbc5138d09ee29a827b0bdd10a6214842f13fe259a50aca15145d051e0a3872898af26ec4da815b139931261268382885b10b44e346e988261ba2620c437138d30fe2178fb498733d1c84784a51f8614d43ea46f58dea3eba1eccfa1056a0f6200ec137141d000e001801c986b000c94d42c180060b0260fc003228925160018944913b000c44e4b6380062d8a172c00305c90bbe00182ee96bf000c5af4c1d8006476a513c003144d0fce00183f29647000c5914a9380062a4a494c0031251306e0019146883b000c20e40938006024a48dc0031235247e001891e917b000c45e4415800610525d6c0031d1d0b8e00182e286d3000c1b44ba980064042143c003050d2e8e0019196821b000c08648ad800622b25cbc0031c692e160018dc0812f000c04b4b3980064652565c00323b92b1600191d68aab000c2aa4ab98006468a046c00301190dbe001836e8737000c1cd417d800605f2556c00321612a960019056953f000c6ff49d58006407a4c3c0031bb11d1600187449117000c445498580063802331c0030cc51b2600186c8907f053c41f445988b2124a4c1c6570d21258e0fa8c90925f471c95a813515891c7e38f892e92b32a1c50784f7146924be55285cf15591af639f8f9d1f6a1af2435c9850b9a261a35bc6b70e7d1cbe4aa91f08e3f174454f46dba04228c221ac435141d1b0e5c281d703ba32122a0c1d50a822eb455c8c868853259c21489628d7b1be44ea46b78dde1be44c146af8dde3c22352c1e3175919662178a2a8ca31a24352404980922e8a0f5c18703d517fe5d491508be31b6c38f45ef89b22b2a133c33f04cd08ee359823a8a83075c5cb44eb82a22ce20a3c677028d10ce35c84ea824700c409142678866099a223c7270a810eee26185fe8233106c4354015852a24ba001c4d90006194408c86bd0d6e111c00a86af0e5e2bea08cc5d90d22000c2ec84c90775000e357872f0cb21b0c2ee85ef0b6a000c23389590be20464715859f15f524961588fcc86f703cc1bd48fb91f62374204892498330aac1c14c1185d2420a607c2a5077128ee83c8c0893bb277451d49418f9e158a46dc8db12812fde62481d917ed2afe338920c92c3257c4ba83c312c10b063938baf0d1a198a141c3b321520a0a00ec023003a008416088ac93032afc276898098131a5c8168694980f3db4263856089eb0a641498d1c845b08b427a4c058dde3f5c38a4bef97de17e25f6cbed13cd300e54389f50786283a600c6570d292fc68d7869495fb0a7457e49df8c2e252a4dfc93f1ed526e64ef89b9137d2ec6019803117612fbe37786fb1419163e294858e96973b7428d483f8b16013c41f493f8d561ac42c64261927e31641af8c608477098411d8b4a93fb28cc1e189fc97db29441e18a0089eb13d42b04bcb97962a2a473c6d311cd2fae38d8689056a39125f1cadf0a152f764f48a5f0786280a5edc9c114aa10cc500471d8bce1a1c38e4bd18056129a5e7c9ed140e0f0c53a4a178df2285a1edc70107b52cc638592d90c36128c5984bcb939e10cc5074bc98cea13fa5e3c66b1331285e37d8a168e5f19cc3aa872e8def179c37b46a5857210b4352438786920e1a24ec62f09392a663668710942f1bbc50b4a158852281a4eeca99031628524dcc9b9031627725e2c6ef256114962f485251d892efe2968f649773363c658856f1b211b1625d922687330d041cc46b78d6e1b125d9cef51d521cb248ac6d91229127624e92d8975f0b149734897918e371c44b46558caa1a422fbc5f71a891186715813508c12e1666381e9192507565c281d51a0d2eb65cb8cc903ea320246dc28f053234b2362c6af0d8a1b0c46d4ba9872a09544c44b6596ca29823a1d2350e85254e4ad8977081a257a0f5c1eb1742079c60245f78bee34944a98be2974f18d4319807c83d707ac5d04ba589fa45f25d1c08721e609e40164b8583aa2e125d0cc3919de079465b4b9f9b3233040f38cf2973b131c47c4b9b86920e12182cd47186a0c1469c41d583aa2ae464681e3190d2e6632b8692972f07a40f78c9483ab07540e88cb6972b092c11f4b9192be25dc2048964971b30e465b81d91a0d039614680e49717009c0974b85999e079c64d4b819d660ddc4204abd872a2d8409a4ab18d72157a44bc42d112d289e111906e93b706dc2b049d98cda2af207bc0ad01ed26f65138ab0936f276c4db89bd031627625bcc6ef20be1c4a367c6cf0e252dce83886928e3f179438f8341246636fa5b6ca550b7e298a5b2c99b081628aa5b1c2c316c90b968d1929d05ca1f9a5afc7251cf92d764f6840d133d2d6e60e81f119352d3e32a8694848b088c122443d92c210f44b24b4d8bf228bc503818b14e92d2e33d920c877719441dd8690968b06147464a9395862b240838a928fd319d497687e8968319b45a04b4389921a4a30cc6310c312d0615b8762967b132434b4b3b8c623ea213ac27507652ce63868e0e90f7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4669e83911ac51c7615a871c91df40947b585610b121b941ca42f9a4760be40ee81d119b906663848e4d03323ea493e82a509924bc46f285a500fa143407792f715f5233654d8c3885df3d0c17746cf8ea61d2a177cccb09a61c8c73f874b1e3239e41578fcb05de2c4230ac6cf077e1852437c22310de1b22224ce590886112475181970456084c10a8ae5038a3fa44978eb29077134c6f286751fa1200e4f58a05078629aa3cfc6890a1d1df647d8fed16be0af443c47418b761b22390c9f51fda3f942e188b28d8b1c84477469b89ba42cc5d186948c2f16a462143a9875e0ea490145ff83de07a465645df99ae07a465145d594f627bc1e18a08807b023401e45c9995e07446814583954a160c7ba45538dca00b423c8abe8a27041c7b043738c020dcc4a285550e8105f60808157236a05f2282c6ab156113ee2a6893d022d120e25c81710ec910ae1bc90aa883b19542834419808a3b5a1d4c3a9083907fe0bf92031f06040470f8e110afa289a0dcd0550a2d06362a986c882b3130c4ef861717a1044e2d7818c8097044c650804b02ba06e46aa816f02d633e462f810102b208ac0aa41598226328402581b91aaa05bc67c81711a8605ac62f8101064e06e40258d5502b233546ab85af02de33e4215822b02b216f44b741b98bc208ac0ac8cd51aae16bc6a9804b00ba05740898ca1037210ac0ff85690b3e16046a885d5109a3794402917508ae49546a741ff82b210ac66a8d570b5e012c0ae81131942055408585b712dd06e60258113194241640dc92030f66317c0b48d428373012c0898ca116a2167c2c1857d0d92088c70f8c5f02d210646a141598096044c65081b903fe33e40d88c5f02d635542c0815883ff06e40898ca1020e012c5a8816d02ce177c6a18c5f0b3e160c0bec57d02f906e60898ca105e2178205ec0d90efa04c2025c5e10456120c6aa81131942012c2c080bd19aa0566034850c817b120c6aa8d531aae044c650804b0b02354425685a30b3e15a40bc80bd22e621346f2880522ea07fa05ec187022632842418d55009616046a8857d0b46160c2cf8d5316a210ac82c86c90446387c62f89471a9e37948c0404b890635546ab8d53022632840bc804b16a20bc466a85af09f6317c01980fd017a424c0ac8027021621e44b7842b183e0eb41d082231a5a236c6a18235008a06e41b083631a92346c0e0869b17aa35642788b0b0d8906e64fc85d313f502f60e78201184a2c4c04281b9017913ee0898ca10456480a241c5950bb507fe22b84831a9d044e2f0811318be07fc66a80ff1aa6355c0f485af191606f45ea411383fe33546ab81e9022635442b984b7a2e6200c43b411383fe335407f8d5309f615246aa8d5703d216bc6458bd50306044c57b853d22a2139485a856910ee1e5441d85c9096e07046a444fb8bb6057c0ff8cd501fe045c3c888490f0e1e7c6a981831aae07a42d7900b143e322c46685690ae613942768bd5184a35447f48d4f01e2262431685fe83ff07fc0d88c5e83ff354c0ff8c25196e057c07d8c9083ff32dc6a981b317aa06c45858c5f02be03ec0ff8d51095a11d62788513251a045a0ffc1ff01da06c462f80fb02be06cc5ea890d196e32646a780430a0a355c27d8dcb08ea2c2c6a985db1156060c4588117051218b43c68e1b0976356223ac8ab08ea1af227dcc991a9e12fc27d9150996f32646a7853d0362317c2a48d55193b13140d9918109a613ec6f24c998362317c6a981b300022f52648cc911927403c8bd4c9183662f52647cec1063d322e5858083191313c47fd809e990316bc04190c693d300ac12f490d806600c462f81b717a9177e10d85de8d333e0c0809203074e0e7434c857d0d91218615883208c27052438685a10b1913e623d850287d30d640cd8f1c8157315c4fa80ab13d2170494189ec815713e429489eb0c1227dc81489ed0b9a02ac4f88e93114e21841f489e713e637ac4f7861311bb12346f240ab87d2279c62b89f51ce626cc0558665121a27ba1f4d02913da315c2e189f4815713e429489eb0c1227dc81489ed18ae27d411588dd0d121fd42e188a71146279c42d875f1bd627bc36a8ef5080a02ac3e783e91da6065c82444f989f218244fb44f993e640a44f68c5713ea08ac27c85dd0b3e27ac2e187f513ce31f634489379ce60e4a27ccc5713ea1b34377902913da08ac46e88a7114a228c42d88510ebe170c4f3867526124bb44f78ef50cca10141f48ed3032e41240e38873024a24dc27c4c5784561d542f0497f9492173c4bf4c498b8a2962608c0f3182106462788190966315242cd4427899201f415884268c47173c3114aa5954a1dca579c0fb0a9a045a54dc04b1e09272678e8db71b7526e6315861b215645fa027d2d9009e2cc2197c32f07fd15d67da8575114926de29486c890e30d3462442fb962a19dc15f841723c20bec1558a9a8edb19b439644759e862c421c9cc571d6611d4233914109a62f24370867510e237ac16789bb1392273c3938ab9011a0b24016876d13660e4c6e148b98d5a1afc2b14871a4a218247f28eb308ea49446f284d30cea380c86a86e109b20f846f5822b0bba167c2d485591c5601f413b8631136e26e4467884111721aec5058af3131a061c4384c79a38e45342534c579fca26323b0c1890ec1230632b88c11d15) (ReplayFast.packedGroup 6 0x5bc58382f10afa07f45b5855700da2ea459a801516a507f608381fd20962dbc17885690bd2179c02d84ab113d05060a0853d00aa2b9c0ae8b6b00b6201c408879102de204c583809d05e105be028900c82bb0e3455985eb0bce155c2a88ba916a60a741368b3f07560ec436441418a7a01545738051156617943e187c90f121edc404881d00b62dac2ab855117522d4c00a8b3500da2dfc04e82f1013f4034583409d8bd2179c2b4858116de12c4249406d898a045412f88ff055600ac11c89eb0d0644a202ec28d05222d1c08a8b7e80b717a42f2809e80ab0e3455985eb0bd2179c2f2806d00b62c6c02a8e1f00ba06f429e8559167e2adc5b5826d09e61f0c404847280ab01b402d8b1b071a2acc2f585e90bce179402a8b3f04da1f0c404809d0a7a15645b5809f94722dc204ec22b03fd015602a88c900da016c58d8b7d02022acc0d88b07075a0ec411b8b69144e21e40f7812d037a15f429d8ab70a02117c56687a316d501b602a8b5302f22acc1448299051e0a7414a8b47167e2dfc59a83ab076201741b984c9128a2dc45b5807d120615f40798acd07762adc43d8b6e80b704041c68051156617ac2f485e70bca016c70f853d0ab22dac02e8b3f04da1f0c3b788090f5211c41ee805916de08740e7904a80bb0eac1d8828680b701545a9838d00a22acc1ad812d079207fc3f681cf0f5a088202ac17900a22acc34c839d074a0e9c0e78151050e2cfc06683d106f204b40228ae316d622c459a9155006e0a2c1158b7100da2c6a028cab30bd6179c02d80511636059c0b7816d02c22b9c5bb8b5315f201541c6839d074a0e9c1438b3f20060e7a02ac0511636058457c816715ce04040b68b5302de2ddc02e815d156617a42f385e515ca05f485e85690a7a15645b7916316d501460a0805100a62be40af81b115cd014e0fe851280a3050402a805d0bd22c1c0288b5302e205a40b18b7715ce2be47c18ae5039e08042b48581159a06e45b74051960e0274573815f15f205ac5bb80fd028201540298051156617ac2f4809f0446160c0e78201159a0214353877f0a2d027e0a083d6813b050402a805300a205742f585e9037a2adc041809d04d22be407f87570ee2027a134c1bd156e3e0c0808327039e08045b48acd1e2a0f545a38b3505a609a204ec1bd156e020c0a0805500b605741bc839f166a1ee43ba809d05a648c45a3439f8bd617943ac414180aa016c2f585e7071a05045bb816b02ca05c45738af916a606c41d28b07167e09b43e18eb7073d1d661ad837912610e7e0de8ab70106027e04f84f116e105061c6805300a2016c2f585e90bce218457c815f15ce050459f826d0f8606c461c414190c22be40b18b5302be2b9c1c6805500a601442f585e9073e2da40d881bd160e2adc0f380ff01061d5c3ac87710f3244c40a08b6b0ad2033261ccb0701fe1a9c612c083181b06f455b4ba583622c1a498c24916692186115838d00a6014402d85eb0bd2179c4308acd126203e40838101160e2b9c04281690d4e2d4c3e183a504da2cfa498c38d00ba016c0ae8ab30bd617a42f39093209638442b4857d16de289c249881b0f8e09b4498486180ba016c0ae8ab30bd2179c07688612126412c70885690afa2dbc513849310361f1c6068931967e0e941d58b53050e05a4573486180ba016c0ae85eb0bd2179c014814f126204041808ae702d22d4c1d283a7167e09ac3e4881d09222dbc2608861174930362f585e704d609b4180838d01a600843b94ba198ea31440f38c46925b2e843bcc77903da07a45ff4779981a07cc64343758106038c644400d80860a541b1892d002e1de43c6800d06e9305e33b85a90b4e27ec34946c58eaa1b125b6ce9f16d9133e26784d10ead2f563ac90f497a3173c7d64ba78332423a5cac41723c12e061d98f3107692d7e2698b8496a30b2c0cf83fe965f169c03e4b238ce64bdc3aa8691055e3cac2ed819921ad2c5629185cd0ded09ce1398b9490bf009401080a910bd2a5e1cf88c890af2a5c42b4b139b520722188c31105ed107e20f824688cb1194016495d85ce25744bc43858692088c9018c1b074e0e12588c3d104a62322585c70d144d2bde0cb82bf088d2bae94189c69407280c51584f714bd2b1e222822b241e064c46f49858cee26141988f4b0fa923364668199894a0662437c4790059136626c886e884f1364213455389b2154a46fc4d911bd27fe26c89fe957f136462c42fb89b20bea0a3c4d9028d250626c8940956313645d34aa589b22e021f9c4d907e52a6e26c8b22952713645494a0989b22cba3f4c4d90fd127ee26c8b14865b136419649f989b22b1a4f7c4d915d5264e26c8992909f1364427444789b2111a1bbc4d906ed030626c80c0874713641d149eb89b2459a08ac4d90229196e26c865a8233136408c440789b2101a326c4d90c9922be26c88ae8a73136429c48ad89b222b2447c4d9111d219e26c886689c3136427041a789b2069a441c4d9110521d626c887490f3136443c487389b221ca436c4d910d924f626c911c90bf136442f485d89b2217242cc4d910b124be26c8e3e90af136442b482b89b220aa3a2c4d90e891f6e26c87da8fb313643ec47d589b21f523e9c4d90fa51f3e26c87ce805b1364016407d89b201f20f8c1f1191924360ee8c1691f7300c5ee85c1179d)) (q (ReplayFast.packedGroup 6 0x202409c8ae700162dac051c4b500a9002e5a98009167e0a3c1c685eb0bce09b43e187b702722b9c0a78b351736001c5bb87c9109601645bf87891d6e014426388ff0c02097c167802b090e44a429e84e50162045c55b800b0145053e2f585e506c6092209cc00716ee2d4c1c685eb0bce002459f828f04da1f24425805916fe1dbc3d487c31d6e05cc0248b6b098e053c58d81b1037a2c1c55b803102a60abc1558b4702722cd20a9c38d0bd6179c0048b3f051e09b43e38045000e2ddc03e80d509062dc20a7c0510652089c5a380d5055e24ba024c38d0bd6179c0048b3f04da1f0c404800716ee17a42f284b5002b151c2384009800e2ddc55985e90bce17941d283ab07622d4c024853d002a15545b584b508e2203c4038845102601645bf80090b761b2429483bb00af2dbc249856d16f900260038b77074a2d4c024853d0bca17a41d583b1156600542aa8b6b096a11c4407884500b22dfc40487ab02e60eb45b48051166a0a540048b1b00ae035410e81e316f9015e152832116de2dc40238152801301440de8ab700122dc200ac049074a2d4c1d883ab000e2ddc1c68ae7173600543f5886500ae2dac02c8b7f260a0f7c59a40598bce1794387829d097a18a202bc00710a6012200acae70a7a2d4c55985e50f121edc00a8b35046e386437286c90f9e14a45738b771fce2c1c1788089039901261d28b53000e2ddc1c680510bce17940248b7f0e1e0a7425e862910961fcc1e640558bd217942a5847080930e945a983b107560e3455985eb0bca015413483b107562acc3588059034e01245a38055074a2d4c0038b77071a014402384af16e203a402b8b6b08be40644648b351c3e00d457383631e7901660248b4700aa0e945a9800716ee0e3402885e90bce15a42c28b6f008e12bc249881b10261fc46fd835b1c3e2b9c01991b316e101260b7814f02a22dc411085850a662dbc02c80dd01c62b340248ab6844305bc02a83a516a60ec41d5838d156617ac2f28b0b04421b220b7c055074a2d4c1d883ab071a2acc2f585e502de09a63648a27044316ec70f8b3515ce0d8c12487b70fd60f7a0b7c3b107562acc358810b02de01640d3cb6f098617d20b7c3b115662dc407380dd16362b34100891a80b3001c5bb84af008e01541d28b5300a22acc2f585e500ae2dac48f88c9166a387c01a8ae70eba0d8c5484057800e2ddc2578047071a01442f485e70bca00dc88180610fde2074408849308e2165c2a583cb15ce0d6c70f4055854a0e945a983ab1566015c13482950532042c59a8b47046e247c5b5816f00b2222412e81730c6601520b7c00716ee01442f4856923422dc202cc2e309c2118a02ac5e90bca01f45b880f3156e13bc490400782f2001c02a8059167e0e945a98269053a15f48a98b7e80b301540038ab3051e0a2c148805916a62cd45bf870d0afa16041ce84c906d10166147829116a645545bf4055800e0154573803302f20e3402885eb0bce016459f804504da1dbc0b78b1b034e088456680d90eb612a42d54221834e05bc02a913f038d069e1c685eb0bce016459f826d0f9220742f481a682df0e342f585e700b22cfc13687c9103a17a40b781a78ad2160424b8b6e82df0e342f585e700b22cfc13687c30f12001c02a8ae702f20bc4583816f0a9a455c5b5405980b22c6c2ec8b8282bb202402dc54d00b5050615087da823b16045b7804700a20274258916c80b30eb45b48055074a2e6c5a9800715ce0e34036805916d613140a08b7d03c645c43d487ad10261fb41ef8b35013a04720a0c1790b55016602c80550a9a2b9a036c0e716e101661d28b5300aa2e6c1d883ab000e2b9c1c68ab30bca0b4c4a78363166a01643648603216e2dac5b7804707ba20240a98b7080b30a7c11b81790d62042c2be8c1b22a642fc262845f1e8a069c29d400780aa2b9c1c68ab30bd6179c29e806d1636001c2ab85511752307c5a98b9b16d209a44a78363166a0164136815d167e04769828b7e80b31dbc3d48b7d03c60882003c06d163614f402a8ae7071a17ac2f385e516d6047400383a500b22cfc0a0826d0f861e2440491cb07ba03e48258b6e800f2dac003811d00da2c6c29e805515ce0e342f585e70bca2d4c13482870d561acc37282d3167e0ed413687c30f12202489583dd160e2dbc2c08aee85a70e3470c8aa316690a1e5b5800700aa1592134cab3051e0a7414a8b3f16fe2cd41d583b10e81001e0368b1b0a7a01442f485e5021615f490d81cf000e017c23888090f56278c5b840078afa042c90d806d163614f402a8ae7006601442f485e503fa11c440488110f2244ac8e58b07000e081c3ae80d9159907f62598b7080b304740e7806d163614f402a8ae7071a17ac2f485e70bca0e841d28b69167e050413687c30f8a1e2440487812256472c2388b07001601641039123159905061468b45168d047629e805515ce0e3402885eb0bd2179c2f2835b17360e9459f811d0f0e1e343b7880d04da017c238406d8a7a0154573817900a22acc0368b9b069210541d283a7070a0bc45b88b3f13aa0804583804500ba2dac56680fd096603743b5406d8a7a0154573838d00a22acc2f585e502822dfc08a8b4703fa204402d8b6b0aae15440368ba9166a13d45a9836304923a6c6fd41fd82822dfc29e805515ce2acc2f287910f7e) (ReplayFast.packedGroup 6 0x1674711911680131e4c0028af907da2df2003c807006e002400a8b770a96001c573401583fa202c3ba8811100e00dc0028af9008601442f585e916e2005406a80f501da03c40308b47159a2adc02e8299052602840408b3f16a62cd41678757085603ec573401596e2060c0fe8807102600dc0028af900162dbc89e8b7c80172044407800515f2010c02885e70bca1304458828900c203740748acd168e2b7c026886d054e2dfc59f8b5300ce2cd2004c8110f22001457c8009202e2b9a004c807006e001e0028af9008617ac2f481bd03622adc583808301fe1d5a002c0510bd21794003800516d6002c573810115ca15a40048b6f217a2ddc25a8015217211c200ac00b15ce0404003800916de42f45bb80050a8e2daa004c009000e002c5738f8304022b345728569039e014c583800516d617a425581b901ae3032005c0070012014c583800516d600dc2f585e901fa002c1008acd008202143ab880700b5002e003800900a62c1c07e800516d601442f38fc50ad2002c40a87cb16de16045bb854b2056028a005c00502ba2daa004c007002a2c1c0058ae715ca00242b4803516dd002e0058015160e2df41038acd000a2dac0148b77096a2c6c028805510121eac0984015800a2dac0148b77096a2c6c00a8ae70a960154811912a802b00145b5802916ee12d400385e90bce1794572856900122dbc22c881510120052004cb1b00da001c57285850b0e15a40028b6b00522ddc25a800b039e2c6c0288ab30bd61794004835b044625145568b3506e22d4c14a87b1044900a65be8179000e01244a88b0716362b94573815701f200a400581cf000a2dac028805916de130405e8acd041a03445b481a518f2233a02cc0510bca13ea024c00b039e00145b585e70ad216045be8b6f09561164402884d006a45cc5834035800a2dac25585e708b220140058b1b00a2081c1048acd215e2da2005cb1b000e3e0c0058b772212071a005c0071f062b9c0028b6b00a212d42a580551012204441887910b3644ac2b48e5f160d001600380051f062dc401a8b470bce179402481751f8a3d8400588250f7601645bf829b0976189a02cc021004e00a45738ab300d62d4c4f78299029e097c59a400b800a001c0248f610042009c0148fc502ea002c5838f8315ce2acc3c6805916fe01ac5a989ef04be0b8459a406b8a6a432c035836f0e12157202cc78d000a001c0248fc500162c1c7c18ae7006600d45a38b7101d20a6c08e8fe716ed012601a8b4700a22c6c02487af065101260028b71000e17a440b80491eea15a42c0914b16dd01265b88b770972206401a8b4701d21462005c007000a3e0c5738033006a2d1c5b880e900a2014c79091091cbe2c6c5a98b770ad20a6425c8049106e20d43de8845050a386c0a7805916de011459a8b7f167e08dc8b0400596e200145bb84b9039e00d45a380e90016080c1008b69159a0c1c6dc803880171774002c035168e2dc40748007156605e40438b1b00162c1c0028ae702022b942ac8e1f217a46d42be817d128a2dbc5a98b35008e12b449d400b839e2dc401a8b47000e17a4083908d15c2081c85e8b690ad22b345b783072296414c01c40058066021c58d84c502f2073c01a8b4716e203a402880fd013a00140428083159a2adc07582891d0e3854256800a813b03f40438b1b0066073c01a8b4716e203a402885eb0bd2278c70a87a90a7a1d5c02390b716dd021e0e78b71006a2d1c00385eb0bd2179c029820304022c1c5b48acd02860c1c020808516de00e485e877f01f20404353803315cd01260288b30806b021c2ee8087163601245a98b71000e01442f585e902f2131401a8b7f055e2b7c4978acd01e6010455b8031010202740ab8ae501f22b9c5ea853d0b5502762f485690b022df45b78a8d20a6452a01ac17901ce001c02885eb0bd20a7425d8035166a0a9c03e890301e62b3455b8041006240d4040811d0eae03e40ab4035853a001c01a811d15c22b945838ae7064a053a043c04916a6001c2f385e5010e2ddc26281150fb605045bf8afd054e2cfc59a809d1eea2b94101820115ce2da4566836306121ed204ec0350bce179404e811d00ce206a043c0f502ea01245a98b7100a217ac2f384b9013e013403e8b3f05120abc153804516fe2cd402c803510c6212c42280610ede0b5c06e826b156e2b3418080870402034a04fc5e9098e12fc5bf8b6f00b2218c409848f16f90126003832a80172dbc29e90b68013073c70f853d1245001e0288009167e002c0bb83a116d201245b5800705120a441468b7f168e24bc07a80ef01e62c6c5668ab703be0c243a6405789222dba003c00716ee015c25c8b7080af0e342f585e700122cfc13685e50016015c3e4884b0f8e2b9c019804916d605dc02280510eca03541bb862716fd015e0248b6b00160e9c1ce8009167e0e3455985eb0bce179408085551c3e40bc1ad8b3505164012024c00b07422da40bb8009167e001c5bb838d0bd617a42f385e5096a027c573810100920a2c148828d166a2dfc5a3902f0a7a11c440788070f8e204c1388309159a2b7c2618056813f001c5bb84b500160e845b48009167e0e3402885eb0bce152c02a880f10221f1c3c8826d04e20a341808309168e2b340778a1d013d002e0048b3f000e2ddc1c685eb0bce2d4c147826d0f86))) (q (q (ReplayFast.packedGroup 6 0x7d4642400f8ce22e8c5b0400d899223e2004c23d13bd00060008d8f008e31c400485490002363c00a8cb1008e31c407d8ed109723632004c001002a2ee2000c0151962011c63880fb02be2e1c00280011a0a00d4004800d1c2a087c29e87a90f561e4c3c4887721ee005c2b4851f0dba0cfc1e090911ac61f748aa8367052e364a006c00d1b1a00240008d05006a0054658804718e203ec0af84ad0976362c6c98e15043e14f43d4879310ee43dc2b4803e801b00240008d05006a0054658804718e2057c01988e880130134000c0151962011c638815f0066010c0c18d8d1b22002495081e903ea03b46738d870dae06cc06d831917ca012c69e80e309e2000414692271b1212b425d8d8b1b261d447608d631a4e0c7c00640099b2236340c180151962011c638815f0066010c00787870f1a1e4c3bb88770ae6362c260822b0462264c144801103662f9407182ff1c3612ec0048c8f1b2500466c88ce70b5e16e44b7400f845636446c68183002a32c40238c7101f6057c08b8af30a7a08c46c484c500fa0a2464e8ce700a2362c25683130ae6003c0088dec80a3364429e8c9d19ce16bc8a8909d12dd01366828015196207746c840479b1a0054658804719ce03fc2f08d9103d216bc0de837517c901260f48c80808f06c42f0404182c2145201fc38d002a32c48aa8df7072100de0eb8ab4806b039c6c64015802a1782018c4f101c600a675c914e802b176c1158d9100520bc467385af1b1a05d45c48f752126480c07c8109021631c42db80310a7a00546c489d5075e00d46c34015a40631c46c885af096613b423685c703de211c6c3878b0f660052018ca590a9a455c6c440299b1a05d42b485a30b02362c25680290fb2012c074803101e224f427e82b11a7a364c30885191e7e1252014c22b1b2236342b485811b1600c40148d870366339c2de85af006b07bc4b740299ac616046c585a30b3e15a46c681751712080c0ff8c7102d200c40d9893d0052339a018c37d17c900a61448073171207fc6388033128e0df46c48be5005203a406e8d490fae30da014c4ad008e1d6c913881309ca115c92a4015822e05a46b1400ba4063e0c5858e1e801312ec25c8d93022a363a003c52911dd001600a800b156e2dc40048b1b01ce001c5b5803516ee13140028af900a213c44f1813b039a15a40bf85590b55005600480151635002e0048b1b000a2be40058b7100122c6c018800716d600d45bb81b715ce001457c80fb01ce01444f18e150f521eac3d7853d0f261edc40c90d90ad200dc5b7845b22a2139428a928100be2dfc80c9155005100c60048b1b000a2be458381d116e2039c02886430c9600c43d089e3221a1ea43e08b7d0b5e175c844818e806f2dc40048b1b00a2278c3d488130bd2179c256849080631eac0048b1b000a2be40e88b7101ce02ea004c00716d600d45bb84c516e2001457c804300a217ac2f48183006e2c1c07f803f156e00c407180830d4e1d5c3c3877100822b34076807d051200243ae8ae7095a453c806894d16dd01060028af901fe079402040098bd217ac0028af9006e2c1c07f803f156e00c402180830d4e1f0c5b880e3000e2dac01a8b77098a014403982890eba002425d8b7e807f00fc0de8ae6807f001c5b5803516ee13144f580f1000a2be401b8b0701fe010c02885eb0bd200cc01f853d022e2f543c8807f109201242b48b7d0ae6287c5b784e5072a02cc31682548093001457c900b16f900fe01a8b77006e2c1c01f800515f22df40f484b6807f060c0038b6b098a45aa01bc03f006a2ddc0038b6b006e14f40028af903622b9c07d8183098a2dc402180510bd6179c0718c93022e2b343c380ed0dae1dbc03e8301051209ac3b58b3f09762e745bf4037800e2dac0028af9006e2df42b9804c806f001457c800716d606c45738b71006e0124026cb6f2176454433d81b3203901262f485e7024100de0038b6b006a2ddc262800515f22acc5be81f303ea2b345b486d7062e18748c0845b1bc900d60028af9006a2c6c01b80fb01fe2e94573403796e200d458d803700920154583804d15ce01440d98ab701c612e42a4847480ab013457384b9221501360028af903622c1c0f48b7c807f06cc55b4037806a2c6c5b8803715ce001457c803f01fe2e9201fcb71006a2c6c01b8ae7009200fc0d88c25160d01260028af90ade2df201fc00515f2010c2f585e9007e1e5435380311819010606e800515f2010c0204037806e2df2020c5eb0bd2392201bc00515f203ec25c856f0a923b5201ac21b0b2a1772014cb53029e2cd200ac00500162be2003cb710bca17a400381fd09da11ba005c1dd16f9001e0fe80068013001457c85eb0bce05fc32d88f916a6430c59f4007800e2c6c036801515ce00dc408800916ee001457c804300a20184144800b168e0a641498b53166a0de4712400b800a2be40218051102200dc030828900122ddc00a8ae702fe201c40985e90bce2dc40058acd01de22c402b400b80122ddc00a8ae702fe202c3ba8807102600dc0148b6f001603cc3ce8ab6805317a42f38490802b20443c8800515f201445794009800e2c6c4088791000a2be40048ae701f6152c8e54009900e001c58d8009160e001c58d880b108e202441887ab000a2be402886490c761a8c2a381b7156e13cc3c185cb0b8e) (ReplayFast.packedGroup 6 0x265a183c09d14c10bfe04e89aa85fb027436f40599666114402c42f59fd242ca179c9fb14120b32176cc3b01ba365a171c8d90f9d0b8604e8a7685af0274543405d86a60172169caf10682102428f86dd05a61bcc17182d705c10b8e320864b12290b8638c876307d618ec6f442d785ae061c2dc42d785ae0b4c3798af10682102428f86dd05c60b8431e42e385ae0b4c3798af10682102428f905d122a224c3258de707ca0b862e0829485af2bc436e851f05a61bcc3a9834108120b841a0840920ba2454449864b1bce1b441f242d395e20d04204851f0dba0b4c3a98f4305ae1c0417089150bce2a02170c6d10c790b5e28f85691442179c37e89150cd6138c50942d395e20b5c1698a1885af2bc41a084090a3e1b7416b8a250df24ab4941842885af2bc4169c6cb0bf10af6346809684f72e9c72684a504f50ab604e8b64854f088c09687cf0ac90a7e04e8c6f1515028e04e80a2853b02744ac429b813a29b207bc9fb01ed05be3a982350ad605ba065c4450b2209e441581950196378214cc66f0e390a5e22a8b8508a10a5650a8a788527088c7a9874523d10a461a98867059a128c6d5428f8e3636c47b88766851b10b4517428b8e1a26da143cdcb179d091e8968c0f0c6d02763a7809c82af35e42788be0813b027427286e102ae1d54339824720ea24e40b5c1c10bc102763708287013a055c3aa816b0bc608ac06a8673048e4a8c20281c10aee16b4514416b8eaa1784370875502d638dc0e0867e82d71d5404e8287045605ac2e886e102ae291c2458da50a9a091c0df8c7e851335fc2d78ce0850f02740ab86e116d90a1605580d4813b027420f81570eaa0a14211873313da29c44cf8673254628bc6d78886850b0a1420f809d18ae055c3aa8a7901aa28bc2178733133e29c44f688871a52187c6c28696850b1d546ef409d98ae1d54339809c850717845a780430ca9090e1218dbf24de0b62139cfcf08a9086622280d10432052c46f42718db626ea136cfb124060712135c7e71fd10886393822108aa0d4420086570cc2222c285422187fe1d0c1104269885e06241cc426197a2378c287424b8f9e22bc095812504931b9401687cf08f2157c8528b2e847b329467e81dd1ad103de17b80f7049601f211bc75314a908b60ca923c844f0d348f8824d07060a8c57441f18b72177436b90b283d707ac49681f11825089620981b1043d074e0e98c0b19ba078466241d383a630540eb8c2c83a7074c0f68d008093334469f8bd31a82012464f42218cc2142a10fc34b20c1079666e8c2d03ca32a210ed0f3061e0cc4101420d85da48fa101cab91fd1066646681988403274472782011396080c0cc89c50413174c2e68aeb01a9066672684a503324adc286858b209e1772101ce4f1396080410180d50ba623344e242038402080c4e285cd15d5080e72788cd139508067da89cc83ff1a2c33141fd84ae013403e41df8736457a00ec01d14d9074612e8ae883731c9c585834b0802384c54b823f033e20aa0d3c727115a0b2c01641a5856230620c7c2ad118906361538fca82ef0f441e9807c82a71a4c153860681ab06340a9896f01aa063c0d289770b8625a44ba86750d9a069c4b886651d1640747f284670136256c0bb8bb3058e226c449861f0c421f346d8884112e60c8c97882dd12da191c3fa41a782a625bc0d289770b8625a46f580d4834b1b8406a418f82d6054c4b780d50dc225dc2e189690bba08bc1188aa50fb23a3423d8f4c831b25e40b581838ea6176a0b5c0d50dc2060c4bc875302d5060e06a86e112ee167c2d4818302a625bc39c85c312d24a7426980af00fa494441d8bad04ee10f20c1c5a701a905f64fd87e682ef03544a986a90a8905ae39180d50b4e16a44bb815312de170c4b486751e3239fc4fd8a09022a4bb4157833b206602bc331850309aa15642ab84810aa207340e287030d9213641fa41539b9603560a9816b01aa25aa0bac9930bc505ce3838e9482df11343a5416b82ae054c4b4896b02de25e4398816a82df054c4b4896b12e211ac20f895b164625b428f86f90eaa1ccc4af85f112ca1cdc0b5c5bf12dd05765af925082a71b144bb815312de17044b541578eaa3caa0a9c4d7021e42ec842410f89ba1c9433d909d1e923a2c27f8089021e2a7c4479183058643ca0a7c9e92251050e7718fcb062a19dc59c41418ef207d40fb81ef17f104ee3868fdd076d04e633b844682172e5409c82bf02160bcc22341398366042a091c197039104862e28f5881d703ac4bf8a8e823b48742ad818c822f357c65181f3184d042e15f92c481ff177c6af40fb93ba26f207cc71f10d6262a078c65d0a0d03ae52485d30b9a25ea06cc39b08a9035e33b82fc81ab25dc2e28968817b0084013870d107d02ee24e82771325028e2108fed0001028611a844c813f105c57b409d8e4a1a6a043c16b1661020606c838a80ff1b041f9406d869e1fa2026c6e5009900fe03d803e809315bc024406b8e722572033c41b10bd00f604b803c80c300ac74c405f8ea6178202ec2bd04e5016e294861280b30bd42fb4057917208b2022c04502450156757865880a3429c7658282809b11fc55892c8808704542ed403f8dca11fc85f860a806b14a4219403384c223aa00bc1ed1b05005635586a4802300446578ce503ce360a008c5ff19c6)) (q (ReplayFast.packedGroup 6 0x5341bf85f905a62f3c087813712c2392c0ab929d09a605740e083b115b6360a0a6c2d3179e04dc1ce816f02ba05321bfc13712c217e408785d1050d04de1ce82d3179e05342fc82d3179e043c1ce828905ca200c09b8a170b9a37ac2ea866518fa4252172c22b1c950b4e6e5810f874e043c6e682e510060fac5ee839d15e20b4c4fe42f5880a0f02087c10f074d0b9694180a1021f37342fc8dcb2506043c0f8c1f10b72023c859410f92c2043c6e688030ba6372c26e8725210a2b2c85d8e9f05ea2b5c5f6410f9b961374392810f0bda16d429b86710d62227490b42898d9a2b7209bc16f07be200c14489e105ca258409b85cf13e6063437985230bf23e94452882d0af212346f28bec85cb02ac144c16f073a0a245cb814c85130e7420689a507860f220b7c39d073e10244fe40a5884a0f5c17280a50ad605bc22a814707060b9c1e58d6d031b170c1ce40a585ca10941eb80a502af0e740a6c5c317d902960ab8d79014614444108eb7014a0a245f040a5880a45e4052814d1862012c691818d06fd0a262f081b3051110962128fe501450b961eb8e67179e2d9c0ab8a4b05ca1094051415796ce35e4272815709da35d423685e108df08bc1188abf072a1432236c21d04d504be92b92dd025d1126420851d20390f761ee843b069e11248f58883043e271c235c5c11385112622483dd08460804451875f069e02ac6e1809f13190f7690c834f138e17042e189c3126e2702114d1eb1f9e178411483dc82df0f7c0b7429186a20a42130c42f04c110ce3a98a7e88531d4c53743bb874210a20fac1f50775104620d84328473106c11c41b9882206e2213c413084d02861ef80a0813f19dc04f43578ea60c9203fc35700fd0836079820c88bf07b48e64441888238c2026c079009910de21b879e88b31b0454d424592920912085c67b04a2042a22bcf891f16429c0cf888f118110fe38c8dc32122224a21ec42f07e50316115844501890ea62f192f910d90e2e37786f914d50dfe85391b6866b05fc45842a387523e0a10bcbf718a905463e98bac81970c840e440c5869213ac0a8870d0b22032c15183d3042e164c2c680c5116105c60b681711a210c764c6843713510bde2c08f7485770c6491a42b1832e10fc83382c506fe1c9c45680d1235d0a9e52485c514ad038667a81e71985029607080a484f724246b940f58bb209ec07a8c5d10d909ee2ec827b05621a5a13dc5d9167a264a12bc38b064d094e27484f309da2eea0d0c2d10341092e7598f191cfe10f47598f190bc611ec13d40c38c9a04b46f5867104a2095c0fe824b066a1a4c26d80c3054d092e457824b0d7e023404b81c483fb08bc11881fc8187030c18e401f825a088c732867705760cc420d833900ce0bdc11c843304a6007a10fc413025a1aa410f923900ae1f7a223d0dd0d2a1f645a285e28887102c5a0443d855e131c4c9443588463eea188c9a313e2103419542598b82235212ac413000100fe33e825907d2382412a803f08f2264c016819f2479093633e82bf06ae429c12788d306221ca20dcc2bf0e4e2c2c0dc824d10550ce619c8dd6884f066c8f34239825a08bc2d481cd1ede02a4219406d8cee1934096822313f63d2c934806708662504983806d015a109c349406d839a072c1158ac880af04b4036838912fa19d46f5929d1d163fcc057847b047201f42d48056886704b4296852f0e5e1f3a218c34b08260e8c813442b86ce26642e1899e88530e7c4f644219286183a20fcfb7069d10561f3842f0ec10286367875301410fd62cb92230a3e22fc2a743f38a62228c20486a11d2e36f21f6c5c31b9e29d20f8d0b303e22b8c06943eb88821b3a1f2c6e51371056e0ad8a5887bf3a543a985e104621b3c22184410ea61c0c38285db05060cb47308e3a87bb300472a8982879b3c7420081cb059602ca023c0470bb50cb63a98abb0bb509ee2d48a088333170c532417b92da27142188a0482bb19d40ae413d84f6066208ac5951809042e976888e81af1dec25d9224808f06f42ec804702f604b42d590b509921072023c1bf036203342ec817b008e08ac1e680d7025e169c09e810b0bb206c43a386bb08020cb432b81150d210cb62ec81b118021002085c5a7132608ac085832d0a0617641ee82ab16010f762ec8696865b169c2ec81151412260c197410b82160cb44e4413d86fa17640be40d7819a009c092810500ee16ac26483dd06fa0f5409e87470d5642fc06b413d8706140c1d28aab127233d4459813c87bb10041eac6612231011e2ec8046879b44e45c58878879722cc1b143c995a60d4a1e0cdcf07410eee0f9890c84e709cc7c541d583aa084c06a43b188a22eb422a43ab8d861724672430b8046009c39740fb8d0e1bfc185409d813a03ea07cc09d01f1007604e801c874f027447d43a5813a255a1d0c09d0ef90e7e04e8720873b0274601439b813a10d20adc09d02b50e6604e8b0e8723027438f438b813a3b221c2c09d17950e0e04e8b9086fb02747f64379813a2c5a1bbc09d15f50dd604e88c2827b027409e4373813a1ffa1b8c09d1e0d0dbe04e8eba86d3027453e4367813a269a1b1c09d14a50d4e04e8a0e869f02744e7434d813a274a195c09d15050ca604e8aae864f027451a4325813a2a2a190c09d08410c7e04e89f4862702744d84309813a) (ReplayFast.packedGroup 6 0xe543c780b4803b028c33b8087003a1a52043c0a30cee08ac06a823100be15ac17384531b36365c5c984b9111630ec176819d0ad21464411882110663adc043917b18ee06f45f4419d846219dc115856b1726222c11787e71d1a11bc6b68561126a1414234893917da480c1db418385121cb20b9ca3713a247444fb40d9842e15341e78d0d03b230f205bc2ab122102d650588e10d2d023e4878ad703ba094a02cd2831b9a399c85985b900b201c47928879113a1a3434580790056421405b84a720423dcc82840599cce16e4859808f210a02dc0c384dd1b961c9439a8879035622840ce853703e21b1c35c90b51f6221d45b182c301922b2c2ee86710d161a348a881b115da086c0da80b50636232c4aa82790742016205ac0d5016a108c228831923fe40841dc8241077e03640b9823708662a142a18a8882e70e2c2e981fb231a1cfa06cc0d914d505c68d5809e82b71a2c943888a828340cc5d7405f8c120f7c02f413b98c604ea070c4f11ab9017e07080d500be08bc11881bd028204b43fd81b1037e480c3a986cf02e6113408783d70ad60df407f41418ea602dc1bb8abf0b5904e629e8121027104ee2b08b03148d038607087fb0ea61b3c7a18235089a0c5419641398b7e056a070c05f045e03840c140f78c6218bc03e40e18ea61fec14186971d2a3d0c8a986ab08c2141a065cfe9019502de48c8e94813f02dc04f40d9949229a42a18a66814307145679242806301341ca4011839e075405080d90bb200445cf8b8f19de365425c803101ee06f45d08fe70f1a206428c821d01d2352a018c01103aa073c06c85d9173e365425c803119dd00460ea81cf014208bc07680d90bb203840f48ced002233ac2b781650d1e2ac425c8cd301d214644118833010e166c626853d0a8e06f40a08ce9253a141c263912e81c3073c0ea86cf0b7203642ec8c87196a32cc2d784b914f2174c8858c45037a00c45db40118d9e2c240ea80a101da073c07085b9002204cc33a925112522102008c1cf0142075407680d9045e17642c5893f00223cd44df8ea5093606f494e804d090900460e780a103aa2c2406c85d91fbe04e42c585b919da050452c82ad0ba200442fc849b064204ec1e88992828315242a38c4d19d206f494e91508273100c32b82c5186904ce0b880d4826304d42838de5225d038633b86051115036606a80d919e232e40f48d9c81b303840f780d881ef2ef40f38be681b323dc67840b99baa302a05bc1f703ea2ffc0f08c94814305040f5409f85462e32049c23d03c6258a01fccff15a204c2003c00723d2105c15f803f237a19dc11282270526178201fc007057e105c1f487270cee00fc43888ac807f105c00382bf007e47a40cf927523d6384c11183e90e4e024c8f680d90372118c60e4093882e001c1f48984807f0e8c003401d8b4e16a44fd4007857e105c19c8677000e3a8c01f801d014100fe39383eb111500761988440800f027c00e828907220f04377839f158a2e5c20b82bf0272024c01f810f20f6108c126866b0b860de44f68689178a3cdc45288a90f4e21441ae8361078a244c48b8727057e105c19c86771116061c06a86ef0e360fa4456800704662aac532852504ca07ec0fc80b7017204cc254821f01ed09961b083c5078e086c07b8b1d1d9903de33b84a90b3203dc38885a9025612ec63d424d830e03545cb82bf0e4e27045258bc50ba2228c7208c1d000e132c1d3403f882e2e5c1c88ac5073e0f0400e809f0272024c0cf80d505120fa415f814720f6108c12689c114961a242e88b790c3e00fc5268fd9009e293a126c417057e41ec211819f0dde0fa42e18379178a229442887130c3e00fc5388fd9009e29ca0a4c70d0a5201e42d0812b029215841698f6c843f19dc78183371325024e20b82fb1f0900761c883c10dde0e7c5628b97082e0afc00e835124223c740c382bf20f6108c06a8ecb05c20d8c1a785d1099a4ac44518e412132001c14d401d87220f041cf8ac5021e0c7c00e809f01a900761a9833f05c21bbc33b84170e4e0e6c2e88fb5114a1f9442886f5072e239c440801d04ca165430f8f7f0656099c310834f06d20cc4372824d0126087a1e1c2b107b90bee198867702720f0c4ed861716860bec60b43c3882e0cc48f08727159619dc5cb845d029e00fc5b943c187820b5a003c59f0bba06c400343c1972e105c1f68a50874f4264524439f958a2e5c1bb439187220c9209cc2bf082e04e21c8c391158a241201fc6e5082e40f401f4391972e29520becb4f02fa490a0b1c163164a3402151c4e716b505c61c88aab120a03aa08ec11d0399058e0b6816302e205a45968c9b0546314a0fbc1f503c607dc5fd439d86422c4a1c1ca2f048b170451540d181a214342bf82448217042c58c888e86ff09dc03e4153805a12642f7405d817a16244ff849b00ba264a026c04d0ce22ac40a9807c85df0a3c44242d388b6163a143c67516bd087e4a087cf024a21bc2af418d8746087a0abc2250bc104de5a890a7026e0d6444741378cf64bb485383fd0336223a087c10f050e04dc30481370ea6043c0c68bed0d9e0f7c125844c829b1d4c1774137826e25842fc810f073a0a241bf82d3179e05340ab8a170b862fb433a8deb1fca3acc2ea89d91766119c716909511360b1c4c886470f9a05be30f844882af)))) (q (q (q (ReplayFast.packedGroup 6 0x5c40b185e109a619d47f2805f15c601dc1ab8de523063a7c09a8b610582395c5d18fcb06de020c5c74171898a16ac8c081699fca379474f813516c24a54922415780b23acc0ab806082cb0f0c06a416380c201640abc5bf05c105467598376829b194c348414780c203cc7f4923f028e03540aa898081eb061407a915515c642d42d586970caa13141d48061127205347f48508829b19dc34841478ad611147f4820e826324e403040479412011a097c7d50cea426c0d3412796ba0b82091cfe925de2fc208fce7f00c104761ee89ba820b0bd45ae40f9829a03542bb85c114c503b6466832a818f061c20f40b584fe0d3a052c5cd01270164170408380b203e2030c06100be2952039c1571e350186049807306c602d4052806111461d7c2e0808301ca291a030c0c7016a018406a80731d263e94527827f14010396954818c818f018407240b580c2035405a85d1014902d605289c10d12024c1b18bc7133202d403080d500e61c9c52891d904b246244f38431109e10141118f890d5219c4882885903bd02d603080d5012601cc3938363030e066c0d1819f016a292c2e88999178e2704528868923b23e7437786cd231209644f388a511461014111834b031a1ff4354812d10a2390452483bf039a1f7c38a909916f23fa403a85950996187c8128509009e3c4a05ac1b100e6067c0308e75018e1764117823103460d8c5258259016a1582063c07303460d8c52585e1003a0962049c00700e5018606388a30ebe01cc049843b032e0ac439c822b028e020c2098b2700c1020e1b182890105031e03980930876108c15883dd178a394c509409380e6065c1588739012604145ed853f112a03b2049c0c7012601cc15892b107b9024e03986fb0df2024c50040c786c601cc0cb8f8911461d7c06380731b763e24041c36301061db44cc410586c601cc0cb8dbb1f12020c15883dd0d121ce45ed89e7178e14fc36c903f1491031e36c89e6812714fc524407394a2029404980d514520d8c03989c10d121bbc31289e700d6031c52486cd1216241c39c84530c4609842e08259068a0d1c267812d0f0e207c08d851118e5031e02c87fd06ed024e04980c7149221fc080c05906ed031e0808a4700b2031a080c0590df2073c0398a2906c6292c4e085cd118e228c6e28785050a210c4cc80fb847201c2063cf3306c501ce0398059018e03b652485cd1495031e063807301cb016406a85d1149501ce514836301ca03540528189085e10f43fb85c1148e279c039899881cb2b1c04940c78d02024e0498a00814b016452540939452062c52840739cde007a038c41b044608ac02c812d00da08b420888d680d3067c165832e80a30df40288061832e08ac10890490a16071c08087d480a3017c1be80490096014472e819707ba043c82481c700c20c8c92280ef0676048c7f488730fc63ef42ee82b3019a156459d812f084602ac18883c9067e03ea030c37d00be01240258051032e071c03081231fd21f8c56085dd0ab2428c4604061818e065c030811f020a01f420083d50bb90186063819720921f542ee83350a0d0146024805f06fa3fbc034819f033646ac792807300a201c403084550126013c5b0868b04c6215a030c051009201a479290df00e60df40cd819f00c20352049c04921e64a7406a805f05ea021e1b880eb0622179c3438083010e0b5c19282e106ce1bbc2e884cd0cde0f62043c0830b862d72041c9e715aa0d8a038c051009201a479290df00e601d48d5837d0336067c87980d500be012c7f785e300c211541fb8c090e160472030c0eb06fa429c1fd907b005a1aec087828107920184697831080a301240348f2521be0df402f804b23560fe4039825b0592195c03880750336067c87982f50d264a740e692570aa618dc09e826d00a210ac087808280d30124879837d00be0724025c6d7045639d4048832e80930df476583d7021e0114024882f009644242ee404b86fa3fbc76583d7021e011402482c5105e0c0402583fb0632036c101806881070bac16a82d1179901a617a80d5021e0f5c02f8069010633dc5e182d5135217445ae83128107077491b8bb505aa17e42e8899e80d334040b18bdf1a66350416a80e480970df476583d7021e0114024882f01aa0fdc0498d01047a076c6544049905e035476581c71f060be2022c37d105e3b2c1eb810f00be01a47aa82bb246a0d647b082f520920c540228049062a3fbc0de8fe9165208ec6918cab18da34dc0d0804a80930df4765810f07ae0c045f08ce111b6012c041907e808b0d642ec81511fbe3fa4099804919ba35dc6bd8ca91a662f7c16a816509720112034c22f01da0df4765810f07ae20bc0cf819b036606c403480a50bb24a7409d812700f60ccc8c08087009a409455e86190261049e11780ed132626244978153161a050c85340a586fa3b2c41780a481d726cc1a7840d131902d6018850c810f167c4df402b80560c2a023c17101a9002e2aa800a803b0074043822f046208ac02c805f0bb60a0c07a859f008e03ac00080b506a20292075c53d038206d40758c7f1b4e35fc5f98cf502d2049a075c0eb0a0e00c449c40b580020f340d986bd18fe369c6bf8bf306c213c44f34087869602d200ec087003902d609685db016a169c4c94087825a08bc11885db050601342d385071326) (ReplayFast.packedGroup 6 0x29d400986cd01f60464765801f133e24cc3b688931b620a0a00fc0fb1cca39bc030801f1891046607d81f70e4e063416281211572018207dc06b01aa004c07d81d50472030c1a5818d03c6017c12990a70242066c33080611792223c0db81d10dd20aa400d40fb84720d24035801301aa030c02f899f0cda08ec62086ef0d9a088c4e392b1114e229442d882910a203ec5328119025a1f847b48241077e1e5c2ca8f4d1282119c12885fd14e1046652c83771dc20fd207dc7fd02ba0dda061c99f0cda08ec62086ef0d9a24cc79b8689138d01be09e8aaa80d70764035806f0232267a037c1d9047601bc8c98a2f10862b1c4e3406b80de464c0ec822b002604b46e981cd01f6061c04d8933133e030c0358a2e818701bc8c980fb0692004c3f081d904761b543668aa701860a02037c1d900de06340fb406f8456076411d801300de07dc503800706963f3c1e182b1032e41242138e53133e198416588a70cda216c1bb888f03ba29c20ecc1d903b60a3208cc1190ccd076e0ec81db047217044cd41db83b208ac00982cf0cda076c1a591931f9e0f0c15881971efa412433082cb0846109c0fd92b1114e216c2e08a5f0d9a0ddc4478a5b03bb316c33c41db83b2076c36681f50706102c42181eb0eda224c6d881dd04c228120fac1d90706210c100822b148203442ee41db8b82297a0ecc0130456374c0cb80fb02df170c08dc05700c103160d3817f046e1b340d1806b8eda226c3e6866d056e110c16f833d04821f82009c40508260a24035816f0346004c08d81ef0852031406c411b8b8601840d087fd01f1004e20d816f02fe10142098289034e1b343b688931072068c15b8de706b615a40fa80d50b8606245e88f91043a01842e0852703b2076c26584d1068e0d140ab80130eae2f2409688270f0e06ec288811b189d07d60b7806b03de2b1c06c416f80d60a24209841b080a05bc4ca81f5131a15dc133416f80d60a24209840502de1b34377876d1132224c4288db1041226ec1228349158e03542e88fb51d26108c9028a30848b098451687fd048909862e085c30b9a089c0308fb5126e08b2104c16f0512101403581eb0aee035410489b51ce60332104c405051215dc06a816f0d9a1db4449806b03ba1ff4100c0c508d507766d886ef158e08044e2904d0412148c1f1828e82df01ac1448413080a2734519857701aa05bc4498343158e28320b7cef50b8229ec52f85c304c101ae209841b00d6069c5198843134901ae144806b02de1bcc37881a1027a07720b7c28900d605bc146c5c102ad05be2028289083601ac0bf80cd025a07bc1a486cd0eda2264428889b0f9a0ad433686751bd6058c0b7861480d7104c20d840500d626540318bc713b217046f5899a80d71b3437786890602104c202866d10864b2c79b85cd084607c40358a2d045649943fe81bb145616fc94e8060851329d4202841b133e1b343b688931b62104c141c23b03ee28bc42189c7158e03542178fb51c9e086c09e8a72850328fc4d7884313ad09ce26685771ef60354062825684db170c53a426b8d9a1abc6da4267958e0352132c18b1d261cfc7ce8fb506521be41ba422991da0352112c8c903860e1a039c0730696178420982c5044a08a40f142619bd6018212dc43906fe20ea125c24b1d4d02566b8809482171b8c0854139824204e404e423980b2001c015806d00e313941bb406d9fca0182015c0590055019e0fb85c3042d00ae12d8239083604b40158677044601c403685a711ae22e44a0852b05c6019c15e801c84b708e420d80b109f201b2034c28d0475017e02f8068810f017c043404b80be012a099c05f026505ce02f817284af017c12b425980be0c72129c05f04e5093602f83b08477017c53c423780be0a7a11ac05f12b908ce02f8294845b017c599422180be088204ec05f0139080602f8200844f017c501421f80be0e9210ec05f0a81086e02f86bc842f017c14e420f80be3d5a0fdc05f17dd07e602f838483ef017c5a641f580be2b620f8c05f119d07be02f85f883d7017c27b41e380be3d520f0c05f06e1077602f8a8483b7017c49541d980be249a0eac05f08a906f602f844e8373017c22841ab80be114a0d3c05f1511068e02f8a368343017c537419d80be2a820c5c05f0649061602f89f682ff017c4d4416980be290a0b1c05f14fd055e02f8a6282a3017c51e4143800e0142093c35f23f9036602f89d0819b170c03040a185c2049c50d8007145d01de0db85590a0601da047c1c50ab2033203bc08100c1003e00780770ea6023c03084d3076205c4759408f80b204840a8408181aa023c0bc826c80ef003c03b809f010213242608b3d0caa3f2c284409f80be001c2b58452810316ac02f800f0102134c1d881691d6502062d5817902fe027c007805900ee035403080a102ae050c508821709da036465e8d0d010230f20a1c14304d5055e02f800f02e2122c9148671052d02860e280cd039a0fc4050415181060c1a04fc077013d003e03b800f013f176462e8992801f03540ab809f15c6075479286cf00b205442bd817109a637945d685f916663a7c09a8aab171e003a0abcae300ee03540bc911f11ea480c2d584c90a1a10741818b0d043a2caa066c5030261028603b84c5019a122c92a89931476009456480a0810701dc0ab84c51326)) (q (ReplayFast.packedGroup 6 0x86c47e403b8e4e0b1401d8fb704f2066c456403180060164025805100aa14fc0ae803080ab015431a86331326016400d868b0242018474581710bb9015602c801b00aa14fc74f82a680ab0bf41ad907700b2006c1a8872700aa134c26f82a7027a261c29a882b13f247fc02bce8102b6143202ac05900361c9c0ff88c10ccd014634a8c01169e48442ed867106a2178405d850705fa0144007404b80060d6c02580a280a3130c38686710ca62ab4123404b800601641ad868b00a2035402b813d00963a2c97688ff00a9015e00d8429155610f45164055a53a02bc3868e9f24a22ac48ff85a500ca27fa028c68b045601447458e9f0872177455885a502e1014602c80318cce006a001c7e7000600c2025c01b01aa012c146823a809701842e18a73145e026434286248063016400d8fe50ccd000e7f280610fce016400d8031033219dc2cf870d0a52392c79a805d0d5a000a018cfe50096167c38681490a52392c2c482310061012e3f3805900363f94030803580b20662015c675056e112200fc40500a1006e009831f05ae1b4c00d801f042e043c1bb815d042e0b5c0c5822b05620f0c2ee81f90d12045200fc01f00360c1c1708013063e00ac1a08327006a16fc0304035853614fc0ae402b803e0a6c170801b060e14840c582d700260c7c369802b0a7e03542e886f701d900ae00f829b05c2006c183852103160b5c009831f0da6078419383770056233419588690dee3e6c1be83670b5e1fe47ad402b8cea0c9c183818b0dde0c7c1a7825725a61a2496082b924b210141be88a7065602c445b87d1093e140c479824f04be49b200fc2e100360c1c290818b05ae1bbc009831f0da617342cb803506a6007c44288910c3e012c37b832b0e1640842ba802b04ad012e16b801b060e004c18f82e1031614842e68597006a0d4c1a0802b064d007e0c585cd1b620a3c00f8341064d00d637786d3067e0bbc473402b8316173418382d70dde007c452882d148a16fc2468de500c1007e0c585cd0e7622d434480b50655006e0c582d70dde004c18f86d305c2078400f800706ce00ac29185cd006a0cac02583690bca19a400d835304fe09dc1a7868917d61fd426584cd114e018442d929d015e0cec33c401b8cd217942e68523067e0f6c00d88a517d63e940b2404b83160b5c377831f0da61b9431583e523521ae4385824106a6043c19f828f0fba22141b5863911cd00d60c585cd05ae1b4c45a8b15114e228c19f885b1c820d4c6e483691bd601842668299018e4262015c2d7063e062c14d859f027a0cac2ee822b045e08c406a804d0ba20da47498eff1b91007e0c582d70dde0c7c10b83270682007c14d859f10fe14a406a85d10aee0624202837d112e19dc1a783311f2e02a4386805d0bb9007e1938341042e062c16b86ef0da6148c1348b1501aa0cac385801b003e3b14225864b0c860da43fa8671252a18ac453834f04ae1f446c0401f83161734193821705ae1bbc41e88a52132231c0c38219069d006e29186450c923ca43fa40138026062c00f87fd00aa00ac14d80a50036039410b8327158e03542bb8189080a3e7c025401b803610140c587fd05360d3c34487f511463904052853d04460d6c01a83e10e4e0d2c354840f12fa20044248057213213342e54035803610140c587fd05360d3c34487f511463904052802b006a374c0c3804ba132133408d401b83161ff414d834f0d121fd44518e41114e1f34052802b06ce006c12b806a80370ad4015812d08261aa400d808300963f240fe8e070609020e209812d003609046e981cd030e026c84c863f05bd01ae0c587fd05361a243fa88a31b8a229c0158367056a085c19383e70d3a035403588f100c100d6015812d0446176411585631cd606ac83087e1006a07f4703406b8ffa23b42d385a904b5015e0c38859109e077c7c4405580260b8200fc01305c2015c11c8013003e0ddc02a80d50cea3a2c94e8b5f1d3e085c23b847d015e026c33a92ed031617441c6817704ca089408588a70482406420287cd108215dc19182d90611007e11c801306ee19d49768e8b253a007c22c8e9f015e19d4111847700d645dc558812907a6085a035cc1120321a4a00fd29d015e19d497682230e4e104c00f8ab9118211f4085910502ee457c102401f88260d2c11c818b250a0ff406a81870336174400f84571146018472084cd0b7e16cc1a682ff0d3e1a8c3378bea80af004c211805704ae104c7c58377026e230202bc42303163eec02a839901a90156158822b158e177404e80d10105007e0c58f9d1f4a0d3c21a82648027015c03580d5003e031407d8013047203e4954805f01f24aa42e883490b820ddc02a8a5f1336270c33a86ef1f6a19b434482b5114e22943e881190216296c2fd864f0c3e49b452e41199f6a229c3e892a913861a24366867506920efc5bc8c050c3e16549368a5d0c9e296c102813681f317041c182ad0aed015e02b802b800e00aa02bc01f019a004c02b40c5823203ec1a4801f00d6035400981a3031203e4096802b12fa031404d85c3039a018427c899281f301ac00f81190346055c2df806100da08dc07c4119803e004c003816f051903ee00f80fb000e00ac03685bf044d03ee035801f0026170407d816f044d03ee1a5818d03c6066c2e180610cea2d7c0ea8456803f) (ReplayFast.packedGroup 6 0x483c2ee81f116b22ae403080cb182e04e2007c00d00b203541168cd916b235ac6b480111aca075c55c81331f0612ec67e856918c217648858d66801b39fc4c18655029a445420e80610a1630741ca8203160500265e28a3e8007187c1ad8059000615a400480610cea3f9494e8e8b0136119c007801b0d1e005c36c800d005a2d744cf86f901aa19b46e18aab212a226c32386850f9a0b7c01e8b36801f4a7405784d3049614e445d800f045e178a00bc00900c2000c2b4861f06b61094347802d01aa3f9433a8e8b08ce0d6c21280590036003413485c10db2134c00b8dc3132a266c5af8deb072627644d084371dfe19e200bc6f901aa173c2918899112620b46d8904d0e7e079c46e8578801b069c0bf840d1b860b1c44c88511122058c6f58156801300242e1835b0006002433580590c3e08ec00b8007001a2d744cf85950306226c449885b1b622a540188e9314e200f63158a72806308ec2e98228802f016411d866b0ad228bc00b82db03ee271c563821a802f016411d83f3087a08cc133842c801b001c11d8b5d0df2060c44c8851153229d2004c0030316024c02c801b00120c9c13488bb01a90026001809300120034442885505ae1b4c0c586f900b2006c30f800706ce2a541b486330c6a264c79c85e2801b062c2e684cd00b2006c41c8db12132061c45d80d504d210dc1a78fb7064d0026001818b0126173429186f900b2006c1ad810f05ae085c1a986d3000e0cfc1b3828f0da6187c42a8885152a1c5c1b485950c6618d40ba4003801a016400d88bb01aa0d6c001800d002e018402c801b03160f5c08780090736325c018827b1ad2027c091403183161744170401780b2006c33a84471176043c018400d80060d6c00680610cea4a7474580af07ae043c00b84a1006208ac17285dd22b61694558403189a63f94126815d06fa08b41908d5a802f018408783d7084a1a3c016801700c2134c12680d5253a00c47e281b3002100c6269824d01aa379411e82f70bb900b633a8e8b098e4a74057822b0bba379409a845b16c203dc2d48486802f19d40bd8b5f0459003600180590c3e09b41ad8059001a170c050400d86b6043c13581ee80070e34001868f055e0024006840700c2325c00b85e3099216945f1890309be05f428690b701be238c48e813f11c9005e3478042801b0a6c001868f001201641ad84250ccd0026125806100b222ac0cc829a8007187c001803100123c6434a88ab0ce20a6c4558a6b00c2016400e85e30b2a003437785c3033900363698711111a170c42d8a9d152a26b2005c2310bc10026018800300b20d6c00d800906fa0c840058023004e003406a81af009617741178231156241dc8ff8235035639d467180171865003602c822b10fe17742d385a90332096c030400b8d16016400d8031005a0154152800b007a025c02b85dd0b52167c006819900c202bc94e40578bb2015a01ec03d117206c42ee403d8b52003407889490b3e03240ac400b805a0154152800306b60024190837d0d16016400d80310a7a002c025803d0d5a1afc45c8b7b16ea2d242af812b01d212e428c84c7226e208c4c98b5710662c7c0b6859a807b012c152868b007a177402bc22f0462264c4978153024a158201ec03d011a252c05d81c8805b000c1ad800906420df43458059003600c43608355115a1f5402b800b009600b4048850a805b39ac0958935098e0d5436386bb0d660b34016855305222efc7528aff0b1244b431b8155062e09d2025c59f0095015e1aa86c1115a1aec3598059021a025c56382cc80ab0024001835b00aa015c1158ac7032606542ee87d5059a45740ff86b51c65015e004868b00b2006c018800306b6015c02d915d223e06641dc80610e1620ea02dc68b00ae016402d805d0d6a409404b81b707390176345805700b22b242b381ab012a14bc0818107180e08141dc405b830206c417890250771015e02c859f0e1a392c73681b111722a4a02ac00306b60024190868b00b2006c018800b00aa167c386805b017a44dc3ea89ff076a142c06781aa80ab0c841be804b0d16177411880bb030220ec02a88b9117a072a02ac12524061f541dc850711a21412025c0d50bb20eac90181c680170164115887f038e17742ac8e8b0015002602c801b0062002421d81970a7e17cc833814b025e002e0cc806080130d44393803100060d6c06a80090016009c16480b7047e2ae4131814f00c245bc3198617132644dc0aa83b90a0a1cf4040807704061e92005c00906a21c9c345803106b6002c0cf819b115a1f541fc804b007604ac89b8b8080970d441b69247076900ee3e786ab00ad002e004868b00760d443938059003600c41ad800b157222b4200840300c204943a48405084619ac0c188931b62086c35b81a080170d4439386610596217402a924700ba0fbc1d7800b0096072a005c12500161194901405d86a21c9c00a83b500ae0a2c90140578aca2344283405586a201541f783b3077a24948ae902480ab0154118822080ab19840e4804ba1e6142a004c68b0076012c33080090a0d012e1a887270d1600c40ff84df009622b43e7819b024a04441d68402809709f402540518b8608ea025c7270d1600ec02b8727157207fc152835b000642ac345803122de1b94319860d13260164030835b0ed217747f4855922ba))) (q (q (ReplayFast.packedGroup 6 0x66c0278e7f010d003e002835b05ea005a002c0051fca0164030800f00a2062a007c06100b20014003800306b600541a080190b8619ac16d81831126181400789d70dde4b1a00cc059000a005e33b8003002d005602c80050cee000c00a801780361a4200ac005000e018402c80118b8628ba007c2570b8601a2004c0031cfd00161ad800501460164002800102d6001400080150022003c0048bc9003a006400680031306178c00b92110b3e447c8d5879b01a900665e4801d07e2005e04785e2802b00140018654802300140018071023d003e00280030d2d0026002800d06b6028c00785e0800b01641ad801b000a0c8400485c300c20d6c190800d050e19d497683510e4e000c55c8841253a134c1f782c9028246dc10681c3054200541da917f00762302004c00d000608ec4cf866d1b86226c3e6800901aa08ac90881a90876065c1e182b30cae198416486890426112486a814b028a01841bb8249005e29c2004c99f1b86224c6d88a750476003400180112042003c14380610242392c5558b04800b006c00680051cba3b2c06a80090476267c6208dc3112636c4727801113ae2aa403791d8802308ec62089668013035400185c30b82018433a80090cda370c44d87cd002200a406c40119b86226c3e685d123b227342e8866d0b86018433a80032312191c224400982fe26942e8899b131a37ac4ec92ca800b001400d800d0012170c2e08061002205fc4ca89a5133615dc3778deb01aa276443f89150a462672008c01b000a1b643368dc31126379c00c81a7002e009c0d18341088641b42d880110de62452013c66d06b608d40b940179b86226c3e6885b0b8601842e0800310820c8c121801701aa009c0a88deb02d1009e36c83410312110a00ccdc3112636c42e18061001a000c013830110820c8c00c82711d26174413340279b86226c3e6866d0b860184001802701aa00ac3e6866d0b86018433a8003023a00a615a8448804f370c4498de707ce17448ec89ba8013006c11d899f1b86224c6d88de7004e0a0403480c300120352013cdc31126379c11d800d145e4b5413340199b86224c6f3889b0f9a19b436c834125aa110c15b80d5030e0b741159292802f2b1c006400980b2267c836805900120472008c42306b6087c115800d01b2068c0d0927b2181003e5aa8eca801b0d6c08783d700060034008800f01b6082c924820f03720754126800700c23fa402480e117ad003e008800d08460d6c08783d70006003c00c85dd005a00a40de80170c0a0df4013402985f2035402c85e100361b641ad80070786007c01381c3005200c46bb8cdd1a022f7c59281908063000c2d78cdb198a337c64185c309760102014c23b133e1a2433681ad14e9009e02c85e100361b6466b8cfb1946357c0028d5d01ce439c88685af0ae210fc4cf4019821e0f5c11581bf01aa06e40ea8f8301fe001c022400f802200341ad810f07ae000c00c822b037207543938007062e0c5410192490d2e21042ec800f02750066008800d038e071400b8727000e0fbc101401780060d6c0de860506410046006805906b6043c1eb80030032009c06a822b042217742f0801b005a00446bb8cdd185a3404634808502ce0e3c07e89e30b822bd2008c0d5045600446058cdb198a312c66f80dd02ce12ec00b4011805200c46328c6b01ba004422f4031810a035411580fd006200fc2d78af4806303f4042845f0efe1e84089402981aa08ac6148c2f182a2fd489284bb005100b670f859f15c900a60b3803713c617145a5402780b2073c0e981b903aa0b140138c29185a30bc60584bb0b5e07a411d8bfd0ba630c47c185d917ea442c615402783a6073c0138f61021210040e0802d03da35dc6be8bdf164212ec4808028805b2f0466d8cdf01c613c406b917a804f07940f680b8803300341ad810f07ae000c00c80d5041e06e40ea8007060200b40d981b100a6045c01880271aee35f45ef8b210976240413740319762000c1ad8c29185e2eac5fe8bf50976038c278815f06ca146c610882321561064611402780a607cc0138ca6805b035463385dc804f06cc0298bb5017e45ea00cc00d06b6043c1eb8003039e065c0de83010c0a0df41908c271ac2357406e8039002312ec6dc400d86b6043c1eb8003001a004432b865f0cc22e64285830f1746081c36b81cf032e00646b58d65194a33f425d816101ce005e79389e2802300341ad810f07ae000c0088017253a01845ec8019845a07c411592cd01822b842ee401780060d6c1eb810f001a00440dd80171fca2ae41be8b56802f00340db81bb06b60f5c001801725de0ba430281f10065005e8d891ad1fd100463938007157201840088b0325de3fa48d840118e4e2ae40cd8197001e49243ea90a7036a17743b984c50af616a4023400f9572141c3318671072900361ad810f07ae003c393800720ce00341ff840315720d6403f80610faa19c48d78507072a3fa4581400d801e001c02c800306b60f5c087800d00361b64159866105962e6416285070a160c8c077830d01a6007c922822b0be6177485b8595217a006402681250c3627645d981c50dda226c44c809b0f9a214416e87151349003e001800f0cae197c3308b990a0e142c0488ba3045617cc2ee8179223242f401382f2801f01641ad810f07ae000c007822b042a) (ReplayFast.packedGroup 4 0x14003c05900250006002805900260954000805900c2004400480070ad2000c03080010cd60164006823b1b6a018c44989c71b622b1c06a821b187d0036066800080130184000805904d9001e0008061000a016400387fd0241001e03080350001000e0028059002601cc03380608003000c002800700b20b840c5801300c200042098373042e0c9c13980ec800f000c030805905c213340c5800500260a6c000841306e6085c193866f082a194406a8ac7069d00160018005000e0eec4f28185050a01642bb89ec800b000c0c28285063e263c3368005001219d44f981830dde224c6d886e7136601645af89ed0aee2792004c00300c20c7c02c85c313d90016001831f020a033400180ab24a2000c33a8b5f0775000e1ad800d000a1014004837d1d96000a004c00506b60bd4004801b0142170c0364003800a0d6c17a8009003602842e180610b82103439586d9080a0034001837d1fde05fc07589a51336007c3778deb01aa268412c85d11f42229c42d800f06224abc13e88730cf20014202835b05ea002400d80a10b8601840068003255e09f443982770cea0504705400f800a0d6c17a8009003618840938fd8801300141ad82f5001e02842e1800900c1003e002835b05ea10140068003001e0df41a88ecb0286017c06a89830802)) (q (ReplayFast.packedGroup 3 0x2c1a58349000e018402c80668017002434b8005000210140d2800b167a264c2f0400b80121a5c0028001080a06942f1822f046224bc00380090262000e004800b0cee1a540028001080a000c375800b015a2c4403e80a90692001c00484211286178c3f088c90b4603d2005c0050002101400186eb0692001c004800b248603cc0c7802500460084044808b06f62afc7f9825d0912183c46485e30b46051a005c00b014e008c0028001080a000c375834900121a5c55880f7034a097486b860f0bc5002e0048007001602ca006c2390009000e001800780120032000c005000e0004006c6751e321a4415784068013) (ReplayFast.packedGroup 2 0xa00042028007001600340018009025a0402004ca23132621f2001c003000e0184004800f00ea002403c800d00162afc03d833b000e00142f18059002204b41bb4011800a0164115800d0016000c000840503960e04918834925520e2456191ba801f131449c400b800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28029 : (runProg 6 (evenMask 217) (s28029,get4 s28029 0) p28029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h96 h103 h110 h111 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u112 (R u103 Z2064 103) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3604,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z736,(R (R Z5431 u32 32) u96 96),Z736,Z736⟩,⟨Z1498,Z6909,Z1498,Z1498⟩,Z2602⟩,⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z964,(R (R (R Z5644 u32 32) u96 96) u124 124),Z964,Z964⟩,⟨Z1755,Z7173,Z1755,Z1755⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z415 65),Z4390,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z6226,Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z7441 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z589 68),Z5019,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1335,Z6562,Z1335,Z1335⟩,⟨Z2224,Z7733,Z2224,Z2224⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),(R Z5500 u124 124),(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R Z1548 u96 96),Z6948,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2668⟩,⟨⟨Z251,Z3881,Z251,Z251⟩,⟨(R u68 Z1002 68),Z5795,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1802 103),(R Z7237 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u57 Z2922 57)⟩,⟨⟨Z470,(R (R (R Z4458 u32 32) u96 96) u124 124),Z470,Z470⟩,⟨(R Z1181 u119 119),Z6314,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u57 Z2089 57),Z7514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z5121 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1373,Z6646,Z1373,Z1373⟩,⟨Z2272,(R (R Z7805 u104 104) u111 111),Z2272,Z2272⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3741,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z864,Z5564,Z864,Z864⟩,⟨Z1594,(R (R Z7026 u64 64) u104 104),Z1594,Z1594⟩,(R u53 Z2725 53)⟩,⟨⟨(R Z306 u39 39),Z4154,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u117 Z1059 117),Z6034,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),(R Z7284 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2941 121)⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨(R u57 Z1242 57),Z6410,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z7640 u111 111),Z2140,Z2140⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R Z5235 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1396,Z6768,Z1396,Z1396⟩,(R u46 Z2354 46),Z3498⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z915,(R (R Z5615 u32 32) u96 96),Z915,Z915⟩,⟨(R u65 Z1700 65),Z7119,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z346 4),Z4274,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1102,Z6118,Z1102,Z1102⟩,⟨(R u117 Z1914 117),(R Z7352 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4953 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1300,(R Z6521 u111 111),Z1300,Z1300⟩,⟨(R Z2184 u110 110),Z7695,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3337⟩,⟨⟨Z714,(R (R Z5314 u32 32) u96 96),Z714,Z714⟩,⟨Z1447,(R Z6838 u64 64),Z1447,Z1447⟩,(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z743,(R (R Z5437 u32 32) u96 96),Z743,Z743⟩,⟨Z1507,Z6917,Z1507,Z1507⟩,Z2609⟩,⟨⟨(R u65 Z206 65),Z3860,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z970,(R (R (R Z5651 u32 32) u96 96) u124 124),Z970,Z970⟩,⟨Z1763,Z7180,Z1763,Z1763⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4422 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1146,Z6260,Z1146,Z1146⟩,⟨(R (R (R u103 Z2026 103) u104 104) u119 119),(R Z7460 u64 64),(R (R (R u103 Z2026 103) u104 104) u119 119),(R (R (R u103 Z2026 103) u104 104) u119 119)⟩,(R u121 Z3039 121)⟩,⟨⟨Z615,Z5049,Z615,Z615⟩,⟨Z1339,(R Z6568 u64 64),Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R Z7747 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),(R (R Z5509 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1566,(R Z6986 u104 104),Z1566,Z1566⟩,Z2690⟩,⟨⟨(R u78 Z262 78),Z3885,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),(R Z5829 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,(R Z7245 u111 111),Z1818,Z1818⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z478 78),(R (R Z4466 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6326 u104 104),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2112 121),(R Z7538 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3158⟩,⟨⟨Z639,(R (R Z5126 u32 32) u96 96),Z639,Z639⟩,⟨Z1379,Z6716,Z1379,Z1379⟩,(R u112 Z2281 112),Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3749,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z888,(R (R Z5589 u32 32) u96 96),Z888,Z888⟩,⟨Z1598,(R Z7052 u64 64),Z1598,Z1598⟩,(R u53 Z2731 53)⟩,⟨⟨(R u103 Z317 103),Z4193,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u117 Z1067 117),Z6050,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z7298,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2945 121)⟩,⟨⟨Z529,Z4614,Z529,Z529⟩,⟨(R u121 Z1265 121),Z6456,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2149 46),(R Z7651 u64 64),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R Z3259 u119 119)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5241 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1415 u32 32),(R Z6792 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R (R u46 (R Z2372 u14 14) 46) u48 48),Z3506⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z938,(R (R Z5620 u32 32) u96 96),Z938,Z938⟩,⟨Z1724,(R Z7125 u111 111),Z1724,Z1724⟩,(R u53 Z2760 53)⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1114,Z6130,Z1114,Z1114⟩,⟨Z1931,Z7362,Z1931,Z1931⟩,(R u121 Z2982 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4979 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1311,Z6533,Z1311,Z1311⟩,⟨Z2189,(R Z7702 u111 111),Z2189,Z2189⟩,Z3353⟩,⟨⟨Z718,(R (R Z5342 u32 32) u96 96),Z718,Z718⟩,⟨Z1471,(R Z6855 u64 64),Z1471,Z1471⟩,(R u57 (R u53 Z2524 53) 57),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z753 u111 111),(R (R Z5442 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1531,(R Z6926 u104 104),Z1531,Z1531⟩,Z2623⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z980 4),Z5759,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u39 39),Z7191,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 (R (R Z2906 u104 104) u119 119) 120)⟩,⟨⟨Z436,(R (R Z4432 u32 32) u96 96),Z436,Z436⟩,⟨Z1160,Z6286,Z1160,Z1160⟩,⟨(R (R (R Z2051 u39 39) u48 48) u56 56),(R Z7480 u111 111),(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z2051 u39 39) u48 48) u56 56)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z623 u14 14),(R (R Z5089 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1349,Z6594,Z1349,Z1349⟩,⟨(R Z2240 u111 111),(R (R Z7767 u64 64) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u112 (R u78 Z799 78) 112),(R (R Z5516 u32 32) u96 96),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1570,(R Z6991 u64 64),Z1570,Z1570⟩,(R u120 Z2699 120)⟩,⟨⟨(R u78 Z274 78),Z4098,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u68 Z1016 68),(R Z5872 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),(R Z7256 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u121 Z2933 121)⟩,⟨⟨Z493,Z4482,Z493,Z493⟩,⟨(R u120 Z1212 120),(R Z6346 u64 64),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),Z7580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3206⟩,⟨⟨(R u78 Z679 78),Z5170,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1387,Z6737,Z1387,Z1387⟩,(R u46 Z2302 46),Z3473⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3757,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z899,(R (R (R Z5595 u32 32) u96 96) u124 124),Z899,Z899⟩,⟨(R Z1602 u96 96),(R Z7065 u111 111),(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u103 Z327 103),Z4230,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1087,Z6070,Z1087,Z1087⟩,⟨(R u53 Z1891 53),Z7332,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2949 57)⟩,⟨⟨Z538,Z4646,Z538,Z538⟩,⟨(R u121 Z1274 121),(R Z6492 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z7672 u64 64),Z2164,Z2164⟩,(R u112 Z3293 112)⟩,⟨⟨Z706,(R (R Z5246 u32 32) u96 96),Z706,Z706⟩,⟨Z1422,(R Z6805 u64 64),Z1422,Z1422⟩,Z2417,Z3540⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z943,(R (R Z5626 u32 32) u96 96),Z943,Z943⟩,⟨Z1736,(R Z7136 u64 64),Z1736,Z1736⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨(R u68 Z371 68),Z4324,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1119,(R Z6158 u111 111),Z1119,Z1119⟩,⟨(R u46 Z1939 46),(R Z7369 u64 64),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z566 4),(R (R Z4985 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1317,(R Z6545 u104 104),Z1317,Z1317⟩,⟨Z2202,Z7707,Z2202,Z2202⟩,Z3372⟩,⟨⟨Z722,(R (R Z5347 u32 32) u96 96),Z722,Z722⟩,⟨Z1476,(R (R Z6873 u64 64) u104 104),Z1476,Z1476⟩,(R u121 (R u117 Z2550 117) 121),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z757 u111 111),(R Z5485 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u78 Z1536 78),Z6938,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2660 u119 119)⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨(R u4 Z987 4),(R Z5786 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1792 103),(R Z7196 u104 104),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u57 Z2914 57)⟩,⟨⟨Z464,(R (R Z4440 u32 32) u96 96),Z464,Z464⟩,⟨Z1172,Z6306,Z1172,Z1172⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z7504,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z629 78),(R (R Z5115 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1364,Z6610,Z1364,Z1364⟩,⟨Z2250,(R Z7788 u111 111),Z2250,Z2250⟩,Z3427⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z843 65),Z5530,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1590,(R Z7006 u111 111),Z1590,Z1590⟩,(R u53 Z2721 53)⟩,⟨⟨Z295,(R (R Z4138 u32 32) u96 96),Z295,Z295⟩,⟨(R u53 Z1038 53),Z5998,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),(R Z7264 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2937 121)⟩,⟨⟨Z514,Z4506,Z514,Z514⟩,⟨(R u120 Z1224 120),Z6370,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2128 121),(R Z7594 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3211⟩,⟨⟨(R u78 Z684 78),Z5220,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1391,Z6756,Z1391,Z1391⟩,(R (R Z2345 u110 110) u111 111),Z3491⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3778,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z908,(R (R Z5609 u32 32) u96 96),Z908,Z908⟩,⟨(R u1 Z1663 1),Z7086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u4 Z339 4),(R (R Z4262 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1097,Z6102,Z1097,Z1097⟩,⟨(R u117 Z1907 117),Z7344,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2953 57)⟩,⟨⟨Z544,Z4730,Z544,Z544⟩,⟨(R u121 Z1280 121),Z6500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z7687 u64 64),Z2177,Z2177⟩,Z3319⟩,⟨⟨Z710,(R Z5300 u124 124),Z710,Z710⟩,⟨(R (R Z1443 u96 96) u124 124),Z6830,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u112 Z2499 112),Z3548⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3833,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z954,(R (R Z5631 u32 32) u96 96),Z954,Z954⟩,⟨Z1746,(R Z7149 u111 111),Z1746,Z1746⟩,(R u117 Z2784 117)⟩,⟨⟨Z387,(R (R Z4370 u32 32) u96 96),Z387,Z387⟩,⟨Z1125,Z6193,Z1125,Z1125⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7433 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4990 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1328,Z6550,Z1328,Z1328⟩,⟨Z2215,(R (R Z7722 u64 64) u104 104),Z2215,Z2215⟩,Z3378⟩,⟨⟨Z728,Z5382,Z728,Z728⟩,⟨Z1487,Z6901,Z1487,Z1487⟩,Z2581,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z737,(R (R Z5433 u32 32) u96 96),Z737,Z737⟩,⟨Z1499,(R Z6911 u104 104),Z1499,Z1499⟩,Z2606⟩,⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z966,(R (R Z5645 u32 32) u96 96),Z966,Z966⟩,⟨Z1760,Z7177,Z1760,Z1760⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z418 65),Z4398,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1134,Z6234,Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7450 u111 111),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z590 68),(R Z5026 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1336,(R Z6565 u64 64),Z1336,Z1336⟩,⟨Z2225,(R Z7738 u111 111),Z2225,Z2225⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R Z5506 u124 124),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1553,Z6960,Z1553,Z1553⟩,Z2674⟩,⟨⟨(R Z253 u14 14),Z3882,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u68 Z1004 68),(R Z5814 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1803 103),Z7238,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z4462 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1182,Z6316,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z7521 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z5122 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1374,(R (R Z6662 u104 104) u111 111),Z1374,Z1374⟩,⟨(R u112 Z2273 112),(R (R Z7807 u64 64) u104 104),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3742,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,Z5576,Z882,Z882⟩,⟨Z1595,(R (R Z7035 u64 64) u111 111),Z1595,Z1595⟩,(R u53 Z2726 53)⟩,⟨⟨Z310,Z4158,Z310,Z310⟩,⟨(R u117 Z1062 117),Z6038,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R (R Z7291 u64 64) u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2942 121)⟩,⟨⟨Z523,(R Z4578 u124 124),Z523,Z523⟩,⟨(R u57 Z1248 57),Z6418,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2141 46),(R Z7642 u64 64),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3237⟩,⟨⟨(R u78 Z695 78),(R (R Z5237 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1398,Z6782,Z1398,Z1398⟩,(R u46 Z2356 46),Z3500⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3793,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z916,(R (R Z5616 u32 32) u96 96),Z916,Z916⟩,⟨(R u65 Z1703 65),Z7120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2752 117) u119 119)⟩,⟨⟨(R u4 Z347 4),Z4278,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1103,Z6122,Z1103,Z1103⟩,⟨(R u117 Z1917 117),Z7353,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z554 4),(R Z4963 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1302,Z6526,Z1302,Z1302⟩,⟨(R Z2185 u110 110),(R Z7696 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3341⟩,⟨⟨Z715,(R Z5324 u124 124),Z715,Z715⟩,⟨Z1459,Z6839,Z1459,Z1459⟩,(R u112 (R (R Z2506 u104 104) u110 110) 112),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,(R (R Z5438 u32 32) u96 96),Z745,Z745⟩,⟨Z1509,Z6921,Z1509,Z1509⟩,Z2610⟩,⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z973 4),(R (R Z5652 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1764,(R Z7182 u104 104),Z1764,Z1764⟩,(R u120 Z2896 120)⟩,⟨⟨(R u65 Z428 65),(R (R Z4423 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1151,Z6262,Z1151,Z1151⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z7462 u104 104),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3040 121)⟩,⟨⟨Z618,Z5056,Z618,Z618⟩,⟨Z1340,Z6570,Z1340,Z1340⟩,⟨(R Z2237 u111 111),(R Z7753 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u112 (R u78 Z788 78) 112),(R (R Z5511 u32 32) u96 96),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1567,Z6987,Z1567,Z1567⟩,(R u120 Z2693 120)⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u68 Z1012 68),(R Z5835 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z7247 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u78 Z479 78),(R (R Z4467 u32 32) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6330,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2115 121),(R (R Z7554 u104 104) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u46 Z3178 46)⟩,⟨⟨Z640,Z5155,Z640,Z640⟩,⟨Z1381,Z6720,Z1381,Z1381⟩,(R Z2292 u124 124),Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3750,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R (R Z5590 u32 32) u96 96),Z891,Z891⟩,⟨Z1599,Z7057,Z1599,Z1599⟩,(R u53 Z2732 53)⟩,⟨⟨Z321,Z4198,Z321,Z321⟩,⟨(R u117 Z1069 117),Z6058,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z7299,Z1871,Z1871⟩,Z2946⟩,⟨⟨Z531,Z4618,Z531,Z531⟩,⟨(R u121 Z1268 121),Z6462,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2151,(R Z7657 u111 111),Z2151,Z2151⟩,(R (R Z3261 u111 111) u119 119)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5242 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1418,Z6794,Z1418,Z1418⟩,(R (R u46 (R Z2374 u14 14) 46) u48 48),Z3527⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3800,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z940,(R (R (R Z5622 u32 32) u96 96) u124 124),Z940,Z940⟩,⟨Z1729,Z7126,Z1729,Z1729⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z361 68),Z4314,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1115,Z6138,Z1115,Z1115⟩,⟨(R u46 Z1933 46),(R Z7364 u104 104),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u4 Z561 4),(R (R Z4981 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1312,Z6537,Z1312,Z1312⟩,⟨Z2193,Z7703,Z2193,Z2193⟩,Z3355⟩,⟨⟨Z719,(R (R Z5343 u32 32) u96 96),Z719,Z719⟩,⟨Z1472,(R Z6860 u111 111),Z1472,Z1472⟩,(R u57 (R u53 Z2525 53) 57),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z754 u111 111),(R Z5451 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u78 Z1532 78),(R Z6929 u111 111),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2634⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z982 4),(R Z5765 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z7192,Z1789,Z1789⟩,(R u120 (R (R Z2908 u104 104) u119 119) 120)⟩,⟨⟨Z440,(R (R Z4437 u32 32) u96 96),Z440,Z440⟩,⟨Z1161,Z6294,Z1161,Z1161⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7487 u64 64) u111 111),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z626 78),(R Z5099 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1353,(R Z6600 u64 64),Z1353,Z1353⟩,⟨(R Z2241 u111 111),(R Z7768 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z811,(R (R (R Z5518 u32 32) u96 96) u124 124),Z811,Z811⟩,⟨Z1571,Z6992,Z1571,Z1571⟩,(R u120 Z2704 120)⟩,⟨⟨Z277,Z4122,Z277,Z277⟩,⟨Z1023,Z5914,Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z7259 u104 104),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2934 121)⟩,⟨⟨Z500,Z4490,Z500,Z500⟩,⟨(R u120 Z1215 120),Z6358,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2123 121),(R Z7585 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z680 78),(R (R Z5195 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1388,(R Z6745 u111 111),Z1388,Z1388⟩,Z2321,Z3475⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3763,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z901,(R (R Z5596 u32 32) u96 96),Z901,Z901⟩,⟨(R Z1603 u96 96),(R Z7079 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2739 117)⟩,⟨⟨Z328,(R Z4242 u124 124),Z328,Z328⟩,⟨Z1088,Z6074,Z1088,Z1088⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7334,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2950 57)⟩,⟨⟨Z540,Z4674,Z540,Z540⟩,⟨(R u121 Z1276 121),Z6493,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R (R Z7677 u64 64) u104 104),Z2166,Z2166⟩,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨Z707,Z5275,Z707,Z707⟩,⟨Z1423,Z6818,Z1423,Z1423⟩,Z2420,Z3545⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3809,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z945,(R (R Z5627 u32 32) u96 96),Z945,Z945⟩,⟨Z1737,(R Z7139 u104 104),Z1737,Z1737⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u68 Z372 68),Z4330,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1121,Z6162,Z1121,Z1121⟩,⟨(R u46 Z1942 46),(R Z7389 u111 111),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4986 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,(R Z6546 u104 104),Z1322,Z1322⟩,⟨Z2207,(R Z7709 u111 111),Z2207,Z2207⟩,Z3373⟩,⟨⟨Z723,(R (R (R Z5349 u32 32) u96 96) u124 124),Z723,Z723⟩,⟨Z1478,(R (R Z6882 u64 64) u111 111),Z1478,Z1478⟩,(R u121 (R u117 Z2551 117) 121),Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z5486,Z758,Z758⟩,⟨(R u78 Z1543 78),(R Z6940 u104 104),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R Z2661 u119 119)⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨(R u4 Z989 4),Z5788,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1796 103),(R Z7199 u111 111),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z465 u14 14),(R (R Z4446 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1177 u119 119),Z6309,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z7511 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z631 78),(R (R Z5117 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1368,(R Z6618 u111 111),Z1368,Z1368⟩,⟨(R Z2264 u48 48),(R Z7790 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z845 65),Z5549,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1591,(R Z7008 u64 64),Z1591,Z1591⟩,(R u53 Z2722 53)⟩,⟨⟨Z302,(R (R Z4140 u32 32) u96 96),Z302,Z302⟩,⟨(R u117 Z1053 117),Z6022,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R Z7266 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2938 121)⟩,⟨⟨Z515,Z4510,Z515,Z515⟩,⟨(R Z1229 u96 96),Z6394,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2131,Z7595,Z2131,Z2131⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z686 78),(R (R Z5222 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1392,(R Z6758 u104 104),Z1392,Z1392⟩,(R Z2346 u110 110),Z3493⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3780,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z911,(R (R Z5611 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1689 65),(R Z7094 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4263 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1098,Z6106,Z1098,Z1098⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7347 u104 104),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2955 57)⟩,⟨⟨Z545,(R (R Z4908 u32 32) u96 96),Z545,Z545⟩,⟨Z1288,Z6501,Z1288,Z1288⟩,⟨Z2178,Z7688,Z2178,Z2178⟩,Z3323⟩,⟨⟨Z711,Z5302,Z711,Z711⟩,⟨(R Z1444 u124 124),Z6831,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),Z3550⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3835,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z956,(R (R (R Z5640 u32 32) u96 96) u124 124),Z956,Z956⟩,⟨Z1749,(R Z7158 u104 104),Z1749,Z1749⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4372 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1126,Z6202,Z1126,Z1126⟩,⟨(R (R Z1972 u104 104) u110 110),Z7434,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z583 68),Z4994,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1329,Z6552,Z1329,Z1329⟩,⟨Z2217,(R Z7724 u111 111),Z2217,Z2217⟩,Z3380⟩,⟨⟨Z729,Z5396,Z729,Z729⟩,⟨Z1495,Z6902,Z1495,Z1495⟩,Z2582,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z739,(R (R Z5434 u32 32) u96 96),Z739,Z739⟩,⟨Z1500,(R Z6914 u111 111),Z1500,Z1500⟩,Z2607⟩,⟨⟨(R u1 Z186 1),Z3858,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z967,(R (R Z5646 u32 32) u96 96),Z967,Z967⟩,⟨Z1761,Z7178,Z1761,Z1761⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z421 65),Z4418,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1135,Z6236,Z1135,Z1135⟩,⟨(R u103 Z2016 103),(R Z7452 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z592 68),Z5027,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1337,(R Z6566 u64 64),Z1337,Z1337⟩,⟨Z2230,Z7739,Z2230,Z2230⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z783 u32 32) u48 48),(R Z5507 u124 124),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1564,(R Z6981 u64 64),Z1564,Z1564⟩,Z2680⟩,⟨⟨(R Z254 u14 14),Z3883,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1006 68),Z5816,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z1808 103),Z7239,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z473 78),(R (R Z4464 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1203 u32 32),Z6318,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),Z7522,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z637,(R (R (R Z5124 u32 32) u96 96) u124 124),Z637,Z637⟩,⟨Z1375,(R Z6666 u104 104),Z1375,Z1375⟩,⟨(R u112 Z2275 112),(R (R Z7816 u64 64) u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3743,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,Z5586,Z885,Z885⟩,⟨Z1596,Z7044,Z1596,Z1596⟩,(R u53 Z2728 53)⟩,⟨⟨Z315,Z4166,Z315,Z315⟩,⟨(R u117 Z1064 117),Z6042,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1859 68),Z7296,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2943 121)⟩,⟨⟨Z525,Z4586,Z525,Z525⟩,⟨(R u57 Z1253 57),(R Z6426 u104 104),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,Z7643,Z2145,Z2145⟩,Z3244⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5238 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1409,Z6785,Z1409,Z1409⟩,(R u46 Z2365 46),Z3501⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z917,(R (R Z5617 u32 32) u96 96),Z917,Z917⟩,⟨Z1706,(R Z7122 u104 104),Z1706,Z1706⟩,(R u53 Z2758 53)⟩,⟨⟨(R u4 Z351 4),Z4282,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1105,Z6126,Z1105,Z1105⟩,⟨Z1924,(R Z7359 u111 111),Z1924,Z1924⟩,(R u121 Z2980 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4966 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1305,(R Z6529 u64 64),Z1305,Z1305⟩,⟨(R Z2187 u110 110),(R Z7699 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3351⟩,⟨⟨Z716,(R (R Z5327 u32 32) u96 96),Z716,Z716⟩,⟨Z1469,(R Z6847 u64 64),Z1469,Z1469⟩,(R u57 (R u53 Z2512 53) 57),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R (R (R Z5440 u32 32) u96 96) u124 124),Z748,Z748⟩,⟨Z1518,Z6923,Z1518,Z1518⟩,Z2611⟩,⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z976 4),Z5685,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R Z7185 u111 111),Z1765,Z1765⟩,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z4424 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1156,(R Z6270 u104 104),Z1156,Z1156⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R Z7467 u64 64),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z621 u14 14),(R (R Z5060 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1341,(R Z6578 u104 104),Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R (R Z7758 u64 64) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u112 Z791 112),(R (R Z5512 u32 32) u96 96),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1568,(R Z6989 u111 111),Z1568,Z1568⟩,Z2696⟩,⟨⟨(R u78 Z268 78),Z3907,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1013 68),Z5837,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z7248,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z485 78),(R (R Z4468 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1209,(R Z6340 u111 111),Z1209,Z1209⟩,⟨(R u121 Z2117 121),(R Z7577 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3180 u64 64)⟩,⟨⟨Z641,Z5157,Z641,Z641⟩,⟨Z1384,(R Z6725 u104 104),Z1384,Z1384⟩,(R u46 Z2296 46),Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3753,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z895,(R (R Z5592 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1600 u96 96),Z7059,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u103 Z322 103),(R (R Z4202 u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1070,Z6061,Z1070,Z1070⟩,⟨(R u53 Z1879 53),(R Z7301 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2947 57)⟩,⟨⟨Z532,Z4626,Z532,Z532⟩,⟨(R u121 Z1270 121),(R Z6470 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2154 46),(R Z7659 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1419 u32 32),Z6795,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2413,Z3531⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z941,(R (R Z5623 u32 32) u96 96),Z941,Z941⟩,⟨Z1734,(R Z7127 u64 64),Z1734,Z1734⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4318 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1116,Z6142,Z1116,Z1116⟩,⟨(R u46 Z1935 46),Z7365,(R u46 Z1935 46),(R u46 Z1935 46)⟩,Z2999⟩,⟨⟨(R u4 Z563 4),(R (R Z4982 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1313,Z6538,Z1313,Z1313⟩,⟨Z2194,(R Z7704 u64 64),Z2194,Z2194⟩,Z3357⟩,⟨⟨Z720,(R (R Z5344 u32 32) u96 96),Z720,Z720⟩,⟨Z1473,(R Z6862 u64 64),Z1473,Z1473⟩,(R u121 (R u117 Z2538 117) 121),Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z755 u111 111),Z5471,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1533,Z6935,Z1533,Z1533⟩,Z2635⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z984 4),Z5766,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u39 39),Z7193,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u120 (R (R Z2909 u104 104) u119 119) 120)⟩,⟨⟨(R Z461 u14 14),(R (R Z4438 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1163,Z6298,Z1163,Z1163⟩,⟨(R (R Z2053 u39 39) u56 56),Z7490,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z627 78),(R (R Z5102 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1358,Z6602,Z1358,Z1358⟩,⟨Z2242,(R (R Z7784 u104 104) u111 111),Z2242,Z2242⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z5519 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1572,(R Z6998 u111 111),Z1572,Z1572⟩,(R u120 Z2705 120)⟩,⟨⟨Z281,Z4126,Z281,Z281⟩,⟨(R u53 Z1027 53),Z5970,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),Z7260,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2935 121)⟩,⟨⟨Z506,Z4494,Z506,Z506⟩,⟨(R u120 Z1218 120),Z6361,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2125 121),Z7586,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z681 78),(R (R Z5209 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1389,Z6753,Z1389,Z1389⟩,(R (R Z2342 u110 110) u111 111),Z3488⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3775,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z903,(R (R Z5597 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1604 u96 96),(R Z7081 u64 64),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u117 Z2740 117)⟩,⟨⟨Z334,Z4250,Z334,Z334⟩,⟨Z1090,(R Z6078 u104 104),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z7342 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2951 57)⟩,⟨⟨Z541,(R Z4682 u124 124),Z541,Z541⟩,⟨(R u121 Z1277 121),Z6494,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7681 u64 64),Z2171,Z2171⟩,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨Z708,(R Z5282 u124 124),Z708,Z708⟩,⟨(R Z1441 u96 96),(R Z6828 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R (R Z2423 u39 39) u48 48),Z3546⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z948,(R (R (R Z5629 u32 32) u96 96) u124 124),Z948,Z948⟩,⟨Z1743,(R Z7142 u111 111),Z1743,Z1743⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u68 Z377 68),Z4338,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1123,Z6170,Z1123,Z1123⟩,⟨Z1957,(R (R Z7396 u64 64) u111 111),Z1957,Z1957⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4988 u32 32) u96 96) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1325,(R Z6548 u104 104),Z1325,Z1325⟩,⟨Z2210,(R Z7711 u64 64),Z2210,Z2210⟩,Z3375⟩,⟨⟨Z724,(R (R Z5350 u32 32) u96 96),Z724,Z724⟩,⟨Z1479,Z6890,Z1479,Z1479⟩,Z2560,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z5494,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u78 Z1545 78),(R Z6943 u111 111),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R Z2665 u119 119)⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z990 4),Z5790,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1797 103),(R Z7201 u64 64),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z4448 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1178 u119 119),Z6310,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2083,Z7512,Z2083,Z2083⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z632 78),(R (R Z5118 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1370,Z6622,Z1370,Z1370⟩,⟨(R Z2268 u48 48),(R (R Z7795 u64 64) u111 111),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z849 65),Z5550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1592,(R Z7015 u64 64),Z1592,Z1592⟩,(R u53 Z2723 53)⟩,⟨⟨(R Z303 u39 39),Z4142,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u117 Z1056 117),(R Z6026 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R Z7271 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2939 121)⟩,⟨⟨Z517,Z4554,Z517,Z517⟩,⟨Z1235,(R Z6398 u64 64),Z1235,Z1235⟩,⟨Z2136,(R Z7596 u64 64),Z2136,Z2136⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z689 78),Z5229,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1393,(R Z6761 u111 111),Z1393,Z1393⟩,(R Z2347 u111 111),Z3495⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3783,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z913,(R (R Z5612 u32 32) u96 96),Z913,Z913⟩,⟨(R u65 Z1692 65),Z7096,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u4 Z341 4),(R (R Z4264 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1100,Z6110,Z1100,Z1100⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7350 u111 111),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2956 57)⟩,⟨⟨Z546,(R (R Z4924 u32 32) u96 96),Z546,Z546⟩,⟨Z1289,Z6502,Z1289,Z1289⟩,⟨Z2182,(R Z7691 u104 104),Z2182,Z2182⟩,Z3327⟩,⟨⟨Z712,(R Z5310 u124 124),Z712,Z712⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6833 u104 104),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),Z3563⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3837,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z958,(R (R Z5641 u32 32) u96 96),Z958,Z958⟩,⟨Z1750,(R (R Z7160 u104 104) u111 111),Z1750,Z1750⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z392 1),Z4382,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1127,Z6206,Z1127,Z1127⟩,⟨(R Z1973 u104 104),Z7435,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z586 68),Z5000,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1330,(R Z6557 u111 111),Z1330,Z1330⟩,⟨Z2219,(R Z7730 u111 111),Z2219,Z2219⟩,Z3382⟩,⟨⟨Z732,(R (R Z5418 u32 32) u96 96),Z732,Z732⟩,⟨Z1496,Z6906,Z1496,Z1496⟩,Z2585,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z742,(R (R Z5435 u32 32) u96 96),Z742,Z742⟩,⟨Z1505,(R Z6916 u64 64),Z1505,Z1505⟩,Z2608⟩,⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z969,(R (R (R Z5650 u32 32) u96 96) u124 124),Z969,Z969⟩,⟨Z1762,Z7179,Z1762,Z1762⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4421 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1137,Z6253,Z1137,Z1137⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R Z7458 u111 111),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,(R u121 Z3038 121)⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨Z1338,(R Z6567 u64 64),Z1338,Z1338⟩,⟨Z2235,(R Z7740 u64 64),Z2235,Z2235⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5508,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1565,Z6982,Z1565,Z1565⟩,(R Z2689 u56 56)⟩,⟨⟨(R u78 Z256 78),Z3884,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u68 Z1008 68),(R Z5825 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z7242 u104 104),Z1815,Z1815⟩,(R u57 Z2928 57)⟩,⟨⟨Z476,(R (R Z4465 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1205 u56 56),Z6322,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2100 57),(R Z7530 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z638,(R (R Z5125 u32 32) u96 96),Z638,Z638⟩,⟨Z1377,Z6682,Z1377,Z1377⟩,⟨(R u112 Z2279 112),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3745,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z887,(R (R Z5588 u32 32) u96 96),Z887,Z887⟩,⟨Z1597,(R Z7050 u111 111),Z1597,Z1597⟩,(R u53 Z2729 53)⟩,⟨⟨(R u103 Z316 103),Z4190,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨(R u117 Z1065 117),Z6046,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),Z7297,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2944 121)⟩,⟨⟨Z526,Z4598,Z526,Z526⟩,⟨(R u57 Z1254 57),Z6453,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2147 46),(R Z7649 u111 111),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R (R Z3258 u111 111) u119 119)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5239 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1410,(R Z6787 u104 104),Z1410,Z1410⟩,(R (R u46 (R Z2370 u14 14) 46) u48 48),Z3505⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z935,(R (R Z5619 u32 32) u96 96),Z935,Z935⟩,⟨Z1712,Z7123,Z1712,Z1712⟩,(R u53 Z2759 53)⟩,⟨⟨(R u4 Z352 4),Z4290,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1113,Z6129,Z1113,Z1113⟩,⟨(R u46 Z1929 46),(R Z7361 u64 64),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z557 4),(R Z4976 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1310,(R Z6532 u64 64),Z1310,Z1310⟩,⟨(R Z2188 u110 110),Z7700,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3352⟩,⟨⟨Z717,(R (R Z5340 u32 32) u96 96),Z717,Z717⟩,⟨Z1470,(R Z6853 u111 111),Z1470,Z1470⟩,(R u57 (R u53 Z2518 53) 57),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z752,(R (R Z5441 u32 32) u96 96),Z752,Z752⟩,⟨(R (R Z1523 u14 14) u32 32),Z6924,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,Z2613⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z978 4),Z5686,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u39 39),(R Z7187 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z431 65),(R (R Z4430 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1158,(R Z6284 u111 111),Z1158,Z1158⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R Z7478 u64 64) u104 104),(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z3072⟩,⟨⟨(R Z622 u14 14),(R (R Z5075 u32 32) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1346,(R Z6592 u111 111),Z1346,Z1346⟩,⟨Z2239,(R Z7762 u64 64),Z2239,Z2239⟩,Z3418⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z5513 u32 32) u96 96),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1569,Z6990,Z1569,Z1569⟩,(R u120 Z2698 120)⟩,⟨⟨(R u78 Z269 78),(R (R Z4070 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u68 Z1015 68),(R Z5866 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),(R Z7254 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2932 121)⟩,⟨⟨Z490,Z4478,Z490,Z490⟩,⟨Z1211,Z6342,Z1211,Z1211⟩,⟨(R u121 Z2119 121),Z7579,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3205 u110 110)⟩,⟨⟨Z651,(R Z5169 u124 124),Z651,Z651⟩,⟨Z1386,Z6734,Z1386,Z1386⟩,(R u46 Z2299 46),Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z897,(R (R Z5593 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1601 u96 96),(R Z7062 u104 104),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2736 53)⟩,⟨⟨(R u103 Z323 103),Z4214,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1076,Z6062,Z1076,Z1076⟩,⟨(R u53 Z1888 53),(R Z7304 u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2948 57)⟩,⟨⟨Z535,(R Z4638 u124 124),Z535,Z535⟩,⟨(R u121 Z1271 121),(R Z6490 u64 64),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2160,(R Z7666 u64 64),Z2160,Z2160⟩,(R u120 Z3292 120)⟩,⟨⟨Z705,(R (R Z5245 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1420 u32 32),(R Z6803 u111 111),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2414,Z3534⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z942,(R (R Z5624 u32 32) u96 96),Z942,Z942⟩,⟨Z1735,Z7128,Z1735,Z1735⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z366 68),Z4322,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1118,(R Z6146 u104 104),Z1118,Z1118⟩,⟨Z1937,(R Z7367 u111 111),Z1937,Z1937⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z564 4),(R (R Z4983 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,Z6541,Z1316,Z1316⟩,⟨Z2196,(R Z7706 u104 104),Z2196,Z2196⟩,Z3359⟩,⟨⟨Z721,(R (R Z5346 u32 32) u96 96),Z721,Z721⟩,⟨Z1475,(R (R Z6871 u104 104) u111 111),Z1475,Z1475⟩,(R u121 (R u117 Z2544 117) 121),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z756 u111 111),(R Z5478 u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1534 78),Z6937,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2649⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z986 4),Z5781,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1791 u39 39),Z7194,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u120 (R (R Z2910 u104 104) u119 119) 120)⟩,⟨⟨(R Z462 u14 14),(R (R Z4439 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1169,Z6302,Z1169,Z1169⟩,⟨(R (R (R Z2054 u39 39) u48 48) u56 56),Z7501,(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z2054 u39 39) u48 48) u56 56)⟩,Z3076⟩,⟨⟨(R u78 Z628 78),Z5113,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1363,(R Z6606 u104 104),Z1363,Z1363⟩,⟨Z2245,(R (R Z7786 u64 64) u104 104),Z2245,Z2245⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3730,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z840 65),(R (R Z5520 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,(R Z7000 u64 64),Z1573,Z1573⟩,(R Z2716 u124 124)⟩,⟨⟨Z289,Z4134,Z289,Z289⟩,⟨(R u53 Z1032 53),Z5989,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z7262 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2936 121)⟩,⟨⟨Z512,(R Z4502 u124 124),Z512,Z512⟩,⟨(R u120 Z1221 120),Z6362,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 Z2126 121),(R Z7587 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z683 78),Z5216,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1390,Z6755,Z1390,Z1390⟩,(R (R Z2344 u110 110) u111 111),Z3489⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3776,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z905,(R (R Z5608 u32 32) u96 96),Z905,Z905⟩,⟨Z1659,Z7083,Z1659,Z1659⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1093,(R Z6098 u64 64),Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z7343,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2952 57)⟩,⟨⟨Z543,Z4706,Z543,Z543⟩,⟨(R u121 Z1279 121),Z6496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2176,(R (R Z7686 u64 64) u111 111),Z2176,Z2176⟩,Z3317⟩,⟨⟨Z709,(R Z5289 u124 124),Z709,Z709⟩,⟨(R (R Z1442 u96 96) u124 124),Z6829,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R (R Z2425 u39 39) u48 48),Z3547⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3830,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z952,(R (R Z5630 u32 32) u96 96),Z952,Z952⟩,⟨Z1744,(R Z7144 u64 64),Z1744,Z1744⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R Z384 u104 104),Z4346,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1124,Z6174,Z1124,Z1124⟩,⟨Z1969,Z7423,Z1969,Z1969⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4989 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1326,Z6549,Z1326,Z1326⟩,⟨Z2212,(R (R Z7720 u104 104) u111 111),Z2212,Z2212⟩,Z3376⟩,⟨⟨Z725,(R (R Z5351 u32 32) u96 96),Z725,Z725⟩,⟨Z1485,(R Z6900 u64 64),Z1485,Z1485⟩,Z2576,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z5496 u124 124),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u78 Z1546 78),(R Z6945 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2666⟩,⟨⟨(R Z250 u14 14),Z3880,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z999 68),Z5794,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,Z7227,Z1799,Z1799⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z467 78),(R (R Z4450 u32 32) u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1179 u119 119),Z6312,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u57 Z2086 57),Z7513,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z633 78),(R (R Z5119 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1372,(R Z6626 u64 64),Z1372,Z1372⟩,⟨(R u112 Z2269 112),Z7801,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3739,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z859,(R Z5563 u124 124),Z859,Z859⟩,⟨Z1593,(R (R Z7024 u104 104) u111 111),Z1593,Z1593⟩,(R u53 Z2724 53)⟩,⟨⟨(R Z304 u39 39),Z4150,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u117 Z1058 117),Z6030,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R (R Z7282 u64 64) u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2940 121)⟩,⟨⟨Z518,Z4566,Z518,Z518⟩,⟨(R u57 Z1239 57),Z6409,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2137 46),Z7638,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z690 78),Z5233,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1394,(R Z6763 u64 64),Z1394,Z1394⟩,(R u46 Z2353 46),Z3496⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z914,(R (R (R Z5614 u32 32) u96 96) u124 124),Z914,Z914⟩,⟨(R u65 Z1694 65),(R Z7117 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u4 Z345 4),Z4266,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1101,Z6114,Z1101,Z1101⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7351,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4939 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1299,(R Z6510 u104 104),Z1299,Z1299⟩,⟨(R Z2183 u110 110),(R Z7694 u111 111),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3331⟩,⟨⟨Z713,Z5312,Z713,Z713⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6836 u111 111),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z3566⟩⟩,⟨⟨⟨Z175,Z3839,Z175,Z175⟩,⟨Z961,(R (R Z5642 u32 32) u96 96),Z961,Z961⟩,⟨Z1752,(R (R Z7171 u64 64) u111 111),Z1752,Z1752⟩,(R u117 Z2787 117)⟩,⟨⟨(R u1 Z398 1),Z4386,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1128,(R Z6210 u104 104),Z1128,Z1128⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7438 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z587 68),Z5001,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1331,Z6561,Z1331,Z1331⟩,⟨Z2223,(R (R Z7731 u64 64) u111 111),Z2223,Z2223⟩,Z3384⟩,⟨⟨Z733,(R Z5428 u124 124),Z733,Z733⟩,⟨Z1497,Z6908,Z1497,Z1497⟩,Z2601,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28029 ok28029)
