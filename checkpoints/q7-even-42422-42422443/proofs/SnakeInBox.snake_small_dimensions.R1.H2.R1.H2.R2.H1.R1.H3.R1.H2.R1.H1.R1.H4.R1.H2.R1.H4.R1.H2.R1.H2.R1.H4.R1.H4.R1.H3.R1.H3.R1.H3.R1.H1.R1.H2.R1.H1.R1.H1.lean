import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s12618 : Store4 := (node (node (node (node (node (lf 155659) (lf 1630279) (lf 860249) (lf 1022418282294476848)) (node (lf 10403111059) (lf 101553901350691461298487312) (lf 3359067) (lf 720652911562194956)) (node (lf 123156108083344) (lf 53332690034775) (lf 131955086458956) (lf 792721500716531744)) (node (lf 1080961229026328744) (lf 1941707) (lf 124804099866638) (lf 1080961229026328744))) (node (node (lf 109962438312080) (lf 14564270279) (lf 9335178535360133824700) (lf 124807186874428)) (node (lf 3825410069) (lf 990910679371776148) (lf 3219847) (lf 76972122832908)) (node (lf 3288670247) (lf 6510338129) (lf 126459138850916) (lf 990888681219424304)) (node (lf 9002857885867424759972) (lf 16980484301) (lf 124804502634516) (lf 9002857885867424759972))) (node (node (lf 112159850864778) (lf 44535388921925) (lf 3227913) (lf 124809065988176)) (node (lf 120409073868947) (lf 1777753) (lf 1867876) (lf 720657310548230164)) (node (lf 15637881001) (lf 15101296800) (lf 8486466157483194499150) (lf 15637881001)) (node (lf 101716906541208) (lf 62129454063665) (lf 1022424877887946778) (lf 101716906541208))) (node (node (lf 3288604689) (lf 52232238784583) (lf 3326241) (lf 666609716033650700)) (node (lf 4093911061) (lf 1810525) (lf 119858310889516) (lf 720660608143589402)) (node (lf 26941189316623) (lf 9076870068535266394310) (lf 1022398488668962828) (lf 26941189316623)) (node (lf 138551150198956) (lf 2056371) (lf 1022438072430329888) (lf 138551150198956)))) (node (node (node (lf 1335443) (lf 1035945575462789314) (lf 1024123) (lf 1022438073504071728)) (node (lf 98966248267922) (lf 1794259) (lf 3318163) (lf 8117306059743079727116)) (node (lf 99517413499043) (lf 52232909938767) (lf 119860592590926) (lf 8117396142730743578656)) (node (lf 3959857203) (lf 1859787) (lf 1022399588717477908) (lf 3959857203))) (node (node (lf 9597722763) (lf 15638143177) (lf 140204511772862) (lf 1022424880303865918)) (node (lf 5973155865) (lf 1761367) (lf 3383707) (lf 8560280119092047478796)) (node (lf 7046766629) (lf 6510321753) (lf 139654083887216) (lf 8560280143281303289912)) (node (lf 1499191) (lf 7449927727) (lf 1022407285433204758) (lf 1499191))) (node (node (lf 1215997189231337482) (lf 51132727140365) (lf 3244303) (lf 1022438076188426328)) (node (lf 119859250946186) (lf 14564384921) (lf 2080894) (lf 8117360107336654782484)) (node (lf 11611234443) (lf 843875) (lf 9298140911126400680014) (lf 11611234443)) (node (lf 9224218816401005428890) (lf 1085498367919587504) (lf 1022438072027676698) (lf 9224218816401005428890))) (node (node (lf 10805715087) (lf 130855776895174) (lf 3227961) (lf 6051225687487578062860)) (node (lf 6241624097) (lf 8389369947) (lf 119858445107246) (lf 8117360110635189665818)) (node (lf 8781505959783715651726) (lf 7584161893) (lf 1022407284762116108) (lf 8781505959783715651726)) (node (lf 140200551866551) (lf 1024117) (lf 1022413883442593828) (lf 140200551866551)))) (node (node (node (lf 598033) (lf 5436416071) (lf 2089211) (lf 1022424879901212728)) (node (lf 1252047979033067543) (lf 14564352149) (lf 3457383) (lf 8117360102938608271372)) (node (lf 1026919682631073957) (lf 12913153249393756520526) (lf 131956025983066) (lf 8117540257918819696672)) (node (lf 33538930286613) (lf 8389501005) (lf 1022413882368851988) (lf 33538930286613))) (node (node (lf 10403045515) (lf 13893214411) (lf 1040497) (lf 1022438074846249028)) (node (lf 10805780629) (lf 52232641372183) (lf 113261777895476) (lf 6936669407425293664276)) (node (lf 11879653543) (lf 6510321697) (lf 9298086866831360507980) (lf 990899676470018116)) (node (lf 105015777091735) (lf 16175194319) (lf 1022435872735952918) (lf 105015777091735))) (node (node (lf 95667176464522) (lf 130306960629901) (lf 3277077) (lf 1044959922884509788)) (node (lf 6241394715) (lf 52233044189211) (lf 138552156323916) (lf 846758100114833428)) (node (lf 97318390243469) (lf 1859747) (lf 9298167937122211463254) (lf 97318390243469)) (node (lf 8389107771) (lf 2023669) (lf 1022408385615937568) (lf 8389107771))) (node (node (lf 11879587985) (lf 130855776862350) (lf 3178833) (lf 7305604284502109274124)) (node (lf 6241624077) (lf 15101305051) (lf 138550545711156) (lf 8560117997202043240474)) (node (lf 11216124826914795094032) (lf 1080992019110461640) (lf 1022425976460066828) (lf 11216124826914795094032)) (node (lf 139650796044470) (lf 2072821) (lf 1022425978070679588) (lf 139650796044470)))) (node (node (node (lf 1646737) (lf 5973352521) (lf 114852565098911132447113276) (lf 1022438074040942648)) (node (lf 1677910037) (lf 14564237461) (lf 3482023) (lf 8560117989505461846028)) (node (lf 1035923583082487970) (lf 53332690051153) (lf 126458870415456) (lf 8117396146029278461990)) (node (lf 103916265447589) (lf 16175177933) (lf 1022425976996937748) (lf 103916265447589))) (node (node (lf 7453250302387237781643) (lf 14698504387) (lf 8389533793) (lf 1022435875957178438)) (node (lf 14563942553) (lf 1108004270019068102) (lf 1687630) (lf 6493974571253223391252)) (node (lf 12416524453) (lf 6510223393) (lf 9298239989218691383372) (lf 1044956066809102428)) (node (lf 11511025036863824265240) (lf 17114718383) (lf 1022405086678351898) (lf 11511025036863824265240))) (node (node (lf 2214731791) (lf 1062970472097464460) (lf 3277079) (lf 5903624713299868942348)) (node (lf 4093861901) (lf 1126020867820241050) (lf 123159664394326) (lf 8560280123490093989908)) (node (lf 8707655931444491223180) (lf 57731273252903) (lf 8855473106447699329120) (lf 8707655931444491223180)) (node (lf 139100906021037) (lf 2023651) (lf 1022424878290599968) (lf 139100906021037))) (node (node (lf 10134659219) (lf 62128917192781) (lf 3424599) (lf 8559982881516640485388)) (node (lf 123156108083344) (lf 15101305037) (lf 123157785346106) (lf 990876586725834778)) (node (lf 132503030849681) (lf 1080992018976014504) (lf 124803965763596) (lf 132503030849681)) (node (lf 1613893) (lf 7986798679) (lf 1044959919126413348) (lf 1613893))))) (node (node (node (node (lf 1204363) (lf 56630687948871) (lf 860217) (lf 1022424879364341808)) (node (lf 7748434236364146507923) (lf 101553901350691461298454544) (lf 3440987) (lf 8117288045344570212364)) (node (lf 2617548835) (lf 53332690001999) (lf 138552156323916) (lf 8117360113933724549152)) (node (lf 1080961229026328720) (lf 1941675) (lf 1022435872199081998) (lf 1080961229026328720))) (node (node (lf 1138699) (lf 15638012103) (lf 8523604031) (lf 1022438074309378108)) (node (lf 5972893717) (lf 1098999269854691476) (lf 3375485) (lf 1044912086343876620)) (node (lf 7046766631) (lf 53332689952801) (lf 131956697071716) (lf 8560280138883256778800)) (node (lf 9002857885867424759956) (lf 16980484269) (lf 1044959918052671508) (lf 9002857885867424759956))) (node (node (lf 112161729912970) (lf 42336231399437) (lf 3260681) (lf 124809334456400)) (node (lf 102264984453258) (lf 6510288983) (lf 1884262) (lf 8560009907512451268628)) (node (lf 3154485291) (lf 15101264032) (lf 8855401038958056620110) (lf 3154485291)) (node (lf 94905178124558541550665770) (lf 7583965233) (lf 1022425977399590938) (lf 94905178124558541550665770))) (node (node (lf 5436088337) (lf 44535523106831) (lf 3195173) (lf 666609716973174796)) (node (lf 6241394709) (lf 6510321755) (lf 131952938975276) (lf 720660609083113498)) (node (lf 97318524477583) (lf 1908841) (lf 1022399588180606988) (lf 97318524477583)) (node (lf 138551150149804) (lf 1859795) (lf 124805307940896) (lf 138551150149804)))) (node (node (node (lf 1597587) (lf 1035945575865450695) (lf 1007707) (lf 124806381682736)) (node (lf 1252030384833749010) (lf 1728707) (lf 3342687) (lf 6936768482219049484300)) (node (lf 1026915284316102818) (lf 69825364451415) (lf 123159127523406) (lf 846764697184600096)) (node (lf 12550840499) (lf 1859755) (lf 1022401787740766228) (lf 12550840499))) (node (node (lf 10403029131) (lf 1663051) (lf 140204511707326) (lf 1022425980218163268)) (node (lf 10268893333) (lf 52232775721031) (lf 1409068) (lf 5903651739295679725588)) (node (lf 3825606697) (lf 53332555800609) (lf 139654889193596) (lf 1044938474622943292)) (node (lf 34638441930775) (lf 7449731119) (lf 1022418280549646358) (lf 34638441930775))) (node (node (lf 1216014781417381898) (lf 51132458639373) (lf 3260687) (lf 124809066037336)) (node (lf 2214813717) (lf 15101272265) (lf 113263388508236) (lf 8560081965106489327636)) (node (lf 1417261) (lf 1876195) (lf 8855473096552094679118) (lf 1417261)) (node (lf 9224227823600260169882) (lf 132507124990128) (lf 124804905287706) (lf 9224227823600260169882))) (node (node (lf 11879456911) (lf 113813011087502) (lf 3359035) (lf 6493947545257412608012)) (node (lf 4093812749) (lf 6510321741) (lf 123156980039726) (lf 8560081968405024210970)) (node (lf 1450033) (lf 132506789404841) (lf 1022418279878557708) (lf 1450033)) (node (lf 140200551866543) (lf 8389566517) (lf 1022418281489170468) (lf 140200551866543)))) (node (node (node (lf 1188989886728962064) (lf 5973286983) (lf 2056411) (lf 1022425979412856888)) (node (lf 100065759912082) (lf 14832836805) (lf 3391851) (lf 8560081960708442816524)) (node (lf 30239724216359) (lf 12913288357932669026382) (lf 138553095848026) (lf 972865486751203360)) (node (lf 31339638464533) (lf 8389500973) (lf 1022418280415428628) (lf 31339638464533))) (node (node (lf 11476787339) (lf 14698520779) (lf 1040481) (lf 124807723860036)) (node (lf 12416393365) (lf 103367511432038939215151174) (lf 1490998) (lf 693635711844433940)) (node (lf 12416524455) (lf 6510288977) (lf 8265123241897275113548) (lf 990910671452045392)) (node (lf 101717107859607) (lf 16175194287) (lf 1022438071759241238) (lf 101717107859607))) (node (node (lf 113259362508938) (lf 1062970472097464516) (lf 3162391) (lf 127558583386206)) (node (lf 1812111373) (lf 104576584825608357357961290) (lf 117661569302606) (lf 990873288056635412)) (node (lf 103915728511117) (lf 107598678076773038304280644) (lf 9298167939321234718810) (lf 103915728511117)) (node (lf 8389107765) (lf 2007267) (lf 1022413883174158368) (lf 8389107765))) (node (node (lf 1204243) (lf 1071970524325265550) (lf 3244369) (lf 693631313797922828)) (node (lf 1318945) (lf 139103322218715) (lf 8264979114614571089974) (lf 990876586591518746)) (node (lf 97318524526761) (lf 1080992019110461608) (lf 124803965648908) (lf 97318524526761)) (node (lf 139650796044462) (lf 16980549813) (lf 124805576261668) (lf 139650796044462)))) (node (node (node (lf 1384601) (lf 7047094345) (lf 1139548161054703836) (lf 124806918553656)) (node (lf 2214797335) (lf 16443449493) (lf 3252619) (lf 846753702068322316)) (node (lf 1035927981128999074) (lf 6510338141) (lf 131956428636256) (lf 882802289357127728)) (node (lf 103916265447573) (lf 16175177901) (lf 124804502519828) (lf 103916265447573))) (node (node (lf 1155085) (lf 14698504331) (lf 925793) (lf 1022438074980466758)) (node (lf 14564139161) (lf 1108004270019068054) (lf 1753174) (lf 6789122476433113088020)) (node (lf 15637749925) (lf 123709890961569) (lf 8043744299713359953998) (lf 15637749925)) (node (lf 101717040857256) (lf 1974385) (lf 1022407285701640218) (lf 101717040857256))) (node (node (lf 5435957263) (lf 8707854107422429315212) (lf 3293463) (lf 6493920523659648335884)) (node (lf 6241345549) (lf 1126020867820175514) (lf 139652339056726) (lf 6493974574551758274586)) (node (lf 8707709976289488486540) (lf 108203214782563847118798918) (lf 9298194966416557129828) (lf 8707709976289488486540)) (node (lf 139100905971885) (lf 2023635) (lf 1022425977802244128) (lf 139100905971885))) (node (node (lf 10403094675) (lf 101553901350691461298487368) (lf 3178841) (lf 6493974566855176880140)) (node (lf 15033704600) (lf 16980386013) (lf 138550948364346) (lf 8560280126788628873242)) (node (lf 132503030833321) (lf 109412288176133264657432618) (lf 1044959917515800588) (lf 132503030833321)) (node (lf 13758963909) (lf 17114783975) (lf 1022413883576811558) (lf 13758963909))))) (node (node (node (node (lf 1335435) (lf 963883583378350274) (lf 729145) (lf 124806381568048)) (node (lf 1220629) (lf 101553901350691461164236816) (lf 3473755) (lf 720652912501719052)) (node (lf 55528894341157) (lf 69825498701911) (lf 139651667968076) (lf 8560081971703559094304)) (node (lf 1080961229026295952) (lf 1958115) (lf 124804099981326) (lf 1080961229026295952))) (node (node (lf 1006739467) (lf 14564270277) (lf 140204511772910) (lf 124807186989116)) (node (lf 3825475609) (lf 1098997070428668052) (lf 3391869) (lf 972854491634925580)) (node (lf 3288670245) (lf 6510338081) (lf 131956831289446) (lf 8117459206319666413624)) (node (lf 9002839869819446395028) (lf 8523735143) (lf 1022401787874983958) (lf 9002839869819446395028))) (node (node (lf 112161729937549) (lf 51132727140421) (lf 3293449) (lf 15234482256)) (node (lf 119857170497674) (lf 12691792317210438467608) (lf 1966192) (lf 6936768486617095995412)) (node (lf 3959808043) (lf 123709823844512) (lf 9298122896727891165262) (lf 3959808043)) (node (lf 105016045559963) (lf 132507124990184) (lf 124804905173018) (lf 105016045559963))) (node (node (lf 5436219409) (lf 52232238784527) (lf 3244337) (lf 8559955859918876213260)) (node (lf 4093911053) (lf 68725718605901) (lf 138550008840236) (lf 8560009910810986151962)) (node (lf 105015240155279) (lf 7047274597) (lf 1022401787203895308) (lf 105015240155279)) (node (lf 1564735) (lf 1859763) (lf 1044959918857977888) (lf 1564735)))) (node (node (node (lf 106663500726410) (lf 1035945575865442498) (lf 1007675) (lf 1044959919931719728)) (node (lf 1252047977019793426) (lf 14698569923) (lf 3375461) (lf 7231916387398939181068)) (node (lf 1026919682362613922) (lf 69825364451407) (lf 119861129461846) (lf 990879885126402080)) (node (lf 1482805) (lf 9224444023323630321834) (lf 1022405086275698708) (lf 1482805))) (node (node (lf 11476770955) (lf 6107537483) (lf 1148555360443678910) (lf 124807723745348)) (node (lf 10805780631) (lf 52232775720983) (lf 1425454) (lf 6493947549655459119124)) (node (lf 7046832169) (lf 6510321745) (lf 8043708269816829296716) (lf 107758448410692)) (node (lf 31339772698647) (lf 16175194343) (lf 1022424877619511318) (lf 31339772698647))) (node (node (lf 1216014783430656015) (lf 121509793849485) (lf 3326223) (lf 1044959922616074328)) (node (lf 2214813709) (lf 15101272217) (lf 119860458373196) (lf 6936804515414115024916)) (node (lf 97318390292621) (lf 1892579) (lf 8265123247394833252438) (lf 97318390292621)) (node (lf 1548349) (lf 132507124957360) (lf 1044959918455324698) (lf 1548349))) (node (node (lf 10805715085) (lf 1071970524325265550) (lf 3473723) (lf 6789095450437302304780)) (node (lf 6241296397) (lf 8389402717) (lf 123157382692916) (lf 6936804518712649908250)) (node (lf 62125695688749) (lf 132506789388489) (lf 1022420478901846028) (lf 62125695688749)) (node (lf 140200551833775) (lf 7852564533) (lf 1022420480512458788) (lf 140200551833775)))) (node (node (node (lf 1253521) (lf 5436416069) (lf 2056379) (lf 124806918438968)) (node (lf 117657945956498) (lf 16443482329) (lf 3457387) (lf 6936804511016068513804)) (node (lf 56628540203047) (lf 1843297) (lf 139652607492186) (lf 990879885260718112)) (node (lf 33538661720085) (lf 16175177957) (lf 1022420479438716948) (lf 33538661720085))) (node (node (lf 13624270987) (lf 13893198019) (lf 1024113) (lf 1044959921273897028)) (node (lf 14563877013) (lf 135804250415303) (lf 1523770) (lf 693635712783958036)) (node (lf 15637749927) (lf 53332287299617) (lf 9298140910026889052236) (lf 120952588042320)) (node (lf 9076626847213796245654) (lf 17114718439) (lf 124804636852246) (lf 9076626847213796245654))) (node (node (lf 113261375783055) (lf 990904631520952460) (lf 3211543) (lf 5682236762817187397644)) (node (lf 4093861909) (lf 121510733373595) (lf 123159127523406) (lf 1044916484390387732)) (node (lf 130304007577741) (lf 9003074085041039229124) (lf 8486529217773582450784) (lf 130304007577741)) (node (lf 8389107757) (lf 2007251) (lf 1022418281220735008) (lf 8389107757))) (node (node (lf 1543675923) (lf 62127843434573) (lf 3260753) (lf 8117261023746805940236)) (node (lf 1297089471455625232) (lf 14832853197) (lf 131953610063926) (lf 1044919782925271066)) (node (lf 132503030849709) (lf 1049465172316979368) (lf 1022435872064864268) (lf 132503030849709)) (node (lf 139650796011694) (lf 2007221) (lf 1022435873675477028) (lf 139650796011694)))) (node (node (node (lf 1646745) (lf 7047159881) (lf 1139548161054703804) (lf 1044959920468590648)) (node (lf 5972893719) (lf 14832672917) (lf 3449251) (lf 882782499087351820)) (node (lf 1384489) (lf 53332690051105) (lf 138553498501216) (lf 8117450194722365145136)) (node (lf 101716973625493) (lf 16980484325) (lf 1022435872601735188) (lf 101716973625493))) (node (node (lf 5167751181) (lf 8043708269824413548682) (lf 3416479) (lf 124807858077766)) (node (lf 1269787) (lf 9076770979996205891734) (lf 1785946) (lf 6936696429023057936404)) (node (lf 12416589993) (lf 15101296856) (lf 8265105228598277226574) (lf 12416589993)) (node (lf 101717040857240) (lf 7584161873) (lf 1022418280818081818) (lf 101717040857240))) (node (node (lf 2214731789) (lf 1062970472097415308) (lf 3244321) (lf 6789068428839538032652)) (node (lf 6241624091) (lf 9224362949183415074970) (lf 139652607492186) (lf 6789122479731647971354)) (node (lf 8707709976289488437388) (lf 108203214782563297027211302) (lf 9298240002412830916708) (lf 8707709976289488437388)) (node (lf 103916332548268) (lf 2023603) (lf 124805307826208) (lf 103916332548268))) (node (node (lf 12013707411) (lf 101553310987325458780586000) (lf 3227993) (lf 6789122472035066576908)) (node (lf 15033704592) (lf 16980353229) (lf 119860458373196) (lf 8117306070738196004896)) (node (lf 132503030833297) (lf 1958125) (lf 1022405085873045518) (lf 132503030833297)) (node (lf 15369609413) (lf 17114783959) (lf 1022424878693253158) (lf 15369609413))))) (node (node (node (node (lf 1597579) (lf 1035941177416278210) (lf 7047159865) (lf 1022435874480783408)) (node (lf 1243022086067363858) (lf 6107619411) (lf 3277151) (lf 8560009903114404757516)) (node (lf 10773132750418941878306) (lf 69825498701903) (lf 117661569302606) (lf 6936804522011184791584)) (node (lf 1080961228892078224) (lf 1958091) (lf 1044959917650018318) (lf 1080961228892078224))) (node (node (lf 1812062219) (lf 15638012101) (lf 1148555360443678910) (lf 1044959920737026108)) (node (lf 5972959257) (lf 1098999269854576788) (lf 3416479) (lf 990868890144440332)) (node (lf 3825541157) (lf 53332555800657) (lf 138554572243056) (lf 990893079265935416)) (node (lf 9002857884217955877012) (lf 7449927759) (lf 1022405086409916438) (lf 9002857884217955877012))) (node (node (lf 1171471) (lf 44535388872717) (lf 3162383) (lf 127558583386192)) (node (lf 119859250946194) (lf 15101272279) (lf 2064508) (lf 792714903646765076)) (node (lf 11745468587) (lf 827491) (lf 8265123242996786741326) (lf 11745468587)) (node (lf 105015911211163) (lf 1085498367919587504) (lf 1022435873004388378) (lf 105015911211163))) (node (node (lf 9731956877) (lf 52232104501263) (lf 3309873) (lf 5903651734897633214476)) (node (lf 6241394701) (lf 6241869901) (lf 139649520484396) (lf 792718202181648410)) (node (lf 8781442908838841073806) (lf 7584161895) (lf 1022405085738827788) (lf 8781442908838841073806)) (node (lf 69823216705583) (lf 9224480056518695862450) (lf 1022408385884373028) (lf 69823216705583)))) (node (node (node (lf 335889) (lf 1646665) (lf 2072827) (lf 1022420481854636088)) (node (lf 10256777044238889312274) (lf 14832836819) (lf 3408231) (lf 792710505600253964)) (node (lf 1026919682631049378) (lf 69825364418639) (lf 123159664394326) (lf 1044923081460154400)) (node (lf 33538930286629) (lf 7315693645) (lf 1022407285298987028) (lf 33538930286629))) (node (node (lf 13624254603) (lf 6107553867) (lf 1040509) (lf 1022435875822960708)) (node (lf 12416393367) (lf 48934106488855) (lf 1474612) (lf 6789095454835348815892)) (node (lf 7046897705) (lf 53332555735073) (lf 8265069198701746569292) (lf 1044942872669454404)) (node (lf 105015777091751) (lf 17114734831) (lf 1022425977131155478) (lf 105015777091751))) (node (node (lf 113811198713999) (lf 121509793800333) (lf 3227925) (lf 124809334472796)) (node (lf 4093911067) (lf 1008925627905540248) (lf 123158993305676) (lf 8117396136133673811988)) (node (lf 103915728511141) (lf 1859779) (lf 9298140915524447191126) (lf 103915728511141)) (node (lf 4094124077) (lf 132506990739632) (lf 1022407286104293408) (lf 4094124077))) (node (node (lf 11879456909) (lf 130855776895118) (lf 3350935) (lf 6936669403027247153164)) (node (lf 6241624085) (lf 8389369933) (lf 131953475846196) (lf 8117396139432208695322)) (node (lf 11216124826914795126800) (lf 132506789388457) (lf 1022424876948422668) (lf 11216124826914795126800)) (node (lf 105015844192430) (lf 16980549861) (lf 1022424878559035428) (lf 105015844192430)))) (node (node (node (lf 1384593) (lf 7047028805) (lf 2072701) (lf 1022435875017654328)) (node (lf 117659959230615) (lf 14832836757) (lf 3285391) (lf 8117396131735627300876)) (node (lf 819750800968704162) (lf 53332690051161) (lf 125359358771296) (lf 8560280130087163756576)) (node (lf 103915996995733) (lf 16980517101) (lf 1022424877485293588) (lf 103915996995733))) (node (node (lf 13624369291) (lf 14698537163) (lf 1024097) (lf 124807857963078)) (node (lf 12416458905) (lf 119311441649815) (lf 1671244) (lf 8559982885914686996500)) (node (lf 11879653541) (lf 6510288929) (lf 9298167931624653324364) (lf 1044956066809086032)) (node (lf 3825655861) (lf 17114718415) (lf 1044959918186889238) (lf 3825655861))) (node (node (lf 113261375774858) (lf 1062962225558880396) (lf 3227927) (lf 5682263784414951669772)) (node (lf 6241345557) (lf 1126020867820241098) (lf 139651802185806) (lf 990873288190951444)) (node (lf 103915460010125) (lf 9003074083391570215076) (lf 8855464099248444571744) (lf 103915460010125)) (node (lf 139100906021045) (lf 2007219) (lf 1022420480244023328) (lf 139100906021045))) (node (node (lf 1812127763) (lf 62128917192783) (lf 3342673) (lf 693631314737446924)) (node (lf 10805772432) (lf 16980353243) (lf 8265123229802647207990) (lf 972862188216320026)) (node (lf 132503030849705) (lf 1080992019110232232) (lf 1022438071088152588) (lf 132503030849705)) (node (lf 13356277955) (lf 974935) (lf 124805576376356) (lf 13356277955)))) (node (node (node (lf 1646761) (lf 13490512069) (lf 1139548161054572732) (lf 1022424880169648188)) (node (lf 2214797333) (lf 1098999269854691524) (lf 3187075) (lf 990868890010124300)) (node (lf 2751782949) (lf 53332690018385) (lf 139653010145376) (lf 8560172052492199690288)) (node (lf 103915996881045) (lf 15906676909) (lf 1022438071625023508) (lf 103915996881045))) (node (node (lf 94567664820362) (lf 1679437) (lf 3211529) (lf 1044959921408114758)) (node (lf 6107389979) (lf 1108003719927611542) (lf 1835104) (lf 720657309608706068)) (node (lf 15637815465) (lf 123709823844512) (lf 8412679181188222074958) (lf 15637815465)) (node (lf 101717040758936) (lf 7584161841) (lf 1022420479841370138) (lf 101717040758936))) (node (node (lf 5435957261) (lf 1695823) (lf 3277089) (lf 6936642381429482881036)) (node (lf 2214764557) (lf 1126020317460381850) (lf 102266124582956) (lf 6936696432321592819738)) (node (lf 1433647) (lf 135805324288199) (lf 9298240003512342544486) (lf 1433647)) (node (lf 138551150198964) (lf 2056419) (lf 1022435873407041568) (lf 138551150198964))) (node (node (lf 14161191059) (lf 101553901283135817486237712) (lf 3277145) (lf 6936696424625011425292)) (node (lf 123156108083344) (lf 1135030266232520908) (lf 123158993305676) (lf 6936768493214165762080)) (node (lf 797232803100295312) (lf 1941731) (lf 1022424877082640398) (lf 797232803100295312)) (node (lf 1026932878649893058) (lf 17114783927) (lf 1044959919260631078) (lf 1026932878649893058))))))
set_option maxRecDepth 524288 in
private def p12618 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd341d185170a320d943cc81750af6054c1e387a10a3505d606f80cd0b46173414b87410f65051629281d903b607341ec838507120d2c1a683a306c60dc43d18375044e0f2c0a9817504ae051421681e50a2e13b428c84f909fe0ea4275414586960d3428b84ed0a3213e428f84ff09d60e940f381448f470e8c09f834d06961e8c1b847bf800601023ddc09b01191ece3dd84010806185a292c1db070a0d2c1a683a30f6603fc3c9837b0202007400d8375078a14943ddc61d080a1932292c34d0f7610ec29247bb86960d941b385228f670d2c1a683a30f5e1efc1b887b30bca10ec3de47b3869a0d2c1b887bb0f651efe1c2834b069a0f141e5817b04520dd23ddc7bb06960d343dec52506ca148a3ddc34b069a14861b383690a411ee63dc8335065e19223dcc643065619023d8c34b06a204ec08647af8f5e1ec23dbc17d07951d1e16987468f6b0ce431647b38672191a3d8c5dd0666177a3d7c337067219021d4c3a902891eb60bd8141078d1eae1d1841a8f5317e42d181930c391e9e3cc85e48f4b1e942bb80df0b3d1e9607180e70ac10e3e1c58159071e005c00d813b020217923ccc65101a21e623d1c38507951e8632383c30c191e7e18784d48f3b05d41e54139827204323cdc5d50b9e064c2c645b58c7a192c15785b481ff1e4c07f40c984c603223ccc5cd0ca2038c07385a30af61e5e03d879580561d523c9c01700e201b41c7479187a6106a221c44305891e3e099811a85a70fc4169478d80de00fa3c2c35702760d52240c0b50e850f3e0368258879b0a9412782a285cb08b4172848086bf0f3c1be83cc86b70d241ad415d8f0a00641bd4149875e0ff2084c15d02b604240a4800c84bb08dc337425580d203da128c25d07020952126c251049a0e3215ac35f056a0822138c39506e909ae13582708f170ddc3c4c01b059d1dde00a82ce85eb006c3bb423384660bd2118c3b704611e1e1e883db05451e1605c82ce8f07007c0c244878896121a3c0c02b0081147621784330a391dfe21b852a8efb00a40338052850304dc08640b38166066c0e0427b804e012a008c27b00220a02245c2190c8d041e10f848a8207040c083415182a2042a3bdc16500d605fa3bcc06d00891dde00a81848eeb020404a41ed874610720b4c3ff077207b20a3c14702d10fae014800c83a70fac0e94481872212023b9c01903fd1dc605b81be8edf07140634767873e0d5a3b2c02d007d1d7e23683810e9d10661fd83b508490fbe0ff829e83a7074c20c439d873a0fbc20d473b856611e424140578062015a009c013088a05c2240c48108311b7e1d0841a8cff00c402942f585ea19be14482d689530ee421544a5873a127217ec3b707f90b4e1d082fd083508b614382e5045a0b4a250c3870849126e11782d2892f0edc212426b870e09aa245c1f704110e3e1a5838e891302c403e435b87f20d6a0f6c41103d90626070818888ef00ac250444b892e112a23ac49708e9113e24d844e88df11bc245446788de11da222c48908cd004e2228012887f10fc009441988121062169c40b05a5109e20884268933103c3b3449588221292246c3b90ebd0ff620883fc80ff01bc03f4429882210a2215c411085510962088424885b104421642db88260b6a16cc41305b1072e20a81ca85bf104c16f42d788260b5a16ec41305b911b6209873a883f103c20f4361869a0d820e4c41503910d5e1a583568843103c210441d881e107220dc40f083511ae209876481930194064440d88e60a12064c211019100ce0288033006a0e321f6c38b071200e43aa438f86a20e2c086815886f702e40804231846209ba1a9c35301c6039c33143538dae037c353424381a616e2120c3b10795070e0c4867f01a61b7a0c4c0cb01be19ba0a2c38f07da0d1c20681450312070c235846d09521264246849506a60dec12182410ae51db608f85fe8ed7104420a816503e5117e23a849708bd110624d84410025032614180c90025127e23d8453893e114a22bc76b08ad11f624d847c888f127c223476b89361172153c76b054e153a3b5c30b061e1522221c013088611fa3b4c013050a032606484408ea311f4064c49b08e5031e0648003018d0a9e186854485430a841ea82a68e9f104c3a8449d881e1d3a23cc49d08f11cee144873a892312642484187803e061a1aec34906b90d6e101835a8ecf0e5c20e476584660a2417a82dc8ec7110c0094469893611a23b0c13b06ed1d7e20a81eb08551d761cc83c4894b0ebc212443d887a12923adc019003a03e2213c3af0855060e1f882a28303060c00b818087fb0ff421241ed83da109a3acc34d06a204623abc00b01891d561a78351001906ee0dd837a86bb080c1ae475386f6121424c84948ea30fc417b841a8e9f0bec1f8841a894702ec0e04481890212a4251407d80fa0222221c49708851d360fb82068e9701c4080407f82a600fa03ec07f00fa0f9a3a4c3f503451d1e1a5834f03fd1d162ed82110bb91d0e03d808883e307bc1dc81f08e8301ec39fc0b301111cf605b80f68e1f0efc1e1870e894f0d3420883fb07cd12860e280c2892701b407b44638942118a07fc0b701fd069e0c581a686ab0d2c1aa41bd888e127c23841bb894e124a07ec1bd003606ea07dc0fb002a03f239dc2f705ad0dce00a801b030d0dc61b8801f06e5) (ReplayFast.packedGroup 6 0x14e05781b107160e140b581e502ce024c0018053012e07d42fe8121066e18bc051843f043218b219bc38507120cda0fac0650c5907960f28629015e06c41c2809707fa07d210ac4f9042905c603283c302e107960f2842c83630f641c287cf0362108c314428186960d4408f81210bde180c2b08151050215ba3e7c1a908aa1f3a236c2a9069a0d3c15682b10c5e11b431547d78bb21f5605b85fe8fa704f41a6835102361f460d981a90f9f022c2d6428181d6187a0d1c3e507a615840d182808f931f243e082290f9b101431747cb80521e323e4c4030c691f1e014807e8f8b18a4216c3d9070a108e319842d08461322018c351069e00c403d800c8f7f037c2b4448b86fe127210ec48b043a086c320448b891619323c7c34d06a21e3a39fc73f05f21efa3e1c2290f81090e12180df019a162a3e0c13f07211eee2b782490c591e8e1a5834d02821e8a1e6c3cd03fd1ede2b6861f048e18823d1c22706e91dfe085819902b5090e121858c8edb0e141bf83ca856f0d341a782b704111cce17c81fe83b307643284711869a0d3c3d1456186960d440a78137826e042a0f9c385071607cc12a8166842f179410b85d28a570f8c1e9851f844a0a8a28ec5d90ade03342e041958102065219bc2b704d10cce1998339066e1cca199c71106661c321eac3d50a5513a628f851d0efd1386274816d09c108ee1be85608187031c0618289000a08ea3a7c22104d106ee1c981ba805b0104022839b00590fe61cb874e86bb0fe41ae441388261db416f47b187e2106a1c8c34d06960dd21aec3a706b9074e177839103a51eb620c84c28f530d941ad47a38446081a3d0c42f098d0ec61d882688377050c0dd479f86ea0d7a3cec3b704d111b6110820883fb07f41284237846e11b20c2c28905e20b5a012c025009100ce0358033030a015201fc153007d1e6e05887428d2f010c022828d0d921de4001801501121a5a3c9c003002a0222294c2870612126a26ec30905c90e661cc83ca85170a8414581fe8943016c26e4379802e0de21eac4350a510d4e1a987150d8203b434242f385e61b7c20d83d507a2128236fc37d070210941ed82d6885310ec29443b587f60ed21f9c3f30dbd07c621281f1085107de0fb81fe82eb02740ba450d87360ecc3ce430f861e143228fc51d0a3d0f561ea841a8f1710c428f43d587aa0b5a11dc23904760b5a2aac3690aa9076e1f983a303b610723c1c6c9079502ae1cb841a812b02ac04a44d98f3e13623bbc0190f05199e0758666876b0ed41b0476d87120f9a377c0cb0ddd0cfe112833e8eaf006c00a817e8abf035436e455d8aba0d942af474d805a0102374c0e101ca1972364c06f008906fe09e81be884310840e446978d2e1b2407186e88e83001c3ab47038032007407b46e98d92035c36d46c98d5a034435c46978e061b2406586e88caf1b3c37780d30d2d183e1b985ff80e203da2fdc037005609620a3c15b00ce051a1aac78506ee0d52146c02b0085025603c8094847708ec0064239851a08e416b45ed800a002406244dd8432137226dc21d09b50c4e01383128bcf08a43c544f780b613da081c11f020506d605381b486b70e9c1ad42b584520ad20a8c13702a1174610f874c8b03037c3664185876206122b0c38104dd137618f826504f9136e09780a9088100fe037803e806701ac01944d789b6135c18484dc8ab302c407b4557872e12722a5c0190eed10861c18420807f00ac01f4525815e06c4049431186320b4418845198036005c07b44f7804e13da025c2650095115e22b87ba817702ec0df445788ae03d2243c24f00810c4e02d826506320b44025848706250816110820480cf00a403380408a2f0a2416c44ff876e10aa130c21104c209f227cc14106e900be0cd8740805b00b4017838c89ef098c02544f387361eda276c3f1083d06260c48657019e197a07fc3a307a603fc20e44eb855e16da0cac0310ea9063e0c785eb0c1e06542c9405980b2160210bc3c10bb9022e04c80750115085610b8635042a191a091c1230eda17e2081c1950205128e033802900a10a061a583510501063e2518595031e163a251c191032617b2091c1290246179a10bc21b042e18b224fc06b02ca06121e3c3c70ada037c2ca43c781c20f1a0cec19d027111ae32383350c990f1e0728560874b0e9430681210bfd0e9609681230bf50d6613083590a950e3e2ec80cb0b81070600b8015038107661e08608836b026c04f85b1028a16720d6c0ad01ed05d6046849f058905160558079011103fe07f83a3093903fe0ed834b069a0e8c292814501fe05d41d285d50bca06b41ba8229080a177a0d6c14502ea0e8c0ed852501fe0e942f285d503b20f641f28017003604d409f85d1071e0f1c3cb80890b72000c03c80410b4e06d423581ad09ee02fc27943c7828a0e8c0ed852501fe05d41d285e50f621e6c27643a9842210fa1d2c34b069a0d443c98101003a006c058810d06ea1ea427641758a4a0d2c1a6851906ca145a07fc1450a4a076c1c2834b069a0e8c07f83a50bca05d42aa8369078a15620bac1450746076c07f83a50bca14940ba43a586960d340a08375003a07020bac385069605d420087ad0946177a09cc34b06a204e21b1c619080e19220f3c1750aaa0da42ac417586ca0d9c2ab4145828a14940ed83850696)) (q (ReplayFast.packedGroup 6 0x41c4834b06fe0d3c054852b015f09640ff40a9808e00041c28389069a09bc2e880a90027004c32282630c7902a60008293069a17441f183d90572027428380a18b6a028415582ad0b5d028631c82b10b6102760568774811f012c023800107b20e141c483e3069a178c13785dd0ba2016c13285db011e0a4c2ef87af05720aac1a1853c80570d2c1a7802b049e1dcc243408f869a17442ed858d0bba178c2f080ed01de0c642b385d7007e135404085a705620cfc1a685d10e8a16341f183d305460b1c047408181021e52043c34b06a2113c2208087023a04940c6810d0b9d023e1a68541069614fc03a8099069e07fc11f809d06ca114422c85e5010e023c3d181b70ba902762ee834b069a11d43b1827f023a0dd410b409187c60d2c1a783d3044e0f3203bc5e50802177a025c001009601da046c4010ca101de03d829d0532011c1c2838907c60d2c1a6834f0c96193c16b864504de0c9c10c805b0ba218f4131807703fe1e5411385790ca60924078827d0c4a11cc01784db0c3501de03d837f0bf60312025c00100960e2414e8047070a0d3413785d100260a641f183d9069a174415c807b06960dfc1a786490c760aac29f85410eaa17ec0ff8227009f0d94328404b8f2e0e241f182e105ae000414c8047070a0dfc1a6826f04b217440098023004e0c5c18c8640804f14bc173854680470b8419e401384ca099c31b400187b20e141c483e306fe004c2cb8023000218c402580270afe013c2e0807b0c660b5c163849d0c5a094c137842504ca1e5426487bb054e014e174852c809f0004318863305a20f8c1c480bd05ba009c2bf838506fe0f4c316826f08360994189842f0a91009e000837f0712094c00985970062170431880db004d012e02980018046004c2cb804b0bb20cec3e2862f000201e429284050c21000600085c10046012c2ec833b0c5e18b410c8633062a16b4236807702e90006011804b0bb20cec317862d0432004c2cb8385071200c4027857f04de016c04685ad013a0002046c0b107b20f8c1a6834f012a012615c8207003203da000c0130b2e00c42bf80010c5e008c18a82c480030d341a8847b08fe111c22987630122023408e81a90002046c02481130bf9012e02580f30686008a04bc15903c5024e1a5834d03cd021603c875480cf0ba417182e70a6d015e17582ed0a6900ee1bf87908047008c318803b0b82015c06d856e80af008c1c4837f00ae094c033405f8a9a0bb42a74057870a0e24137857f0c66015c132862c80af18cc011863100761704168838907c60b5c2a383190c5900ee009859700761e5c2b7403b8026165c018803b07120dfc011825b0afe18c431983850c5a09bc3dd831904ca14ba029c3e307a60a7a025c013052e165a011c0230c5a18cc0098597063e015a011c0130b2e017c2ec83d907c6008c2e08297009e012c15d850e809718b43198385071206542bf826f04ca1352011c0130b2e18b431980bd052e18bc042805308f6111c22980970b5a01e404987550052008c2bf805b0095025e03b846d0119024e058807907da01a407c40858026165c04e80a90b5a18440a2819b0c3e021406c856e810b004c2cb80b100da040202fc0130b2e017c053805680bf18b403180130b2e03d422e847d00a6015e14b862e80a718b410c82c5009f18cc0098597055211b404a85ac8027004c30880a100a6015c30180850ade013c02f85d9071e0184015862d0c660c8c049862901ea11743aa8469010206e40d585ac8127017c2ec80e10c3e015c3018061002618441c780850ade028423b8073010218cc2d6846d08ad017e07d80130c22017c3e2838907c618c407780d70c3e17040e282d7018d021606f85d901f603b431880df0bb2004c308805f86761f3202bc0130f921842029c0130c22021409581270c06068c2f7404f802618441a58351031a064c0c885ef0c3e055c087404d8262058c3ac402780ce15ba009c04f08c601342fe805f004e180c09080930bb2027c009815f02c215fc251805301261472029c0270c0601342fe804f08c6017c09080930bb2027c3168053002605842bf815f07861104239805704be1ed414140138c5a0f0c029801281271f1405b8027009a0f641c2873d00da15bc06980eb0b82187c0e2842503e5009e3eb8093012e15fc09e804f08c601342fe805f00a60d2c1a8815100de17bc08f80af02a600fc0bf85c102be009c39e85d9013e11042248048815f0d441a581510bde01342fe804f08c6187c081814b0f1a00ac06a85c0812f1f542ec80970f8e038430f40978faa1764049c0df0add017e316834b06a2019402d805f0c0615fc2b787c702a21f2c30f85ef0296040a026c0530c5a04cc3ac804d00ca016c30181630afd0136026878f036616b404c81330eb2057c220876308ca11643e981710c050136099875902be0d2c1a8809308b61164222844b012e180c0b1857f004a01342b7825f04c6054431585ef0e2204a431a409782661d640af834b069a0d44092812d0bde18d4085837102960eec0b7404f88aa013c049c7d10f1d013e2fe81b1009e16b404c828100a610fc316806500c6180c2ec813d0ee1014e107834b069a0852027c04f0c0602bc0d881be809f17f41c2838b069a0d3c0b5812103ca059c0fa80530032013c03482070bb218b4315809f0751) (q (ReplayFast.packedGroup 6 0x15d4065802b0b8d00be029812d025e04a4300802f0bd5014e30e812b024e18342fc802f853a068a00ec015003a0034000802981be0a742d1401d802a0034000801d01be0a742c9401d8002005400e8407053a167200ec0df0019005600a800d003a19240738574803b0034014806300020d2c1a7837f002a0e2412c81ff044e083c00e80270f72029c02982c508fe017401780e701a203a42b2856d0e86067c02f402f8aee033407285c90c461d8c017812f0c310176006800106960d3c1bf838904b207fc113879880a700041a5834f06fe00541c4825903fe087c11380270552100404a801a805300041a5834f06fe00541c4825903fe087c113820f004e00343dc86410ae6191c31b80a700ba014c014844280a704bc0948615033a17ca014c2ab0c890056006801500c6018402986430c0a00a403f80e90c4100561f183d3002a0a8a032c0650b92032c2cf406581a2038c2c540478c86038c2cd40158f2e011c00a819d00ca051400681b5043a1ee407980010f4e01dc1a685c70b761694094844305520abc08385c280cb0054006819b00ca0344067862280ef034404640658b9203a42df4015808e003407987a7002a03441b1404786960d3c000822703fe08fc048800d0f720d3403280a7008e1744083879704be0aa4039864301a21712039c21904fa1d441624047801a000404880470c761e5c06885c2808f01940008227012200343dc80470722084c053811d0f2e110c15482af012a1692023c065042600340538001044e02443dc80d10722047422182a9012a011a032c00101221e5c2e3800d01a2192202fc57b0aea15dc2b480a7065604a4221405b814e029430b4059823a1d64091405380c6016200dc64d09d618fa00ac5c70b9a101c2de400d8036000400a857d0bba0e241bf8351069e028c2f2807704360ef414c82930b1a009c2f0825901ae03bc11f832d005216e42eb800d032a00fc03985a70ba602640328087081900560008015014602bc02983d9070a0e241f1805f057209a43ad8078802b000400a80af070a000405b83d9084a1324245838907c60d2c1a7818505f207fc10f82b900b502de1a5834f044e1cca02dc26900b500561a5834f018a1d6c00a80b703fd0316057833c816f0e241bf83ce815f08943a382930532009c1c2838906fe0d3412c80af058e061408382690efa0f641c28425099202dc2c240af80da0dea051c227011d01e61ec8385084a13241a5834f03fe1d1c119805a80bf01a41ec83e3069a041c15d80ad01f1016e21782a70c96100432940538b0e10042c1404f870a0e241374015802a03e2025c1b30f1d011e32482af0b65009e1f1834b069e0f4c28f81fe804701b42ac401b80020e241f1804b003616e401185dd00b6013c2f082dd01ae163414c85df064e0864013823f008e176c131827d08e2111c27b4047808e014a013c5dd008e0e141c4834b069e07fc00c821f008a09b42ed80ff004d013e149829d012201da011c5b90ace090c06d829d0bc1006e02580010046006c14e8001008e006c029805f01460e241c2826d00f2000414980af01a615d42b9804f0af102be00082930b3616842ce804f84c6013a051c05305260f641f182b880f315c4069859880a70e141c4834d00a5017e000801b0b8a011c2e182630b860e24000838504da0a4c2e383d907c60ae42e5804f8556141a00dc047069a028c2e8801b041e089c112852b07da01cc03c805f062a0dfc1c4825907a6106c027808d01b6158c2b8857501530abc0ba405f87c60f6415e837f0712096416e83d30836013c04680db00ce158c2b88575055e017a046c08d0c91013e1f1838905ba170c2e285c9004f098c013401b87120d2c1bf834f015d00561a5834f003a006c00a80b9009e07fa051c389070a011c139838906960dfc1a7821f015d008e0238001070a0e241a6802300a709bc2e840238096008a027c3e307a607ec15180b10041009e01380530a61009e17382ef0a91008e1c48001070a011c13680a907b20f8c1f283d30826028c0628299053a0ae406480dd047e009c081800106960d3c0ff822709ee1134237804f0c920b4418c80230a8d013e1a5834d05560c4429f804f0a81009e31b86390c760c7c011802681bb0f8c1ec82b907ca0f4c2098389070a011c13681010c6e18e406e81bd0941040608081038c82190c15582d10a75040602d84f7089a119c250826106321922064c3e307b20ae41c48385008e09b42e385c30b8a17241558319067a14f2062c00101460e241c2804704da01b406280c9017203da064c3d307c60a8a062c3e507a60f641f18413000201b41c28293049e0ae402280ff084a132405bc42f054d028e1f283d307b20f8c209806d0b9618f432280b70c4a03142d080d70c9e0a4c12780910c96011432980a301fe055c0a982ff0bee182c18a812507820322062c5cb0c7a1914108805b07ca0f4c1ec83e308260e241c2804704da02a414c829d0c96193c19380dd089a119c13e823f0189037602d827a818b193c322864b064e0cf401340b781aa03742d0829d0c9d02a61a6825f0ba2004a047c38506960dfc1a683710f820f2a025c04700020e141c4834d0096023c13785d100260f64054808107c60d3400083850712011c13785d1057e02dc05080bd8172124a05bc3850712011c13784d28153) (ReplayFast.packedGroup 6 0x12e086812d0786012a03ec10d016e01f409180ef01be04bc33b86710caa099c25840e582020392096c14b025a05020a5c3c30d7104b61e180d30cf501f61de807c824704b406680cb0cb9043609186b3021a1b82091c123021a0334330412382461afa0a3c1cf03a213920a2c0c50146037c04f409986720262075c0c500fe03ac065814482830f0c36d412f81be064c334410785a602a207ac245086a140a02fc12f05de017c09740e9820e050206cc0c500fe0344098405780ae04c206ac52101b2035433c80e70df5036607a80d901b61c5a06ac0cd01a21aa2051c0e9077e028a05bc0f501b2034c06a409f816e0efc04f41318296051a083c131020e1afa0a6c1530d91052e1e1814a826304c40a0414b877a1c8a0a3c721077e1cda0a2c0b70782027a0a0c6f30da6032c386413181c6034435940eb80fe031407580cb077e1b52075c6e70d8e032c38040c58e1e0312072c0eb0262196c07286c481d71bfc33d80eb0d7104ce11c87408263037c070868a825f134417484cc823f047c36c80df0d51012e097804b019a196a086c0cb01be19ca030c37f0712094a02bc05700c20bbc1748532820f035c37040dd886a131a053c0dd0133029c0864093876e1d3c08340278132009c04986670d5504be02586ac825b19b406f86ae803f007c3c4407d81960334332401d80fa0072095c39f06a901f60cb807c811b04fc046412986fe0e2c0ad41278df6032c36c41258442082a091c0d30d0101f605a807c82430bd43bb82ce823f038c0738664823b03b4343411b8772059a08cc7290de2036c34c411586ce0da42ad411384521d82086c0dd099d040e1b98102821701ac046817300a201540038035020f08243ce41038a96061c1674101895a05b425540ff84d6088407cc3b704de09ac11a820881eb1a041de868681df1acc1de86b681d31a4c1de868e81bb09e413b84ca81b31b941de86e081ab1afc1de86c281930d9c2aa40c58e020ef438240b78d960ef436340af877602ba029c3f500a6129c1bb40af88620f52054c4bf0872131a053c2750a15029636a80e30e6d028e1e186a2813f0f0c36a409b86fe0e2412b4099804e03940c4409381aa036432c40278386009a048c2870e7614a2047c0d101961b5a046c06b0041022e04586a70cc6035c33b408b81161be407686b48117034c06d86d6810f03ac07286c081031a6c36880df0e1501fe03f83c3077e1bd203fc6e7077a1baa03cc4d9060e0c14269407787ea062c0eb842080eb0f9c14f81f9000101ce075867c80a704ec0a0805280cf0e5c1d783c480cb0e5c3d8403f807e1272031c0f30689018603380570aa500ae030802b0e42091c38e402b849600aa030c6910d1e0914346405f85ce144a01bc0370479017620481ba80af0b8c02b405b886610a202cc3f50341014e1fa81a4809b006400b83768097037c065866a808f106c1d181dc807f0df4212402f822a0d72015c2490e3500a61fa81a6804f197c35e80cd0d61009610f81f6803b0a4414d83e6803705343b240158452023a008c18f085e13c2007c351069e0faa006c00103f20f8c1e982a480030054000800f0526003400883250c9d005600e8011804a00a401280150002003c1498299004e0034008809f003608fc02380e3043618240ec812d0ed100a60088001001e0a4c00680e30ca100961a5834d06e2006c3b640158036003403180610c09004600d8001001e0a4c14c8027047e0894006834b069a167c2c88061002a174415b825f0b42162418e809b004a0dc41dd859b01ea117c00840258002003c1a68015020e0b1c00682930532167c2d0831d00360e141bf85a30792024a00ac00d0002003c14c837f0526009c1c4859904b200540408589013608fc00d859100c2166c108859f065e0094142846708c203d2012c01b0002003c14c83c30b210076198800c803700040078293053200343d28015007e006c2cf80e90b29006e000800f0526003407180e10c450056000800f05260a64032800c801f0004051800d06960d4400d802f001e1934014812d0252181c0a8802a801f00bc00d811d003a000400a821d001a0e141c5834b06fe0d341a8834f001e04a4012824f03fe087c026878f035e046402580530272042c0a88199028d014e2c785f30b5217c419a8075015101361a58351074a05440914025801a00bc00d800f0252007408e812d004a00ae1e385610f7e163a012c38b06960dfc1a885e90efe04e2007c02f0036007400a800d0b46003c09c819901c2189a007c00f001a000409180590bf21e3c0af8125035206cc30685b7009a022c2c384590196112c2e68025005615ea017c001053a0052014c64d025217d200dc001002a0a7400d859d001a000400a80cb0b8e00a401585748053006c00680df0b39006e200800d014e00041a5834d069e191c23580630036174410f810704be07fc154823f00e5006e0068001002a006c014857a8037003400080150c8e018c23580a7043a0a7400d85a2803b000400a821d001a0d2c1a7805b005e0074029864d0c8e15ec2358063053a093c2d181ff043e006e221801b0102032c2e6405380020054017801d001a016c10e834b069e0a7402986170c2a15ac2c9833500c6093c0ff821f0c26110c15785ab019602042de4053803a0054000829d002a003400084070b3a)))) (q (q (ReplayFast.packedGroup 6 0xf4c2128102801b004c00680b3002200e43d940118072004c006800f070a0d2c1bf834d07a60dc43e082230022107402480e50f5d01261ec83e305720e1421284c9012a0284217855080230e2400983850f82088c13483d900720f8c15c84250992003400780b300f2004201cc297001b004c007800d07b20e141bf8425078a016a006c7c30019004e007838506fe0f2c1c283d9084a016a008c64b080a186a007c00f0022004a018c42f015d008e21780c480230e143e183d9084a0e141bf83c50021004e1ec8385084a0dfc1e5801185f6028a007c2fb07b20f8c1a6834f0686003c00880ad001a004c0ca809d009e0122009c085015a0e241c58255007100461a1800d0162004401882f1069e0d341f183d90576013c10680a1070a1094264837f0bfe004c1e584310a8500461a1800f001a008c1c583e50392004401180b10bfe04a2011c0b10bfe025a008c09b070a0f6421284c9000207e405587b7085e140a007c34300da06b4041834300da0e141ec84250992003c3cb83e50e7a1d2408581a30021003e1a18023001d020e00682f9020d003e1f183d905760e1421284c907120f941a6834f05be020c007804f041a0284009842f0a8902ce09e80b2812f042c0cd809682170e141a5837f069a0f2c1b887b2820f0e141a5837f069a05341e583710f66066c0e0873e80c300040fc8060812f0e2c1bf8139012d004e009804d0b09006e037801b0059040e20e84e881c30ebc0704101897e0b0c25d40eb816e03aa00ec3dd003903d625f843b098903c625781b7096503be21984c880ff01fc25f40ed87360ebc279874c819f0b4c06740e186be09c41e540db875a0dd2067c3f1073a0fba065c3b300e20f2a043c0cf0195016e02d808681930b4c06f407381921ba403940cf819e03842af407380e61c1a06bc65701da036c06b865c81db19b407686ae81cf0e8c1d0828c80e701cc35d40cf8d5e033c35d40cb8dda1b340658706803701bc00d824c81cb02c43a583ca81c7138428840df80861e4c02240d58616141a068c0d501be038c06886ae81bf1bbc36740d58dba1c2406b86ba81a70c3c28440c98d2a160438340c5886214e2057c1150ab9028e1ea842f015e149a048c28707ee0c24101849b01221214248840106b5027e11787530a5101d61ec8074810f1e2c28d40818102021c34280e10cc501ee1c0807a80af027c02b80a2813700040fc809a81870a2c0c140bd8a421ef203ac3d307ca0f8c03a40b986de0db401040a7814e13a205bc01906f102d617582e309f902a605483328157051c26f81d509f502a618d832906621c4a053c0ab00b5026627a81b709dd023e04786c10d0a034c371408f811e1ad40668662811f037c065867680fb01f43cf407f886e131a03ec22906bd01ee1c383c480e305dc0bc802080bf05ec0be802080af034c03f401d87ae0072026c30d061d00761f083e50039012e02587350d4e091c398404b80961a7412286a080970924125872c803f007c02580d101ce19da025c6e301b61a12020c04100961b8c06b86c08097023c07186b480831be436b80cb0e29007e35386f9019a1c52001c041003e0a5c1a0801f052e0a6c1dd800302061eac0544041803e000c03880b501ed000e05c801f052e012c0268101016a10641dd80410f02011402f80030a2e02240ed8056809b012c011801e8097007c14b829904a2007c14b829b08320eec026805f00960e74276841b0ebe0df4215876f01a9017e1a085e68097012c00f8297070219bc02680578682015a025c04d003e0a5c14d829908320eec02580c50262039c051404d803e0a5c14d80b508320eec0ae80f7009a04c4051805f09da0bcc20d837d08561dbc06d807e80bf0eec20c801f016a03dc026829702620574165829b053201ec1aa86df00bd01ee07b83bb08320134051813101e2036c03f807b018601f40e28521021a03d4395407d88560e1c337805e809708a41aa8370803f007c05b804b00fa0eec14a810301ba05540a9841c809702dc02583bb0131012e053804b0179029e05b801f00de1e040258341014e03a205ec341020d02de05e80b7017a01f4025801f08320eec2a585e70f0203aa05ec04b08320eec1a085e7018a027c07181308177049c38b404b817a007e00f804b016f0b4c17c80a8809702dc1a0804a81730b4c06e40a5823e1c5c08e86c28097041c00fc3bb0096007c04cc4ff083203fc0b281810eee0bd4085405383c2009a00fc053003e01f617d80dc803f014c14a83bb0832049402580b7003e179c0908103091a05a42548165017602a43af81ed03b6031c0a7807c80a702dc1a0804b07760484081848d02d207c405483d10f55012e06480b708320eec05c804b092e0edc1e883dd07b60294114811306e2014c14982f105f60d5c3b3838103c609a415a8741004d012e05b809908320eec052804d0cfe012a05cc419077602e2064c0b7077610641a080b98bce051204cc099083202dc1dd80a50452179c1bb8371026a0bec1478293052a1e14095837d0706109408d83dd00a6078c07240a5816e051204cc41901fe02dc1dd83410bce04c4062834101520cc41ce80c90132029205bc0ef017210641dd80f70bfe013405b410d8e3e0f0c3974047808e0fc40ef41018682152a077c33b02b902de051809f01da04c2023c04703bd) (q (ReplayFast.packedGroup 5 0xf0c38640198ef2183c34883c30d3d005e36480450f060d7c00c801701b5001611f8029073a0014014839d09de138c0828522800b00143bc851902221a22002c683000a1bf2014c02900060cf2014c4bf07ea106c1cb838106fa0fcc1ce805b084a10641ed8371017a0b5c05a873906421cda000c4110001009e18a80a6803f102c04f400b85a61c0c03b83f10006103c00f8031016202241ed800a803f1c0c001839d0185007600f80df0081006e178833c802b01ec1d8400b8016033a004c08f0ede0202001c557058e0b4c01383f105f6107c00d81d7094a155c00183f108360e8c1c0841f05a6039c06f80450ef2005416d81c1016e034420180bb05ce1442001c2fb06820fc417d841f08360df416984a505960b3416380f70ebe01a411d800302661dbc0ff842b0092012a001c2fb07e2106c20f801b03ae0b3407b8069047612942ab80b70382005c3af85ff07460e0c163802905320074044804b0056072c0058009009207a40f58205022e000c20c80e301320b9c39387250e320d6408c402985f60fc420d841f0036075c16680f700d208ec2528557016e07043af85ff058e035c0458057009200fc1ff809880370bec1f8841b070219bc00d40278a0210c4016401b85f60fc420d83a3083e0b4c2528557018e006c0a680450ef202dc06c84c480370b1c17d83f108360e8c16985570036009c0148501005b000c2824029818e00f4014851100061452014c2e70cea02fc25a402789c6000c273401b8aae10c42624015829a037c022877901d5001608780050085001e003804f06860ffc24a804c800f0d0c003804d082e028a003c03506860b2c17c82f1009e0ebc24a8419084e123400a83dd000e03fc20a8297004e17b43b781c7006e00b41cd8395003600ec0144027804e073401c404f882e0042014c07d005204ec1af40078832001c00b806b01c100d61a18417006a0044026c003098900d617880c7052e0be40088419084e00540f7850d00a5001e02a8051000e00d4049404989ae034c26b804d01a900ee3ab8137037e0162000c3af00021e0a01bc2d50e8200da01cc3e9097a12e425d84dd096d000600080ec80670004019403180021222016c0010719008e06e84c4803703f40788087051a01ca00ac001075e104400d802d0032005c07040138956075426340118f421322007c3c30989003617c81fc8003000400680608003003c006800107b20e141a5837f069a004400a842500760f142648023048a00c4323400f802600341ec838506fe109401d83c5001e1322009c01500230f7c0068074801f0d341a58371001a00c4328400d801a003c1ec838506fe) (ReplayFast.packedGroup 4 0x3600184c5075e005c25e83990eba017c038808d027e12ac256817f04620e4c0a1806f097200341d584c1068e007a00cc4c7002e0ba425e400381ba006400183bb05f603d200bc017004a0bcc00d8022804b03d400dc01707f2131c012825d09720a2411c82330cde0b6425b83810456009c25d8437097e12541fd83ff084e006c26184b3059a0b2c1a483a7005212b40f7802f018207142478001087a01740e984ab095e017c08440298702032a013c149002d009617b84c705e210dc25f401d8402080c1da84c2802f005c3af80a280330b4c25b4017809e131c2ab82f707e2009c25f400f897e0c0c18084b9097a08dc03f400b8ed61dec24f8165073600ca003c41905fa03e2002c0070681000e00183a30f61000e11f8029000a03cc001828d01921a5c00b800f01d1000e11f800501e6002c00c8003097e0c941a9401987e2106c1cb837d073a030c1508787044e0094052836101520d140f3400b800a03cc00c8029001603cc11f84bf064a007200cc00501e600a42408019015212fa00cc0290902018c0024017873a0e5c00b400b80060d12002c00505d6002c25f80030685002e01480fb00321e6c0054019873a08fc00c400b805213b40058046803303ec381800301850016002803d0955001611f802900ca001400c86830d2e))) (q (ReplayFast.packedGroup 3 0x4213876f029212ec080800f0dee1c4c06686a4800f0d0c20c84270e061464003800b01c1001600184c5000a155c25f8009001a08a403380ee801300141f88003098a0e5c20d82970aae03ec25f82d3002e12f416484bb08660c0426480010012109a006c003098a00142ab84bf001a12ec0a480ee801b001400184c50aae0aa4167400580fe131c1608017097a0b1c16682cb0976004400c800d096e004c1848419097203e412a80048027000c26283af07ee131c1f48017097a0a1c11682e5090a120c248847905660804009801d002a12e2009c003098a004c1cd84f300be008405c824106d6130425c87a90985) (q (ReplayFast.packedGroup 1 0x10cc2ab84be8003132400184c50002052425d80050aae131c00b84bd000e12e417480910f59000603f84c900061314002801707e20e5c24c82d301f6) (ReplayFast.packedGroup 0 0xc26280010f42)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12618 : (runProg 5 (evenMask 217) (s12618,get4 s12618 0) p12618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u14 := (R (R (R (R (R Z4738 u15 15) u32 32) u78 78) u79 79) u96 96)
  have u60 := (R (R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96) u124 124)
  have good : Claims4 f s12618 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1765,(R u64 (R u60 Z3069 60) 64),Z6450⟩,⟨(R u65 Z424 65),Z2054,Z3733,(R Z6787 u104 104)⟩,⟨(R (R Z810 u78 78) u96 96),Z2402,(R (R Z5594 u32 32) u96 96),(R Z7428 u104 104)⟩,⟨(R Z1230 u96 96),(R u117 Z2740 117),(R Z6078 u104 104),(R Z1230 u96 96)⟩⟩,⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 Z1853 68),Z3209,(R Z6546 u104 104)⟩,⟨(R u4 Z560 4),(R u106 Z2184 106),Z3868,(R (R Z6871 u104 104) u111 111)⟩,⟨(R u4 Z976 4),(R u64 Z2462 64),(R (R Z5638 u32 32) u96 96),(R Z7674 u104 104)⟩,⟨Z1336,(R u117 Z2787 117),(R Z6158 u111 111),Z1336⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z1925,Z3353,(R Z6654 u104 104)⟩,⟨Z644,Z2242,(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),(R Z7079 u111 111)⟩,⟨(R u68 Z1016 68),(R (R (R Z2504 u104 104) u111 111) u128 128),Z5720,(R u68 Z1016 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z2878,Z6262,(R (R Z1446 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z1982,Z3475,(R Z6742 u104 104)⟩,⟨(R u14 Z664 14),Z2348,(R (R Z5119 u32 32) u96 96),(R Z7301 u104 104)⟩,⟨Z1135,Z2660,Z5958,Z1135⟩,⟨(R (R Z1550 u78 78) u96 96),(R u121 Z2941 121),Z6334,(R (R Z1550 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1815 u67 67),(R u57 (R u53 Z3110 53) 57),Z6478⟩,⟨(R (R Z487 u66 66) u78 78),(R u121 (R u106 Z2115 106) 121),Z3756,Z6802⟩,⟨Z895,Z2412,(R (R Z5600 u32 32) u96 96),Z7440⟩,⟨(R u57 Z1242 57),(R u117 Z2747 117),Z6102,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z202 65),(R u68 Z1864 68),(R (R Z3260 u111 111) u128 128),Z6570⟩,⟨(R u4 Z566 4),Z2189,Z3881,Z6879⟩,⟨(R u4 Z986 4),(R u64 Z2466 64),(R (R Z5649 u32 32) u96 96),Z7728⟩,⟨Z1341,(R u53 Z2819 53),Z6178,Z1341⟩⟩,⟨⟨(R (R Z302 u3 3) u15 15),Z1939,Z3385,Z6674⟩,⟨(R (R Z649 u78 78) u79 79),(R u106 Z2272 106),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),Z7114⟩,⟨(R u117 Z1059 117),(R u57 (R u53 Z2518 53) 57),Z5730,(R u117 Z1059 117)⟩,⟨Z1498,(R Z2908 u104 104),Z6278,Z1498⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z2024 u104 104) u111 111),Z3583,Z6765⟩,⟨(R u14 Z668 14),(R u14 Z2358 14),(R (R Z5239 u32 32) u96 96),Z7339⟩,⟨Z1179,(R u60 Z2677 60),Z5974,Z1179⟩,⟨Z1592,(R u60 (R u57 Z2947 57) 60),Z6354,Z1592⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u4 Z1825 4),(R u121 (R u117 Z3142 117) 121),Z6502⟩,⟨(R (R Z518 u3 3) u15 15),(R u106 Z2166 106),Z3789,Z6825⟩,⟨(R Z916 u66 66),(R Z2423 u15 15),(R (R Z5628 u32 32) u96 96),Z7479⟩,⟨Z1300,(R u53 Z2761 53),Z6122,Z1300⟩⟩,⟨⟨(R u65 Z212 65),(R u117 Z1900 117),(R u64 (R u60 Z3269 60) 64),Z6614⟩,⟨(R u68 Z583 68),Z2207,(R (R Z4941 u15 15) u79 79),Z7058⟩,⟨(R u68 Z1002 68),(R u64 Z2470 64),Z5661,(R Z7812 u111 111)⟩,⟨Z1373,(R u117 Z2835 117),Z6214,Z1373⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),Z1970,Z3417,Z6694⟩,⟨(R u14 Z656 14),Z2299,(R (R Z5000 u15 15) u79 79),(R Z7134 u111 111)⟩,⟨Z1114,(R u121 (R u117 Z2551 117) 121),Z5800,Z1114⟩,⟨(R u14 Z1510 14),(R u121 Z2930 121),Z6298,(R u14 Z1510 14)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z2028 u104 104) u111 111),Z3689,Z6772⟩,⟨(R u14 Z672 14),(R u106 Z2375 106),(R (R Z5350 u32 32) u96 96),Z7351⟩,⟨(R Z1207 u32 32),(R Z2713 u124 124),Z6002,(R Z1207 u32 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R u121 (R u106 Z2978 106) 121),Z6374,(R (R Z1602 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u4 Z1836 4),Z3183,Z6518⟩,⟨(R u4 Z548 4),(R u106 Z2177 106),Z3830,Z6837⟩,⟨(R Z966 u67 67),Z2456,(R (R Z5633 u32 32) u96 96),Z7584⟩,⟨Z1325,(R u117 Z2782 117),Z6142,Z1325⟩⟩,⟨⟨Z225,(R u117 Z1914 117),(R u64 Z3278 64),Z6634⟩,⟨(R u68 Z590 68),(R Z2236 u111 111),(R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96),Z7070⟩,⟨(R u68 Z1010 68),(R u64 Z2474 64),Z5703,(R Z7849 u111 111)⟩,⟨(R Z1415 u32 32),(R u117 Z2847 117),Z6234,(R Z1415 u32 32)⟩⟩,⟨⟨(R u4 Z339 4),(R Z1974 u104 104),Z3427,Z6733⟩,⟨(R u14 Z660 14),(R Z2344 u111 111),(R (R Z5022 u15 15) u79 79),Z7168⟩,⟨Z1125,Z2623,Z5843,Z1125⟩,⟨Z1535,(R u121 Z2936 121),Z6318,Z1535⟩⟩,⟨⟨(R u65 Z415 65),Z2044,Z3719,Z6777⟩,⟨(R (R Z806 u78 78) u79 79),(R u106 Z2385 106),(R (R Z5514 u32 32) u96 96),(R Z7392 u111 111)⟩,⟨Z1218,(R Z2718 u124 124),(R Z6018 u111 111),Z1218⟩,⟨Z1712,(R u57 Z3013 57),Z6394,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1782,(R u64 (R u60 Z3070 60) 64),Z6462⟩,⟨Z436,Z2055,Z3737,Z6789⟩,⟨(R u1 Z814 1),Z2406,(R (R Z5596 u32 32) u96 96),Z7430⟩,⟨(R Z1232 u96 96),(R u117 Z2741 117),Z6082,(R Z1232 u96 96)⟩⟩,⟨⟨Z175,(R u68 Z1854 68),(R u64 Z3221 64),Z6554⟩,⟨(R u4 Z561 4),(R u106 Z2185 106),Z3873,(R Z6872 u104 104)⟩,⟨(R u4 Z980 4),Z2463,(R (R Z5639 u32 32) u96 96),Z7683⟩,⟨Z1337,(R u117 Z2788 117),Z6162,Z1337⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z1931,Z3355,(R Z6658 u104 104)⟩,⟨(R (R Z646 u78 78) u79 79),(R u60 Z2248 60),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),Z7080⟩,⟨(R u53 Z1027 53),(R (R (R Z2505 u104 104) u111 111) u128 128),Z5721,(R u53 Z1027 53)⟩,⟨Z1469,(R u64 Z2879 64),Z6266,Z1469⟩⟩,⟨⟨(R u4 Z352 4),Z1984,Z3489,(R Z6745 u111 111)⟩,⟨(R u14 Z665 14),(R u14 Z2352 14),(R (R Z5123 u32 32) u96 96),(R Z7304 u111 111)⟩,⟨Z1161,Z2666,Z5962,Z1161⟩,⟨(R (R Z1552 u78 78) u96 96),(R u121 Z2942 121),(R Z6338 u111 111),(R (R Z1552 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1816 u67 67),(R u57 (R u53 Z3122 53) 57),(R Z6482 u111 111)⟩,⟨(R (R Z514 u3 3) u15 15),(R u121 (R u106 Z2117 106) 121),Z3757,Z6819⟩,⟨(R Z913 u66 66),Z2413,(R (R Z5601 u32 32) u96 96),(R Z7450 u111 111)⟩,⟨(R u121 Z1268 121),(R u117 Z2748 117),Z6106,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z206 65),Z1871,(R (R Z3261 u111 111) u128 128),Z6602⟩,⟨(R u68 Z574 68),Z2194,(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),Z7053⟩,⟨(R u4 Z987 4),Z2467,(R (R Z5652 u32 32) u96 96),(R Z7757 u104 104)⟩,⟨Z1347,(R u53 Z2822 53),Z6190,Z1347⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),Z1942,Z3386,(R Z6678 u111 111)⟩,⟨(R u14 Z653 14),(R u106 Z2279 106),(R (R Z4991 u15 15) u79 79),Z7116⟩,⟨Z1076,(R u121 (R u117 Z2538 117) 121),Z5743,Z1076⟩,⟨Z1499,(R (R Z2909 u104 104) u128 128),(R Z6282 u111 111),Z1499⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z2025 u104 104) u111 111),Z3589,Z6767⟩,⟨(R u14 Z669 14),(R u14 Z2363 14),(R (R Z5240 u32 32) u96 96),Z7341⟩,⟨Z1182,Z2699,Z5986,Z1182⟩,⟨Z1594,(R u57 Z2953 57),Z6358,Z1594⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 Z1827 4),(R u121 (R u117 Z3148 117) 121),Z6506⟩,⟨(R (R Z540 u67 67) u79 79),(R u106 Z2173 106),Z3803,Z6827⟩,⟨Z922,(R Z2425 u15 15),(R (R Z5630 u32 32) u96 96),(R Z7480 u111 111)⟩,⟨Z1302,(R u53 Z2762 53),Z6126,Z1302⟩⟩,⟨⟨(R u65 Z213 65),(R u117 Z1905 117),(R u64 (R u60 Z3270 60) 64),(R Z6618 u111 111)⟩,⟨(R u68 Z586 68),Z2210,(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96),(R Z7062 u104 104)⟩,⟨(R u68 Z1004 68),(R u64 Z2471 64),Z5680,(R Z7833 u104 104)⟩,⟨Z1375,(R u117 Z2836 117),Z6218,Z1375⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R Z1971 u104 104),Z3422,(R Z6702 u111 111)⟩,⟨(R u14 Z657 14),Z2316,(R (R Z5003 u15 15) u79 79),(R Z7159 u104 104)⟩,⟨Z1116,Z2581,Z5821,Z1116⟩,⟨(R u14 Z1519 14),(R u121 Z2932 121),Z6302,(R u14 Z1519 14)⟩⟩,⟨⟨Z387,(R Z2029 u111 111),Z3691,(R Z6773 u104 104)⟩,⟨Z758,Z2377,Z5424,(R Z7384 u104 104)⟩,⟨Z1209,(R Z2714 u124 124),(R Z6006 u104 104),Z1209⟩,⟨(R (R Z1603 u79 79) u96 96),(R u121 Z2979 121),(R Z6378 u104 104),(R (R Z1603 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u4 Z1837 4),(R Z3205 u128 128),(R Z6522 u111 111)⟩,⟨(R u4 Z551 4),(R u106 Z2178 106),Z3854,(R Z6845 u111 111)⟩,⟨(R Z967 u67 67),(R u64 Z2457 64),(R (R Z5634 u32 32) u96 96),(R Z7661 u104 104)⟩,⟨Z1326,(R u117 Z2783 117),(R Z6146 u104 104),Z1326⟩⟩,⟨⟨Z228,(R u117 Z1917 117),(R u64 (R u60 Z3281 60) 64),Z6638⟩,⟨(R u68 Z592 68),(R Z2238 u111 111),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),Z7071⟩,⟨(R u68 Z1012 68),Z2493,Z5717,(R u68 Z1012 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z2859,Z6238,(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z1975,Z3428,Z6736⟩,⟨(R u14 Z661 14),(R Z2345 u111 111),(R (R Z5028 u15 15) u79 79),Z7295⟩,⟨Z1126,Z2634,Z5855,Z1126⟩,⟨Z1544,(R u121 Z2937 121),Z6322,Z1544⟩⟩,⟨⟨(R u65 Z418 65),Z2051,Z3725,Z6781⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R u106 Z2386 106),(R (R Z5519 u32 32) u96 96),Z7393⟩,⟨Z1221,(R u53 Z2736 53),Z6022,Z1221⟩,⟨(R u106 Z1749 106),(R u121 Z3036 121),Z6402,(R u106 Z1749 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z1813 u67 67),(R u64 (R u60 Z3071 60) 64),(R Z6470 u104 104)⟩,⟨Z440,Z2056,Z3738,(R Z6790 u111 111)⟩,⟨Z882,Z2407,(R (R Z5597 u32 32) u96 96),Z7432⟩,⟨(R Z1233 u96 96),(R u117 Z2742 117),(R Z6090 u111 111),(R Z1233 u96 96)⟩⟩,⟨⟨(R u1 Z176 1),(R u68 Z1859 68),(R (R Z3258 u111 111) u128 128),(R Z6558 u111 111)⟩,⟨(R u4 Z563 4),(R u106 Z2186 106),Z3874,(R Z6875 u111 111)⟩,⟨(R u4 Z982 4),(R u64 Z2464 64),(R (R Z5643 u32 32) u96 96),Z7714⟩,⟨Z1338,(R u53 Z2817 53),Z6170,Z1338⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z1935,Z3357,(R (R Z6662 u104 104) u111 111)⟩,⟨(R (R Z647 u78 78) u79 79),(R Z2264 u42 42),(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96),Z7108⟩,⟨(R u53 Z1038 53),(R (R Z2506 u104 104) u128 128),Z5723,(R u53 Z1038 53)⟩,⟨Z1476,(R (R Z2906 u104 104) u128 128),(R Z6270 u104 104),Z1476⟩⟩,⟨⟨(R u4 Z353 4),Z1986,Z3547,Z6746⟩,⟨(R u14 Z666 14),Z2356,(R (R Z5125 u32 32) u96 96),Z7305⟩,⟨Z1163,(R u60 Z2668 60),Z5966,Z1163⟩,⟨Z1553,(R u121 Z2943 121),Z6342,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z1817 u67 67),(R u57 (R u53 Z3123 53) 57),Z6486⟩,⟨(R (R Z515 u3 3) u15 15),(R u121 Z2126 121),Z3775,Z6821⟩,⟨(R Z914 u66 66),Z2415,(R (R Z5617 u32 32) u96 96),(R Z7475 u104 104)⟩,⟨Z1288,(R u117 Z2752 117),Z6110,Z1288⟩⟩,⟨⟨(R u65 Z207 65),(R u53 Z1879 53),(R Z3263 u111 111),(R Z6606 u104 104)⟩,⟨(R u68 Z577 68),Z2196,(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),Z7056⟩,⟨(R u4 Z989 4),(R u64 Z2468 64),Z5655,(R (R Z7805 u104 104) u111 111)⟩,⟨Z1349,(R u117 Z2833 117),Z6202,Z1349⟩⟩,⟨⟨(R (R Z306 u3 3) u15 15),Z1959,Z3390,Z6682⟩,⟨(R u14 Z654 14),(R u106 Z2281 106),(R (R Z4994 u15 15) u79 79),Z7118⟩,⟨Z1105,(R u121 (R u117 Z2544 117) 121),Z5789,Z1105⟩,⟨Z1500,(R (R Z2910 u104 104) u128 128),Z6286,Z1500⟩⟩,⟨⟨(R u68 Z371 68),(R Z2026 u104 104),Z3594,Z6768⟩,⟨(R u14 Z670 14),(R u14 Z2364 14),(R (R Z5345 u32 32) u96 96),Z7343⟩,⟨Z1186,Z2704,Z5990,Z1186⟩,⟨Z1597,(R u57 Z2955 57),Z6362,Z1597⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u4 Z1831 4),(R u121 (R u117 Z3149 117) 121),(R Z6510 u104 104)⟩,⟨(R (R Z541 u67 67) u79 79),(R u106 Z2174 106),Z3806,Z6829⟩,⟨Z935,Z2454,(R (R Z5631 u32 32) u96 96),(R Z7483 u111 111)⟩,⟨Z1305,(R u117 Z2780 117),Z6130,Z1305⟩⟩,⟨⟨(R u65 Z214 65),(R u117 Z1909 117),(R u64 (R u60 Z3275 60) 64),Z6622⟩,⟨(R u68 Z587 68),Z2223,(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R Z7065 u111 111)⟩,⟨(R u68 Z1006 68),Z2472,Z5685,(R (R Z7837 u104 104) u111 111)⟩,⟨Z1391,(R u117 Z2843 117),(R Z6222 u111 111),Z1391⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R Z1972 u104 104),Z3424,Z6715⟩,⟨(R u14 Z658 14),Z2330,(R (R Z5005 u15 15) u79 79),(R Z7161 u104 104)⟩,⟨Z1118,Z2607,Z5838,Z1118⟩,⟨(R u14 Z1520 14),(R u121 Z2933 121),Z6306,(R u14 Z1520 14)⟩⟩,⟨⟨(R u1 Z389 1),Z2033,Z3692,Z6775⟩,⟨(R (R Z783 u15 15) u32 32),(R u106 Z2379 106),(R (R Z5439 u32 32) u96 96),(R Z7386 u104 104)⟩,⟨Z1212,(R Z2716 u124 124),Z6010,Z1212⟩,⟨(R (R Z1604 u79 79) u96 96),(R u121 (R u106 Z2982 106) 121),Z6382,(R (R Z1604 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u4 Z1838 4),(R Z3206 u128 128),Z6526⟩,⟨(R u4 Z555 4),(R u106 Z2180 106),Z3861,(R Z6860 u111 111)⟩,⟨Z970,Z2458,(R (R Z5636 u32 32) u96 96),Z7663⟩,⟨Z1328,(R u117 Z2784 117),Z6150,Z1328⟩⟩,⟨⟨(R u14 Z248 14),Z1919,Z3331,(R Z6642 u111 111)⟩,⟨Z599,Z2239,(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),Z7072⟩,⟨(R u68 Z1013 68),(R (R (R Z2501 u104 104) u111 111) u128 128),Z5718,(R u68 Z1013 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R u64 Z2876 64),Z6250,(R (R Z1443 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z1976 u104 104),Z3471,Z6737⟩,⟨(R u14 Z662 14),Z2346,(R (R Z5035 u15 15) u79 79),Z7296⟩,⟨Z1128,Z2639,Z5858,Z1128⟩,⟨(R (R Z1547 u78 78) u96 96),(R u121 Z2938 121),(R Z6326 u104 104),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z421 65),Z2052,Z3727,Z6782⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R u106 Z2391 106),(R (R Z5590 u32 32) u96 96),Z7407⟩,⟨Z1224,(R u117 Z2737 117),Z6042,Z1224⟩,⟨(R u106 Z1755 106),(R u121 Z3037 121),Z6418,(R u106 Z1755 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z1814 u67 67),(R u60 Z3072 60),Z6474⟩,⟨(R (R Z464 u2 2) u42 42),(R u57 Z2095 57),Z3754,Z6791⟩,⟨(R Z885 u2 2),Z2409,(R (R Z5599 u32 32) u96 96),Z7434⟩,⟨(R Z1234 u96 96),(R u117 Z2744 117),Z6094,(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z186 1),(R u68 Z1860 68),(R Z3259 u128 128),Z6562⟩,⟨(R u4 Z564 4),(R u106 Z2188 106),Z3875,(R Z6878 u111 111)⟩,⟨(R u4 Z984 4),Z2465,(R (R Z5648 u32 32) u96 96),(R Z7719 u104 104)⟩,⟨Z1339,(R u53 Z2818 53),Z6174,Z1339⟩⟩,⟨⟨Z281,Z1937,Z3382,(R Z6666 u104 104)⟩,⟨(R (R Z648 u78 78) u79 79),(R u106 Z2269 106),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R Z7112 u104 104)⟩,⟨(R u117 Z1053 117),(R u57 (R u53 Z2512 53) 57),Z5725,(R u117 Z1053 117)⟩,⟨Z1487,(R Z2907 u128 128),Z6274,Z1487⟩⟩,⟨⟨(R u68 Z361 68),Z1995,Z3550,Z6764⟩,⟨(R u14 Z667 14),(R u14 Z2357 14),(R (R Z5126 u32 32) u96 96),(R Z7337 u104 104)⟩,⟨Z1178,(R u60 Z2671 60),Z5970,Z1178⟩,⟨Z1568,(R u121 Z2945 121),Z6350,Z1568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z1818,(R u121 (R u117 Z3136 117) 121),Z6494⟩,⟨(R Z517 u3 3),(R u106 Z2163 106),Z3786,(R Z6823 u104 104)⟩,⟨(R Z915 u66 66),Z2418,(R (R Z5618 u32 32) u96 96),(R Z7477 u104 104)⟩,⟨Z1299,(R u53 Z2759 53),Z6114,Z1299⟩⟩,⟨⟨(R u65 Z208 65),(R u53 Z1885 53),(R u64 (R u60 Z3265 60) 64),Z6610⟩,⟨(R u68 Z580 68),Z2198,(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),Z7057⟩,⟨(R u4 Z990 4),Z2469,Z5656,(R Z7806 u104 104)⟩,⟨Z1372,(R u117 Z2834 117),Z6206,Z1372⟩⟩,⟨⟨Z317,Z1968,Z3415,(R Z6690 u111 111)⟩,⟨(R u14 Z655 14),(R Z2293 u124 124),(R (R Z4995 u15 15) u79 79),Z7124⟩,⟨Z1113,(R u121 (R u117 Z2550 117) 121),Z5794,Z1113⟩,⟨(R u14 Z1508 14),(R (R Z2911 u104 104) u128 128),Z6294,(R u14 Z1508 14)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z2027 u104 104) u111 111),Z3613,Z6769⟩,⟨(R u14 Z671 14),(R u14 Z2368 14),(R (R Z5348 u32 32) u96 96),Z7349⟩,⟨(R Z1206 u32 32),Z2705,Z5998,(R Z1206 u32 32)⟩,⟨(R (R Z1600 u79 79) u96 96),(R u121 Z2977 121),Z6370,(R (R Z1600 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u4 Z1834 4),Z3158,Z6514⟩,⟨(R (R Z544 u67 67) u79 79),(R u106 Z2175 106),Z3823,Z6835⟩,⟨(R Z964 u67 67),Z2455,(R (R Z5632 u32 32) u96 96),Z7484⟩,⟨Z1320,(R u117 Z2781 117),Z6138,Z1320⟩⟩,⟨⟨(R u65 Z219 65),(R u117 Z1911 117),(R u64 (R u60 Z3276 60) 64),(R Z6630 u104 104)⟩,⟨(R u68 Z589 68),Z2224,(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),Z7066⟩,⟨(R u68 Z1008 68),(R u64 Z2473 64),Z5691,(R Z7838 u104 104)⟩,⟨(R u60 Z1398 60),(R u117 Z2846 117),Z6226,(R u60 Z1398 60)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R Z1973 u104 104),Z3425,Z6732⟩,⟨(R u14 Z659 14),(R Z2342 u111 111),(R (R Z5011 u15 15) u79 79),(R Z7167 u111 111)⟩,⟨Z1119,Z2611,Z5839,Z1119⟩,⟨Z1533,(R u121 Z2934 121),Z6310,Z1533⟩⟩,⟨⟨(R u1 Z398 1),Z2038,Z3696,(R Z6776 u111 111)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R u106 Z2380 106),Z5481,(R Z7389 u111 111)⟩,⟨Z1215,(R Z2717 u124 124),Z6014,Z1215⟩,⟨(R u65 Z1689 65),(R u60 (R u57 Z3002 57) 60),(R Z6390 u111 111),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u68 Z1848 68),(R Z3207 u128 128),Z6538⟩,⟨(R u4 Z557 4),(R u106 Z2183 106),Z3866,(R Z6870 u104 104)⟩,⟨(R u4 Z973 4),Z2459,(R (R Z5637 u32 32) u96 96),Z7665⟩,⟨Z1331,(R u117 Z2786 117),Z6154,Z1331⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z1924,Z3352,Z6646⟩,⟨(R u14 Z609 14),(R Z2241 u111 111),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96),(R Z7076 u104 104)⟩,⟨(R u68 Z1015 68),(R (R Z2502 u104 104) u111 111),Z5719,(R u68 Z1015 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R u64 Z2877 64),Z6254,(R (R Z1445 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z1977,Z3472,Z6738⟩,⟨(R u14 Z663 14),(R Z2347 u111 111),(R (R Z5102 u32 32) u96 96),Z7297⟩,⟨Z1129,Z2647,Z5864,Z1129⟩,⟨(R (R Z1549 u78 78) u96 96),(R u121 Z2939 121),Z6330,(R (R Z1549 u78 78) u96 96)⟩⟩,⟨⟨(R u65 Z422 65),Z2053,Z3729,Z6783⟩,⟨(R (R Z809 u79 79) u96 96),(R Z2398 u78 78),(R (R Z5591 u32 32) u96 96),Z7424⟩,⟨(R Z1229 u96 96),(R u117 Z2738 117),Z6070,(R Z1229 u96 96)⟩,⟨(R Z1761 u66 66),(R u121 Z3038 121),Z6442,(R Z1761 u66 66)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12618 ok12618)
