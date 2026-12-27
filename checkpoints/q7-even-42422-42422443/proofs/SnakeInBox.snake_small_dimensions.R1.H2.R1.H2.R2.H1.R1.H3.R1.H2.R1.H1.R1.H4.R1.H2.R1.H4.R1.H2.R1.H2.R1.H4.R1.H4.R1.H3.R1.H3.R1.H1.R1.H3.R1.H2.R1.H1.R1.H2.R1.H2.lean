import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s20678 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12080021509) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 8855355984270085161004) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 104463000387596) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16175194343)) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 9298086866831360507980) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 101165136543766) (lf 118211661586583) (lf 118211661586583)) (lf 16712114405)) (node (node (lf 14429659287) (lf 138547391594586) (lf 14429659287) (lf 14429659287)) (node (lf 8389107757) (lf 8855473106447699329120) (lf 8389107757) (lf 8389107757)) (node (lf 123710025162959) (lf 127555160834096) (lf 123710025162959) (lf 123710025162959)) (lf 3293443)) (node (node (lf 8338730055520019054755) (lf 136351925076026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 16845832248) (lf 5973286983) (lf 5973286983)) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 8855247898978539700270) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573321) (lf 101164599672846) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449)) (node (node (lf 113811198713999) (lf 1026922978682372154) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819308695) (lf 8486529206778466173004) (lf 12819308695) (lf 12819308695)) (node (lf 103972048137830297584074776) (lf 96767358402586) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114783975)) (node (node (lf 10805780629) (lf 1135033558861054054) (lf 10805780629) (lf 10805780629)) (node (lf 8523341871) (lf 1022399588717477908) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 122058407919676) (lf 6510288977) (lf 6510288977)) (lf 3211535)) (node (node (lf 10847144904496058220550) (lf 14362001492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 1022435875957178438) (lf 15638143177) (lf 15638143177)) (lf 811051) (lf 3539291))) (node (node (node (lf 1237127) (lf 837764097616855084) (lf 1237127) (lf 1237127)) (node (lf 62125695688749) (lf 9372026949020989390894) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609906933904) (lf 6493974571253223391252) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 974899)) (node (node (lf 10805715087) (lf 1080976069681348684) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 1035945568885194836) (lf 12416622761) (lf 12416622761)) (node (lf 6510305365) (lf 6936804522011184791584) (lf 6510305365) (lf 6510305365)) (lf 1121531563521933496)) (node (node (lf 2214813709) (lf 123156845821996) (lf 2214813709) (lf 2214813709)) (node (lf 1441185969646010416) (lf 1022405086678351898) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 127558247841886) (lf 1859779) (lf 1859779)) (lf 3309861)) (node (node (lf 11879653541) (lf 15435874394) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 6493893502061884063756) (lf 44535388872717) (lf 44535388872717)) (lf 1663147) (lf 3408241))) (node (node (node (lf 1384593) (lf 927837185984806917) (lf 1384593) (lf 1384593)) (node (lf 1080961228892078224) (lf 9298185932829023305780) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704818709) (lf 7231952420594004721684) (lf 5704818709) (lf 5704818709)) (lf 1859795)) (node (node (lf 12013723795) (lf 126452763508820) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 9150621006130030886998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304397) (lf 101166076067876) (lf 8389304397) (lf 8389304397)) (lf 1139548161054703804)) (node (node (lf 172045) (lf 113261777895476) (lf 172045) (lf 172045)) (node (lf 1026930679425286276) (lf 1022421580024102948) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 57731273252903) (lf 3309881)) (node (node (lf 12550791339) (lf 6641611587432091074604) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 6493974566855176880140) (lf 44535523106831) (lf 44535523106831)) (lf 16980484325) (lf 3391869)))) (node (node (node (node (lf 1138821) (lf 13691297868) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 9298122878036193493036) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 122055186694156) (lf 1712209) (lf 1712209)) (lf 17114718439)) (node (node (lf 7453250302387237781643) (lf 1026919680013271092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995749) (lf 1135019264605585484) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191327264458147414166) (lf 6493974574551758274586) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16443547829)) (node (node (lf 1677910037) (lf 1144037459580928096) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665325) (lf 9298276031209849946212) (lf 103916399665325) (lf 103916399665325)) (node (lf 1144037465621446862) (lf 107764488110136) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3547567)) (node (node (lf 55528894341157) (lf 117661435084876) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1022435875286089788) (lf 5973352521) (lf 5973352521)) (lf 136905372803301) (lf 3244369))) (node (node (node (lf 172037) (lf 16107217008) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 918829987132964910) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595473) (lf 108861181181966) (lf 132505178595473) (lf 132505178595473)) (lf 132507057660081)) (node (node (lf 7600842263877932630150) (lf 1135009369605242938) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12013854871) (lf 9372026965513663807564) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043081) (lf 8191210137324945391642) (lf 136903762043081) (lf 136903762043081)) (lf 2023655)) (node (node (lf 14563942553) (lf 1135039056419192944) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866543) (lf 1022420479438716948) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179345) (lf 8560226106682844512324) (lf 123710025179345) (lf 123710025179345)) (lf 3178773)) (node (node (lf 15503581351) (lf 15435874388) (lf 15503581351) (lf 15503581351)) (node (lf 6107553867) (lf 1022435876628267088) (lf 6107553867) (lf 6107553867)) (lf 1941731) (lf 3391845))) (node (node (node (lf 598057) (lf 94566926204972) (lf 598057) (lf 598057)) (node (lf 7583703057) (lf 918833286070501428) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 8191075026037589147668) (lf 6107619411) (lf 6107619411)) (lf 2023669)) (node (node (lf 11879456909) (lf 113258623828046) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 138546787336276) (lf 16711622809) (lf 16711622809)) (node (lf 6107603021) (lf 8191201133424225517600) (lf 6107603021) (lf 6107603021)) (lf 1121530463204868280)) (node (node (lf 4093861909) (lf 139649520484396) (lf 4093861909) (lf 4093861909)) (node (lf 4765294659) (lf 1022431474957811738) (lf 4765294659) (lf 4765294659)) (lf 59930162274341) (lf 3309863)) (node (node (lf 15637815465) (lf 17046683738) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (lf 8389533805) (lf 3359091))) (node (node (node (lf 1646761) (lf 95666437783598) (lf 1646761) (lf 1646761)) (node (lf 1482931) (lf 8265060181606887161914) (lf 1482931) (lf 1482931)) (node (lf 52232775720983) (lf 103364025614356) (lf 52232775720983) (lf 52232775720983)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 138547391594580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 1080987063388209242) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 8560081975002093977638) (lf 1826911) (lf 1826911)) (lf 14093884496544902529118)) (node (node (lf 794657) (lf 131953475846196) (lf 794657) (lf 794657)) (node (lf 56630687948871) (lf 1130506871703568422) (lf 56630687948871) (lf 56630687948871)) (lf 9076870068535266394310) (lf 3473723)) (node (node (lf 6862972516324592599178) (lf 783720899202629676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609573945547) (lf 6936714439023520940044) (lf 122609573945547) (lf 122609573945547)) (lf 16980484269) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 1106004) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1144008871808548908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192781) (lf 82472901722126) (lf 62128917192781) (lf 62128917192781)) (lf 17114718383)) (node (node (lf 112711552868493) (lf 1116991672560844852) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 1080976068271882316) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 7969714100451206758426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121147479)) (node (node (lf 3825410069) (lf 1117018060839911524) (lf 3825410069) (lf 3825410069)) (node (lf 103916332548268) (lf 1022405085738827788) (lf 103916332548268) (lf 103916332548268)) (node (lf 139652943757518) (lf 104466221613116) (lf 139652943757518) (lf 139652943757518)) (lf 3227913)) (node (node (lf 99517413531813) (lf 139651667968076) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 16845865020) (lf 14027399367) (lf 14027399367)) (lf 9150666052579048063144) (lf 3178841))) (node (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (node (lf 7010555477762724118670) (lf 927837186790375470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556881) (lf 127552879132686) (lf 123709085556881) (lf 123709085556881)) (lf 8892402629997261095088)) (node (node (lf 2214731791) (lf 112159112200268) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974287270054) (lf 9298122896727891165262) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454570696) (lf 122056126218266) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496543863466164312)) (node (node (lf 10404369013426299748362) (lf 1144052852743716988) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228358193) (lf 1044959918052671508) (lf 4228358193) (lf 4228358193)) (node (lf 123709958062288) (lf 8560226107782356140102) (lf 123709958062288) (lf 123709958062288)) (lf 3211543)) (node (node (lf 3288670247) (lf 17046683732) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 16846028880) (lf 13893198019) (lf 13893198019)) (lf 1958115) (lf 3424615))) (node (node (node (lf 1253511) (lf 1080958477495304236) (lf 1253511) (lf 1253511)) (node (lf 132503030849681) (lf 963869282075836468) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 91269397528596) (lf 14430134419) (lf 14430134419)) (lf 2007219)) (node (node (lf 14027202705) (lf 1026933973798649934) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550665770) (lf 1144037459110920276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 745549) (lf 114359947362336) (lf 745549) (lf 745549)) (lf 1007707)) (node (node (lf 499739) (lf 11677630510) (lf 499739) (lf 499739)) (node (lf 14161584323) (lf 16845586458) (lf 14161584323) (lf 14161584323)) (lf 134705812644005) (lf 3522861)) (node (node (lf 3959791659) (lf 139653010145376) (lf 3959791659) (lf 3959791659)) (node (lf 936861435992506508) (lf 81373255860236) (lf 936861435992506508) (lf 936861435992506508)) (lf 7315693645) (lf 3252619))) (node (node (node (lf 1812045835) (lf 1035923580733145134) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 1008908577555562554) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 107762072190996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121131061)) (node (node (lf 83572884127876) (lf 1117010364258517078) (lf 83572884127876) (lf 83572884127876)) (node (lf 33539064504365) (lf 1144039658134208602) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001999) (lf 103365904662576) (lf 53332690001999) (lf 53332690001999)) (lf 115457101795695841518534718)) (node (node (lf 15033704600) (lf 112162668904506) (lf 15033704600) (lf 15033704600)) (node (lf 7896134315035445444742) (lf 1130506872374657072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454243941) (lf 3375425)) (node (node (lf 90673421238059478307651620) (lf 8264952087519248678956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 6789194529629104635916) (lf 114912858267791) (lf 114912858267791)) (lf 8523751535) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 1089626) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 8855473077860397006892) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461298454544) (lf 7674593210272011567118) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 1144013270325116980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 8412724216084984234060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 90170288537626) (lf 66526963769431) (lf 66526963769431)) (lf 17114800375)) (node (node (lf 10268893333) (lf 1144039658604183652) (lf 10268893333) (lf 10268893333)) (node (lf 138551150149804) (lf 936826794463068174) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510338081) (lf 8191291220809935880252) (lf 6510338081) (lf 6510338081)) (lf 3178765)) (node (node (lf 8412526037914533249156) (lf 123159127523406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 16845881406) (lf 14564270277) (lf 14564270277)) (lf 9150666052578913616040) (lf 3342681))) (node (node (node (lf 188423) (lf 17046741118) (lf 188423) (lf 188423)) (node (lf 8781505959783715618958) (lf 9298122879135705120814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966728) (lf 7010456383720266088468) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 974965)) (node (node (lf 3288604689) (lf 112156226453511) (lf 3288604689) (lf 3288604689)) (node (lf 1107989973884518550) (lf 9298167932724164952142) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9150593986187843141784) (lf 90170691190816) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905641238713)) (node (node (lf 12483518602) (lf 112161729380396) (lf 12483518602) (lf 12483518602)) (node (lf 4094107697) (lf 1022435872735952918) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 118761215164496) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 11342766245) (lf 136353804124246) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 16846094424) (lf 44535388921869) (lf 44535388921869)) (lf 1859787) (lf 3391851))) (node (node (node (lf 1253509) (lf 1144008872278605868) (lf 1253509) (lf 1253509)) (node (lf 1080961229026328744) (lf 9150548929844295155764) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 8191147083631627206676) (lf 46734814781461) (lf 46734814781461)) (lf 2023603)) (node (node (lf 10403094675) (lf 117656670355540) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 1135024762163773526) (lf 105016045559979) (lf 105016045559979)) (node (lf 794709) (lf 6936768495413189017636) (lf 794709) (lf 794709)) (lf 2056379)) (node (node (lf 4093911053) (lf 131953073193006) (lf 4093911053) (lf 4093911053)) (node (lf 55531042086981) (lf 15235022880) (lf 55531042086981) (lf 55531042086981)) (lf 9003074085041039229092) (lf 3375413)) (node (node (lf 11745468587) (lf 139653412798566) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027648652) (lf 6789095450437302304780) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16175177957) (lf 3449251))) (node (node (node (lf 10403029131) (lf 1135002772669693998) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 9298194943326812946490) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653084887) (lf 127553281785876) (lf 135804653084887) (lf 135804653084887)) (lf 7852564565)) (node (node (lf 1237015) (lf 125353386082394) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1144052852273938522) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 108863462883376) (lf 69825364451415) (lf 69825364451415)) (lf 1148555360443678910)) (node (node (lf 1335331) (lf 123157785346106) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 1022420481854636088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642341) (lf 3522881)) (node (node (lf 95119232770189) (lf 8412553061706957799468) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 8560081960708442816524) (lf 122609439695047) (lf 122609439695047)) (lf 7449927727) (lf 11543814188))))) (node (node (node (node (node (lf 286731) (lf 12080685108) (lf 286731) (lf 286731)) (node (lf 130304812916909) (lf 9371864818334892130348) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 107761535320076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114734831)) (node (node (lf 13624270987) (lf 98964972666932) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 112156226519116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 103364159832086) (lf 122609976533143) (lf 122609976533143)) (lf 16712114357)) (node (node (lf 14429642899) (lf 138547525812314) (lf 14429642899) (lf 14429642899)) (node (lf 1024061) (lf 9298194964217533874272) (lf 1024061) (lf 1024061)) (node (lf 140202833862871) (lf 103366441533496) (lf 140202833862871) (lf 140202833862871)) (lf 3326211)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 1022424880169648188) (lf 7047028807) (lf 7047028807)) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 1597603) (lf 15301910628) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 7527109347266800336942) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595529) (lf 103363622961166) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074417)) (node (node (lf 113811198697611) (lf 1035930177937129530) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454265) (lf 9150611993433217990732) (lf 16577454265) (lf 16577454265)) (node (lf 103972048137830297449857048) (lf 8191183115727181119514) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17114783959)) (node (node (lf 12416393365) (lf 1135033558995271782) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 1022401787740766228) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 127555966140476) (lf 6510288929) (lf 6510288929)) (lf 3244303)) (node (node (lf 15503532199) (lf 737364) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 1022439174492110918) (lf 1663051) (lf 1663051)) (lf 614443) (lf 3277151))) (node (node (node (lf 1368199) (lf 837764097751072812) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609772716176) (lf 6936696429023057936404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811059)) (node (node (lf 11879456911) (lf 1117004866700378188) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 1117010363385823316) (lf 12416622745) (lf 12416622745)) (node (lf 6510305357) (lf 101165807632416) (lf 6510305357) (lf 6510305357)) (lf 1121531563521802424)) (node (node (lf 4093911067) (lf 125355869110316) (lf 4093911067) (lf 4093911067)) (node (lf 1441185969646010400) (lf 1022413882771505178) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1859747) (lf 3162407)) (node (node (lf 12416524453) (lf 16107044954) (lf 12416524453) (lf 12416524453)) (node (lf 5436448781) (lf 78074720927756) (lf 5436448781) (lf 5436448781)) (lf 9224444023323630321834) (lf 3441009))) (node (node (node (lf 1646737) (lf 927837189676056622) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 9298194940028278063156) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 7969822183543728963604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1859763)) (node (node (lf 14161207443) (lf 131950321729620) (lf 14161207443) (lf 14161207443)) (node (lf 9224218816401005428890) (lf 9298194958719975735382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696397) (lf 103365099356196) (lf 696397) (lf 696397)) (lf 139105000128700)) (node (node (lf 499733) (lf 12080283700) (lf 499733) (lf 499733)) (node (lf 1026932878448541828) (lf 936838889090973732) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108203214782563847118798918) (lf 3359035)) (node (node (lf 11745452171) (lf 7527055302971760164908) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 6789122472035066576908) (lf 52232238784527) (lf 52232238784527)) (lf 15906676941) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 13825515598) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 1008900880974168108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 127552744914956) (lf 62127843434573) (lf 62127843434573)) (lf 16040911055)) (node (node (lf 5167751181) (lf 1026919677798285319) (lf 5167751181) (lf 5167751181)) (node (lf 103916265447589) (lf 8265105227498765598796) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 6789122479731647971354) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 3825410071) (lf 1035953267547095140) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021045) (lf 9298276032309361573990) (lf 139100906021045) (lf 139100906021045)) (node (lf 123160269340878) (lf 108863999754296) (lf 123160269340878) (lf 123160269340878)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 13690945612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1130525564877914172) (lf 7047094345) (lf 7047094345)) (lf 136905372803273) (lf 3424597))) (node (node (node (lf 303109) (lf 16107233392) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 918829987535618094) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556937) (lf 114358739402766) (lf 123709085556937) (lf 123709085556937)) (lf 132506789224625)) (node (node (lf 927837190414786694) (lf 1135009369739460666) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12819161239) (lf 9372081008709192351820) (lf 12819161239) (lf 12819161239)) (node (lf 136903762043033) (lf 104463939911706) (lf 136903762043033) (lf 136903762043033)) (lf 2023639)) (node (node (lf 14564139161) (lf 1144046255673950320) (lf 14564139161) (lf 14564139161)) (node (lf 17114325167) (lf 1022425976996937748) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179297) (lf 114362363281476) (lf 123710025179297) (lf 123710025179297)) (lf 3195157)) (node (node (lf 8486285992611741450374) (lf 16107044948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 1022439175163199568) (lf 13893214411) (lf 13893214411)) (lf 2056429) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 1008900883457245228) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91882494582086001678942224) (lf 8265060178308352278580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 87970862596116) (lf 6107586627) (lf 6107586627)) (lf 2056437)) (node (node (lf 14026940557) (lf 963883579015348302) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280857) (lf 1026943867054456916) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389353557) (lf 103364830920736) (lf 8389353557) (lf 8389353557)) (lf 2056315)) (node (node (lf 221205) (lf 102266258800686) (lf 221205) (lf 221205)) (node (lf 5033746499) (lf 1022435873004388378) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304280644) (lf 3375405)) (node (node (lf 15637881001) (lf 131956428636256) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 6936642381429482881036) (lf 114912724033677) (lf 114912724033677)) (lf 7584194637) (lf 3391859))) (node (node (node (lf 7379454317793767374980) (lf 963865986829303854) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 8412634134196832010298) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 104463537258516) (lf 48934106488855) (lf 48934106488855)) (lf 8389599349)) (node (node (lf 5704687637) (lf 139646903238740) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 1135030259721961562) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 103365233573926) (lf 53332690034775) (lf 53332690034775)) (lf 14093884496544902529086)) (node (node (lf 6509830161) (lf 136351522422836) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 936839988602601510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870068535266394278) (lf 3506491)) (node (node (lf 1417261) (lf 9371729710346070769708) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 7674584201973245181964) (lf 114912858300559) (lf 114912858300559)) (lf 15906480301) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 14362386518) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 9298167914032467279916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 84671925010446) (lf 62128917192777) (lf 62128917192777)) (lf 16040714415)) (node (node (lf 774698310208405636) (lf 1116991671687872519) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 1117004865827717196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 8191075029336124031002) (lf 1777753) (lf 1777753)) (lf 8523800679)) (node (node (lf 3825475609) (lf 1117018059967332359) (lf 3825475609) (lf 3825475609)) (node (lf 1135011022429913260) (lf 1044959917515800588) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843297) (lf 107764756545596) (lf 1843297) (lf 1843297)) (lf 3260681)) (node (node (lf 125906229502117) (lf 13825114190) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 1022424880303865918) (lf 14564270279) (lf 14564270279)) (lf 8855486620552901755048) (lf 3227993))) (node (node (node (lf 1351813) (lf 16912523388) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651750) (lf 9150512897748741242926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 82473304375316) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919390896)) (node (node (lf 3288473615) (lf 963882479369502796) (lf 3288473615) (lf 3288473615)) (node (lf 1107989974287270038) (lf 1026933971449757774) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008925627905540248) (lf 127553684439066) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 13872496543863466164280)) (node (node (lf 102264984453258) (lf 1144052852877934716) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228325425) (lf 15234924564) (lf 4228325425) (lf 4228325425)) (node (lf 123709958062240) (lf 114362497499206) (lf 123709958062240) (lf 123709958062240)) (lf 3227927)) (node (node (lf 3825541157) (lf 14362034262) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1022439175700070488) (lf 13893197963) (lf 13893197963)) (lf 2056431) (lf 3457383))) (node (node (node (lf 1384583) (lf 1116987274514333740) (lf 1384583) (lf 1384583)) (node (lf 132503030833321) (lf 1008905279020630068) (lf 132503030833321) (lf 132503030833321)) (node (lf 117661905731730) (lf 6789194534027151147028) (lf 117661905731730) (lf 117661905731730)) (lf 2056439)) (node (node (lf 1543675923) (lf 1080977169192976462) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 1117018059967332436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1024091) (lf 118757993938976) (lf 1024091) (lf 1024091)) (lf 1007675)) (node (node (lf 2214764557) (lf 117659421818926) (lf 2214764557) (lf 2214764557)) (node (lf 13624729795) (lf 1022425977802244128) (lf 13624729795) (lf 13624729795)) (lf 128108474179749) (lf 3359023)) (node (node (lf 3959808043) (lf 126459138850916) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 82472767504396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693613) (lf 3375481))) (node (node (node (lf 1812062219) (lf 1080959577006932014) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 1080966172667232314) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 114359142055956) (lf 122610110882003) (lf 122610110882003)) (lf 8389566565)) (node (node (lf 810731505810817156) (lf 1135024762163740677) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 1144040757645852762) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701911) (lf 8560145030894435418160) (lf 69825498701911) (lf 69825498701911)) (lf 140204310388959)) (node (node (lf 15033704592) (lf 12482936890) (lf 15033704592) (lf 15033704592)) (node (lf 8486430125394151096454) (lf 1022431476434206768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500755045) (lf 3408193)) (node (node (lf 90673421238059478307651596) (lf 8855247897879028072492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606508239) (lf 6936768482219049484300) (lf 131406606508239) (lf 131406606508239)) (lf 7584211023) (lf 3473791)))) (node (node (node (node (lf 1335435) (lf 737287) (lf 1335435) (lf 1335435)) (node (lf 26941189349391) (lf 9298194935630231552044) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461164236816) (lf 91268994875406) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 13577312605488510992432)) (node (node (lf 1171471) (lf 918836587491065914) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 8855446073854818779212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 91269800181786) (lf 66526963769429) (lf 66526963769429)) (lf 16712130791)) (node (node (lf 10805780631) (lf 1144039658738401380) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 1022431474152505358) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 114361826410556) (lf 53332690018385) (lf 53332690018385)) (lf 3195149)) (node (node (lf 8412526040113757855876) (lf 131955220676686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 15235317828) (lf 15638012101) (lf 15638012101)) (lf 909411) (lf 3359067))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 1080959575597465646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8265082710607389065360) (lf 7674539170375017906196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958515)) (node (node (lf 5436088337) (lf 1008918475643289676) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 9372081009808703979598) (lf 1515577) (lf 1515577)) (node (lf 1117015867454455960) (lf 91270202834976) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136905641107641)) (node (node (lf 102264984453258) (lf 113261241024556) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094107681) (lf 1022439171270885398) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 122059750096976) (lf 843875) (lf 843875)) (lf 3195163)) (node (node (lf 11879653543) (lf 139652339056726) (lf 11879653543) (lf 11879653543)) (node (lf 5167996997) (lf 16846143582) (lf 5167996997) (lf 5167996997)) (lf 1859755) (lf 3457387))) (node (node (node (lf 1384581) (lf 810743599364210734) (lf 1384581) (lf 1384581)) (node (lf 8855234388183685070992) (lf 1008905279020679220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973385285) (lf 8560081965106489327636) (lf 5973385285) (lf 5973385285)) (lf 2056419)) (node (node (lf 12013707411) (lf 8926216276) (lf 12013707411) (lf 12013707411)) (node (lf 105016045559963) (lf 8855446079352376918102) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389402701) (lf 7010555471708161441828) (lf 8389402701) (lf 8389402701)) (lf 2072701)) (node (node (lf 270349) (lf 139649654702126) (lf 270349) (lf 270349)) (node (lf 97926090784102505085681668) (lf 16845635616) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8707908163813707907236) (lf 3391797)) (node (node (lf 12550774955) (lf 136355548954736) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 6936669403027247153164) (lf 1695823) (lf 1695823)) (lf 16980517101) (lf 3187075))) (node (node (node (lf 11476770955) (lf 1144009971790233646) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 9372080998813587701818) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 84672461881366) (lf 122610110881943) (lf 122610110881943)) (lf 7852564533)) (node (node (lf 1252013892092182534) (lf 126452763508826) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 499765) (lf 8486529217773582450784) (lf 499765) (lf 499765)) (node (lf 69825364451407) (lf 114361021104176) (lf 69825364451407) (lf 69825364451407)) (lf 1148555360443547838)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 936849884207251512) (lf 1646665) (lf 1646665)) (lf 66527500738633) (lf 3547567)) (node (node (lf 103915460059277) (lf 9297996777246626889772) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609439662223) (lf 96766418878476) (lf 122609439662223) (lf 122609439662223)) (lf 8523735119) (lf 11543830572))))) (node (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (node (lf 130304007577741) (lf 927836086876094508) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 114358605185036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194319)) (node (node (lf 11476885643) (lf 98961684070407) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1008918473160163404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 114359276273686) (lf 135804116066455) (lf 135804116066455)) (lf 16980549861)) (node (node (lf 963853893275631750) (lf 139646903238746) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 9372081019704308629600) (lf 4094074925) (lf 4094074925)) (node (lf 140202833862863) (lf 104465953177656) (lf 140202833862863) (lf 140202833862863)) (lf 3416479)) (node (node (lf 55528357404707) (lf 139650460008506) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973286981) (lf 1130512370738184252) (lf 5973286981) (lf 5973286981)) (lf 136905372803303) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 15301927012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 9297996778346138517550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 104463134605326) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809)) (node (node (lf 783705509597364358) (lf 1080966174076698682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416508055) (lf 9371972922318135263308) (lf 12416508055) (lf 12416508055)) (node (lf 136904298930391) (lf 101165404979226) (lf 136904298930391) (lf 136904298930391)) (lf 2089207)) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 1022405086275698708) (lf 12819325103) (lf 12819325103)) (node (lf 6510223393) (lf 107764890763326) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 11745419427) (lf 15033172052) (lf 11745419427) (lf 11745419427)) (node (lf 5302231115) (lf 15235334214) (lf 5302231115) (lf 5302231115)) (lf 109412288176133264657432618) (lf 3318163))) (node (node (node (lf 1630343) (lf 918828890909671468) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 8412553066105004310580) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 7674566191972782178324) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 14026940559) (lf 1135019265209892940) (lf 14026940559) (lf 14026940559)) (node (lf 16711622837) (lf 123151745499220) (lf 16711622837) (lf 16711622837)) (node (lf 8389402715) (lf 7674692299359418548256) (lf 8389402715) (lf 8389402715)) (lf 9187586568371679461560)) (node (node (lf 270363) (lf 131952938975276) (lf 270363) (lf 270363)) (node (lf 1441185969645944864) (lf 1022418280818081818) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1876069) (lf 3227943)) (node (node (lf 15637749925) (lf 16643981402) (lf 15637749925) (lf 15637749925)) (node (lf 5167947789) (lf 5682263784414951669772) (lf 5167947789) (lf 5167947789)) (lf 1941613) (lf 3457393))) (node (node (node (lf 1384601) (lf 927837185984806919) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 9372080995515052818484) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 8560117993903508357140) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 12013756563) (lf 136348368306260) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 9372081014206750490710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1024085) (lf 7674728330355460833316) (lf 1024085) (lf 1024085)) (lf 139105000063164)) (node (node (lf 499725) (lf 12080332852) (lf 499725) (lf 499725)) (node (lf 1026932878649892996) (lf 15235055652) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 108203214782563847118798886) (lf 3391803)) (node (node (lf 12550758563) (lf 7600842279266732589100) (lf 12550758563) (lf 12550758563)) (node (lf 52232104501263) (lf 6936696424625011425292) (lf 52232104501263) (lf 52232104501263)) (lf 15906676909) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 13825531982) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1080958476085837868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 6493920524759159963662) (lf 62128917192783) (lf 62128917192783)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 1035926879268028468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447573) (lf 1008918473160212556) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 6936696432321592819738) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523817079)) (node (node (lf 5972893719) (lf 1035953267681312868) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021037) (lf 1022398488668962828) (lf 139100906021037) (lf 139100906021037)) (node (lf 139653010940118) (lf 118759604551736) (lf 139653010940118) (lf 139653010940118)) (lf 3178761)) (node (node (lf 88255274378863047984037892) (lf 131955086458956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1130531062436134972) (lf 7047159881) (lf 7047159881)) (lf 136905372803241) (lf 3424599))) (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 8855355985369596788782) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 118756785979406) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919587536)) (node (node (lf 1187857) (lf 1144016568860000314) (lf 1187857) (lf 1187857)) (node (lf 16577257623) (lf 1135020364117213262) (lf 16577257623) (lf 16577257623)) (node (lf 136904298930377) (lf 114359544709146) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 1269787) (lf 1135043454465704056) (lf 1269787) (lf 1269787)) (node (lf 139650796044462) (lf 936830092997951508) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025113761) (lf 118760409858116) (lf 123710025113761) (lf 123710025113761)) (lf 3277077)) (node (node (lf 1384489) (lf 16643981396) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1044959922079203408) (lf 13758980291) (lf 13758980291)) (lf 1941707) (lf 3457381))) (node (node (node (lf 1106053) (lf 1026915281966759980) (lf 1106053) (lf 1106053)) (node (lf 97318524526737) (lf 8855355988668131672116) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586579) (lf 90169885884436) (lf 6107586579) (lf 6107586579)) (lf 2007267)) (node (node (lf 11879587985) (lf 113258623877198) (lf 11879587985) (lf 11879587985)) (node (lf 1116994424494424216) (lf 1080987063388209236) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 745557) (lf 104464342564896) (lf 745557) (lf 745557)) (lf 1024123)) (node (node (lf 4093861901) (lf 112161863598126) (lf 4093861901) (lf 4093861901)) (node (lf 13356277955) (lf 1044959918455324698) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 3440941)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7674512144379207122956) (lf 130306155323533) (lf 130306155323533)) (lf 7584194605) (lf 3424627))) (node (node (node (lf 1138699) (lf 95666437832750) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 9371864826031473524794) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 7674728321559367811092) (lf 52232641372183) (lf 52232641372183)) (lf 8121131109)) (node (node (lf 83418980840614172431630340) (lf 117656670388310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499771) (lf 1144037459110920282) (lf 499771) (lf 499771)) (node (lf 53332690034767) (lf 127554489745446) (lf 53332690034767) (lf 53332690034767)) (lf 14093884496544902398014)) (node (node (lf 10805772432) (lf 138550545711156) (lf 10805772432) (lf 10805772432)) (node (lf 118211393151171) (lf 16845684774) (lf 118211393151171) (lf 118211393151171)) (lf 9076870067985174806694) (lf 3522875)) (node (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 90169349013516) (lf 122609573945543) (lf 122609573945543)) (lf 9298240007367613317292) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 8855464070661142249516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192721) (lf 87970459942926) (lf 62128917192721) (lf 62128917192721)) (lf 1974385)) (node (node (lf 918813498284261508) (lf 1135006071070359604) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 1135019264605634636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 87971265249306) (lf 53332287348821) (lf 53332287348821)) (lf 8523800663)) (node (node (lf 5972959257) (lf 1135032459349426276) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198964) (lf 15234859020) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510338137) (lf 108864268189756) (lf 6510338137) (lf 6510338137)) (lf 3293449)) (node (node (lf 6641602578041397330052) (lf 117661569302606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 936853182742134846) (lf 15638012103) (lf 15638012103)) (lf 9150634525732254580904) (lf 3277145))) (node (node (node (lf 1613957) (lf 16912539772) (lf 1613957) (lf 1613957)) (node (lf 8781442908838841073806) (lf 95663552102446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 5903651739295679725588) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367650955440)) (node (node (lf 5435957263) (lf 112156226453509) (lf 5435957263) (lf 5435957263)) (node (lf 1107986675349635222) (lf 1135020364117262414) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117015867454570648) (lf 6493992592248802672672) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 13872496543863466033208)) (node (node (lf 10403070090) (lf 95669054717996) (lf 10403070090) (lf 10403070090)) (node (lf 4228325409) (lf 16845537300) (lf 4228325409) (lf 4228325409)) (node (lf 123709957996704) (lf 122059079008326) (lf 123709957996704) (lf 123709957996704)) (lf 3277079)) (node (node (lf 7046766629) (lf 123159664394326) (lf 7046766629) (lf 7046766629)) (node (lf 927853687049044106) (lf 1044959922616074328) (lf 927853687049044106) (lf 927853687049044106)) (lf 1958091) (lf 3211625))) (node (node (node (lf 1646727) (lf 1135001673023848492) (lf 1646727) (lf 1646727)) (node (lf 132503030833297) (lf 1080962874132299828) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369429) (lf 7010555462912068419604) (lf 48933972369429) (lf 48933972369429)) (lf 2023651)) (node (node (lf 1812127763) (lf 1117005966212005966) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 1144052852273938516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256205) (lf 122056528871456) (lf 6510256205) (lf 6510256205)) (lf 2072827)) (node (node (lf 4093911061) (lf 11677679662) (lf 4093911061) (lf 4093911061)) (node (lf 14161633475) (lf 1022431475360464928) (lf 14161633475) (lf 14161633475)) (lf 134705543946405) (lf 3457327)) (node (node (lf 3959775267) (lf 136354743648356) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027697804) (lf 5903651734897633214476) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389500973) (lf 3408249))) (node (node (node (lf 5033385995) (lf 1116988374025961518) (lf 5033385995) (lf 5033385995)) (node (lf 12550824083) (lf 9298167921729048674362) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 118757188632596) (lf 119311441748167) (lf 119311441748167)) (lf 8389566549)) (node (node (lf 98966046916740) (lf 1135024762902249558) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860085) (lf 1144046255204073562) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701903) (lf 104465416306736) (lf 69825498701903) (lf 69825498701903)) (lf 140204310257855)) (node (node (lf 123156108083344) (lf 117660227125306) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 15235153968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 57731273498665) (lf 3440961)) (node (node (lf 103915728511147) (lf 9297969755648862617644) (lf 103915728511147) (lf 103915728511147)) (node (lf 122609573945487) (lf 7231916387398939181068) (lf 122609573945487) (lf 122609573945487)) (lf 7584210991) (lf 3506559)))) (node (node (node (node (lf 1597579) (lf 1106010) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 9372026947921477763116) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 8560081961807954444302) (lf 123709085573325) (lf 123709085573325)) (lf 13577312605488510795824)) (node (node (lf 9961448974183116652550) (lf 102263507550266) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819308723) (lf 9298167931624653324364) (lf 12819308723) (lf 12819308723)) (node (lf 66526426865737) (lf 6936768489915630878746) (lf 66526426865737) (lf 66526426865737)) (lf 16712130775)) (node (node (lf 12416393367) (lf 1080990363332509798) (lf 12416393367) (lf 12416393367)) (node (lf 4228341807) (lf 15234875406) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 8191327249606954909756) (lf 53332690018337) (lf 53332690018337)) (lf 3244301)) (node (node (lf 1368103) (lf 136353267253326) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 16845930564) (lf 14564335817) (lf 14564335817)) (lf 909387) (lf 3391835))) (node (node (node (lf 581639) (lf 783720902088310828) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1116988373153300526) (lf 1450033) (lf 1450033)) (node (lf 8855378520966094717072) (lf 8191048004439824875540) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 974947)) (node (node (lf 5436219409) (lf 1026932874152804428) (lf 5436219409) (lf 5436219409)) (node (lf 8120639541) (lf 1008923970718318676) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 6936768493214165762080) (lf 6376087579) (lf 6376087579)) (lf 136904835801273)) (node (node (lf 102264984453258) (lf 11543412780) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094042145) (lf 15234940950) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 127557308317776) (lf 1876195) (lf 1876195)) (lf 3195173)) (node (node (lf 12416524455) (lf 15033172058) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 15571116136) (lf 42336231399437) (lf 42336231399437)) (lf 2056395) (lf 3285391))) (node (node (node (lf 1646725) (lf 837765197128482862) (lf 1646725) (lf 1646725)) (node (lf 1080961229026328720) (lf 1080962874132348980) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973385237) (lf 96766955749396) (lf 5973385237) (lf 5973385237)) (lf 2056403)) (node (node (lf 14161191059) (lf 123154228576340) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 9298167937122211463254) (lf 103916399583387) (lf 103916399583387)) (node (lf 794701) (lf 8560081973902582349860) (lf 794701) (lf 794701)) (lf 14020088513050675347516)) (node (node (lf 499745) (lf 102266661453876) (lf 499745) (lf 499745)) (node (lf 918844288368394372) (lf 1022420480512458788) (lf 918844288368394372) (lf 918844288368394372)) (lf 9003056068993060733092) (lf 3424565)) (node (node (lf 11611234443) (lf 139654083887216) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139599) (lf 8191048000041778364428) (lf 44535523139599) (lf 44535523139599)) (lf 16175177933) (lf 3219847))) (node (node (node (lf 13624254603) (lf 837768495663366196) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 927853679464792140) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 87970996813846) (lf 135804250415303) (lf 135804250415303)) (lf 7852433461)) (node (node (lf 10256777027746147745798) (lf 131950321729626) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107765) (lf 8855464099248444571744) (lf 8389107765) (lf 8389107765)) (node (lf 69825364418639) (lf 118759067680816) (lf 69825364418639) (lf 69825364418639)) (lf 1148555359906676926)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 12348842040) (lf 4899528773) (lf 4899528773)) (lf 66528037642313) (lf 3195205)) (node (node (lf 103915728511141) (lf 918828888023990316) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 101164465455116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523735087) (lf 11678031918))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12483338298) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 1008900880974118956) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 118756651761676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194287)) (node (node (lf 13624369291) (lf 98964972716084) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 1026932871938080844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 127553416003606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16980549813)) (node (node (lf 1253401) (lf 1135030260460388448) (lf 1253401) (lf 1253401)) (node (lf 68723570810925) (lf 9298194966416557129828) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699579599) (lf 7969876246530466807864) (lf 140202699579599) (lf 140202699579599)) (lf 3514795)) (node (node (lf 55528894308389) (lf 13690896460) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1022431477239513148) (lf 7047028805) (lf 7047028805)) (lf 132506789404841) (lf 3178833))) (node (node (node (lf 106501) (lf 15436128358) (lf 106501) (lf 106501)) (node (lf 97318524510351) (lf 7600977388355065577518) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085573265) (lf 107761669537806) (lf 123709085573265) (lf 123709085573265)) (lf 132507057856721)) (node (node (lf 927820697673220230) (lf 1116994971095728186) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819259559) (lf 9150621000632472748108) (lf 12819259559) (lf 12819259559)) (node (lf 123709622509721) (lf 103364428267546) (lf 123709622509721) (lf 123709622509721)) (lf 16577781975)) (node (node (lf 12416458905) (lf 1144040758250029158) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 792714904921833492) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 127556100358206) (lf 53332287299617) (lf 53332287299617)) (lf 3293455)) (node (node (lf 15503515811) (lf 15301640276) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 16845946950) (lf 6107537483) (lf 6107537483)) (lf 1958125) (lf 3375461))) (node (node (node (lf 598033) (lf 94566926155820) (lf 598033) (lf 598033)) (node (lf 7583703081) (lf 9297996781644673400884) (lf 7583703081) (lf 7583703081)) (node (lf 6107603027) (lf 7969714097152671875092) (lf 6107603027) (lf 6107603027)) (lf 111830139851395718072385586)) (node (node (lf 10805715085) (lf 1144026464464650316) (lf 10805715085) (lf 10805715085)) (node (lf 16711622825) (lf 125351037190228) (lf 16711622825) (lf 16711622825)) (node (lf 794715) (lf 7969840204539308245024) (lf 794715) (lf 794715)) (lf 1121531562716496056)) (node (node (lf 1812111373) (lf 138550008840236) (lf 1812111373) (lf 1812111373)) (node (lf 1441184869865881632) (lf 1022420479841370138) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 57731139018789) (lf 3260711)) (node (node (lf 12416589993) (lf 16912449626) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 5903624713299868942348) (lf 114912724082829) (lf 114912724082829)) (lf 7584194661) (lf 3482023))) (node (node (node (lf 1646745) (lf 927837189810274350) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 918836584605384762) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 101165002326036) (lf 52232775721031) (lf 52232775721031)) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 136347495596039) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1026943867054456922) (lf 1548349) (lf 1548349)) (node (lf 1024077) (lf 127554355527716) (lf 1024077) (lf 1024077)) (lf 2089087)) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 16845668388) (lf 1630279) (lf 1630279)) (lf 128108608413863) (lf 3440955)) (node (node (lf 12550758539) (lf 783720898799976492) (lf 12550758539) (lf 12550758539)) (node (lf 100949364581849158054887438) (lf 87970325725196) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 16980484301) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 1089620) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1116987273641672748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418185) (lf 81373390077966) (lf 62127843418185) (lf 62127843418185)) (lf 17114718415)) (node (node (lf 112711552835723) (lf 1080962875541815348) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 1026932871938129996) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 7674566195271317061658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121147495)) (node (node (lf 2214797333) (lf 1080989263820882020) (lf 2214797333) (lf 2214797333)) (node (lf 139100905971885) (lf 1022401787203895308) (lf 139100905971885) (lf 139100905971885)) (node (lf 139653010940110) (lf 127555697705016) (lf 139653010940110) (lf 139653010940110)) (lf 3211529)) (node (node (lf 125906229436579) (lf 136353133035596) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490512069) (lf 15235252284) (lf 13490512069) (lf 13490512069)) (lf 9150666052579048063176) (lf 3473751))) (node (node (node (lf 1155205) (lf 16644087928) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 9371864819434403758126) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 122055320911886) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367919587504)) (node (node (lf 1140973581) (lf 927853682350473292) (lf 1140973581) (lf 1140973581)) (node (lf 855785096216887446) (lf 8412679181188222074958) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930329) (lf 118757591285786) (lf 136904298930329) (lf 136904298930329)) (lf 66527500640313)) (node (node (lf 6107389979) (lf 1144050653720461432) (lf 6107389979) (lf 6107389979)) (node (lf 4228358201) (lf 1022435872601735188) (lf 4228358201) (lf 4228358201)) (node (lf 123709622460577) (lf 127556503011396) (lf 123709622460577) (lf 123709622460577)) (lf 3162391)) (node (node (lf 2751782949) (lf 16912449620) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 15235416144) (lf 13758980235) (lf 13758980235)) (lf 1941675) (lf 3359079))) (node (node (node (lf 1187975) (lf 1035922481221517356) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 9371864822732938641460) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 6494001592850987663380) (lf 14430134467) (lf 14430134467)) (lf 2007251)) (node (node (lf 14027071633) (lf 1026933973664432206) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 1135030259721961556) (lf 1531963) (lf 1531963)) (node (lf 8389353549) (lf 108862389141536) (lf 8389353549) (lf 8389353549)) (lf 1040507)) (node (node (lf 221197) (lf 113261375242286) (lf 221197) (lf 221197)) (node (lf 13624713411) (lf 15234973722) (lf 13624713411) (lf 13624713411)) (lf 134705812644037) (lf 3457325)) (node (node (lf 3154485291) (lf 138553498501216) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697860) (lf 8191020978444014092300) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8389501029) (lf 3539315))) (node (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 1008908577555513402) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 7969876226739257507860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121131093)) (node (node (lf 810731505810817156) (lf 1026938371845161046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107771) (lf 1135032458745249882) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701915) (lf 101166881374256) (lf 69825498701915) (lf 69825498701915)) (lf 14093884496544365527102)) (node (node (lf 123156108083344) (lf 139650057355316) (lf 123156108083344) (lf 123156108083344)) (node (lf 127008023109831) (lf 1022420481317765168) (lf 127008023109831) (lf 127008023109831)) (lf 1908841) (lf 3350935)) (node (node (lf 33538124849165) (lf 810742496966901804) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 91268860657676) (lf 131405666967751) (lf 131405666967751)) (lf 7584211047) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 737285) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9298185928430976794668) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 90169483231246) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 62129454063665)) (node (node (lf 918828891447050372) (lf 1135006071204577332) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1144026463994593356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 8191093043734633545754) (lf 66526426882133) (lf 66526426882133)) (lf 7986798679)) (node (node (lf 5973155865) (lf 1135032459483644004) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198956) (lf 16845471756) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338129) (lf 7969930291925018607676) (lf 6510338129) (lf 6510338129)) (lf 3326217)) (node (node (lf 8412490009117514285188) (lf 13825163342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 15235268670) (lf 14027399365) (lf 14027399365)) (lf 9150666052579047833768) (lf 3293529))) (node (node (node (lf 122887) (lf 17046683653) (lf 122887) (lf 122887)) (node (lf 8781505959783715651726) (lf 1008901980485746734) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 6936669407425293664276) (lf 132506252353681) (lf 132506252353681)) (lf 1085497268139327664)) (node (node (lf 2214731789) (lf 112159112249420) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287171734) (lf 8412724217184495861838) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117012018962432152) (lf 8191093047033168429088) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905641238745)) (node (node (lf 12483518610) (lf 102266124582956) (lf 12483518610) (lf 12483518610)) (node (lf 4228259873) (lf 1022425977131155478) (lf 4228259873) (lf 4228259873)) (node (lf 123709555343520) (lf 127556637229126) (lf 123709555343520) (lf 123709555343520)) (lf 3293463)) (node (node (lf 3825606697) (lf 131955757547606) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 15235481688) (lf 1679437) (lf 1679437)) (lf 1958059) (lf 3359083))) (node (node (node (lf 1187973) (lf 1135001673158066220) (lf 1187973) (lf 1187973)) (node (lf 797232803100295312) (lf 1116991671688134708) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933445) (lf 7231916391796985692180) (lf 5704933445) (lf 5704933445)) (lf 2023635)) (node (node (lf 10134659219) (lf 1135020364855738446) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 1026938369496268886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402709) (lf 127554087092256) (lf 8389402709) (lf 8389402709)) (lf 2089211)) (node (node (lf 270357) (lf 123156980039726) (lf 270357) (lf 270357)) (node (lf 1613893) (lf 1022435873407041568) (lf 1613893) (lf 1613893)) (lf 9003074085041039229124) (lf 3309873)) (node (node (lf 3959775243) (lf 136354877866086) (lf 3959775243) (lf 3959775243)) (node (lf 1062962225558880396) (lf 6493947545257412608012) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7315497005) (lf 3424633))) (node (node (node (lf 9597722763) (lf 1135002772535476270) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 9298185936127558189114) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 122055723565076) (lf 122610110881991) (lf 122610110881991)) (lf 8389566517)) (node (node (lf 98966248267908) (lf 125353251864666) (lf 98966248267908) (lf 98966248267908)) (node (lf 68723570860077) (lf 1144050653250650202) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 107763951239216) (lf 52232909938767) (lf 52232909938767)) (lf 1148555360443678942)) (node (node (lf 123156108083344) (lf 12482986042) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466157489772093574) (lf 16845766704) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66528037642343) (lf 3473729)) (node (node (lf 97318390292621) (lf 9371756731943835041836) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 8191147079233580695564) (lf 131405666967695) (lf 131405666967695)) (lf 8523735143) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 15033475168) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 9372080991117006307372) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 96766553096206) (lf 132505178595533) (lf 132505178595533)) (lf 13577312604388730732592)) (node (node (lf 9961593089371192508422) (lf 1026922978548154426) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819308711) (lf 9371954907919625748556) (lf 12819308711) (lf 12819308711)) (node (lf 103971162662587912732344344) (lf 8191147086930162090010) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2040055)) (node (node (lf 14563877015) (lf 1117019160351539302) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 16845488142) (lf 8523341883) (lf 8523341883)) (node (lf 53332689952801) (lf 118759872987196) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 10846892702916925472774) (lf 139651802185806) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638077641) (lf 1022431477910601798) (lf 15638077641) (lf 15638077641)) (lf 909355) (lf 3490139))) (node (node (node (lf 1171591) (lf 810742499852582956) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 9298167915131978907694) (lf 3288719405) (lf 3288719405)) (node (lf 8855446076609906966672) (lf 84672327663636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 974931)) (node (node (lf 9731956877) (lf 1035940073407561804) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 1026938369496236116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 96767761055776) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1121531563521933528)) (node (node (lf 2214813717) (lf 11543461932) (lf 2214813717) (lf 2214813717)) (node (lf 3825606689) (lf 16845553686) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 122060286967896) (lf 1892579) (lf 1892579)) (lf 3227941)) (node (node (lf 15637749927) (lf 15301640282) (lf 15637749927) (lf 15637749927)) (node (lf 5436448837) (lf 16846225512) (lf 5436448837) (lf 5436448837)) (lf 2056363) (lf 3375473))) (node (node (node (lf 1253521) (lf 918829990421299246) (lf 1253521) (lf 1253521)) (node (lf 1080961229026295952) (lf 1116991671688183860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48933972254741) (lf 6936804515414115024916) (lf 48933972254741) (lf 48933972254741)) (lf 2056371)) (node (node (lf 10403111059) (lf 125353251864660) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150620029098) (lf 9298185951520720978006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1024097) (lf 96768029491236) (lf 1024097) (lf 1024097)) (lf 139105000128748)) (node (node (lf 4093812749) (lf 112162266251316) (lf 4093812749) (lf 4093812749)) (node (lf 8412634141899923931268) (lf 1130506871569350692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074083391570215076) (lf 3473717)) (node (node (lf 11745452195) (lf 139654620758136) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 84671790792716) (lf 52232238784583) (lf 52232238784583)) (lf 16175177901) (lf 3375485))) (node (node (node (lf 10403045515) (lf 837768495797583924) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 8412643151291691417676) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 96767089967126) (lf 119311441649815) (lf 119311441649815)) (lf 16980582645)) (node (node (lf 118207768879251) (lf 136348368306266) (lf 118207768879251) (lf 118207768879251)) (node (lf 499757) (lf 9371972933313251541088) (lf 499757) (lf 499757)) (node (lf 12913288357932669026382) (lf 122057602613296) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 9408965512754617893054)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 15235219512) (lf 5436416071) (lf 5436416071)) (lf 108807751488355205353373736) (lf 3342661)) (node (node (lf 97318390243469) (lf 8265060173910305767468) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 103363488743436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7449731119) (lf 11678048302))))))
set_option maxRecDepth 524288 in
private def p20678 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d42df85b30db215fc31988a114ee245448b806b0196084447748a18db22e445bb82ef067a228444f8b5b11ef033c035457f859606d436c88f717220c0417789f91142227c2bf48f7859606d436c8a77122a245c035825511df285c39ec2eb17210e0e16581b50ca6192c360858d0b162e445c0833b06722d6c5bb862b07050b2e0da86530db2192c1c38b9105961b0c5c0812906762d6a165c58905961cf453b82e914c11cf6165858905fa0bbc52243878ca6192c35f812b0d8106d6329864b036a1b0c39e838702522d6a1c3c73d0c96194c0da86c10b1616346fe8aef16b60e1c1c148d19c062eea1c1c5bd0b6618cc5d88383019a01ac6bf803f174e100458f83e111a11cf63258653036a1b042c2858b0b1a1b0c6fe8aef0b66246c39e8633176223bc2528ac691df0e0c2de85b311ee01ac6bf803f121a23bc5d3840106d2234247bc0c9162e2ec42de83d507862a3c2658a868e7b162c2c68387870e132c26b873d11ed246e48d864b0ca606d436085850b161b0c6fe8aef00b2014425784ab023e049459f8b3515fe29ac20f8365173a11841c34a6b8dae14241bb8bbb174e29ac2368ad695ff2ec4563c52515ce132c565491b8ca6192c0da86c31bfa2bbc36b8af1123612bc2628afe9237192c32981b50d8237f436b86d91702162c2c6891b067e0cd45bb8b99155f094419648f98a122eea47bc8f911ee01aa535c4f909f62aba3dacd6f0e1d1cf621984371532133c57341b59bfa2bbc2d981b50c6613941c3cac7098a0e1a389c4a300961c4c3ca4387958e2b2c267842f150d06d636c8dff1bfa06d43158383047a16142c582bb05ce16f41c383d506c915fe12a806a870f2c5c5d886d70b7a1b641e98b9d07822a845358aa5063e38246e64383976216f401a802f07a62e7458b83c1117906d66fe86d70ca616cc32586150d5a18bc31686bf038e03441ce812b12362efc70881eb049e08040fe8b1716ce009c0da83830afe1ed43ee873d031a05ec5b6829f1b0a2e64190886e87070e0c1c38ba7173a011401a806a9c231b6418b4e0f8b7e16cc6c2806b007e08ea39fc7d10e7d246e48c891b00d537f632d85b30db2192c2c48dfd0c5e15640fe83129c1b03140354e0b833a0ad2704cd490681381e3f98da31bd53816095806a95df2bbc36c8a77025e2d4409cc6d9026f04e400c81369c07107c2844e0189f62ac26ffc201062d37f632d86530d061624360828b0ab137ee15c82b101be04740824df9819e05d403384409b8f1b5c3088dc69bef1b5c35086090df137766ee86f89beb0344035476d8ef61db26d1c7c70f6516962d28da30ed11bae36786eb0c820b426f9c61b047a08ca6f8c06904c136ae2e68daa9bdf1a4c2fb86e89bdb030c0534deb86d2158a6f4c5710c3530e60a281571871379e0e382cc9bcb08fc1a24de38e26012a3b0c7a50ec111c622484708dfb1b6419486fc9bc3159c2ca470b8e161d2a6efc5dd0c59377632c82de9bb717c437447bb8f7616926ecc6030ded375e35186f68e0b1c143f04dd583c2170a3cdc7ed0f351bbe36786ee9ba7018c033816e9ba30dbc0b94d5382e2335225ac7e10fc61dca258c6d91aa5097625880670969096612e806104b1123e36c83271a851226247865709110ec61d983b10049373e6cf8dcd8d9e1a4c2fb86ea9b9714fc305836f0d4e15b26e4c3ab1b61371e19486f89b8b0cac37c4dc3837e06e42ac47b78a7e150c0d5479f8e161edc2d247078e0e1e7a3cec7e30f390ebe1d783ad00493706010813486ab021c1aa80e7004936fe18685e9041936f6122861a9b7715c42b247b18f621fc26dcc5410a8600926dbc5e70dc936d63f087e30f8136ce6a387be9b6317ac6c54daf8be236b636786ea9b57091430e4da9999a31ac0a98c009b3f367c3f54da58d9e36923d8c7d90f61369e0e982228f731ee42d2478f8f661f1c3c74da5839e0c8411f86f11b3a088a6d1c7c70f751ba636786e89b4304ac1664d9f8fda1f7a3aac7c70ea936763aa87c70fe51c4e3de87129b3709c433380e3056536661a6837281bb00cc0dc817f0331024e01782010125036e06e80db0ccd365e13582de9b2b1aac0824d938c0e026404985dd00fa078c2e14d9184d20aca23cc0310d0603da0b9c6a902e511ce23984790ccd363e0bf81969b1b01141a983ab06e10fe62f185dd0b250de61bc83f906ee0dd41f6834d079d0fe61c78391079d0de61fc83789b171b640ed85c29b13182c6c3c3ab0b85361602181bd00d503be06c80ee9b07036409180ee9b03049c0b64d7f808a0e540354d7d99ae185c6684d7b840209826bcc53f0dae1a843334d77840e35c26bac2db026535ce063816c9ae300bc0494d6f8fba1cf2215c42b00d535b606480949ad71b542f086850dc135a606b80f49acf017c2594d658c26101a21fc7ed0ec510e621c8063087d358e135829a9ac314f42ab47798fee0d14384c7090ef1357e13686669abb19dc2ea83070db9356e36c826d05bd35663f78d578fc61d926aac26505a1354e13681e105bd35462d287ef0f731f8c3dc469189321a446a7c671057a1ad26a6c34d071e1a041b04d4b847e17f419083410dd635263b88d478fda1faa6a2c2ff01162f920b9c53f0c1a06a42b6417182e2017c0b9437986a60de26a1c6a50dfd164602f806504c1163e2c780690b21) (ReplayFast.packedGroup 6 0x149c20d837710d6030c421441b97622ee41c483db0cba194c23284a10f261f443c4841b0f6621ac24680c310f3047403547b3876e0dcc6cc801d173a0f046b68b168a132ec428484ab00d6030c58f886b07c611dc5dd450997620f6c36b837710d62e9c06183df00d62eec25785088aff08a40d544b58afe12d436147918f221cbe3ed872e8b7f12bc03544b5824e12d21b6c5b30b7a00fc022840106da1af42df886b0f651f2e3f187cb0c8d21ae5d88ba707c22c7a3d9c65d00820114329848d11962ee42358ba68b7f010459f44c5859622843d986530c961314361862b0b1a16fc421c2c900d516fe5dc8b770cba194c2df85b3008200fc0218045167e2c7c5b68235174e123410e846b10d51cae3ee872a8f6722840da82cb098a032c0678437086615145dc8b5b162e0d945ce845b078a148c54244c58c561af442180cf17021ecc5bb4383898a0e0a421c6bd0c5616345c08b7706da01ac09487b3867e2d6a26acac509c22a321c1c4cf09962a121b6c0430082194c32f82b484a3034c07e4015859616142c688a10dae197c32985b30c96094431980150d860e0c421836d09aa01ac25588d1070d13562198387870e135454e84c9159d135626084c315110db6329864b0d86210c3d986d70db2135403580c506da0cb226ac4ab10fd0db62df85b306da08d21c3caeb152a1354564436d89d2194c32586c310861ecc36b85bd0b660aac1c38429080e21e4035836d10ff04a443f438789d2194c32e86d9070e12441b9801d004204f45a884bd138d21fe43f851916b521fe36b8b0515d613e456e4879908610a403584ab0a1a215e1ba8406908712bc3e6c43700d51ece329864b0d862e6432f865306361ecc3e6887f00d51f3618d85bf0b661f3200ac5b304a218cc165858d114216fc00a831b0f660b2403587cd818a08dc36b86d90f9a29ec1908a248f9b0c7c18e8a428f670c6c32f86530cb7010402182b8802b0b2c2c2858d036a228400a82c90f6511c617d82ff13e900562d982510c6610a40628437002a0b2c35e85850b1a15bc0da85450a721b5c365865d0ca616fc36c8b990f9a0b1414f82a1033608d423888431776142432d8a7b14ca290c50f82e9047e2dc2421c65d0ca613a424583868f9b384400ac2cb0d7a16cc12886330b0a16340da8545114216fc16487b30196084400a820e8f671af429c86d70d96197432986d900d635fc0208903126622ac491848d0bee1a4c47a84f908920b1437888970fe2099433d878f8fb21f3432340158dae1974329828b0332008c00a806b086e10a45cc8373054212341c388f88eb71f8c3ad473d8fa21e4a34bc7db0e3d0e1e36b838715f22aec27b8ae4870f0e1c7008ad8870f13e427e8ab484a30b2c0da88a10ca6192c1c386c305920942238c6d90626286c53c847114c5196e34985f7091a122c27483670de21ec42b1447185d211c2128c58d0b0a194c32586c30d2e18ac2b785390d9619742de85b30e7a0944707806b1afe0c6c11680411246123420085f70d26196c42b88f48e7b16342c286530c961b0c34b82c50c5615bc29c86cb0cba194c2de85b30db21cf40358d7f008200fc455892310f2225c24684010bee1a4c19081d305d2099447a88d705a237ac6d187688e7b151436c82550626066c39e89fb148e062417c8b5e8e7b1b64189873d13ea0ba45c846978a8a1b5c36c8a7b12660b240358255143e0bac162831303362994238c18916bd0e1e1c384710f6511be34b846f0f1e158a3d9c6d715f22b542608b0488e32284165858d0dae0e1c499862b095e01ac56a80c90dae2be42de83d509922aaa1c3c2cb0d7a18ac2c2858d0ade06d429c88a10b7a16cc23884af094a196c3d988430d2a1b2c2de85b3007e010c0228923070e10042fb88578de2381c46b48438afe01ac0648b5b02b62c5a38dc7dd0e351ece36b865f0ca61b6447a8ae300d617dc349825504a2282451c8da5033a1e3619682b08cb713a432d84f909f623d4558806b0186100a32dc4e912062b6403584fd0186100c55a447188e22bac481885688e30b2c35e862b0b0a16342b781b50a72228436b86cb0cbe194c2de85b30db2210c53a8b030bee1a4c23884ab023e2b7427c831f0de21fcc3e387b31c161592238c90700d6030c23884e909f6100c55c447194ea241c18f806b04a228fc12a8a130d2617dc2498da50de206743f887d9056a0ac43c680f90cb611c456e484385961af4315858d1142197c3298383108521fe08f82b290af2284165862b0b1a210e2bf8bb10a4a2d6a32dc4ab155e01aa2bfc129096b033403543878cbe194c18d82b08707010402182b4859706d4450865b0ca616cc325862f0c5a1b041c381c701a20e0c25a806b1b0a01142b582cb12450e0e1c184b5806600d45df8b670a8e2e721c1c0d10c96194c36081c7047a0e1c0358d850b66196c329856b008a19cc2e7864b0d820aec36b86cb0db20b2c451892705de0c7c1a084b50db90b2e5df8b6d0ac22e9a0dac8a10cb6194c2d9864b036a0b2c1c185890c5e18b42ab86c10ab2071c068803500d636142bf86d917220c0417e82ef1086064c43f457f8b66196c329856b008a1b6449188ab0afe0bac17488570326225a2bfcb8d16d215845c24383914216cc1c1857f038e163431748a18ca616cc325858b0c5a0e7435f457f8596)) (q (ReplayFast.packedGroup 6 0x192a0f8c5d3031207c2164c2c90fc11fae08087ea90af32840a08bfa8d9300741d988568d8f1b1c32486c891af16fc29b48d1825205da2dfc4ad0b7d1d963b28a89099a2a52435c6050756100a3f5c4ab09111f86163806a8f67004400981348ecb138c2688ac88ec7181420f86328e17351c3d346dd8e161d8a339c6730b9e17e636686dc877714fc32543138d321422114c5f9006a05e4114865f111108a641983bb0f261d943f086cd0b9e19cc36e87df0fda197c3f588330f660eec3c987650fc217e443e8313063e344434f82288f670eec2fc80150cbe1eca3f0c30105de21023d9c60711321a646e247658cbe1a7c4198015077617e43b287e103c2249c366803502f2222433985cf0dba1f7c3f687eb0f2608a413687b284530c6c6e6888d0a7e08a23f0c65f11311d9634c8dc68bf309dc1dd879310660bf42fc876506262e3a2fcc83304ee0eec3c980150eca0c4c17e87930c0e00d40bc869f1b8a1f842fc8919113e0c7c68845f985fa00cc2fc8ce31a22062418f88408e9f1f1c3a747e185fa19dc3c9803502f20c6c11487e105fa19dc01985cf0bf221ac6718189109d17e601985f910b11f8648c88ef109908a630385850ad608a447c47b599c631a413f8d028ecb0eec0f082770f2600543da45a5805e00d421783d88777245c3fe883305fa23442d286550a7e00d40bc8033002a1d9428487e1124a22b418e8b61172624642a383ba8fc30c845cb47658b4a16ec019802f11a209dc41982fd11ae0c4c107823d0cee1b3401a817900620c6c5998b6504fe0d043b987e30fc21d9436e89010b9e227a46bc5b10b76015c018802f006600d402d8b831652084c48182570c5e2dbc35e823f1712117c42348d18b4a19542dd853f1066005446888d69267051c5a04927805e00cc17383011246249a46bc03502f200bc019865f11ae222442d888d1132173c339832110d60b9c1808927842620fa481c03100662ca45ae827f16f1234641982fd0cee169432a853f006a05e400a88d71072240c190886f10e2173c468490385fa19dc29f88231206209a2d2c5a5122d248e01880330d06358a48dcc891882051c5f049178cbe200a486cd490685240e2e7886a9203074c6aa464b8b0a1a6c25145a58c9600d40bc85a5104523be2ea886b1215225e6258be7028e32522d2c69f106619dc13b805700b600542e7889704ae23e447783131202173c29c80330b4a0c1c2fcc18919c51696006800903d21b3442c8841107a213c30182ef03a6099418e85f90b860b441d185a491df015c02d82570b9e19dc46b88ef1203240418381891205241e30284250c65240e0198cb919be08fc19b886b10e1240633b883d109e0bf4190886a91f3161447ac6010c5d23be02b805b04ae00cc43d8859047e062466f48d7864e142244bc897115700c40178033197231340a98bec912f20cc00a889711ae1a7c2848031005e22ac2c2892510e20c846d448ab806a23bc4558d270a8e3492477c50910711e163e3878491af0bf434f85090cee235a42ec321063e217246bc5cf1072234643588ab86421ff2450c4f90dd1225e44b88a10b0a209a450c31b1066173c33b827705fa21ac450831505fa00c4017800b001204cc45588cb986e310c0a08bca9157002c004813305fa00bc451c84317ca051c6464843827e054c5ed43bb8b9e14e433b86cd005e00d4456884310f6074c13282d107461d8c3f687a70a960eec1eb88c691430c9c41c4897906622842a384cf047a0c6c2e7803105fa19dc366889718f12286267823d0636173c018803505fa19dc3668c71112f1b7413f887f8fd21c241a0486b8d9a373c36e447588ea199a421c8ad10f6074c13282d10bf216923a9c1890ea51eb613282828ebf0a0c3d687c70ebd1ed613683250f670c6416f4793805e00cc12781d9041d1d4e33d85390ba608fc0e782f90a9a07c43a6c7ab0fb21d3238fc8950cbf1a0c32f437f847e0dfa388c5b70c65197e018803304d2197a365c7ed0ea5197e16282988ca71814212862c8c97016402b816c8aaf015c02d82568a13180c37c44cf805e00cc31784c58b6e083a251c6010ad5106e6878ce10a8e342220cc43f0ee10dfe0e7822286db05a466a41b58d3a129435f41798a7a1a042c48556802b005401780350b7a0f5c0da817912021324474417989c205e2165c7c70f5906d646288b7099605e645884cf11b5047601b87db0e3e027a089c5f70ac500863e887110095005620d864b0ca62284165858d0b66131431981b5002a0db425a85850ade1514365865f0c2a2ec45ad80210d7a047403584ab023e049459a8509174e0dfc3c98029167e00e45c08113176202ec2d98633094607ac127841902f21ecc5b381b304fe012c3da818a8f67197c32980dd05691e4e33985cf0a720a6414b818305ce153436e87ab0fb21f92251c6d9094514265c0865f0db2192c1ba80230832093c0cb829909470c4c19d8b908833197c32981ab0569047612a86d906060c5c5c840219762192c32984b516b602ec35686c317720e2408a852708321e243e8879309461284232811d06ea00841a68b9d08be2cd409180f0823b119436b85bd0b662e9c2358467167e2eec08e806b01861004288441b8c96194c45082cb0b1a16cc262863306da12d42c286150d5a0f6c5d88b5b017614243618bb9022a) (ReplayFast.packedGroup 6 0xae53b8ddd02d218542898b5119a2144c30a8b5104b207ac209802b04be03240618be70f463052015c065035a071c0e481c10376330c66b8cb9197600ac0bd803b18fa1c343818d6f0e2e06360c68571034131f6088810b189631f46f5c0d701e12d460668b5104bd37760b4851302e232fa3d1c06f0f46027a6ecc5130a3a37e465f4dd781a21104034825e9b9f172433b82fd0bf1371e35286fa9b8b1aa430681a90ad5370e3d2877692af16b42e0820c8cb317a45b843cd878e0f342e142b7836600ac01c810b1bc50abe15b8659055d25064ab89cb04822502072c0e50ccd36fe13486669b7703640784da58aa60d823d1cda5004d1c9639287a29b6f01e404a4da9810a04d26d2c71b0e41029e03b80bf014d1bae6a3843f0dd5367e3b987711aae351c3754d998cc6195415a46438da618f43d587690fe61baa31ec63d0c86365e6d68d5905a136560e181969b271a7c1584d1d8f321aca68bcd1d1a2e147c6634bad8c820b423d8c3891759122e227848a82271a4c6e687b1022508960e982248fa30e3c3e84d8f8f321fc26c1c1ff032d35fe17d83429aeb076c6ba8bb09af704944934b3f82522cfc2594d758ca20b8a5dfc26d177d09d613a82e29adb0ce46614d69818e02626aec60b034e15b26aac72b0e61353603c81349a971a1c185826b0dc216bc1714d4381d60a12692c26d05652e4e136832717262e62688c26505d20b4a685c05f04bd2efe19281e105c92eee34686ec8f8f039c229801d02690ca619487c6977319fc35f4bb18bd20c343704ba781be0412544c2c515112e760b8813719292e663528b97864e1be25c9c5b705c92e362f486e09713017c0784b858c161a9c1b7856897070e842cc4b81831219ec2a64b798bfa1bba544c26915112dc634386e08f8b1a9430887c496df19fc3614b6d84de06aa5b4c1d9046d2d9e344866696c307642e14a158b9e175450a4aeb8c162baa5afc5e30d1235825aec6990df52d6e2b7856a96a301940b747c78c2207843e34b3f80c605d259ac05f08852ca61358296962f0b6c09b4b0583262c0e2f2855e95ff0bac0e882d495f3184c2e142df83b60b7a577c07b1ae12bae1b783fc95cb0d441ae4add8d42182437b4ad98baa0c042fc4ad79a1611ac6404ad59b3e17e2563c34d06e128e630486a10ada15a40df85988edf037c51c404b811a1dbc0254abb8bc21a1436f4ab98cda152a3bdc77b0fa52abe38287d4955704ac25d4a9d8cda15cc3594a958e1e1d240cf47db8ba21f6a544c683052d1f7634e806509561b1c3ee86c2950f179c36f4a8580fe029a53dc61114f31a6437b4a778c2228fa055c0c5015529d63078a3e94d7126469f4a65819e05ba531c4770971240630785050ded210e0e0819a8fdb19fc36047e38392164a3eec6810b251f6e1ac854a8fb31a643ebc60f0ded0ffe2da83fe8fa30d341ba4083807e020a364c0110d9111be29d846e8cb7196c6fd47cf805e364a3e4c6cf1a951f1e36b8ddc86f301141bc47c58dae37123dec15510851eee369890084a300e412841138a76044a2bfc0430afd03de01780f68f5f01e46ba4563819235ea16ac6d305a9152e29c854a86b714ec2b1418d805606320c5c02b03150236016835a804f009c04640fd807203f207dc03901f503b601480ec813b00dc04e409f806e027a0d0c03b0341067e01d819e86d700f41b546ed8d9e1bb22b2c53b0ac91ea63f187a88e2b1fb438a477b8fda1eba3a3c7bd0e8d1c963de87248e8b1f443a247338fa21cca3a8c77b0ea11eae3e387ba8f4b1f1c3e247998fb21f5a3aec7d90eb91e2e3ec878a8eff1f643d5476f8ede1dfa3c1c76f0f311df63b787828eaf1e943ab47498f4a1d223a0c7a50e811d0e3ee877c8e771f7439d47178fb61d0a323c7cf0c8d1c563e4864680971c5c025470f8e2a012a386c70f00951c0e386804a800f1c0c00347018e02001a530c5ef0a7636ea168c6d305a10b4e36982d285af1b4c16b46f18d9e1bc225fc6d1097d153629c854c86271b5c18945098dae1422522c03f1bd9128e29f84a290d7107c43547638bba1d8a2d2c5dd0b49005636a801494871b5c6ec46fd8c221bf251fc6d71bad28e60208d94812703240494a258a7a370a50fc0451b31286e0ed8dbe942f1b546db4a138db2365a504c1b91b1d27ee0188d8281df00c407741ab808606aa1bac04506e90dce022837286e301141b84377808a0dda37dc6d70df51be636b86f88def1b5c37b46ff8dae1bfa4fcc6d71a85065e019819685cb1b6417246e38daa1b8a04bc02f012d025601780948303150c0c040f5806203d2078c03101e102a601f80a88adb14fc2b649f5806235a2082c041020902ae01f80aa814b00fc05240a7807e029a04cc02f013103ce01880f2924f00c407b45598a7a15622aec53d0ab915ae29f856a8ad314fc2b44195806606520cdc03303350666019819886bf00d41af435d806a0d721b1c03506c50d8601a836086cb00d41b242df8db20b7a170c6d905c10b8e36c82e2924b1b346ae455b8a7a156a2afc53d0abd1b9636a86e48dc31b5437046df8daa1b7a0bcc5d902f11e4e2ef87928f6f010c3db4919806a3532041c0a50102020c2e149039a0233f43578cee83cf16ec0f381e50cce113e2278451004923be6658d03067e33c23f0c03f008608d2325c53f0352))) (q (q (ReplayFast.packedGroup 6 0x378607882969b3704646f54c2d85c60cb2613c1231b75309600c80f096d30a7c5b44c218022013c04a4b1f963e03c2595c0770151239e1c988e696432cac2358b209837018402f82cc982f019c03482cc982b1934608c5e90dbd2ece09089268f2303f43c8849e9677036407a42a981de01441544b31872e244a580c53d0a7e072c2ca806705992bf657e8afb0af22c0257ec5730aee2bf23acc43f0eb12c7e00c8094958300f401c8b36957f14f429f8ac10ae62afa589c3a10b2927d629285231751246612a8632922714f42a0836091cf14fc2a0847706e90aa601882a89127015c02c81769117048c4934885863e25ca169c7ef1aae0b4a341c53d0a82153e1cc8360855b0514156443b819610ea240cba3176611ac59d447f825e26f2156cb4d02ae056c5988b130553036403c8db8852717c43468dac81bb00e4608803b183600f461482a9054a308406e86830d120ab4616847f072a0e3c6188293184d11fe34486830076306c01e8c29090a309c4498c3105271abc44588e7182e117c1498c0e855b047c23f8393096d037601d8c1b054a3084154803d185227d46078481185a047c23f8393096e246434086b7184e03741568c30890327d4607803b18360a9461082a9007a30a42a7845f184e0e3c240454f8076306c442827f182e03742a8868118621abc473448193ea303c154803d185224641a684850a9e12046184893837e3782445c6af0a8e244a242c34d06c11206154803b18360a9461086af11ce224c22f827f184e305c2aa8360855b305c13f854711150aa62428c15023600ec60d803d18522c7c58e82ab055a0aa41528d9b09020412242c03b18360aac1528c25066a3082240c481090a199a6fcc0c91ae137b62af81c51ac137762f582128fbb19b43ee4c7d8c5218942e148d1819a234247cc3bb11f216140dd8c7c976319fc5d845858c0216143164dd98bb6375e1858b7095ab1a7c159463795aa1ba231ac6370b4e18d26dec5dd085e18b26c4c603173129d608d81048a0f141c53a4d8795b236d454a48a18d2a22826b7c69f1a15357e2bc86b09a3b14fc6c44d0b8db2357a67cc76d0fee36b2667c1ab056132ee2b885ef152931f6068825696a336b42cf82d088ab1d743cc878f050a115435a4ae18d661e643e147ad857a1eb254ac5cd1b7929de3528a42947f180c51f4a3d8a0a2b72519c2bd04ca1f2c3ea86b2944f17c418f864293cb10641a049538be2172c2088618929f0744168471d8e3a1fca433c26b1ac60a5409180f08f531ea43e048659a3a1fc2430c5790a9a1e8c35947dd8af2152a3d1c7a90fa91cfe0948a648e3b1e9430d416f8b1a08a403540ff819e14bc0b740e3803e006407f848a81c3038c07086668e3301dc05f8d71012a029c05282498756184c12447178c1a08ca387c0c102d9188606980ec87b3169c2da83d287a30f642d683d08acf09cc0f282e28ac3048407844f18b5e17041ea4439873e110c31386210b851016344855e87f30e542b383f91b0e0dca1ffc3ff08090db63878757049500ae123802b06d910562938d3e84071f1412f406d8b2e019425c402b805601b412187c50d4a1f5c4a784f112a501b6123861500da103410187c50ac1080e03683db00562b7430a851306ee080c22080d1018a33e41f28c1e840701b4206824702d23342036c24700561854289806d076e10443e285610406334467d851d1a7206b425942038a2610e420a87d904051586031806904be32fc67d851d073a33f220ac0d10885080e2898cbf19f614742218cfd031b017c25c406d848e00ac30a806d0a32144c65f80c9031a334428d8cd30f8a097c0fac06900ca12ca0c6cb590f8a032436b825904be375c0fb80690c1e05ae1e6844280db091c0158add0c2a144c03680ad02d6105465f8be719a202bc60a871704be375c0348065039206ec0e387d907e212e466b8cbb1986333c2b08cd280db091c30a8ddd00da05a45f3818d182906b60328d0a831b01bc0c6400581f600140cf418d813e1c8438d802703d61f1412c406d848e1b5c30a851301861c5c12c825f038e01b45fe8be7162a0cec28f8bff180a080c0fa8dd707d6183c2e1406d8186185438b825f037607040e481ad04b207ac123816919ae32e465d818d0e3a009c03680a4831b1cfc3a2817b03191c5e308822d13f1158623386af0ac22b82209c5a70b6a0f521c8c6a50fad09262f58b60805700ac123c51302e106863b88342805700ac53b8a75072206840b480650492091c1218cd11afa103420981cb037e07144308865198632ec65c817b18fa2a520d0c3910056090c53b8a7515ba185438b816919a233546be840d0a36218c4338cd30742068403587dd0b2d1c5e1c8802b048a090c51f85b50b6e169c53b8a7515ba05a4031823d0c2a33446be840d0822164c4f28a2701220f4c2a9820e872300ac122824904861a8c37d8a7714ea18542898439076e05a41c88441018a032c60a8be700de009c38c869701390e4666a839f07220e7466b848719a6122432786bf0542330c3578a3d09da28ca386c06900c211020d0c6bd0b2d00ae53b8a750c2a144c0158dd719fe376467e839d0882033c0b48cbe805729dc30a851302d237740158415034100ae53b81691bba1c3430a8513005610440d0411d80e60472386c6150a2610340d0cb5119a1) (ReplayFast.packedGroup 6 0xd643ee4ea580f204ea751c36107a13a8618e895a9d3f1aa40d482b49cc3371473081729d3b019c74dc0650b3121863a781f28ebf17340c4857910c21534320875e9d1b054c1a24b5b825e2722111c7550f4a088c30d819d16b53a263078e8888ab19bc22a4d079a0e3a3274cc5050dfd3a5e2d685c104253a261d58e889d2b00cc017820a8657184419589f89d270ee430e4e91883a3a3e1d583d4827b039409e494793060bac4a345d7983636021dac08b0bae07ca1a7c34f0769341e22e84611a0d3a36630845b18c525b617d896c9d17076c135830905c53a2620e8402891f183c2474b0b8af22c2a743c32705ca16dc2474e85835a39ba430c5c710c13a0e03d80949d03076c6ba420d841a01e410947a98b8e15e43ee87a90c3539fe06480989cfb169c2da83ce9cc7398c1714e7b8bea186a73cc69b0ad512c619284b0993b327465e4e679cce39b41ae4dc1803a3702644cc89029a2f8264ecbf30282327273bc3a30b8539d60318a4180ce05b250ec9df057a25ba4f5ca4113d62872567c2f9159d06f60de81aa9ce7032c7164a85833a08cc1188613150939c62c88e6f819a05b238bc1a90e2d2906122823f148137b6072813493d7090c4f54a458466291411d427384e62fa417245598b2e15626b0cded0b2e3582736ce6700d20e6c0ca85588acb1a3c2f785770aca1dec3594e6b8b9a07ca734c3d107aa00d41d747cb8da2111c3e54e678abe37b40ca4e658d1a1a545614e6397d236526f0c079012d36561358de101b2358c6ca82969bc309ac433819700ca070c6f04e6183960e542cc4e5f8bbe18ca72ec56f0c35077e121871c834b15e45d3418183be06940c04e5b8ba608fc0f98e5982820d125d3c5f5174d10c60d38180885710c421548658e3a1a3419c87ac8acf2fa42b347ad8af21d6643282928e3b17c42e382930af21c72178c2e903120bc43ac87ac9c6b0be411f81cf03e137ce5cc85b71ca537a634c86f89bc718346e281a90ade37ca6adc1db1ab536d61ca83709b07090c6f44d7584da0b8a5f4c01b003e04d23bcc5fd04861de43774ae18b4e192437c494f95c2186a182c08b060a2fa23a8cd8f05250c1e18381cf048224940f887510fd11f3621a87cc85e30994178894e99f30bb467c416b819605aa0b7c58b02dd0fe60df83f89aa31b3c6a8403d86fa00f20f3c6d903cd279617489e49abb17246da4ba78b9238d226dc2eb09b5027e039809e8c7b1a346f140e380b2038a036c3a100d9166e2cd863c91ef010447b4a9d816a2e9a28bc53d0a2d03fe09080fe87eb1a3c54e40ab87ea02aa2a9c39b0aa51f762e387dc96570c346ba4b058d523572563c1c11b0528562e48a1484a30424128457f837615fa07bc12101ed158e0e385628e8701dc3a140dd824236ea01bc03701b912161c78484817f02fc59546898d122c122d5c38f158d00562d58014943f0e3c50f4a09806628226a8c53b1aa2373272bc2e90486279272ac2fd048621fc6e74e53864e356a3d6c6710f59279618e89e50ec9394634c8a4299f30c7c0978cf905a938161d084ba8c57071c702428f873e18ac0e485988247048c1474e2986ba38a41b04703871202f43814e4f81960262726c39d096d38e61748e38851f0a3c70a4e4b80d2018c12f4e4980d2018c12b860704c1391e34085589c8b16b42014e43894a1222720c0c91c5938fe2db85c1080d38f600b8360810b021c04285c28c4f032c3134e3b8c0a0eac2ee85c29c7309943b28759050923de08d88f69c6f1a8c2844aaf85fa0af43398aaf153936d61228ad91b6a187271ac2430c3538ce33f8a868caf193c32b86c289ef26ec4cf84f7139108e6090816c831b018c0c64231847216dc1184e318b0637126c6cd8d079d38be0638e2d80f235c23cac4c70f29378e33586369b1b17ac6b883d088df0da42b8846e959f062466c479589a6133456744a19bc61e5425044ff87fe1f4427f8d8d0c16100a715c5d90ab1039e13880e881cb039c0724e298bc615620bdc17b033d2e9e0398ba687f70fec05346278796025210ac6270b31082e10585af0429389e00c8d709c4b04ac70d4e2387360d82710c12b0d7a0e8425b4b67818e0252392c0c71ae1145e1348b6689ff0d341c7835c89670e64259409f816a0f8c28b84bd013e1c9427f4e1f839601aa70ec0e102090a8e03b80bf01290a76151829d0ccd20ee41d883900d5386e0e582cc9c0f03647034e198016004c0354e1780120044035404b809603c270ac0db01e1384e02f80630975383e0708e0a88f303cc025c47901b500f601e8349009527ee0e585948f030a344fd407b80f601f42e1447b88f61e022a9c55306bd36961cd8da4974f0f8404f4a83843a027248cc5df12311e0608f8ba68e8702fc6b843f7805e031c03543eb87d60fdc2e1408d86fa0d241b5808d0e861e0237fc60f0dfd1d96174831d0f75196633585f889b70c7c0e886ea89ab0c3c32c438786a20d8a1c1c383070e135426b84db15050e0e1c18386845f1d9427284d309ce2a0a113c227045e170a705c11f08f60412703c12501e1359e0318d669c07072c0e185589c030fec542428f851e222a3dec7bd178a050c5e54dff8d0e1a140cc420d841a084c0648094963702c458d4dfd8212034c07d4aa78ae22a9a087c115021e2cba6fdc033005e084a6f5c1250975)) (q (ReplayFast.packedGroup 6 0x15041cb8f5b87aa0d8a7acc6c307421f8a7abce131eab0e74220474d839e1d327a9c39f0f412ee62528bb89ea33b245684e0d9c1a32540a78be69c1b05140ad8bde997332e4625815b17a132e60ab8f5095930e743e684ba8f2b0e7470644df89be1e5426c8ac883db32e45f381ed197d3d460b08be685cb0c841218cf485c30b941704e458b4e39127a7c0eb1899237676488dc8a4b14942918d389e7f08fc12288728e671ccc3e94d358b1616340354c2f8c92193c7a74c2b98560f946994b819a7634d41f08c2e8eb3183c1d5840686733014656814718e50cc62fd8b80865f19ac2e485f10d1a3cfc19c832f0662253a19ccf3f0cd617242f8868d05261d6419c87f29e7f17243358f3f0cb115ae30681a90ad61f6a6e1c2431b863aea7a7c041008a12427a6c0950132177c03d477d8b8216bc3be4f4b938a13bc4ef46dd8eca1b7471a46f18d2a1bc279cc2fb188528ee1d58a3a9de71d742d04db59e721fca222c4450d2a191a3fac7651de639ea3d0c53f0a7a1652383c5c90bf1167e38387f50f421db42cf456b8ada15ac1a98db4838b07140cb479b80f6024a2cecd470f36112427c859d114109d607a8b3b04e9009603c80249e931a1c01980310531395e3438e56926b091449a4dc39b860d1278dc3ab1e35377e3018dde834b1e940d246458c8a12fa7a3c2bb07e93d162e083ce9e873d0c0b48ad09e8705a47644f4199ee151c66f4f318a061bda3a8c68d0ea2357a432c5cf0d1a17c42bc8f3f0ce63cc419888649e7f17c434687e70fca1f7c3d287991a8e186c359833305253cf64d184f913410ce63d283390c353cee24d8ec89e730b2c21846879e723cec34389c69e73133479c4eb78b9e1a342b98eb71bdd3cee2728f389d6f1fcc3f882cb0f323ada79cc6871e6f26bc26989a29b1f1a346ed8d8f1abd2de61908b788b3f0c7c2cf4f35826e36dc0ed8210975b0dbc7818aeb160a040c1d8459f8dde1bb42cf8bac93af15c44eb4f338be21bba694c5711a510e561ca81c50b313cc62e385790c361ea43e1845b0f32357a5d3c7e70f4a2e9a584c5770ae22c22797c06700ca164c3634f2d8b1218d2795c2bd0681387e1cf8e1e9e530af433886b28ef30c843bc4b818d1a1ba23a2c56f17011cce6a38ed8800b1ccc3a2800480df01bc04e4f2784023902792c67f0dbd3c8e67e8c5d08be33da682c12101dd0cde19b8d048e5b1cb40764d4385f6350a78ec41f0c0a377a57cc1e115f13bce3d287689d87177478e4dd58a7a3bca139c6d91ba907960f2827283bf0c840ef40e380a2038a5b0c5dd1d851f6e36a8b60886319e43ed426f84de10c25c0c5d317013c8603085988f47174c2b98b810f460fd278fc4e3131527f64fe84d514913afe3508ebe9b7b10bc1ea83d108260eb47118dbc9e3b10bc3194f1b883e0ff278cc5e11d7116062c0855a9e2f116c6384f158be6103430c4a3f8a0628fa789c1d305a13c0e3538f029e23176c3724f0f85d20a0a786c40d0c393c2e2f886188f2304343c84f098b6a0f5a6afc66d1abd3c1e3cc85a094ff10342088a7e9def1b5477b476b8a0214c2378c76d0fee1dac383844909f21bc42cec59d097d241e2ed89069e0b0b3c1884f0386de1242780c1d904693bfe2998e4d0a693bf60a68be69df710bc31a4ef983b6095a77bc61316c13bbe3008eee90cf09ac14d80d910cd1df601a802f07ad001e3be80068a1319242844eef8bb23bba1adc57706b5376e3468dda9deb17c44504ef38a7e163c5de4ef194120ad23a6c5c704822e043a681f096cf01e45b34d97864617f40e98d969ddf16043174eed8bfe0e943cf4eeb8df21bec307850a9dd309943234b519a8e10fc5a84e6d8bbe08424dac4f913692bee2bc8afa8ab3065473685589dcf03ac71c4ee59a3e348c3578d029dc7393c73f8632876b136c3a583b49dc337845f34edf89b61d2a76ec5db0dbd1e3e15e868d0f1d0a2614486669db700cc018829a9db30c8476b4d518bee35423eec6870dc51c2e149870b0fb9191e36786469daf17f46d64ed58d52128a6bfc2bd1afd1e3e17c87c88b37179c34386de88ab0c7c34686cf057a0994174859b08aa16863b385a08c8f166c323878f0eda16863f88b508b3716842cd4ed38be218f24ccc9d1137a13ec4cc4dd58c0e3752768cd1f1a26117c634402780de02bc0134ecf873212ea766c1bb04ad3b2e24b8c629d9313344de4eb1857a38e2172ceb105c93b1e16e85c29d8b1e544de4e8f8bba107c7474ec3883e0eac1e94ec1872e0d926adc30d1ab5395e14a8123053504f6042813c97ab057c5ea494d9cae253216fc26d064e0c3416f4e63861635ac26a8687061609ac37085af1cc51d7e15e875e9d3738141d08e9a9d7f18242b44b618bd230545b04e7b848639ea75dc2431d753af615e8e569d7717d430e4eb9806a00cc2af475f85f21d7a555cc17155521862ea8ad9047e073c43087e69d6f1ac422d854a81d3040c22880e89d6b16046e24eb38d56079a758c1db06313abe07588989477184c201411d882e04743c34a2183a2091457f8e591cd51d1e2b78dc48e6b010c022856c833f067c3a3873493e7288411f89f2941b283411f8a3a9d5b05fc0d54eab8bca156a754c5770d1e1aca743c5e30ab51d261368e8681b7036c07a47018e921c020c0c26f03013a9e2e9854a8fbb) (q (ReplayFast.packedGroup 6 0x23a2376c8330fa2209c40a805b00b21bb413b82cd031200cc15e8ce0902b1bb40c4803100663d3c47246ed8dda1eb647284cd11fd1bb63d684670dda12c443e46ed8aea1a3402c805700b6017418f837b0dda1fbc6ab8aff025e221a3d6c66d0aea1a3402c805700b601743d688810616226c18f837b04d21bb47a487f105761e6435983f510291eb63d688310b361334443483191060c2c44e47ad83d63c143db86b584d23d2415d8575063e016c02c805700ba0dec33685750d1a1bb43d687f10f321acc35a83f50ade3cec6e285a51239209e1ff857500b2015c02d805d12221a34413888908ce0b9c185889f06f609a418f8f490dda0aec3f787f71aae1c2457f81450685209e1ff891111be209602c805b04ee0af4166803101d6319a40ac56f1027371445f480d83b217a410747e1914a105c42847d189c6203a3d8c66d0aea1a343d847b78cda15d4346805b00b2015c02e837b09220c7c37687f10f321ec635983f50ade12823cfc31f05e10bde49285f905ee21f2246c2bb09191e265df826d1ba206a4354865a8e2b15dc38a473d86f61cf23c3cdef12151cf66f787159b8a242a318c63107ad1c3e3c9890e8d5f17142e785c91d72243a34bc12f100d04ee456803100160024097813b187d19be47584e31c66231a332c681160519862f5820e8c9f0d640458bf48c630eac22046278616248a2bac05900ae016c02e87c510751506018803518ce11846844517857a341a27ac31708cd137e44f83ff115112866e288e089230aec15e8883091b09a47a44417861a105a22cc7d308b21c52242c033006a17142af8a14890314e43cf874b03e10f9601980350bc63ae42ad86810b2d0e2e2058d2886f70dec1c5806b072f206440784cb10650dee274832b071601ac40c837b107613ec405838b00d6386470b8481103213a46e886ab0daa0cac41d880f104e201c22383970a761a4c1f2880304ca1f2c3f7831f1b990ffe3428f1887cb119c173831f07ca0ffa240c135177d119e34382691db5105e0ec85e91bf50ffe3498dcd0c8e1fc413182650f32200c32f85171e9220bc7a3882287cb1a4c332864f00663d2432f82bb105e37343f887990d663aa41fa856f105238ac41143978cde19f448b882e871f0ba4774438b89d20cac41d838b101a13ec40e438b808a05cc021803f008213a41ff86131aca0eac71f87e10b5a08ec11e831b07161aac2488c2f15ca20742778821084a390c6b0882b10621c74412438b902a13e440e437b9076206427c881286d735ec3438e1486c71b5436c83148693137c76242ad84020c620cfc97b025e26fa087cb0f027e2c3204dc34906d501de0cf80fa804b2e6c3418b9b16622e6c29e85410b5200942dc8f5a804b026c5cd8363004a02ec05c839716e601dc049815d170d00965cd838f1226018c02a853d090a0dec1b1809b006a0ab4012814502ae2c8a012c417021e19841c589f50caa14f429f80251c5a12345608c1508ce0f942728adf15c623cc2ba85730941119e20b81571641105e0ab8b2e87cb19543268abf0d7e2b0a1c7c3e51b760f94493838f01360a340a2841681af010406b438f88ce0dec5cd83630b62198c29e85a90a8619341c78631158e120414a438f8136051404d865506f619343628b9b06c62d345a4838f02ba276c5a3861716861206049801915f9119e1f28926882f05745a343e589022e6a1cbc0bb16350e3e5a58b4d0d5e2d121bdcf5f1735026e04d8b5917362c74240870e86bf1edc4e6411d87b613d44cc40f9818e0dea04dcb9b01f20f945a0846706c62d5405a868316ae14841c4809b076e04745a983e1082e1e1c34b8a9c823b02d429f8a1f07b6047204dc36316aa026c2d885b90a7a15041af8063071e02642008b53182a0e5a233cb41029e2c421f2cb9b08ce0f92273cbbd16ea2eba1cbc3e1072d119e2338b9a8903019c4894467818e29044894397872e2a042698a7c872f13442738ab486f704a40b643638a7a15041cb8f6481f3026c5cd85b10b7214fc07c846700f2189c2018a1f06f6195423380250cc214fc5cd85b10b72026c03c86270806287c24884810a7e2e6c50f868306c512062d885b90136100c4ca446797360f967ae891286f70f945d583e117450d8e240836308ce11a459b4363974211b459c40258082037c01240f997362cc45cd853f16b203e450f87d10a0205c207cc0f9122601547ae802501be2cf207cc5b90b62026c20086550cc214f42a080f912260d8c341837b1ba60edc24685130f622e945d780b507c2105c3c4873d176e0434235849f09ca2ac257ec91300ce03c21f2c3e307ca2e7a3dbc53d0a7e2bf206bc0d71b7108ae6128d70804b150c2a0802f004906ee0dd822b0f6d3db60638d80943317c42fb8a189eb306fc7a94bb58caa14f429f864d1eb21b025d4c06502d91ec629e85410c9a2a1c1b1438b8f620e341c58ba88f631ec45da4b65977a2e6c2a38b649ed7385c6b8493392663da60a981411645072e0e58f529ecf0af44f2442d80c610b404a4aaf8d1e2aba592c1bf035524ce4998b248e7f14bc39f4f6587960d7a43fc87f0ce53d8e32a86630a7e150c159857f1b312dfe5b28b7f04fe2cca7b0c06300c2164a7afc53d0a82388a5bac61716e908b632a8663045a08ac15841978a7a150c0fe81c1032d3d762dc853d0b52) (ReplayFast.packedGroup 6 0x15d40178033006a07642a5845708b60bf42f583d10bf2083c20487e7047a1e9425085f10c39128625082f48a9708cc27082f4899703ac447445b86f60134460857110250dee02685cf05ea19e42ba805900ae016c02e84e108ae0bf42fc87e70fbe1e946a3816f08b6132c2f5837b1b8a37bc45f445b805e00d4422885107a21024785416f85ea1e4c42285a510961304424404d8b9e1b6c17a86790a8a09e42ba805900ae013401780350ade138422b82fd0bf21f9c3ef87a51a8e116c42283d108123c2c42885dd02dd116e2b7857500b2015c02d805d03b21e4c2c984cb0bd623042f8837b08b5132e3c981d905ea15d40178033041e08f42a084cb118115062f8861a899700bc01a83d10812187c250c4cb11f9115e17a84cb110d08ce4198279082e115c2b78233080a150417a833104f215d402c805700b60174130885106f61284420831f1c663ccc6da884488af3714119c40504f208cc4278417124108ce2028279046620fc44a84178bd23c92119c2fb046615d434984050a820bd41988679082e24a445485c70ae20c7c13286470b421dfc22b854a882f15d42fb8693080a0cc417a805900ae00bc019803500b601741bd8def0fe61fbc16587a5082e171c2b884310c32186c204823d07a22034422441785ea19e429c87e104ca1f2c47e4233880a15040f085750bee1a4c19882f500b2015c017803500b601741bd83251bde1fcc1658da30f4a105c49485c70ae2298430d86190862067411e8409118a0f6411944178aea016c02c805700ba0dec6f787f31b460c945df81e1059e1a4c2028331082e1f841308a8514c1150613c879309222152202c40506620bd40c4803100663d3a250c1e1064a1c5a202c1eb066209e402b805b080a22542508261111e09142a08e331101150617a803506b233da250c279080a2254248c5db1e49101619882f50cf22b643ef8d47080a223c13c857500b2015c02d805d06f6192c6f7888c880b0bd433c8ad90fce1e942ba85f11976361c3a3888c86630bd413c8575006600d4198888907fe05e4340855d09222254447856f107e19d42f88d8686630cc441182f50cfa09e42ba805900ae00cc01a805b00ba0ffc0bc86810aba157c2c184910b8a213c42a8a190d260bf4250433184f215d401980350ba215043df8d47080a0ffc340855d0b0624843498330880b174417a8915080a175445e45418ba2150441145d5806200bc075808b17a10f0667b83c117f5150613c8575006600d41ff86810aba0bdc2b785408ba309e40198035124a1f9c3d285d10bda1a042af85e30ba917b62e889250fbe351c3f387a50aea016402b805b00ba243c2a0856f0e79175636d81eb05ea09e42ba8033006a17b4340855d09c215bc2a088c08ba324943ef8d4704f215d402c8057006a016c02e817906f6192c3c345418be22a52250c37b0c6d124601980350cc90cc602d805900ae01741bd82790aea37bc37489210be2192c49442f5866209e432f805b00b2015c02e837b0aea220c47482f5108e24943f387df0596351c6f788e11c6237143a288de85eb0cc447482f504f2197c441867700b6016402b805d06f615d40ec879311c617c42e485f90c6e1f9c3ef86930f4a351c470845b8d6a1bba17ac2790cbe220c17382f509622272198c05b00b2015c02e837b0aea00bc0198331080a22c42e8845b108e07643c985e9082e083c471889d047a17c418f86ef0fe61e9430d856f0ae2128222dc33104f2197c4418189080a22c4017803301162fb2202ce3304f10cc61ff88de85ef00d448a8179125109e613c8331105e0bdc3f2879909221ec213cc3310aea1504417866b00b2015c02d805d06f63adc26582790ade371447d42798aea1504417868d05ee1f943cc87e705960cc433582791d4e116c35842f78a8209e42ea882f0cd617e417384b108ce0bda198c27903d615d42a0882f0cd61a3402c8057006200d402d805d15b21f943ef87991a8e0dec6ed8def17760cc418d831f0c7a15bc35986b1057a0ccc24884930dda10141308f22880b176420246ed913e242c3c488ce880b00cc01a8eb5080a223231ec033006a371448e890b0bb2156a13cc2790e1e150422cc4cb10910cbe6e2884e84f31c3c2a08793065e09e42f584e1118109e63c9832f0aea15040ec870f105e19ac34686cf00b2015c02d805d1bf60b9c13c86ed0b3219cc3ef8d4706f637146f7891c84f301640188033006a016c2ad86890ade0b3444782bd18ce1acc5be8d0919c209e422c432f83b215d42a0882f00b2015c02d805d0be217241978dfb05ce18f2197c7930e1e15d42a0882f0cd6016c02e85e50b3221942ba8541105e1c54197470f905e15042ba8033006a211c3c988e3065e15bc2bc8eab11bd18f61bd863c8ddb1c3c42646b58636378a2a0c7ad0fa21bb440a86b50e3a016c02c82cd057a1edc20b86ed0a82211a3dbc81507fe1f4437686b50e3a1edc15e805b00b20b34018805d113e210444e8793114a16642bc80eb18c91ede2ba84550f6e237a38ec3ff0aea00bc0198889107e22040ec87930bd6083c20b888f047a1c7443e46b5902a0ffc37687d108ce0c2c1878841108e211435a884c902b1bb43e88575005e00cc01a892d118a21540ec87931bba17ac1078929047a205444a868906122454454871d863e1c7240ac92d104a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc411181d3059e0a1c121839707fe17f42e682eb09b6289c3a587bf074639ac75d83b908120b940f988bc85cb00bc01a85e707a5088e179865f06620a1c121832105e6013402b805b03d2097c1cb85fd08b600bc01982e50bd23a5450d820f05ce0fd426f81cd0b6e0c8c2e3897d0d3e088c3bb83450bda0d02172c7f905fe0a1c1988243009a015c02d81e904be0b94678437b87fe208a172c331050e090c026805700b607a412f845b006200bc1fa837b05ca137a1fac331050e090c026805700b607a412f8031005e21f4172cc5d17f60b940a382db19410dee14383310486013402b805b03d2097c01980351e821d4a143c2f3009a015c02d81e904be0e5c1ff8331006600d44878287114a189c50d888f10a21d4c165cf3f1e810a1e1cb83ff03d2243c179867f06620dec447867b0eca0ba413287690ece0894165878b0eba18fc34588e30996350c14382bb08c610c471988c086f7197c179c39707fe07a419883f50d1a10143f987ef0fee1d3c6ab870906421204487845705e622942a3846703a62144173837a88af12041fa804d00ae016c0f4825f072e0cc40198a1b10a21e3c22b888e89030fd4026805700b607a412f839707fe0cc422d803303be120426f8a1b109a1e3c22b888889030cc41fa81df06421a3420287f70e121fbc6ab87f30e9e0e5c1ff81e91d7a22242a38467109a0b9c51043f580b607a402e839707fe166419889db12220c84191891f07ea3b64799869511e22e1446a84fb11fd115e185846687eb07a44ed833104860e5c1ff8911009a015c02d825f006600d42e387f30f4a0eee7a08e7a8647171c19085fd1b0636cc6e642f38d1a07a419888a5111e0bcc11242f784860cc216cc033006a3ae42ae85c51cb909ee018803304f609f4626428f806200cc670828118cd08961328d9683e70cc40e785fd1102226c0f883230dd61d2a0f4c2250662116c14781e90d1a07cc44a846705ce12343e441f386620c8411281e90d1a3b643fb87090fde355c14781eb009a155c11f845b006200bc1ff81f31112119c18582e709be0d1416c8aff027e2f220f9c22505fe0cc4190822503d21a3476c87f30ba6073c11f87f70e121d3c0f5804d0aae0d140f9803105b3054c62e41e9851e0cc41128321039e116c0f48ed90fe61fbc3fb874f1aae1c2416c83ff05ee2444448846706160b9c453837b9cb62bfa17bc45b06620a3c1908225047e07a476c82d90fee1c240f5804d0aae00c4017858105ce31747468bfa83d30a3c22d81e905b31c7c49641e98d260a3c11281eb009a176c0f488f90cbe22320f4c5db07fe1b541478331064208940e781eb0bfa0134004800d1222247c44885d30a7e1804233830b05ce229c0f48e770c850a3e11281eb009a155c198823f0642073c2fe845b0d9e00cc17c878f051e1a4c17b86d507fe176c1bd8911123e174c36e81890a7e180424088a719b2336c1d182d90b850dee2ed83ff03d601342ab803311f2337c0c4890a85ef1854496892105ee0eec71a819d0e961b2c1bf428f8662089417c81eb009a155c11f83210f923b643fb87090bda0d12112c33108b60dec22b85a10bb6119c112828f1d2a37ec11e81db114e21f43468321057a3b643fb870905f60d02147c37b08b60cc422b85a108ce176c0268233107e214c336868d0aae0fd2112c37b0662115c2338225107e214c132868d05e6365a112c37b1d2a08f419883230bfa116c22b85a108ce0894448868d1db21fcc3aa8da7033a01646f382cf0bb61b9c02686e10c9219443c64225847a0cc4191837b08b6115c2d083ff0bfa09944f282e90eca0af46cb87690eda1a2c34a86930eaa1fdc478891f044a369c377819d0946372c14788d507c6346a2d0c855125a3a542ef823d1bf6119c0ed88951ece22a222bc37b08b6160422b88548b03176c28bc67f0dc10dee1cb85810b4212441bd43bd80b601641668031006a229c43e851711390dee18682e706620ef411e837b114e21f434682bd0642382476b437b8662173c132837b1b2d173e19881d30bfa17521dec05b00b20b342ed83ff066217f40178033041e133c0e685b70ade173c1de85d591221a3467c8886877b0cc42fe83231b3e00c40178033006a09946cb86390d1a24442ea85ed0c3e31345e88c711896152444986431d860ef4461461f81d623922f6c03102ce0cfc455827f18b9175671c8bfd0ba3054c1a145cf8662116c45384df10fa1a3433682bd0e661aca2d0c5db0b423c9442945a1866201342ab845b0466160441f867b0bb61a341fac2bd1db21fc43cc83f48b03176c17383310bfa116c026830f0616155c119885d1082074c37587d304d2197c7a4885305761a3433683f58d660fd42b788f5109d151e026805700b60c3c12f8e9488c715bc2a386c50926118a2bac033006a3a1a1ebc5eb005e00cc01a8e9707ad152e0268057005e00cc02d85eb03b6097c10744a18b9200c4019861918f2339c3e082810e0a1c1a22dc4e5101d0cbe2ec832e88af177c11444059db20cc21bdc68d105d0cc602687fc865f00cc01a858085eb17742ef884484f303ac440416f921e2304340816e846721541ff884c809b09e432f804c82df00cc01a85e30abd013620282f504660134270816e809b0cc4202823306f6013422b88510ae20cba22bc3310466173c20282f50cf2) (ReplayFast.packedGroup 6 0x57c12f8059006200cc0ba881f02d2310465a827f068d09e60af882884831a6448041ef9006013402b805b02be097c02c82cd03de08ce10589da83df016c02c82cd1006013402b815f04be07bc43a820b857a33ba0f7c8031b9e1f7c21f805b00b20b34026805702be097c3b28cef0c1e200c15e8b99114d05e618a8e9482bf200c0f4883902be013402d8059059a05dc0bc887505fa07bc48886730fbe10fc3b28d89114d07be026805900160034019803500b61764197855f11ca06ac3248651056a041451f84d7139905e617e867700b6017415e81790a8a19cc3f2875d0f3207bc2b785950d66190414286730fd21c240178bfd1bee0c6c2e841ef82f20af40198035083505e615e8179147e208c0188c67006a342402c800b001e017419784b706ea343422f810515ae23620bcc8dd09ae203a0bbc13b1065057e09d81e9009a00d40bc815f126221dc48a83130452177c42a86dd064e22a20afc13b03d2057c47584e1118e1774114415f806a05e4411815f009a05dc270886882ef04ec11485df062605dc22c884682ef1b7427083271139057e09d82290bba0c4c01a8179009a0bd445e885f0dba0c9c44d413b8276016c0bb804d00ae07bc12f846700b21604166803100661ed413d828e8277013402b805b03de097c0bb813b0b02237402c805d0976119c018802f1122220c24d8d1f18ea057c60341ef809a082c1198f3f02ee00bc0198cf117f607bc66f4233841605dc09d805900ae016c2c08467059a05d417f88ee841705dc01780330416016402d823310a216042338853059a20fc15e828f1a0508ce0bb802f0066082c026883d0062090c6788c5d02be2fea0bbc17704821a1c1ff805b00ba197c76e859882ef04ec120804d061e155c0bb823303d90906006805b009a0a9c0d58279048204ec02c805d09760ef415c81770a0e016c0268059059a20bc14e885b057a0a1a15cc1770d4a016c02c82cd00160ae436f8651020a0ad215cc5e705710a9e0bb82f30a0e0a9a179c241027605dc56e850b057205dc1ff802f006a01742f38b61075628e41f683d2857304ec40f881909862022153c27900b6016412082cd009a20bc3fe8807053b0ffc41181d30da600cc01a8539100620644058765057a17fc1d487691a1233842a487aa850f01741ff805b0b2a0134437887510e215cc687427980b6016412082cd02ee013400686a5173209b41938609199d09060bb824104f218245cc4279848205dc193800d00b601340d581770d3219fc1ff86d500ba0c4c5ae86f90b2616c435f8e0f04b709b415c42418cfe088e608831083e700c4017891a83db013402b805b04be01640ba87fd103e20a40b48243197d05de0f4813b1212016402b805b03e624bc0f68899059a0af40bb8169198507b60f484d510b204ec026887b00b2015c018802f0066155c11f8c5d17f605dc0a981ec83e707a4337413b83e612441bd81f31c6619fc1ff81e900ae003c02d805d027623ac45888e30d32240414388c9087a23841b98593081615c45dc8d3106d2236209dc37b03e638cc0f4804d00ae016c13c887b118e24ac11181e904f224140f9854717623abc09d422390b2096c120822284f307cc719804d0d32240414e827910be1324436429d915e1324466427980b60ffc02e81f30cfe1a64143859300ae38cc480843d06f600d42ff8279116e23f447d835907150a1e480800b001e01743048add1bee140c22983711af20a9c2b64279888e07cc34c837b1c6619fc1ff800b001e016c02e85930d7e2ee4249845304f213a426488c1116611bc45f42798d321fb433f86d50dee2d742d8829c83e70dec02681f310da133443441f383e61eb2111c02f006a193a0f9c1e9009a016402b803100b60174111825f0aae169426a82cd04f2231c458888103e628fc15e84b71d9622ca13cc04d0446155c26a8c1500ae016c12f85db03d200bc0198279050e1324475889d0c060c3474b8d8a85cb07a441c428783d2236c1ac883911b60164018803500ba0a1a13cc04d0446155c26a805700b6097c3368059006200d402e84d111b60d6413c8287947e221c25b88ed01d6125c637427983d222647578eb0844719b41118243047e0a1c2d282791162134446d42798446090c11f866d050e176c37285a504f20c34271884484f319b41118243047e0a1c2ed805d07fe016c13c85950c0218cc02c86df0d0e0b342d2832305e60b92191c1e900b222b41de8a3f1c990bce27181f285cb19b4018802f006a0b9415e8c7117a20f1444042e5806200d46308e3906b22202143c03310a2151c50d888f114a238c15e8ee684f307a431784cf0c062162119c5db0c0618ba111c3ff00b200c4017803500b6088c2ed85a50dbe1a1c166823317ea058462b423384660af44408359110508ce018802f18a62fc41e281f2844707a4007805b00ba1664111892b046615cc48e8ebf147a2b742818370846700c40178bf902c2316a111c5791a0107ce13c88b083d3013402b805b03d2097c1cb83ff066217f419082870486088c0e981f30a8e3a541738d9f068a0d0411985ed111108ce19882870486013402b805b03d2097c01980350446074c19085fd03e63a5417386eb0f7e171c1dd41f38662088c143824305e6013402b805b03d2097c22d8033006a197c0f98233107e171c7a087f483e7)) (q (ReplayFast.packedGroup 6 0x3b7c73542f58b4e1bda179cec9134906e60dc8eac85cb1b5430085db0b850b2e27589ba842b068c2c38ed4818b0d1420c87ba81031aa430587351b960dbc5c281a7037e05ec32e829907662bac203839f018a0204035808308721fac2f1821482f72e146e581bf034e0dbc354860b0e6a0b2c2438f030206047c13d82e5080d00ee01d870102f5006604b809900322e22177c6990d85035e6cd81768013002406b42e580121e5216cc00915910b560048d34859700245d642c980123aca163c00908550ae600487cc854f002447b429d801218aa14dc00909150a66004844e83cf00240f3429780120d5214ac00911ad0a3e00482c8850f00242df4281801212d213dc009076109e600483ae842300246c2406b801201aa0eec21103ba076c099427385b60c52138cdff0dc1098e004839d1be9097e354856a84831b6457c411d8dce047204dc37d013500c61d98030835f0c943c4417b835e05ea037c0af00dd03a613880e884671a1c59442298d0e0a52110c6870535087e343829684371a1c6ca4219810a04d2105c5dd1b7907ce1328f0e83db1a1c433403d8ce21d7a016c02d007907a61a88e2283c707fc72041d3928e0bbc1808936839f169c2d68400834b2084263881c82f33c743b181c9083e177430283ab1d1e0f3c0648357004a3724139825682ef1a1c14c417582ea3cec4e68495137105d64d289a1093226b20b7c3db023a266427689c882bf002470f413b858e364a086ce4f012a081403d40a9855e2db415940a5934613944e340a389fa26ca02ec12506d50166162868704da2a2414c83091411015e0678238809b31a40a98bfe806b00d46668333198500d619f83368067043407e403183c6028c044402f801201ac31581c90d81003e2ec85891c8d0036159857f0569002e004804110f1002602687fd00160024403400b801e0034017800b006a1a2418e81d3104600341348f49057605dc33585df05de19cc43f87e50fbe08f43cc843f05a21904359856f099d003e006802f0016177c00780350d120c740e9891102ee0bbc00486730fbe10fc16a869711fd002e414800b001a119c173865f02ee1a1c3578031001200d442088a5114e1a2432c889f034a1f9a005c243063a05dc17781d3001a1a1c357800b0ce617e431d86751e261da43d288e311be17d416c403183d600be004800d027613d2005c00d0fbe1fa421f870905a20d0413182bb1e9100260f48839001a1a1c01880331ac60c240bb8d89090a02a4193865f0d4a01342ab82e70d9a015c00480a502be3a64005802f0ffa1fe441788291016073c33586590bea21843f38d5d02a60f7459387aa8017003402b80590d0e00c40198d6302da02a402683090aae002c004805c82bf36240f640a9801a1a1c01880331ac60c2402687fd047e1fe2017c031005e2f040a98c0c80bb04d40f9405b981a313c1108c54801f04ec114400d827620cc006856f009a015c02d815f04be0864172817510060164019803500ba003c42f88c1115e090c6e785c90fce1e9475d840d117602a445e855d0ab6192434085a71e620b3446184b7120502a610c800f02be2304026885f0486003402b805b04be00cc01a8f40801f00342b7804d00ae016c0af825f006600d42ba8179001e214441e884d04863d02007c00d0ade15d4026805700b6057c12f8033006a003c165886e801f00342b785751006003c1838822801f05e4006856f0aea013402b805b02be097c401813b0066243c79f8319159d0036026805700b6057c12f821910060164007800d118205e442887531e7e05bc1668232801b003c006804d00ae016c0af825f0432200c09d805900ba090c05488c502f221543a9891507ca160c166820b125905e6026805700b6057c12f813b0a9605e2054cba71b9d0036054800d0636013402b805b02be097c401813b006200cc1218c5b19ba09fc72a88328153013402b805b02be097c10c8803005e00cc4608575121e1d4c42885eb0efa083a007c04d02be08640ba8803027621dc439886310be19dc2f98d87107a152c18a83d6801b0b940048057009a05d4054880302be04ec007805d1bee0dcc006887710e6218c33b85f3186212841f08d36801b086c006805b009a0b946fb81ab043e015c0af825f001205d4054824104863074679822119d10906026805700b6057c12f821905ca200c01780331182243c4ed87530d32214437c85eb0989086e006805b009a0b946fb81ab043e002402b81750152090410d8c308483200c09d804d10ee21c4557886e843f00cc01a855d15c2156a10dcd27044233b210cc15f009a015c017803500b6086c10c825f078108660ba821902be234c026824310c5086e0ba821902be234c02688630486015c0af804d00b6097c0ba815f00ae01741db843d19f5086602687fd04f204ec419840b0b96015c02e815f02ea0edc21e8803006200cc01a86cd0cee08642fc821b078a33941408c6c843700c40178033179a0a045f542198816172c2ff83a500ae01740af8175076e10f41728009009a02a4401800d00b61f9c3ef87850f4a187430c856f04360f9c58c83671dda3afc10c81ab1831086e20585cb006200cc10f821b043a3bb45b58b95165a2d8c14f827f16f507be2e083d282eb0b9413c82f7027620cc40182791b9e1fa438481ef04820bf4026805700b6) (q (ReplayFast.packedGroup 6 0x5b2026c04d1995064625c8896829b088c18a413d829a2a2434c80e114f216c40a686d7027a128c162822905120d4417e413d829a038453d8615027a07f4114413d8d32038453c814d027a06b430a8add0b4e16dc25681911e4a0c5a0c8c687041e0a2c0c881930b261b020d6c0e10689053607086150fb229e40d683a107a637cc09b814c87a703840d68e33068a0c5217ec54f1b4a0bf21d0c5b50b4e0ca46b3840907a50ca62978412835b038453c85a703e904f60708a790b4e3c941c140e1827a381c070413d8c2a038421f832908fe11b42758e2d083637dc58b860900d22e0c1d087a1099604f409b81ad12ad04f62f286a10c121b5c2a8832702790ca622b85290a56038423f843f0c2a04dc25a81ad9e4e0ca40d644eb81c211fc21f846d1b6d132e2f58d8b026d06ae3e281aa87eb0fd4687447f88ae14ac65c445784ba10fe070813701c2132c03c843f0a521a6436b84570d7613ac23f8dec88af038423d869908ad13d60ae8c6889db058c66544eb81c2132c6f084e7976208ba265c43f0a52132c2d38f25082608ba265c0e1026e1a645cb44b5891a055c101443f887e03841938136887f1a6477540e181c2132c29484b5087e1bd436b847f00b910fe26584b50a56038427386151bee106c09284b7124e0e645af843f1966051466b44e78dae1a646f485b100b913860b1848b0296323225ac4cb0a560f9625a83e5028a30fa26fc3d10bce2aec1ea83ad06c1135e2f581fb0b85133e08481111901132e12e80e1098b38cc1a44335997e0cd467744c396b205145a744b982ae05140ad8bc4896b055c1f2c3e5192912ce0b0816317b505260a3814917fd00b66878d011a7a34dc6978c87021602f401644a38b4e3c2219ec2ed05f60bfc4f6400181660002070c33d01c208bc37287dd06f617a46bd846d0132116a19ec52b167d0cee19e88ef197e0cec67744a1891a05141b543ff97f6302c30b8c0484070ffc62e40e181c2128430a846d00d2080a250c22f01c22aec30a84a100d22e0c1b5825d0a56051424644a1873a14a419184b887ff31e430b8c7281c3038434c86d7024a012c2d481f59e4a08ba070c0e10a0a14ac29481f509420ffc62241f583ea138c205c4cd131509a61008e7e83eb264c205898681c318540fa8d670406038208fcf411a01038630a8d67023e1a640fa83830cfe3c9455d80e10bd209a208fc39d08850386705811f01c238641d084e6805f030c017426984d22e4c1884269858a09a2250c157028a30ea246cd7d197d122e0ab815d028a30da243c31905c51216242815d02ca2f82242ccbd02b62fca240c24512790006085800083df16bc0f74269845209a4778447f8d0616a42dc83ce88df0b6c18b43ff8296323a034c06907fd11b6031805f096d106e1d0859707ff019425b41ad9c9606b425b43d39eaa0f4a1f1c41b07a1038608f80e0829b0ffc1f1814d17aa30d2233c2ed0606260a087c93316223da408744638256305c25c43bd91ce0ef2102c1f7040a170a082ca7f156e29fc2058a9881c31b5c08286a501c1117e6c6809488b7117c22d816302ca2f1a22fc15d0099116e5f2816118850e4e2bc857715410dde1c9837688b317ac1ea4457864e3492229c24504862782227c2430189111e5848b0b160d07f60fe825887fb09ec1fe441b873a106a21fc43f13aa15dc4e944458726298a21fc57913ad10e62d78f448863259415e89c486e3090c49a436986d20dc2215c42b13990d1e34f8346811b11b4046442b8aee2bea213c1c1038e05da210c245048627a220dc6310885106612189e2882b042c619433d847a23bc19e8d6c881b0f2c2a94409825212ca202c72f1bf910062d485b907a50b2613682c887ff0f8c0ac87bc829b05240a68bc687c7228c4654001843a00021dcc3b919610f160b48966878705c434c867f0dbe1b8c2d385e91bd21bdc29586c3058a0f8a1dfc3c507860efc60143e3864e0c421e2cd2b078a30121efcb8107c60f7c61443f5836606dc66f43e782ca2f9a1f2c14b18950f8612289e687bb1a1c29f86a91b7d0f6e13c8db087af0c3450b415f824e033c0af42898d0e0a221e0c60d0fb509f606c8d4c81db042c069827d01d90ef62dc85b108010eee0708a74818b0c7417480c481b735ec06d43b9995a147c64a43b38b521b7a1d8c12f12fd0ebe5ad8984874b328c61e827f192d0e8e5548a2f1406293c3a68aa4872f11fc4bc437385960dcc4e8438b87162f3c0a58bdc8717053c0b08c3c86fb010c0df806a860b210c18240db81b6222c493869b1e5d0d56289835486f719fc3714375884e10840354373936a26f21b8c4151a750dae6508cad0c2e32ca165c36b059627221b5c4f309de26ca1b4c51f0a3a34e21aac11d09de265a1a3c687058a1b021a2c3271b8d0cde13282e905a10cc672b868700ca070c70a821e865f159c10d422984d20b140bb41838cda1dfc3cc854d0d66060c15d8228835f17c40e88245063e0bac26d82f70c861efc74941a98cfa0994222407f8c1a078419281a9177e06bc522807f04750c8e0338b34814302841268f0086270c7c6d68d591a210c262ed86030c590c1e0608e0083631a3427786e880ef091411f8a2c800b14f43408666800709a4114400183620014391809d0002000c03b4301838208a217ec6810d810bde0e885f1048a) (ReplayFast.packedGroup 6 0x2f8a219cc89028605645eb442d80ee28021bfc3211dae36741bf43fd8c0a1d0c4358096850b04fc142429d895a0a721bac37507f90f5621785dd07a9093e12786071d8510ae1908de487530bec79542d78622285a0eac5fb03a9053633f814c85a71dec75441d5825e0ea427d81d485070a0c26884e314690a0e51584cd145105066658bff0282329a0ebcc0102c231aa0eac2ed0b3e1914169403b8aee1a3c29d86d30ce20af41328f29085615943ea844b089a355c3ad82d70506075c0ea803a885719c4519441f8c1639e220dcd1f190611a4690414d829a0dea204cec9159907860f08ef88803049422243ff90ae32fa169c31f05a61bba1ecc3d917fd080e075820283ff03240ff8f6a87eb09b456a43f1993e2fdc0a38c5887df16b42da862c866b080c19a83fe87c7019c02f844086d30da424d849514b10da6528849914ad01ce039836907c501ce1b48cd280e301c40398bc287cf325428e8cb085131a7c14486c287c7335428d8cd087bf034c3c843d982b6332a1e9c46118e90e460688390871f032c1c78e4e87230434102838f95de0f32197c15d07cd0c160318f2083e31a7c05441af8d0e36fa096c42d087503361a483d30dca179c1c780cd03e21b942f385af07b235ac1c8812d065e352a096c3050be209146ba812d1bc206ba182cae91536132456641f187b216042ed89cd1ea23b246eb8a53140e1e3c2588a36835f07c40d784d1151506be27c81ae83e32b9c52d8a8d03120c1424241af88921674450874b0fde1e7425f85a3074e2a6452582f903e103360d783df0a2e16042f380cd071f2bb456884c9153d06be5c684d50cd219fc7a88ec91cca2b145378abd14a6112418f838e819b0e44066814f035e0bfc09782f715d103361c880cd035f29c42688a68819b0c7c57f876d0fee0f8c0d780cd1e650f8e56d86f115d10f7e6b586e3139a3d443438ec914de294c565879f140d0f662f486e487a714341d043bd883e38ec74785b703ee397a1d9c52519a6148466843a1874233542918d3e805b162c01643a18a2a146466943998b5a16d431940978e86025c727807d08050e4e1e68632820b024421981048723282c26889fe86ef0c844868ed886af303c10e8c5084b71a3418f82651e0e353a108c26d056604ac60d8c170422096a17ac1251d9d04162ee810483eb094c12a806a83570c7c190894a820b0f64319402f89de270a016c5891c7a0b52012c2f506ee2344012853d0a7e18546ea839116b100960fa8377004a0d5c17a81970c2a00b45da8563080100b629e853f0c2a2ebc017802d1ba900be5d7802506ae195429e853f0c9a185425484ab005e1f8c0d58b6502090e460b4842a86ef0d2417a861511a20e441bb8201061e35ec65c43918d3a0d2436a805d05ea2344262826919710d561aa83d4805f00fc017402d8856104401643778b22384c6f884ba86ab0eb475143518d461bea1a2cc6b1802051c6554335828e0daa17ec0df1a990bd607c817103ea0bd40928dbb1c0a128217ac0f902e207d41a4861515763a6c25a41f581f20d241ce81f51bd62aec1ce81710c2a384c22185e707ca370409b83611ab639cc1f141f5873a37ac0b881f482df05bc4cc8355133d06be2e581ae814713ec05142e5821218820d5c3bd03550a4635e8e24851714fc17242378c0a3c6a0facb1707c903e634e80f906921b54111805c81f308dc07c84c51bc208240fa40f9846e03e41f2423782e232e211ac17107c9064e03d819284570c3c3a142238c9a0eca107c2370ad202a20e7c0cf088100d601a833519e906ae2dc85b10805064e26b8d70827b080c0b083fe823f31dc0b08c0881c30c8418f8a22805b0e4c01640cd953e2a3427c8a8a814f029c270848b02a230d2053c4e10916310a04ac0951926052c6244095828a055c61e408d8b923b4a036c3ab039e0f3a034c14b0965007e0c9801e805b2a9c551401f81c201b404a825d024a3bfc036801f019a023200fc09501c201b4092825d1dfe025403681251c9a18540708add0836047c6dd836b027a0edc25b839908da01a41bb86e702ce03dc11585611cfa10e4343859b16be3a2c00f89f903560c6c05382351b360a2c01684e5044504f604a846d00da049458f811f812a01b40928e4d0c2a038456e841b07fe047c2468e0702820daa08fc09500da11b4046409f8dc61b9432482f4811b04940b6402d851600b404f8d33190a34ec0468d2a813f047c6a0809f1861047e30b815119e100b6173814d051a0a440168447023e17242698dc3146100b61fa802c823f111c30b84d3023e2aca04ac0e114f201b42d886990dae0172036c13d00da0d1479382fd045101b61a882fd027a038456e820f00da0e741c8837707de0fc436480951d1209721c8c0e1027a0d4417e820f15ba1b5c036839d07221f5c30786550e321d643648094872301b41ce80e1027a0d4417e820f0c2a10f41f281371c5a0f5c052406d86a20bf40708add0c2a14d403684b4814b029426684d3135d0d4609e80e105fa0d1453c85b10d322d7436b8079026a2c5c07286bb06750d161f282fd81f204f2145c3df18562e02144c651056908a611484f5189508a60ab84ec84472ab42668ab4817b02d405e8c1e841f0634065853483fb080c0a5836a827b04f465c41ad803a0d820c9c0e1072104f609e812908da)))) (q (q (ReplayFast.packedGroup 6 0x13e44ca436b8842283203bc077083210b21afc24307c10236301808d1dc50d6e1738b7106790d3e6e08be91ccd0d261768c8c866313544b7432f861a0c7210dc30b0ace086a193c0eb1e710c8e17d82ff13dd0c762b385e903b62cac1068271062f01840e08f34843735ac10d8d4a861304bc4b94303941e135452f40cb8146265a046c08d01950bde046845685eb023421f42d3811a0ef2154c08d072108160468204854b02341c741af811a06ba0c9c08d03250a360468e1c84b702347414255811a0f6a124c08d0775036e04680da84830234198410d811a0432116c08d04810176046805c845702347a64227811a1e6a042c08d0109088e0468248824702340914219811a38ea03dc08d00f5084604683ea8413023411340e5811a0392025c08d0095072e0468c7c838b023468541bd811a1c620ddc08d07f1068604683cc810702340414197811a1f3a0cac08d0431063604685c282f3023433341778f8a1a645cc8b93064e09b43048be90cb606f459286c682d717742c24155938201fc4aa414385a61a3c0a14153863e25da0a1c5ef06b504fe0468d6e821f0c0c4b6410585d2068207cc4f314d503c62fe837e81df14b40ca40e18576105206bc2550209030e174825a81570bac17b407d80fa0d3a046c2230149022625280f88033004c02880f08013002405486870dc60d22004c17100320d7c07080190b6216ec33180a9069230540468197001208ac0648d9b084e05dc12b82a1054a08ea004c30b182a19542dc85bb0cc604dc087828d001202240dd80c3045a0ac412b80ab065a0724184408d803203840548349182a16c4331853d0b52150c046862f038a035a070c01901c20d7a046c5b10b52023431740e1803202a407080ef051a2d64599813f02a62d3c7938b1481df00647b180e1803216c42d4862f0c663d640e58d98811b072c3194087980e10f463a401982e20062036c0e1145e0c74536401981de006436a8e10803302a400c806d010e03bc5c9831680db01b405480198b36021c077801880db03bc18b808705ce0f94706801900da143a00cc01907c901b60bc806c810f050c04680a9051a366c04386a3162e3642043c0a902aa021c28741438152050c0aac30b026d050e28680ef011a36ec054828d08de050c0aa4087811a36ec054828d01de0c5c237808702f205562c88034810f03bc18b82dd08de023406c80871b76381c054828d05e60ecc1918c7d0069050e077808d062e0364043860308da17741c1412d9aaa0b92046c0a90d0e055404680ef01521a1c18b826b19723c9c6f08e2d1ce6050c3e28157128204b41d9408d81521a1c04681558dbe118465c408d81de0c5c65c8e73015209ac343850d08e61232036c74309d2143c23c808d07660bd4200806c80330064706412d88e60632077c0a9061e0d22054c0a9025a03bc1b586630b760b8c154817116b22e3c0aa8b3281df02a4111831906d602a4100820702e216c42d4835f0c6618bc5ac8b011ea60f140328b7f01de130a054c20901520dac0b5812d01523a04104c12d06920c341b583c902e202a41f241438c0617741c7879b0c6502a61b580a9025a128c0b882db1e4e0c347168c1b006902a625181710422123409682db02860fa46fb836b06320f8c048820905ba01e436c83cd065e1c3437986110882305c1ec80a887d308440b8848d06d604b418c8209065e143a108c36b1e4e04b416d817108f600d423186ab0421050e09686d907c60b7471d814287c70dac6db8c1b1e4e04b416d817100690f6606f813486e327ac1b889db128a25a43c78958872f2f4c63d814718650e4e2198c9c86d705c40fd8e0c86bf14f429f858f177a2d640b4835e82870b6c0a1432f87d20fcc236429b865e0f62043c087026908d62848edc83f705c40a0408d939a272c4e7808d13a1050659d8cb8825b04b40a08311026e05ae0b883c9014d05060968311028104b61a485e9025a1b920a0c171026e0502065c5df0c063a0c0658918825b0c5460a8363026e05c455d812d046a35ec49380671d3a383424581fb02d60ecc1cb836b081105ae0b583f307c508d609b8234825b0c541b1813702e238342f48c15040207ec244829b1cbe01ec1c983e90259128e0b88b3b0451073e61c8ccc832b0fcc0e7401b80360652034c0691796053c61b449b8c66126631a84958c021652246c3b305e511fe23f8980891708041e441438a1638dc287414182860502244c6030c0a143a242c6ab056911fe09789c488f30fcc1c744758bce3a4220ac4cf0829056634e84a516dd050e0a18efd1929050e0a1815917bd0596633816117f9058e23c816502c62f420a8c47502a2058c61f447d83b62bba23ccbff02c231a223acca7029631a20abcc5d02ae32fa238c5af0e210f2649380f500be389a1a7c3c9069d112e34e80e28877345c225843a88db1b64763429b83f608242e140458912011414d43e387c6249a230c5e90bce378222bc47d08e9020629f808088a727dc4f884ef13dd1136181847088570bec21540e3924e03d46bd80e28897147428d8cc48893114c4f9444784ba334a222cc67194a051c5fe443f824211e2215c2ed0606291a1bbc2bd0d1a0dda0d0c68d057a099418f8b5103410c86190842b1a923b5a21ec147195d10ee68c8527199110e621c815b028a2f6221ccc8b029e) (ReplayFast.packedGroup 6 0x316167832d1d4232a2050c2cf015205bc065406d80da03e436a8223014205c430a8f4302d603144c28137075e0c3c1a4416b9e8605c418684d519960bec4b7415d89d201f41b940f980da028436a82230c2a03e41868bb105e635ac0b584c102b903e603680a10daa088c19681ab02e201ec66640a1942e1b541868475026e17a41d580910326182c0478093083a135471986151576163c0fe80f7094101b626a832f01f20aec2f486d500da06f4050895f129a25c2050c61304b609345b480a080db03e4445806d0c2604dc0d481908143184c05041a9824e360473780c116d23c02036c32d00da04dc1a240f9882e06a428984d5132217a4372830d131e02a40b8813703e626241b980f91af602520f9c513004a0e820d4c2f3035213544af41a984ee06a418681db176209d44c380eb05f6317c15e898e83530bec4c881f312e20c7c4c7898702b206a44c441f392e211544c34003853e000a00cc0191ded071622a8a7282ff010c0d7404589d20dcc3558044807f09b40e282b502fe00fa0d7c6ab035d02ae1af80aa83cf268c09b83091949075605481691aa504b64d689871576166c096818792c600f44d3412d930e04b41eb893c825b261c2cd8963135a261c44286150daa0a4c3fb87090752090c122893d12e62544111812c822b140c35186f70b4e3c92078c69501e1030e336868d063e0ba413282bd020a030c178822516a2075408a87710fa6061c1a08f29017215ec1b640418d46010472941df86d602aa0eac265063e0ba477981f282b714041b7815a834b090c00d415f8152290a008c01102bd065e0088e6881e7004412a406b8022098a02dc01105b1015600882c880a70044163405180220ae2027c01107ed010e0088298808300440f3403f80220a5a016c011051d0066008827a802f004413c401380d600463d98051009e05b400880191069004600980171056013c008805309aa35c413087fb048a0ffa009c051002603cc1f24017802e00662728810802f20d4009803f002204cc027805102da069436a801700aa2aec00c8361032200b4610403f9bb201046ad8197007e010c1188051002603cc40287fb10221ffc075823f00b50106028801301e6013c0b68011008216045d882db1ae20642020c051002603cc2ed80430082014c166826d056a19240ea82db0dc10756027805102da0644028804f00a601547b5847d037f0c341714197809e014c0f08257008600fc303823a82f717cc786416b935a26ac4a881df134d05764aa89c3138a077c4df415b970a372c0df86a70c161cd4582817b00fa1144253837482af09644f5801a8277138c4d8412d9c6604b4040c2ed063e27144e1868d1b5e1fc43f787f70eba355c3848081127e135421889650686099433882851a2104b609781d5133a266c34685f119f20c4c0e8896109aa24ea090c601027d035e195895480f705a4179403180f600c2062c0d712b625bc0628984820f0964122801a8157096400d4081863e02aa03ecdd10101006e03e8cbf003605c2064c39f06f9006e00d80c881db00741a9845e8037006c62e812101da32840a78d7317f503b600d80dd18b9006e00d8b77018206f45fd823902c2317200dc16117f6006c6b940c980fa32fa05ec3ed0b5501f60b3815702ba05140ad8cf119422fec0b3878101b21ebc01a401b824e33bc08d8c7f025233f40908c5d00ca031c03e8cfb0a5a33fc22e8469025a094413f873119be1cac00d407d80ca046c0948121024e041c0638cfd18ba11741c480bd19de31fc0258cdf00361014394401b85ca03b413b8cf11aee081c00d404b81a60adc13f872c8047143c1d04015884a1daa007c491045e0036006800f0b12082a006c00d085e14dc01180430026005c020800d0d3e003c2c48015094a388402e854f056a09b4752802d885e177473e80a7044e3b0a011c00f1c6610bc006858d052a14dc252805f01923b0c301860702d6012a006c00f0b1616342c4842f02d61774063807d001a0e64016828700d60a3c08d8289164a008c71183ce805b003c028807d001a3b0c063842f005a39f203ec0c7002a093c0cb400d8d3e003c2c5858d001a0a040288e6e801b003c31180c70d3e162c2c6842f02d638cc00a86510d0e1adc35c82ad01ee04ec035825702360814169800d00fa159c2338ed11e6d04ee02080430511003e21785dd1df60fbc1ea83cf001e015400b836103ea1a04714400f885e0fbc1ea8e331df6003c1a382ad0d3e03242ee862d0c0e16dc6ef81ff0ca2094c12b8e2f1d9a30b409d42539df610bc1f783d50192003c12982871b021b1a0ffc6bf053a1b020fac05100a601540ff400f9df610bc1f783d50bba0f3c29b84af095a07d402980170a9e07fc00741f59df610bc29b84af095a07d41f783d50bba0f3c06482870382391c1b0801d1bf10b5622e849e858b129400f428d861a285c197412d825a09420f8c245127102ae17580ab048a396457f41e9950e10bc7618685041639f431a86011c460e6c00e859500c235c209fc5db0daa2a1c50b8ec30d0a089c105405980b2277206bc95b04862772065c137075e32c202cc9b709f2270a025c0150d3e012c31a84711e5a163435b86bd05aa0a340f8832d04da016409f87c703d20b8c06b831880b309b434f8687058a016414682b4814713dc06584f70146)) (q (ReplayFast.packedGroup 6 0x139a05ec1390d3e0d741b084df08261a0418c80e501e502e60148e75009e02e205dc44d000102e66828162816f07bc6e08360816b0cf400040b393b6080c4b540b187a208ba053c063014d02be0068abb1d820f2c09b8090814f31d40b0814b180e38bc6574091810e11745e8814f187d018e22e8f16805b0eac22c80910059012e3568446802b00547068015011a0f5c05340158bce1b941eb86df0c92023455d86d505b60b7400a81bd1e4e38b473981e900c6018402f8c1b060a02c429a84b708ee11ec6e083611cfa083a00ac08d0281003604989870bce1b9404680150622023400a8093130e179c36f86491c661b540068123015e079a006c08d0126261c71989a3098e0bcc00a8309026e179c3728abb0daa0f9461f80291cea175c0b081e717be06f41008207009e304c006801b1932046c059859904fe31ec6598a5512d615f402540b18a6e02aa057c963057a26b2055c2f301520e82053c3c907c9026e1db809b0116029c0558ee107c902ae04683c917cd029e0468bb30116138c1db8d69157605c473a8365005213741df8bd118061cfc29682a7180e047c5e9838508d20f7a04dc4e3127902667278e7f01323b8c31a806300c21252046c09b011a1a1c36f85db0b3613444c6409b811a1a1c36f85db13850236046809389c6024a046c59b09aa07c434386df0bb61f741858137003616441348e6f1c1901d60ae816e8097042c025406d8dae0232026c35b03a5012651f806c806302140184047830205fa01cc3b1138500ce49b812f127d00a60308ba88023175c34f82f480030004008809b1995004600080ad1722004461180b5015e02cc68d8bff19e200a429680330072374c0774039854a04340fb81a08067189411583c7055100a600080470176347c0538c83015631a406981091a42106c01987390f06145416a4011972206f40558162800302ac11482470176347c05580a719062e44008841b08d634540148001009a02ac63483fb060e02c2014c0bb1a3e029c641846b1a2a106c2328389070a02da000c0ab18d2029c6418109002202f461184650176106c05c80491a06012c6718d1f08d63454014803917220bcc296815102c6031c5b38e2f03c617ac0fc801b06f234740db80010b561c4c67580ed1cfa06ec772404981563db40b140118176347c0538c83015631a40698011017a1e42008c0bb1a3e029c64180ab18d2034c084804907120e141c680751a36344c69182290022340c07e87370e621d8439580bf0f6a0b9424e82be817f10340b140b7816e346a05ec0bb1a3e02ac22e8c68817702e409480ab1ae6058a026c1bd009902e611480ab81562ffc05c814f194d02ae05580f70fba029205cc0dd015502de05e8d128157332c05b80d91676309c681829b00f204cc0f681e3015502de6658145194d026e05b809b17fd02c60a48ca6814f02c405380dd01be35340b140b19b360542055c33f0035014e0f58052814f366c05382fd08b5026e5c880bb017202c468d8cf118460a8c3a185eb078e07dc1088209017d01d61c083851a2a0d3468940078ba619b4175831f03a217dc2b98dcd1aa2136c08987ef06961e9c6ab8ab90a9a2bfc168809b030a01d41338006801b10bc00684991d85028626689b080ff00546ec807f1355005603f80151355024e26889a2802b0054248809303aa2692049c28d0922268c55d8f1109a2261c09f81e9085e082c7248e7d035a024a00ac4910142268c27784fb134a3cf400a8992814326c403f8d891355023e0ed820d0ace0c5c0cc407f851a086c050808f019618542f08685015601961368bbf064a01fc5f4855900ca289470182af0ede0ac2065cad3030e250a050c08f134e028430a8bbf015502862f0867f043638cc1a7408f811e26c43e280a0818b04541628176811f268c06280cb0ae215bc04785c701b61fcc3d280e9130e179c49e824502f6264c4d483ab083e2e14116819d134203c44a840e98be210446d5893c81b713bc06d40cb89de171c06587bf1a8e37bc06dcb7912a201fc4d440cb8be2254c30d8f15130e179c1af8245140a03261d5822c811f023c4d640c58be2171c4d180c5135a1a34336857909021ea44a785410f861f043df877f0f32351c2a68d5f1dea0e1408b849f0f2e1d0406481b30be2171c2a285390da204b415e83a70f7205f40c3818a81930c2c1358182818b151430a86d50cfe38cc10d80db0902185400d85911cfe39bc65c40a18c2a02aa047c4ef0b8e17c40d885791b1e1fcc3d285210c3100be040802f15d1020627782f280db1a8c0048a42802b176c483865303922aec00a815b1625014e30a8106802f0f5c1db8e33002e0edc02984cd0259014e30a808112ed00ee18f8980802f13547198017051a0ebc0298217130a0bb441b89c913be25bc4c2803b13b1014e1d7813700a6261200bc01707ae261200bc33100da2d6c16781370c2a38cc5438abb0ca2005c288805302e639842418e9e80a70b3c1968ea11955005e30a82771c66028454386511576285c16781370d52031405180e301d2032c19680c9002e306c6c08ea1039d005e07486a905660ac408081a3034e014c00b845903fa023c04940c9860a3a7470d816d0562032429a40cb83b205cc6e283c1072a09bc00b40c596b60b3c09b82770d52031412f81731b8a398407183950749) (q (ReplayFast.packedGroup 6 0x25cc4458326802f003c08286ad002e00544bb4017801e1ab417d8377002a24fc18684b112a9005613b80010041003e000807a801b00040b8888b155626c40758f3b188d00160028977001a0c3402a400d938a00040068323137e01ec1bb82bd127e1e8c0aa400d80020bcc0068af115ee0af40078015142206243d18af3042a066c00080a902d205c403a8cb6802b0034578800f0bb609b400086d5061a076c171816902e202a417d808f199208640b7400f95ee2bd401e8a11061a005c18e400d85be36240164005938a001400089c900f60412002c005000201ec4e1844f0152035a002c0010d4a057a000c001000a176c51f8603027e01b4046849101263b747888235001a26243248b17148600cc5498a49092e03ac15e800f0872222c0c8400f9766003c2958c62800b00cc4e180010f8a00dc2f486e51576000401a84d5026e00a401980150a06007c0188537176600147428e9d03f900c62968e0d040206944aa40159576000401a803709aa04dc01989a300522b74018858f07ca0014742812903fa02bc00a4037806a023400e4035800200cc146802d8f8a077a014c001018a00fa00ec31101690006000800c802b018c1e98d2c80031334000859b002a04ec54b4015800200742ed802d0052166c55d8e63002a1b5449f804d0132268c4df89771316022c02e835900be0f7200ec001005a00a400a8abb1392270c73181531346166c13b801d1286010438589fc803b398c0a98245003639c429b8493009e1d444df4001805a00a44d1832300020c4400e8060805b268c7198f1e8053105c2f4828d002a2aec01b8a17005a082c127813f024208041968e7d0c6a0e6c24d89fb005200d201bc28d09aa2aec0168615006d005655d808d002a17a41468f25005a18542178037812601a200ac061006e14b40468e33142e0054188403793460164033802d051a023401889a3006e007600e8014806f0234727801d197100b6046803f005a00dc030402d934600b452e81c513b501a645a8a8f152e292445c8a6701862a4a033c42f00c3024c4c5405f870e300a02ec4d100be01742fb89c080bf08f411f86330c0e255202ec1d10769016e18f895c803b00140948bb31cea0a3455d80a706c200746e08725012101660498e330815015e0ba8cc680ab0bec000405199aa00ac7a5404f8b36263c26889c4804f009c4e2404184ee0c0a01fc08d029900c66bd8bb30a65008e03a89c08027184c018400384d61b6401180030c4a18a401f82e3045203640ca400380463624001805b0676004c0664023819e360402b8232802710dc21a804e800709ac3438041000610a421b80cf00b6008c179400384d6000c02d86d90d560904028801314ca0bcc2118022807f09ac068805903c1000e343805500be019c13586870db2284c17184b100ba018402786ab000608cc01f81b904fa072c7368eef14110186135806700be01ac02eca1305420464119405b80ba2a24135805d043e04ac11081c300b50176092805d00b609ac07f8061024a01a41ce804f067501ae027848480d30164035405d8d3e1b6402e4059838e0c02027c2c10586004a01bc01705ad00ce266800c804f13344d6402181020754179400f824e003a008c033048a00e2002c00f1cde39d4014816d009e001449380110042009a016c0a115e9009e0678e7509be2aec0498305130e04f40598a4d057a0592010c011000a05b40678e75005239bc1cc863508e20a2c55d85948023249c002816d1cea00a4027800f1cde0594008801b02c609cc19981d68023006c06780c1015a0ce422281b7021e0044000831506320b3c13681eb05c2008415580e1072e009c61f816117bd009e01b817101aa01c407d87310e5e1cec3818131010e14ac25e838a804300b439187270e421d5c38d8021029e052c5e84021836e00dc61f8c1317be326c0888027043a0084207824a805b00b46098bdf19360874037402d80e200b40a38c0f06ae0272016cbc315062fba008c82d057a2002002c16d1cea00a40278171001e004434c83c3124e001429586f7065208ba002c1710786033c17786c70d0200b4281800502ee04da016ce5115ba3d82008c16d019e030473a8029009e05c40078e6f0d3e004436a867f1c66056417a86c3049214ac76e837b029a024c1fa8325176201dc16d808907e100464938e6f002200a40b68e75009e08bc34f80cf005a04e434085e301ca2fa40cb402d819e00a473a80b717d206643308319017500460b680cf018239d4014804f001e05c473a8005071614c425280a309fe02c2002c06904da1b6434f81711cea14ac32b8005002208bc2788459090d00462d68355045d003e016809b02da033c0608e750052013c1668e6f001e004422586d50db216cc2de86d706c610ac20180a31715003e0b8838b011201a43a4838b001e14c414884a5066a0162044c3c306f63c942988e450112028a016c171013605b40678e750052013c1668e6f124e02e426f802d00d30c542158068805b0f4427884df04da2e4c1718319005a11642f586610a220eb41aa85551b4a06d205cc1710a5613a4007869f02ce08bc33f83c306f6053403f8abb01261afc1738bbf065e15bc1d18283099a1de4548409b80520b340b680cf1cea013c05c81371b822fa405e83d1026e059c05f831900fe026c20540bf87a2) (ReplayFast.packedGroup 5 0x52808d0006002c000800f02e200140068013000e0cf41888c8d00220e4a003c00900260034001800b000e006c5df8370800f000400480a900060bcc003802b13b5004e005800304b20064006c005000207ea002c0050013002c00e805900fd00160008171001e000c054800513b601444e64005800202a40058005000e0072002c005000202a4005874302e2003c36a8cd502de114c0048613054a28ec04b40098006000400f8053005d001e002800300161bf400640038002000c01086ad001229da001c00100f600041798017004e3354000802100061a3400b8027000a176c00586d5059605bc277811d09e60ff44b2893f1036205c17f832112aa004c00a813712ee32540d78023008e010c003818f033d0056005893f061603246a2898a80070004014816900060ebc5ce400380421ab400a80270016000401086ad0052005c01882ff02d200940b783fd005a1b54343826b0616000c6a2843b05ee08dc4c8403180162522016c01700421ab40008373001e0092014c0011ea1009e01086ad00020022012c00100123352010c491004d007e005815680332efc00e400b882e002a00bc00102e1002e005800109aa005c4b582fb02e2003c00c825d00ad006626a800f000205c400b89cd0152002c186813708fe09741f38c90802f1354002800f000205c400582f306d2012a005c00b0ca23042005c00b082e000426a80a9013e000426a84170152002c1a886a30fae01240b882f3061a2c5c0558f57004a00e41dc400b8016114400b86d50041005e26a80010016114417980a90d56040c07180e7026e136403f400b89aa03d42f48017003e0064792800102e2002c0e74019802e007c26a80f5065a00040b885e90dca00a400c8181040e0642014c00102e2143c0b78094804319fc34e8178803f076c0df40178bd204dc5f48da9026a0c3403c81dd04260704138401592de00144ef400d84b2112400d400b8016016c4b7400b800a00ec4ef400580020bcc00286710d5a09dc00086d5015205c415e807b0016305c60d86a50656290c0068aab00e61104221860f0dfe179c1d58083063606342038d7f039a0d9c3ba87730f32355c348833712ea25fc03e814312f9002e000807b02e2002a006c00102e202a460b8c1b15563624247844100e5002e15e8cc2800b00040b880050d5a09dc50e800f1986001400786ad04ee0032002c6ad002a003c08280170f1e0af4356800105f207ac13b86d5003e255400285e10d0a008460b8c1b1c0601941928bbf1b42002c30381e5010a01140ea4021800205c4661401f800205c413b83111982))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20678 : (runProg 6 (evenMask 217) (s20678,get4 s20678 0) p20678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20678 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4057 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1116,Z5134,Z1116,Z1116⟩,⟨Z2026,(R (R Z6855 u64 64) u128 128),Z2026,Z2026⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z5661,Z1305,Z1305⟩,⟨Z2230,(R (R Z7247 u64 64) u128 128),Z2230,Z2230⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z529 91),(R Z4642 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u32 Z1515 32),Z5843,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2432,(R (R Z7687 u64 64) u128 128),Z2432,Z2432⟩,Z3325⟩,⟨⟨Z859,(R (R Z4976 u15 15) u79 79),Z859,Z859⟩,⟨(R u4 Z1827 4),(R (R Z6532 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2693,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5204,Z1146,Z1146⟩,⟨Z2061,(R (R Z6991 u64 64) u128 128),Z2061,Z2061⟩,Z2891⟩,⟨⟨Z317,Z4400,Z317,Z317⟩,⟨(R u91 Z1373 91),Z5693,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2267,(R (R Z7342 u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z583 68),Z4702,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1562 32),Z6102,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2465 46),(R (R Z7767 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3384⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1864 68),Z6634,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2732 53),Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4134,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1186,Z5309,Z1186,Z1186⟩,⟨Z2081,Z7070,Z2081,Z2081⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z365 68),Z4498,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1422 91),(R Z5756 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2349 46),Z7434,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u14 Z654 14),(R (R Z4914 u15 15) u79 79),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6234,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7852 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3495⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,(R u117 Z2751 117),Z3827⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4209,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1234 u96 96),Z5406,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u46 Z2154 46),Z7120,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),(R Z4570 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1496,Z5808,Z1496,Z1496⟩,⟨(R u46 Z2365 46),(R (R Z7521 u64 64) u128 128),(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4941 u15 15) u79 79),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R Z1762 u106 106),Z6366,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2623,Z3586⟩,⟨⟨(R u117 Z1064 117),Z5057,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6781,Z1984,Z1984⟩,(R u117 Z2784 117),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4074 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z5163,Z1122,Z1122⟩,⟨Z2030,(R (R Z6882 u64 64) u128 128),Z2030,Z2030⟩,(R u117 Z2843 117)⟩,⟨⟨Z225,Z4290,Z225,Z225⟩,⟨Z1319,(R Z5670 u106 106),Z1319,Z1319⟩,⟨Z2237,Z7295,Z2237,Z2237⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z548 4),Z4670,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1531,Z5860,Z1531,Z1531⟩,⟨(R Z2448 u109 109),(R (R Z7711 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3339⟩,⟨⟨Z882,(R (R Z4993 u15 15) u79 79),Z882,Z882⟩,⟨(R u4 Z1836 4),Z6550,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2703,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4106 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,(R Z5248 u106 106),Z1160,Z1160⟩,⟨Z2066,(R (R Z7021 u64 64) u128 128),Z2066,Z2066⟩,Z2901⟩,⟨⟨Z330,Z4414,Z330,Z330⟩,⟨(R u91 Z1381 91),Z5704,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z7367,Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z590 68),Z4714,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1594,Z6130,Z1594,Z1594⟩,⟨Z2485,Z7806,Z2485,Z2485⟩,Z3412⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1885 53),Z6654,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2738 117),Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4158 u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1202 32),(R Z5355 u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),Z7079,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z372 68),(R Z4514 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1430 91),(R (R Z5766 u106 106) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2353 46),Z7450,(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u14 Z658 14),(R (R Z4920 u15 15) u79 79),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u1 Z1663 1),Z6270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2579,Z3505⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6736,Z1957,Z1957⟩,(R u53 Z2755 53),Z3833⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4214 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5525,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2196,(R (R Z7136 u64 64) u128 128),Z2196,Z2196⟩,Z2946⟩,⟨⟨Z436,(R Z4582 u106 106),Z436,Z436⟩,⟨(R u32 Z1501 32),(R Z5819 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2401,Z7576,Z2401,Z2401⟩,(R Z3232 u64 64)⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4948 u15 15) u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1782,Z6412,Z1782,Z1782⟩,Z2660,Z3594⟩,⟨⟨Z1070,(R Z5065 u109 109),Z1070,Z1070⟩,⟨Z2005,Z6796,Z2005,Z2005⟩,(R u117 Z2788 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R Z5171 u109 109),Z1126,Z1126⟩,⟨Z2044,(R (R Z6916 u64 64) u128 128),Z2044,Z2044⟩,(R u117 Z2847 117)⟩,⟨⟨Z270,Z4302,Z270,Z270⟩,⟨Z1331,(R Z5683 u109 109),Z1331,Z1331⟩,⟨Z2241,Z7302,Z2241,Z2241⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z560 4),Z4682,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5970,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z7740 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3353⟩,⟨⟨Z901,(R (R Z5001 u15 15) u79 79),Z901,Z901⟩,⟨(R u68 Z1851 68),(R (R Z6568 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2714,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4112 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1176,(R Z5260 u109 109),Z1176,Z1176⟩,⟨Z2071,(R (R Z7036 u64 64) u128 128),Z2071,Z2071⟩,Z2908⟩,⟨⟨(R u4 Z339 4),(R Z4474 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1389 91),Z5723,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2289 u106 106),(R (R Z7396 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z625 u15 15),Z4730,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u32 Z1608 32),Z6162,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7821,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3424⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R (R Z6672 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2742 117),Z3787⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4174,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1218,(R Z5373 u106 106),Z1218,Z1218⟩,⟨(R u121 Z2125 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z379 68),Z4532,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1469,(R Z5773 u106 106),Z1469,Z1469⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z7478 u64 64) u128 128),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u65 Z1694 65),(R (R Z6292 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2601,Z3534⟩,⟨⟨(R u53 Z1032 53),(R (R Z5041 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1972 u110 110),(R (R Z6747 u64 64) u128 128),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2759 53),Z3854⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4234,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5559 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2212,(R (R Z7151 u64 64) u128 128),Z2212,Z2212⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4610,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1505,(R Z5827 u109 109),Z1505,Z1505⟩,⟨Z2406,(R (R Z7651 u64 64) u128 128),Z2406,Z2406⟩,Z3237⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4967 u15 15) u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1813,Z6456,Z1813,Z1813⟩,Z2667,Z3614⟩,⟨⟨Z1098,Z5081,Z1098,Z1098⟩,⟨Z2010,Z6818,Z2010,Z2010⟩,(R u53 Z2808 53),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4090 u15 15) u79 79) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1130,Z5183,Z1130,Z1130⟩,⟨Z2055,Z6965,Z2055,Z2055⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z280 u78 78),Z4310,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1338,Z5687,Z1338,Z1338⟩,⟨Z2248,(R (R Z7319 u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z574 68),Z4690,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6077,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2458 46),Z7756,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3372⟩,⟨⟨Z914,(R (R Z5005 u15 15) u79 79),Z914,Z914⟩,⟨(R u68 Z1859 68),(R (R Z6600 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2718,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4118 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1180,Z5283,Z1180,Z1180⟩,⟨Z2077,Z7059,Z2077,Z2077⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z351 4),(R Z4483 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1393 91),Z5736,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2293,(R (R Z7410 u64 64) u128 128),Z2293,Z2293⟩,Z3093⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4909 u15 15) u79 79),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1617 32),Z6214,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7836 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨(R u68 Z999 68),(R (R Z5026 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R (R Z6688 u64 64) u128 128),Z1928,Z1928⟩,(R u117 Z2747 117),Z3803⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4186,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1230 u96 96),Z5387,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,Z7115,Z2145,Z2145⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z418 65),(R Z4554 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z5794 u109 109),Z1475,Z1475⟩,⟨(R u46 (R u14 Z2361 14) 46),Z7502,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u14 Z666 14),(R (R Z4933 u15 15) u79 79),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1729,(R (R Z6346 u64 64) u128 128),Z1729,Z1729⟩,Z2608,Z3563⟩,⟨⟨(R u117 Z1053 117),(R (R Z5050 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1976 u110 110),Z6768,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2780 117),Z3861⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4248,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1296,Z5579,Z1296,Z1296⟩,⟨Z2221,(R (R Z7172 u64 64) u128 128),Z2221,Z2221⟩,(R u57 Z2954 57)⟩,⟨⟨Z493,(R Z4628 u109 109),Z493,Z493⟩,⟨(R u32 Z1511 32),(R Z5837 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,(R (R Z7672 u64 64) u128 128),Z2413,Z2413⟩,(R Z3259 u128 128)⟩,⟨⟨Z811,(R (R Z4972 u15 15) u79 79),Z811,Z811⟩,⟨Z1817,Z6494,Z1817,Z1817⟩,Z2677,Z3619⟩,⟨⟨Z1108,Z5109,Z1108,Z1108⟩,⟨Z2014,Z6827,Z2014,Z2014⟩,(R u53 Z2819 53),(R (R Z4050 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4058 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1117,Z5137,Z1117,Z1117⟩,⟨Z2027,(R (R Z6862 u64 64) u128 128),Z2027,Z2027⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z214 65),(R Z4274 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,(R (R Z5664 u106 106) u109 109),Z1310,Z1310⟩,⟨Z2233,(R (R Z7256 u64 64) u128 128),Z2233,Z2233⟩,(R u121 Z2976 121)⟩,⟨⟨(R u91 Z535 91),(R Z4644 u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z5845,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2433,(R (R Z7696 u64 64) u128 128),Z2433,Z2433⟩,Z3327⟩,⟨⟨Z864,(R (R Z4977 u15 15) u79 79),Z864,Z864⟩,⟨(R u4 Z1828 4),Z6538,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2694,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4098 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,Z5223,Z1151,Z1151⟩,⟨Z2062,(R (R Z7000 u64 64) u128 128),Z2062,Z2062⟩,Z2892⟩,⟨⟨Z323,Z4404,Z323,Z323⟩,⟨(R u91 Z1374 91),Z5695,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2268,Z7350,Z2268,Z2268⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z586 68),Z4704,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,Z6106,Z1568,Z1568⟩,⟨(R u46 Z2467 46),(R (R Z7768 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3385⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z5013 u15 15) u79 79) u106 106) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1871,Z6642,Z1871,Z1871⟩,(R u53 Z2735 53),Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4136,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),Z5312,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2082,Z7072,Z2082,Z2082⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z366 68),Z4502,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1423 91),(R Z5758 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2350 46),(R (R Z7443 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u14 Z655 14),(R (R Z4915 u15 15) u79 79),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6246,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u121 (R u117 Z2551 117) 121),Z3498⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5032 u15 15) u79 79) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1939 46),(R (R Z6730 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2752 117),Z3828⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4210,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨Z2160,Z7123,Z2160,Z2160⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),(R Z4574 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1498,Z5809,Z1498,Z1498⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z7530 u64 64) u128 128),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R Z1763 u106 106),Z6377,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2634,Z3589⟩,⟨⟨(R u117 Z1065 117),Z5061,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6782,Z1986,Z1986⟩,(R u117 Z2785 117),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4078 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R Z5165 u109 109),Z1123,Z1123⟩,⟨Z2033,(R (R Z6883 u64 64) u128 128),Z2033,Z2033⟩,(R u117 Z2844 117)⟩,⟨⟨(R u14 Z248 14),Z4291,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1325,Z5673,Z1325,Z1325⟩,⟨Z2238,Z7296,Z2238,Z2238⟩,Z2999⟩,⟨⟨(R u4 Z554 4),Z4674,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1533,Z5866,Z1533,Z1533⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7717 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3341⟩,⟨⟨Z885,(R (R (R Z4994 u15 15) u79 79) u109 109),Z885,Z885⟩,⟨(R u4 Z1837 4),Z6560,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2709,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4108 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,(R Z5250 u109 109),Z1161,Z1161⟩,⟨Z2067,(R (R Z7026 u64 64) u128 128),Z2067,Z2067⟩,Z2904⟩,⟨⟨(R Z332 u79 79),Z4416,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1384 91),Z5707,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2278,(R (R Z7369 u64 64) u128 128),Z2278,Z2278⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z592 68),Z4718,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1597 91),Z6142,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2487,(R (R Z7807 u64 64) u128 128),Z2487,Z2487⟩,Z3413⟩,⟨⟨Z966,(R (R (R Z5017 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨(R u117 Z1900 117),Z6662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2739 117),Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4162,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1205,Z5356,Z1205,Z1205⟩,⟨(R u57 Z2100 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z373 68),Z4520,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1436,(R Z5768 u106 106),Z1436,Z1436⟩,⟨(R u46 Z2354 46),(R (R Z7452 u64 64) u128 128),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3105⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4923 u15 15) u79 79),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u1 Z1672 1),Z6274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2581,Z3527⟩,⟨⟨(R u68 Z1016 68),(R (R Z5038 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,Z6738,Z1963,Z1963⟩,(R u53 Z2756 53),Z3835⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4220,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),Z5526,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R (R Z7144 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z2947 57)⟩,⟨⟨(R u14 Z459 14),(R Z4586 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1502 32),(R Z5821 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2402,(R (R Z7596 u64 64) u128 128),Z2402,Z2402⟩,(R Z3233 u64 64)⟩,⟨⟨(R u32 Z778 32),(R (R Z4949 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1787,Z6425,Z1787,Z1787⟩,Z2661,Z3595⟩,⟨⟨Z1076,Z5072,Z1076,Z1076⟩,⟨Z2007,Z6800,Z2007,Z2007⟩,(R u117 Z2789 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4086 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,Z5176,Z1127,Z1127⟩,⟨Z2047,(R (R Z6931 u64 64) u128 128),Z2047,Z2047⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z275 u78 78),Z4303,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1334,(R Z5684 u109 109),Z1334,Z1334⟩,⟨Z2242,Z7304,Z2242,Z2242⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z563 4),Z4683,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1548 u96 96),Z6022,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2454,(R (R Z7747 u64 64) u128 128),Z2454,Z2454⟩,Z3355⟩,⟨⟨Z908,(R (R (R Z5002 u15 15) u79 79) u106 106),Z908,Z908⟩,⟨(R u68 Z1853 68),Z6570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2715,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4114 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1177,Z5265,Z1177,Z1177⟩,⟨Z2072,(R (R Z7052 u64 64) u128 128),Z2072,Z2072⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z340 4),Z4478,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1390 91),(R Z5726 u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2290 u106 106),(R (R Z7397 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4732,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1611 32),(R (R Z6166 u64 64) u128 128),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7822 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3425⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5021 u15 15) u79 79) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6678,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2743 117),Z3789⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4178,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1221,(R Z5375 u106 106),Z1221,Z1221⟩,⟨(R (R Z2131 u106 106) u109 109),Z7107,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z389 1),Z4538,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,(R Z5776 u106 106),Z1470,Z1470⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z7482 u64 64) u128 128),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u14 Z663 14),(R (R Z4928 u15 15) u79 79),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),Z6322,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2602,Z3536⟩,⟨⟨(R u53 Z1038 53),(R (R Z5042 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,(R (R Z6763 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2760 53),Z3858⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4238,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R Z5562 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,(R (R Z7162 u64 64) u128 128),Z2216,Z2216⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z490 u106 106),Z4613,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u14 Z1506 14),(R Z5831 u109 109),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2407,Z7658,Z2407,Z2407⟩,Z3254⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1814,Z6470,Z1814,Z1814⟩,Z2668,Z3615⟩,⟨⟨Z1100,Z5084,Z1100,Z1100⟩,⟨Z2011,Z6819,Z2011,Z2011⟩,(R u53 Z2809 53),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4091 u15 15) u79 79) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1132,Z5185,Z1132,Z1132⟩,⟨Z2056,(R (R Z6970 u64 64) u128 128),Z2056,Z2056⟩,(R Z2881 u64 64)⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨Z1339,Z5689,Z1339,Z1339⟩,⟨Z2254,(R (R Z7331 u64 64) u128 128),Z2254,Z2254⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z577 68),Z4692,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,Z6078,Z1553,Z1553⟩,⟨Z2459,(R (R Z7758 u64 64) u128 128),Z2459,Z2459⟩,Z3373⟩,⟨⟨Z916,(R (R Z5008 u15 15) u79 79),Z916,Z916⟩,⟨(R u68 Z1860 68),(R (R Z6626 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2726 53),Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4120 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z5288 u109 109),Z1181,Z1181⟩,⟨Z2078,Z7062,Z2078,Z2078⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z352 4),Z4486,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z5752,Z1394,Z1394⟩,⟨(R Z2294 u106 106),(R (R Z7422 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3094⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4910 u15 15) u79 79),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1618 32),Z6222,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7841 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3443⟩,⟨⟨(R u68 Z1002 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u46 Z1929 46),(R (R Z6708 u64 64) u128 128),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u117 Z2748 117),Z3806⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4190,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1231,(R Z5390 u109 109),Z1231,Z1231⟩,⟨(R u46 Z2147 46),Z7116,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4558 u106 106) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1476,Z5798,Z1476,Z1476⟩,⟨(R u46 Z2362 46),Z7503,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3158⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z4936 u15 15) u79 79),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1734,(R (R Z6348 u64 64) u128 128),Z1734,Z1734⟩,Z2609,Z3564⟩,⟨⟨(R u117 Z1058 117),(R (R Z5051 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6769,Z1977,Z1977⟩,(R u117 Z2781 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4250,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,Z5586,Z1299,Z1299⟩,⟨Z2222,(R (R Z7187 u64 64) u128 128),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4630 u109 109),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5838,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2415,(R (R Z7677 u64 64) u128 128),Z2415,Z2415⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z4973 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6509,Z1818,Z1818⟩,Z2680,Z3620⟩,⟨⟨Z1110,Z5113,Z1110,Z1110⟩,⟨Z2021,(R (R Z6828 u64 64) u128 128),Z2021,Z2021⟩,(R u53 Z2820 53),(R (R Z4052 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4060 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1118,(R Z5138 u106 106),Z1118,Z1118⟩,⟨Z2028,(R (R Z6873 u64 64) u128 128),Z2028,Z2028⟩,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z218 65),(R Z4275 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,(R Z5665 u106 106),Z1311,Z1311⟩,⟨Z2235,(R (R Z7282 u64 64) u128 128),Z2235,Z2235⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z541 u79 79),(R Z4646 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u14 Z1517 14),Z5852,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2435,(R (R Z7704 u64 64) u128 128),Z2435,Z2435⟩,Z3331⟩,⟨⟨Z871,(R (R Z4978 u15 15) u79 79),Z871,Z871⟩,⟨(R u4 Z1833 4),Z6544,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2697,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4100 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,Z5233,Z1153,Z1153⟩,⟨Z2064,(R (R Z7008 u64 64) u128 128),Z2064,Z2064⟩,Z2895⟩,⟨⟨(R Z328 u79 79),Z4406,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1375 91),Z5697,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2274,(R (R Z7352 u64 64) u128 128),Z2274,Z2274⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1590 91),Z6110,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2469 46),(R (R Z7775 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3386⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1874 53),(R (R Z6650 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2736 53),Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),Z5334,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2086 57),Z7076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z367 68),Z4506,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1424 91),(R (R Z5761 u106 106) u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2351 46),Z7447,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3102⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z4917 u15 15) u79 79),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6250,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2560,Z3501⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5033 u15 15) u79 79) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1942 46),Z6732,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2753,Z3829⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4211,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z5417,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z7126,Z2189,Z2189⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z430 65),(R Z4578 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1499,Z5816,Z1499,Z1499⟩,⟨(R u46 (R u14 Z2367 14) 46),Z7540,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R (R Z4944 u15 15) u79 79) u109 109),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R Z1764 u106 106),(R (R Z6398 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2635,Z3591⟩,⟨⟨(R u117 Z1067 117),Z5062,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1995,Z6783,Z1995,Z1995⟩,(R u117 Z2786 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4080 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,(R Z5168 u109 109),Z1124,Z1124⟩,⟨Z2038,Z6889,Z2038,Z2038⟩,(R u117 Z2845 117)⟩,⟨⟨Z251,Z4294,Z251,Z251⟩,⟨Z1326,(R Z5680 u109 109),Z1326,Z1326⟩,⟨Z2239,Z7297,Z2239,Z2239⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z555 4),Z4676,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1535,Z5958,Z1535,Z1535⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z7726 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,Z3351⟩,⟨⟨Z887,(R (R Z4998 u15 15) u79 79),Z887,Z887⟩,⟨(R u4 Z1838 4),Z6564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2710,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4109 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,Z5254,Z1163,Z1163⟩,⟨Z2068,(R (R Z7030 u64 64) u128 128),Z2068,Z2068⟩,(R Z2906 u128 128)⟩,⟨⟨Z334,Z4418,Z334,Z334⟩,⟨(R u91 Z1387 91),(R Z5715 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2285,(R (R Z7387 u64 64) u128 128),Z2285,Z2285⟩,Z3052⟩,⟨⟨Z599,Z4722,Z599,Z599⟩,⟨(R (R Z1603 u79 79) u96 96),Z6145,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2489,(R (R Z7811 u64 64) u128 128),Z2489,Z2489⟩,Z3417⟩,⟨⟨Z970,(R (R (R Z5018 u15 15) u79 79) u106 106),Z970,Z970⟩,⟨(R u117 Z1903 117),Z6666,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2740 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4166,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1211,Z5359,Z1211,Z1211⟩,⟨(R u57 Z2102 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z377 68),(R Z4522 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1446 u96 96),(R Z5770 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R Z7460 u64 64) u128 128),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u14 Z660 14),(R (R Z4925 u15 15) u79 79),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1689 65),Z6286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,Z3530⟩,⟨⟨Z1023,(R (R Z5039 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1966,Z6742,Z1966,Z1966⟩,(R u53 Z2757 53),Z3837⟩⟩,⟨⟨⟨Z175,(R Z4222 u109 109),Z175,Z175⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5531,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2207,Z7146,Z2207,Z2207⟩,(R u57 Z2948 57)⟩,⟨⟨Z464,(R Z4590 u109 109),Z464,Z464⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5822 u109 109),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2403,(R (R Z7632 u64 64) u128 128),Z2403,Z2403⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4950 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1802,(R (R Z6448 u64 64) u128 128),Z1802,Z1802⟩,Z2665,Z3596⟩,⟨⟨Z1088,Z5074,Z1088,Z1088⟩,⟨Z2008,(R (R Z6805 u64 64) u128 128),Z2008,Z2008⟩,Z2805,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4088 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,Z5179,Z1128,Z1128⟩,⟨Z2050,(R (R Z6945 u64 64) u128 128),Z2050,Z2050⟩,Z2859⟩,⟨⟨(R Z276 u78 78),Z4306,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1336,(R Z5685 u109 109),Z1336,Z1336⟩,⟨Z2243,(R (R Z7306 u64 64) u128 128),Z2243,Z2243⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z564 4),Z4686,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6026 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2455 46),(R (R Z7753 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3357⟩,⟨⟨Z911,(R (R Z5003 u15 15) u79 79),Z911,Z911⟩,⟨(R u68 Z1854 68),Z6577,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2716,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4116 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1178,(R (R Z5269 u106 106) u109 109),Z1178,Z1178⟩,⟨Z2073,Z7053,Z2073,Z2073⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z341 4),(R Z4481 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1391 91),(R Z5730 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2291 u106 106),Z7399,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4904 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1612 32),(R (R Z6168 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7831 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3427⟩,⟨⟨(R u4 Z986 4),(R (R Z5022 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u109 109),Z6682,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2744 117),Z3794⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4182,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1224,(R Z5378 u106 106),Z1224,Z1224⟩,⟨Z2140,Z7109,Z2140,Z2140⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z398 1),Z4542,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,(R Z5788 u106 106),Z1471,Z1471⟩,⟨(R u46 Z2359 46),(R (R Z7487 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u14 Z664 14),(R (R (R Z4929 u15 15) u79 79) u109 109),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1703 65),Z6326,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2606,Z3540⟩,⟨⟨(R u53 Z1041 53),(R (R Z5044 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1974 u110 110),Z6764,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2762 53),Z3859⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4242,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R (R Z7166 u64 64) u128 128),Z2217,Z2217⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4616,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1507,(R Z5834 u109 109),Z1507,Z1507⟩,⟨Z2409,(R (R Z7659 u64 64) u128 128),Z2409,Z2409⟩,Z3256⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4970 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1815,(R (R Z6490 u64 64) u128 128),Z1815,Z1815⟩,Z2670,Z3616⟩,⟨⟨Z1104,Z5086,Z1104,Z1104⟩,⟨Z2012,Z6821,Z2012,Z2012⟩,(R u53 Z2810 53),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4092 u15 15) u79 79) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,Z5189,Z1135,Z1135⟩,⟨Z2058,Z6980,Z2058,Z2058⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z302 u15 15),(R Z4382 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1368 91),Z5691,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2256,Z7333,Z2256,Z2256⟩,(R u121 Z3028 121)⟩,⟨⟨(R u68 Z580 68),Z4694,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1555 32),(R (R Z6098 u64 64) u128 128),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2461,Z7760,Z2461,Z2461⟩,Z3375⟩,⟨⟨Z917,(R (R Z5009 u15 15) u79 79),Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R Z6628 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2728 53),Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4122,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,(R Z5289 u109 109),Z1182,Z1182⟩,⟨Z2079,Z7065,Z2079,Z2079⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z353 4),Z4490,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1407 32),(R Z5754 u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2299 46),Z7424,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3098⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z4911 u15 15) u79 79) u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1620 32),(R (R Z6230 u64 64) u128 128),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7842 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3489⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5029 u15 15) u79 79) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,(R (R Z6710 u64 64) u128 128),Z1931,Z1931⟩,(R u117 Z2749 117),Z3823⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4198,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1232 u96 96),(R Z5393 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u46 Z2149 46),(R (R Z7117 u64 64) u128 128),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),(R Z4562 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,Z5800,Z1481,Z1481⟩,⟨(R u46 (R u14 Z2363 14) 46),Z7510,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R (R Z4938 u15 15) u79 79),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R Z1760 u106 106),Z6362,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2610,Z3566⟩,⟨⟨(R u117 Z1059 117),(R (R Z5053 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1981,Z6776,Z1981,Z1981⟩,(R u117 Z2782 117),Z3868⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4258,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,(R Z5655 u109 109),Z1300,Z1300⟩,⟨Z2223,(R (R Z7201 u64 64) u128 128),Z2223,Z2223⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z515 u15 15),(R Z4634 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1513 32),Z5839,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2418,(R (R Z7681 u64 64) u128 128),Z2418,Z2418⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z817 1),(R (R Z4974 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1822 4),(R (R Z6529 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2683,Z3633⟩,⟨⟨Z1113,(R Z5130 u109 109),Z1113,Z1113⟩,⟨Z2024,(R (R Z6838 u64 64) u128 128),Z2024,Z2024⟩,(R u53 Z2821 53),(R (R Z4054 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4066 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z5150 u106 106),Z1119,Z1119⟩,⟨Z2029,(R (R Z6877 u64 64) u128 128),Z2029,Z2029⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z219 65),(R Z4282 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,(R Z5666 u106 106),Z1313,Z1313⟩,⟨Z2236,(R (R Z7292 u64 64) u128 128),Z2236,Z2236⟩,(R u121 Z2979 121)⟩,⟨⟨Z546,Z4668,Z546,Z546⟩,⟨Z1518,Z5855,Z1518,Z1518⟩,⟨Z2444,Z7707,Z2444,Z2444⟩,Z3337⟩,⟨⟨Z879,(R (R (R Z4992 u15 15) u79 79) u106 106),Z879,Z879⟩,⟨(R u4 Z1834 4),Z6546,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2699,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4102 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1158,Z5247,Z1158,Z1158⟩,⟨Z2065,(R (R Z7015 u64 64) u128 128),Z2065,Z2065⟩,Z2897⟩,⟨⟨(R Z329 u79 79),Z4410,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1378 91),Z5699,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2275,(R (R Z7361 u64 64) u128 128),Z2275,Z2275⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z589 68),Z4708,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),Z6121,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2472,(R (R Z7796 u64 64) u128 128),Z2472,Z2472⟩,Z3388⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),(R (R Z6652 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2737 117),Z3775⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4150 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1200 32),Z5338,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2089 57),Z7077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z371 68),Z4510,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1429 91),(R (R Z5762 u106 106) u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z7448,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u14 Z657 14),(R (R Z4919 u15 15) u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6254,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,Z2576,Z3503⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z6733,Z1954,Z1954⟩,(R u53 Z2754 53),Z3830⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4212,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),(R Z5524 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R (R Z7127 u64 64) u128 128),Z2194,Z2194⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z431 65),(R Z4579 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R Z5817 u109 109),Z1500,Z1500⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R Z7566 u64 64) u128 128),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3211⟩,⟨⟨Z758,(R (R Z4945 u15 15) u79 79),Z758,Z758⟩,⟨Z1765,(R (R Z6400 u64 64) u128 128),Z1765,Z1765⟩,Z2649,Z3593⟩,⟨⟨(R u117 Z1069 117),(R Z5063 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2000,(R (R Z6792 u64 64) u128 128),Z2000,Z2000⟩,(R u117 Z2787 117),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,(R Z5169 u109 109),Z1125,Z1125⟩,⟨Z2042,(R (R Z6900 u64 64) u128 128),Z2042,Z2042⟩,(R u117 Z2846 117)⟩,⟨⟨Z264,Z4298,Z264,Z264⟩,⟨Z1330,(R Z5681 u109 109),Z1330,Z1330⟩,⟨Z2240,Z7301,Z2240,Z2240⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z557 4),Z4678,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1544,Z5966,Z1544,Z1544⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z7732 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,Z3352⟩,⟨⟨Z899,(R (R Z4999 u15 15) u79 79),Z899,Z899⟩,⟨(R u68 Z1848 68),(R (R Z6566 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2713,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4110 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,Z5257,Z1165,Z1165⟩,⟨Z2070,(R (R Z7035 u64 64) u128 128),Z2070,Z2070⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z335 4),Z4470,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1388 91),Z5719,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2287,(R (R Z7391 u64 64) u128 128),Z2287,Z2287⟩,Z3072⟩,⟨⟨(R u14 Z609 14),Z4726,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 Z1607 32),Z6150,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2498,(R (R Z7817 u64 64) u128 128),Z2498,Z2498⟩,Z3422⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R Z6670 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2741 117),Z3784⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4170,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1212,Z5362,Z1212,Z1212⟩,⟨(R u121 Z2123 121),Z7095,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z378 68),Z4530,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1447,(R Z5772 u106 106),Z1447,Z1447⟩,⟨(R u46 Z2356 46),(R (R Z7473 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4926 u15 15) u79 79),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u65 Z1692 65),(R (R Z6290 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2600,Z3531⟩,⟨⟨(R u53 Z1027 53),(R (R Z5040 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1971 u110 110),Z6745,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2758 53),Z3841⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5544 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2210,Z7147,Z2210,Z2210⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z487 u78 78),Z4600,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1504 32),(R Z5826 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2404,(R (R Z7642 u64 64) u128 128),Z2404,Z2404⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4951 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1808,Z6454,Z1808,Z1808⟩,Z2666,Z3613⟩,⟨⟨Z1093,(R Z5080 u109 109),Z1093,Z1093⟩,⟨Z2009,(R (R Z6817 u64 64) u128 128),Z2009,Z2009⟩,(R u53 Z2807 53),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4089 u15 15) u79 79) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,Z5181,Z1129,Z1129⟩,⟨Z2052,(R (R Z6958 u64 64) u128 128),Z2052,Z2052⟩,Z2878⟩,⟨⟨(R Z279 u78 78),Z4308,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1337,(R Z5686 u109 109),Z1337,Z1337⟩,⟨Z2245,Z7317,Z2245,Z2245⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z566 4),Z4688,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2456 46),Z7754,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3359⟩,⟨⟨Z913,(R (R (R Z5004 u15 15) u79 79) u109 109),Z913,Z913⟩,⟨(R u68 Z1857 68),(R (R Z6598 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2717,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4117 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1179,(R Z5270 u106 106),Z1179,Z1179⟩,⟨Z2076,Z7058,Z2076,Z2076⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z345 4),(R Z4482 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1392 91),Z5732,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2292 u106 106),Z7408,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3092⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4907 u15 15) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1614 32),Z6206,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7832 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3428⟩,⟨⟨(R u4 Z987 4),(R (R Z5025 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,(R (R Z6686 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2745 117),Z3801⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4184,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1229 u96 96),(R Z5379 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2141 46),Z7110,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,(R Z5790 u109 109),Z1472,Z1472⟩,⟨(R u46 Z2360 46),(R (R Z7488 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z4930 u15 15) u79 79),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,Z2607,Z3550⟩,⟨⟨(R u53 Z1043 53),(R (R Z5048 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1975 u110 110),Z6767,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2763 53),Z3860⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4246,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,Z5575,Z1288,Z1288⟩,⟨Z2220,(R (R Z7171 u64 64) u128 128),Z2220,Z2220⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4626 u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1509,(R Z5836 u109 109),Z1509,Z1509⟩,⟨Z2412,(R (R Z7666 u64 64) u128 128),Z2412,Z2412⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4971 u15 15) u79 79) u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1816,(R (R Z6492 u64 64) u128 128),Z1816,Z1816⟩,Z2671,Z3617⟩,⟨⟨Z1105,Z5087,Z1105,Z1105⟩,⟨Z2013,Z6826,Z2013,Z2013⟩,(R u53 Z2817 53),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5192,Z1137,Z1137⟩,⟨Z2059,(R (R Z6981 u64 64) u128 128),Z2059,Z2059⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z303 u15 15),Z4398,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1372 91),Z5692,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2264,Z7340,Z2264,Z2264⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u68 Z581 68),Z4698,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),(R (R Z6100 u64 64) u128 128),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2463,(R (R Z7762 u64 64) u128 128),Z2463,Z2463⟩,Z3382⟩,⟨⟨(R Z938 u27 27),(R (R Z5011 u15 15) u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1863 68),Z6630,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2729 53),Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4126,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1184 32),Z5296,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2080,(R (R Z7067 u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z361 68),Z4494,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1418 u27 27),(R Z5755 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2321,(R (R Z7433 u64 64) u128 128),Z2321,Z2321⟩,(R Z3099 u128 128)⟩,⟨⟨(R u14 Z653 14),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1623 32),(R (R Z6232 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7847 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3491⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5030 u15 15) u79 79) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1935 46),(R (R Z6712 u64 64) u128 128),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2750 117),Z3826⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4206,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1233 u96 96),(R Z5394 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2151,Z7118,Z2151,Z2151⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),(R Z4566 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1495,Z5805,Z1495,Z1495⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z7511 u64 64) u128 128),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u14 Z669 14),(R (R Z4940 u15 15) u79 79),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1761,Z6364,Z1761,Z1761⟩,Z2611,Z3568⟩,⟨⟨(R u117 Z1062 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,(R (R Z6778 u64 64) u128 128),Z1982,Z1982⟩,(R u117 Z2783 117),Z3873⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4260,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z5657,Z1302,Z1302⟩,⟨Z2224,(R (R Z7237 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2973 121)⟩,⟨⟨Z523,(R Z4638 u109 109),Z523,Z523⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5842,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2425 u15 15),(R (R Z7686 u64 64) u128 128),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3263⟩,⟨⟨(R u65 Z840 65),(R (R Z4975 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R (R Z6530 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2692,Z3641⟩,⟨⟨Z1114,Z5131,Z1114,Z1114⟩,⟨Z2025,(R (R Z6847 u64 64) u128 128),Z2025,Z2025⟩,(R u53 Z2822 53),(R (R Z4056 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20678 ok20678)
