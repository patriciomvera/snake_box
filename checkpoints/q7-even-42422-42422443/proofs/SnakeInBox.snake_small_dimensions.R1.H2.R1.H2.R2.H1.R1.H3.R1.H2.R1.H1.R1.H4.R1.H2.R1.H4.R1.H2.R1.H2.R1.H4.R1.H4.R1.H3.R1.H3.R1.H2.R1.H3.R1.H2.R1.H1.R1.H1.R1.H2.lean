import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 8560226089090658467876) (lf 90117)) (node (lf 29140078370853) (lf 425991) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 117660227125306) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 139652943790238) (lf 8117504219226196017166) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 1187973) (lf 3375413) (lf 8191291218610912624696) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1080981567239487574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 846753702403866636) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 7305793440084505690132) (lf 811051) (lf 811051))) (node (node (lf 936845489248256140) (lf 3391845) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93091568025198314593337364) (lf 12215107638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794259) (lf 7674485122781442850828) (lf 1794259) (lf 1794259)) (node (lf 9445818464106941382832) (lf 1153030366324899862) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064576834265106) (lf 100066162434102) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 9297978763947629002798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426882073) (lf 7674728317161321299980) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283577) (lf 855787287454646304) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597573) (lf 3162383) (lf 7674692302657953431590) (lf 1597573)) (node (lf 10846928735012546469894) (lf 12214902838) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12027664485213765386246) (lf 9372080998813587701818) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1099008067021611204) (lf 1153003977911222292) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 2885804043) (lf 3506491) (lf 1153029269363392572) (lf 2885804043)) (node (lf 105015240155303) (lf 16912449541) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960662733) (lf 103360737280032) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 6051225692985136201750) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 1080981568917209174) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832836757) (lf 6789077436038792790028) (lf 14832836757) (lf 14832836757)) (node (lf 2007251) (lf 1153012774407028762) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 139648581017726) (lf 12684845205) (lf 12684845205)) (node (lf 1432213954964701238) (lf 136351119769646) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 52233044189211) (lf 7231790287708884205582) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007675) (lf 990899676335603744) (lf 1007675) (lf 1007675)))) (node (node (node (lf 565253) (lf 3293463) (lf 7674692308155511570480) (lf 565253)) (node (lf 3825541157) (lf 12483354682) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 16107044942) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 1044916484389994516) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940491) (lf 3342663) (lf 1153029269497610302) (lf 9731940491)) (node (lf 1450033) (lf 1135039056419192944) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 140749300326448) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 6936714444521079078934) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119913) (lf 426028) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587159) (lf 6789140486433576091660) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 1153049058291286042) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031895) (lf 136348368306220) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911243935) (lf 14362001460) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956933029609626) (lf 792711602964267022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 6936723459416915230756) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598023) (lf 3326245) (lf 1153042462697816112) (lf 598023)) (node (lf 3154485291) (lf 638981) (lf 3154485291) (lf 3154485291)) (node (lf 5167996995) (lf 138553095848026) (lf 5167996995) (lf 5167996995)) (node (lf 132506789388489) (lf 8191147083631627206676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3277145) (lf 8191345269503022563398) (lf 1140973581)) (node (lf 3959873587) (lf 95668115243054) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226540187664) (lf 140750105632828) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13577312605488510992432) (lf 8560117995003019984918) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 3473791) (lf 5972893717) (lf 5972893717)) (node (lf 34638576115739) (lf 1135019264605519916) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881943) (lf 7231952416195958210572) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 140748628738080) (lf 16712130743) (lf 16712130743))) (node (node (lf 158331889188880) (lf 11677319175) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248493745) (lf 12214452278) (lf 17248493745) (lf 17248493745)) (node (lf 2072797) (lf 7674674275065304383502) (lf 2072797) (lf 2072797)) (node (lf 9445881521099733975230) (lf 1153022670682914852) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 8560280132286187012132) (lf 286727)) (node (lf 88255274414891845003001860) (lf 131950321729588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495683) (lf 8855419042361449857082) (lf 13490495683) (lf 13490495683)) (node (lf 811043) (lf 8191345238716696985614) (lf 811043) (lf 811043))) (node (node (lf 1253521) (lf 3408183) (lf 8560280143281303289912) (lf 1253521)) (node (lf 26941189349391) (lf 14630469639) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132727140365) (lf 140747018625038) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 1153029266679037972) (lf 2056429) (lf 2056429))) (node (node (lf 3422724115) (lf 3539301) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930775) (lf 12483543098) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 666609712812425228) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 1153042460952985622) (lf 958547) (lf 958547))) (node (node (lf 12550660251) (lf 10604306510) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860085) (lf 9297996778346138517550) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691900403601495359512) (lf 1153030365653811212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956185273) (lf 972880879511109664) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597575) (lf 3293455) (lf 7674701309857208188966) (lf 1597575)) (node (lf 12282306727) (lf 1026920779659116598) (lf 12282306727) (lf 12282306727)) (node (lf 13490512067) (lf 125358016593996) (lf 13490512067) (lf 13490512067)) (node (lf 1099008066820014244) (lf 8559982885914686996500) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11476770955) (lf 3350935) (lf 1153030368875036732) (lf 11476770955)) (node (lf 105015105904807) (lf 17046683653) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886822541) (lf 138003473989664) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 8559982887014198624278) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642742935) (lf 16107421808) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443482309) (lf 1153003977374351372) (lf 16443482309) (lf 16443482309)) (node (lf 2023603) (lf 1153022670011826202) (lf 2023603) (lf 2023603))) (node (node (lf 14832607387) (lf 8925904940) (lf 14832607387) (lf 14832607387)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 1153002877996924942) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056379) (lf 1044943972181000224) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1613957) (lf 3277083) (lf 1153025970023153712) (lf 1613957)) (node (lf 7046897705) (lf 1135009369605242938) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 119861129461846) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960214593576) (lf 7010501419716539875348) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1171471) (lf 3457359) (lf 1153042463637340222) (lf 1171471)) (node (lf 62125695672337) (lf 1135043454599921784) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465358) (lf 936849884207251512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1153011674626949142) (lf 7449731119) (lf 7449731119))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308765289750265880) (lf 139646432870444) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 48934106488855) (lf 8191093036038052151308) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 855774093314916384) (lf 2072821) (lf 2072821))) (node (node (lf 122608365592731) (lf 139646903238700) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551833759) (lf 15301640244) (lf 140200551833759) (lf 140200551833759)) (node (lf 68725718605901) (lf 936826793187606542) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 6936768495413189017636) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 204817) (lf 3260711) (lf 7231970454783723536440) (lf 204817)) (node (lf 11745452195) (lf 125353251864654) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 131956697071716) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803273) (lf 7010591491709087449108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731789) (lf 3391835) (lf 8191345275000580702288) (lf 2214731789)) (node (lf 12282388627) (lf 11678236718) (lf 12282388627) (lf 12282388627)) (node (lf 131955422757064) (lf 1130525565414785092) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507191877809) (lf 7305757412386998288406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 95666437472263) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 1135024762163740716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 118211661586583) (lf 1153022669072302092) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 882802288551657504) (lf 2023639) (lf 2023639))) (node (node (lf 158331889188880) (lf 1116988374025961518) (lf 158331889188880) (lf 158331889188880)) (node (lf 140750240546992) (lf 8855419040162426601526) (lf 140750240546992) (lf 140750240546992)) (node (lf 69825364451415) (lf 7010609502809062080526) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358969585) (lf 8117414159328276348964) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 8560081975002093977638) (lf 548875)) (node (lf 1026913085091496068) (lf 139646903238708) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13758963909) (lf 136351925076026) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 5682272796012252938260) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1646745) (lf 3227961) (lf 7674701321951836094524) (lf 1646745)) (node (lf 25841409253391) (lf 15301640199) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 140754333892628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 8560226080294565445652) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 1135009371282964538) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832836819) (lf 7231790286609372577804) (lf 14832836819) (lf 14832836819)) (node (lf 974931) (lf 828746997589868570) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 1294469) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 1135002771931119662) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1153040261258608652) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 140750105313312) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335443) (lf 3227925) (lf 1153035864956862502) (lf 1335443)) (node (lf 12282355879) (lf 1135007170716205110) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 16040648871) (lf 792714901499150356) (lf 16040648871) (lf 16040648871))) (node (node (lf 13624270987) (lf 3227973) (lf 8117540273311982485564) (lf 13624270987)) (node (lf 131403384938639) (lf 1080989263820882020) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 936838889090973732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 846759197344530454) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1080989265498603620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854691524) (lf 792710503452639244) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1126035163149123762) (lf 8191201130125690634266) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14832607373) (lf 112159112134700) (lf 14832607373) (lf 14832607373)) (node (lf 12819292319) (lf 1026922976333217844) (lf 12819292319) (lf 12819292319)) (node (lf 104576584816600607743361050) (lf 6493929531958414721038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14020088513050675216444) (lf 999913472794427424) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 319495) (lf 3277089) (lf 1153029268558086192) (lf 319495)) (node (lf 15637749927) (lf 13691297868) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 131955757547606) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 1153011674492731412) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938927759) (lf 3244369) (lf 8191291225207982391364) (lf 96217938927759)) (node (lf 11879702673) (lf 1144052852877934716) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434573) (lf 882808887701962812) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089199) (lf 1153012774138593302) (lf 2089199) (lf 2089199))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 1144014369366392876) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 6789194529629104635916) (lf 65427317907479) (lf 65427317907479)) (node (lf 8121147479) (lf 999889283538255904) (lf 8121147479) (lf 8121147479))) (node (node (lf 122608365592719) (lf 819750798753185838) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819341489) (lf 17046683700) (lf 12819341489) (lf 12819341489)) (node (lf 14832853197) (lf 8191093037137563779086) (lf 14832853197) (lf 14832853197)) (node (lf 141304358953151) (lf 8560081973902582349860) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 598041) (lf 3440941) (lf 8191201146618365050936) (lf 598041)) (node (lf 12550758539) (lf 138547525812302) (lf 12550758539) (lf 12550758539)) (node (lf 14698504387) (lf 136355548954736) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 7010609506107596963860) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3539291) (lf 8191345279398627213400) (lf 5436088337)) (node (lf 31339638579237) (lf 102265185058868) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422724240) (lf 140751448006736) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419314385) (lf 8191201127926667378710) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877013) (lf 138547391594503) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 16107044908) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002144061571270) (lf 7674692288364302270476) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 140749299908640) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476967587) (lf 100064618266676) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 138550679928886) (lf 5570601027) (lf 5570601027)) (node (lf 1576329145188302926) (lf 8191201123528620867598) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 17249050873) (lf 8191210142822503530532) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 100064484245558) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9298185936127558189114) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 7010438369321756573716) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1006739467) (lf 3359035) (lf 1153025970828460092) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 16107044871) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 140747823931418) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764565676202) (lf 1153042460818767892) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10403111059) (lf 3441003) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 1135019266887614540) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832787605) (lf 1153002877862707212) (lf 14832787605) (lf 14832787605)) (node (lf 679987) (lf 1044919782924877850) (lf 679987) (lf 679987))) (node (node (lf 102815008776331) (lf 131951999623280) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638576148527) (lf 119858445107246) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885001) (lf 1153049057351761932) (lf 16711885001) (lf 16711885001)) (node (lf 9445854496202495295672) (lf 140750239547424) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1089541) (lf 3162391) (lf 7231952435987167510576) (lf 1089541)) (node (lf 3288670247) (lf 102263641718842) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 14630469710) (lf 7047028807) (lf 7047028807)) (node (lf 130857454583974) (lf 882786895388737556) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 9887652990688889487364) (lf 3162439) (lf 8560280145480326545468) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 1135032459349426276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139599) (lf 936839988602601510) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 1044917583901622294) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 3539315) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 837765192095219756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269451923604) (lf 990868890009731084) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131061) (lf 1153025968546758682) (lf 8121131061) (lf 8121131061))) (node (node (lf 120958896783500) (lf 1089580) (lf 120958896783500) (lf 120958896783500)) (node (lf 17114325151) (lf 13690830900) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 8559964868217642598414) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345131196) (lf 1044956066809085984) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1368199) (lf 3195173) (lf 8560226095687728234544) (lf 1368199)) (node (lf 12416589993) (lf 1080976069681348684) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 9298185951520720978006) (lf 15638143177) (lf 15638143177)) (node (lf 16175145129) (lf 7010555462912068419604) (lf 16175145129) (lf 16175145129))) (node (node (lf 783705509597364358) (lf 3424599) (lf 1153043563551637572) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 102265185058860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843418185) (lf 990895278759051324) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1153018271696814102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825410071) (lf 3359103) (lf 3825410071) (lf 3825410071)) (node (lf 16711622809) (lf 1135009369000722476) (lf 16711622809) (lf 16711622809)) (node (lf 122610110882003) (lf 8191147079233580695564) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 828753594659684384) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581552459918) (lf 95666571952174) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248542897) (lf 102266795671606) (lf 17248542897) (lf 17248542897)) (node (lf 14832853197) (lf 1153012773601722382) (lf 14832853197) (lf 14832853197)) (node (lf 140204310257855) (lf 7231952429390097743908) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1187975) (lf 3457327) (lf 1153025970560024632) (lf 1187975)) (node (lf 33538393350157) (lf 14362386518) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 139654620758136) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 7674701299961603538964) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3277151) (lf 1153049062854688862) (lf 14026940559)) (node (lf 64325255864357) (lf 138549069316148) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151171) (lf 140754334580840) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107210014928) (lf 7674728322658879438870) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738707987) (lf 95668115922990) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 1135039055815114796) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002144061472918) (lf 1153024868095590412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 936849882931986464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013887651) (lf 117656670355508) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 112162668904506) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 1153025967741452302) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1153035864822644772) (lf 155653)) (node (lf 55528894341157) (lf 1105972) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 9150548933142830039098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139652943757470) (lf 8191291195521168441358) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 1253509) (lf 3424565) (lf 8560226100085774745656) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1144031962022789206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458688525) (lf 1130525561656688652) (lf 51132458688525) (lf 51132458688525)) (node (lf 614443) (lf 7674728321559367811092) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1026920781202620470) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728707) (lf 1152999579327774732) (lf 1728707) (lf 1728707)) (node (lf 9445818463007429755056) (lf 8117504223624242528278) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064576834265098) (lf 102265185673274) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227823600260169882) (lf 9371765740242601426990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1549304248486510664) (lf 8117450174931155845132) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 136905641238745) (lf 882808885621522464) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1138823) (lf 3211535) (lf 7969840207837843128358) (lf 1138823)) (node (lf 10846928735012479320070) (lf 12214255623) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027664488512367419398) (lf 13690847308) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1099008067021611172) (lf 6493947549655459119124) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 2885902347) (lf 3522875) (lf 7969885255928744820796) (lf 2885902347)) (node (lf 97318524477583) (lf 16912523388) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301325) (lf 104460248924192) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194605) (lf 6493947550754970746902) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 14631026778) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443449541) (lf 6936651388628737638412) (lf 16443449541) (lf 16443449541)) (node (lf 2007219) (lf 6789194537325686030362) (lf 2007219) (lf 2007219))) (node (node (lf 14832328853) (lf 139648581034110) (lf 14832328853) (lf 14832328853)) (node (lf 1432213954964701230) (lf 138550143057966) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 51133398278171) (lf 7674512145478718750734) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072827) (lf 1044942872669356064) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1155205) (lf 3326231) (lf 8191201142220318539824) (lf 1155205)) (node (lf 7046766629) (lf 1026922978548154426) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 16643981390) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 140747420729364) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758472331) (lf 3457357) (lf 1153030369009254462) (lf 13758472331)) (node (lf 62125695688749) (lf 1144046255673950320) (lf 62125695688749) (lf 62125695688749)) (node (lf 61029271330831) (lf 140749300523056) (lf 61029271330831) (lf 61029271330831)) (node (lf 7584210991) (lf 7674584207470803320854) (lf 7584210991) (lf 7584210991))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279119897) (lf 125351036878892) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775721031) (lf 6936714439023520940044) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 792723697592205344) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076311) (lf 136347495268359) (lf 122606218076311) (lf 122606218076311)) (node (lf 140200551866527) (lf 1135024762163740724) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224362949183415074970) (lf 828740400520101902) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 7010510435711887654948) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 139269) (lf 3162407) (lf 1153043562209460272) (lf 139269)) (node (lf 3959791659) (lf 1089614) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 139652607492186) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388457) (lf 8560081965106489327636) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731791) (lf 3293529) (lf 1153042464174211142) (lf 2214731791)) (node (lf 3691405347) (lf 819750800296689710) (lf 3691405347) (lf 3691405347)) (node (lf 12396716465226405969936) (lf 140750105829436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 1153022669743390742) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 3506559) (lf 3825475609) (lf 3825475609)) (node (lf 34638576050203) (lf 639020) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 7674674273965792755724) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 828759092217905184) (lf 2089207) (lf 2089207))) (node (node (lf 19327623192) (lf 11678048302) (lf 19327623192) (lf 19327623192)) (node (lf 104466222612656) (lf 117659958689846) (lf 104466222612656) (lf 104466222612656)) (node (lf 16980353229) (lf 8191183109130111352846) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 7010609514903689986084) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 1153043561404153892) (lf 548871)) (node (lf 125905424130211) (lf 136348368306228) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758931139) (lf 9298140900131284402234) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 1153042460416114702) (lf 1876069) (lf 1876069))) (node (node (lf 1384593) (lf 3424567) (lf 1153043562746331192) (lf 1384593)) (node (lf 34637904994343) (lf 14630838362) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468997) (lf 140754333843470) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941707) (lf 8560181044298291658772) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3211625) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1026922980225876026) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 1153043560464629782) (lf 958515) (lf 958515))) (node (node (lf 14698143899) (lf 117658348478550) (lf 14698143899) (lf 14698143899)) (node (lf 68723570860077) (lf 112161863598126) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900403601495359512) (lf 8191291194421656813580) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956054201) (lf 990895278289027104) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1204363) (lf 3326223) (lf 1153025969352065062) (lf 1204363)) (node (lf 100617059360931) (lf 1080963975053443126) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430052551) (lf 131955086458956) (lf 14430052551) (lf 14430052551)) (node (lf 16040927431) (lf 1153006176934510612) (lf 16040927431) (lf 16040927431))) (node (node (lf 13624254603) (lf 3547567) (lf 8117504244514963456060) (lf 13624254603)) (node (lf 96218744414351) (lf 17046741118) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132676) (lf 17180680224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 1153006177068728342) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243022086067363844) (lf 3482023) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135802505322647) (lf 16644292728) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832672917) (lf 693631310576697356) (lf 14832672917) (lf 14832672917)) (node (lf 2056403) (lf 7010609509406131847194) (lf 2056403) (lf 2056403))) (node (node (lf 12684796045) (lf 100064484048940) (lf 12684796045) (lf 12684796045)) (node (lf 12819325087) (lf 12214255668) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961290) (lf 675618011578810382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 140750776483872) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3178785) (lf 7674728336952530599984) (lf 1105927)) (node (lf 11342766245) (lf 1144016568860000314) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 8855419057754612645974) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757233557544) (lf 7231862348601457147924) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9961448974183116652550) (lf 3490127) (lf 1153043563148984382) (lf 9961448974183116652550)) (node (lf 11215841098488869093392) (lf 1144050653720461432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 1130524465097834552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974511) (lf 6936723451720333836310) (lf 1974511) (lf 1974511))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511308765289616048152) (lf 837769590141796396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232641470487) (lf 8560027917512914272268) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007269) (lf 882795691481792544) (lf 2007269) (lf 2007269))) (node (node (lf 105014031999119) (lf 139647037456428) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 16107044916) (lf 140200551768223) (lf 140200551768223)) (node (lf 191321265094732) (lf 140747018076174) (lf 191321265094732) (lf 191321265094732)) (node (lf 115457101795695841518534718) (lf 7010555471708161441828) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 335889) (lf 3309863) (lf 7305757431078695960632) (lf 335889)) (node (lf 12550791339) (lf 131950321729614) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 136354743648356) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 7674674278363839266836) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3440987) (lf 1153042464845299792) (lf 3288473613)) (node (lf 12550824099) (lf 1026916383156109358) (lf 12550824099) (lf 12550824099)) (node (lf 114912656949392) (lf 140754334285892) (lf 114912656949392) (lf 114912656949392)) (node (lf 132507057856689) (lf 7674692293861860409366) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393367) (lf 9060122629) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 14630469676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 7010609501709550452748) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023607) (lf 936845484885409824) (lf 2023607) (lf 2023607))) (node (node (lf 1335331) (lf 1144009971790233646) (lf 1335331) (lf 1335331)) (node (lf 140750106329264) (lf 125356540198966) (lf 140750106329264) (lf 140750106329264)) (node (lf 69825364451407) (lf 7674692289463813898254) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067257) (lf 8191201135623248773156) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 1153018272770555942) (lf 286739)) (node (lf 125355399856260) (lf 837769595174993974) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369576645) (lf 138550948364346) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 675621310113693716) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646761) (lf 3277113) (lf 7969849227131725791292) (lf 1646761)) (node (lf 34637770743823) (lf 15301927012) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947084) (lf 846759199962005526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1153035863748902932) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 1144016570537721914) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352197) (lf 7674512144379207122956) (lf 14564352197) (lf 14564352197)) (node (lf 974899) (lf 846761396367786010) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 1294343) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 1144009971320078382) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 8191345237617185357836) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 936853181466918944) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1153043561538371622) (lf 1597587)) (node (lf 6715398561535624495238) (lf 1144014369836744758) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 9372026965513663807564) (lf 4899528773) (lf 4899528773)) (node (lf 16577519783) (lf 828743699054985236) (lf 16577519783) (lf 16577519783))) (node (node (lf 11476885643) (lf 3260741) (lf 8191327249606954909756) (lf 11476885643)) (node (lf 131404458745999) (lf 1117018060839911524) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1130525563267301412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 882787994900365334) (lf 16980517101) (lf 16980517101))) (node (node (lf 47832446984211) (lf 3424627) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 1135032461027147876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679371776148) (lf 846753699786391564) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 1153024869035114522) (lf 2007157) (lf 2007157))) (node (node (lf 103364428988556) (lf 117656670355500) (lf 103364428988556) (lf 103364428988556)) (node (lf 17114325175) (lf 1080966172666970164) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825607806998102042) (lf 6789077437138304417806) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050138345532) (lf 1044949469739221024) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 581639) (lf 3293473) (lf 1153030368069730352) (lf 581639)) (node (lf 11879653541) (lf 13690830855) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 136353804124246) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 6494001592850987663380) (lf 15638241449) (lf 15638241449))) (node (node (lf 96217938911371) (lf 3260753) (lf 1153035866970128452) (lf 96217938911371)) (node (lf 16174686383) (lf 95668115193900) (lf 16174686383) (lf 16174686383)) (node (lf 44535523155985) (lf 891816086956720188) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958063) (lf 6789194535126662774806) (lf 1958063) (lf 1958063))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 12482723884) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426780905495) (lf 7231916387398939181068) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147447) (lf 1044925280483049504) (lf 8121147447) (lf 8121147447))) (node (node (lf 855771350710796430) (lf 837765197128482862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248542909) (lf 1135032458745249844) (lf 17248542909) (lf 17248542909)) (node (lf 16980353243) (lf 8560027918612425900046) (lf 16980353243) (lf 16980353243)) (node (lf 141304358887647) (lf 1153018272636338212) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 598057) (lf 3457325) (lf 1153024871048380472) (lf 598057)) (node (lf 837765199679471754) (lf 139646903238734) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698504331) (lf 138554572243056) (lf 14698504331) (lf 14698504331)) (node (lf 1007725) (lf 7969840197942238478356) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 3195229) (lf 1153043564893814872) (lf 5436219409)) (node (lf 33538930286629) (lf 112160789856308) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823225868432) (lf 140754334384208) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419314353) (lf 1153024868766679062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14564139161) (lf 10603560965) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276715) (lf 16643981356) (lf 105015911276715) (lf 105015911276715)) (node (lf 8191327264458147414166) (lf 7969840193544191967244) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 846777889042399264) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 102263507337268) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 139650191573046) (lf 13356277955) (lf 13356277955)) (node (lf 1576329145188270158) (lf 1153024868229808142) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 17249050865) (lf 1153025969217847332) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1153022670817132582) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 100064618463286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 7305586274501646270484) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812045835) (lf 3391803) (lf 7969876248729490063420) (lf 1812045835)) (node (lf 97318524510375) (lf 16107233392) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 140754333941786) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1153043560330412052) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3457387) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 1294414) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161584277) (lf 675616912067182604) (lf 14161584277) (lf 14161584277)) (node (lf 111830139851395718072385586) (lf 140747823382554) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 131951999639664) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 8855419035764380090414) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 5534689832924518449166) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 891820483057057824) (lf 1024123) (lf 1024123)))) (node (node (node (lf 106501) (lf 3211543) (lf 7674674293757002055728) (lf 106501)) (node (lf 3825541159) (lf 12482723845) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1080983764853276750) (lf 5436416069) (lf 5436416069)) (node (lf 135255501095078) (lf 891794094777696276) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 1153042463503122492) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 1135032459483644004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784583) (lf 846773493613166640) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 140747554947094) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777044238889312262) (lf 3252619) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1515577) (lf 11677319212) (lf 1515577) (lf 1515577)) (node (lf 1098999269854576788) (lf 1044912086343483404) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 1153030366593335322) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282450497676) (lf 360455) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911309487) (lf 1026932871938015284) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 1153003977508569102) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345000124) (lf 140752253059104) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630343) (lf 3227941) (lf 1153035865627951152) (lf 1630343)) (node (lf 15637815465) (lf 1135019265209892940) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 125358956118106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016073) (lf 7231916391796985692180) (lf 16712016073) (lf 16712016073))) (node (node (lf 783713206245908614) (lf 3178841) (lf 1153049061109858372) (lf 783713206245908614)) (node (lf 1466419) (lf 112160789856300) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 999902478013808700) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722499121) (lf 6936804516513626652694) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 1116994424628641944) (lf 1144016568389681196) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 119311441748119) (lf 8560081960708442816524) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 846767993437601824) (lf 17114800375) (lf 17114800375))) (node (node (lf 999903581552427150) (lf 963865986695086126) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685090993) (lf 9297996782744185028662) (lf 12685090993) (lf 12685090993)) (node (lf 16980353243) (lf 7674638246268285353998) (lf 16980353243) (lf 16980353243)) (node (lf 140203773386943) (lf 7674674287159932289060) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1253511) (lf 3522863) (lf 7674728341350577111096) (lf 1253511)) (node (lf 33538124849165) (lf 14362001415) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140427) (lf 139654889193596) (lf 51132727140427) (lf 51132727140427)) (node (lf 909387) (lf 8117423157731438084116) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 139648580960308) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151123) (lf 639588115048153100) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107210014896) (lf 8560172038198548529174) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738707979) (lf 10604290100) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 1144052852273938476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798001593970114710) (lf 7674701295563557027852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956299961) (lf 999900278654697504) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 801734203301724323) (lf 119855693643828) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 945866985711370435) (lf 8855355991966666555450) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202699579551) (lf 1153029266276384782) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1153040262869221412) (lf 90119)) (node (lf 88253503491431971867082756) (lf 125353251864628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 9298122885732774887482) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491))) (node (node (lf 1384581) (lf 3473717) (lf 1153035866164822072) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 14630469637) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 140754333827084) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 8117450179329202356244) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1144014371514466358) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 5534689831825006821388) (lf 1728659) (lf 1728659)) (node (lf 974965) (lf 8560226081394077073430) (lf 974965) (lf 974965))) (node (node (lf 10671579283) (lf 102265185689658) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 837765193437495342) (lf 1548349) (lf 1548349)) (node (lf 1549287205854838808) (lf 8191237151226128269324) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 136905641107641) (lf 891816085010481184) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1204359) (lf 3244303) (lf 8191201136722760400934) (lf 1204359)) (node (lf 96218610196643) (lf 12214919222) (lf 96218610196643) (lf 96218610196643)) (node (lf 12027664488512300269574) (lf 117661435084876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1062977070777794724) (lf 7305604288900155785236) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 9597722763) (lf 3162431) (lf 8117459208518689669180) (lf 9597722763)) (node (lf 105015240155279) (lf 16912449543) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 114355853721632) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 6789095455934860443670) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1080983767940464730) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564237461) (lf 7674521151578461880332) (lf 14564237461) (lf 14564237461)) (node (lf 2056439) (lf 7674638252865355120666) (lf 2056439) (lf 2056439))) (node (node (lf 12684845197) (lf 95666437472300) (lf 12684845197) (lf 12684845197)) (node (lf 1432213954964668462) (lf 139649654702126) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 51133398212635) (lf 8191020979543525720078) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089211) (lf 140750642249760) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3162395) (lf 8560136023695180660784) (lf 1220741)) (node (lf 3825606697) (lf 1080966174076698682) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 16912449614) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 6493992585651732906004) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758505101) (lf 3490125) (lf 1153035866567475262) (lf 13758505101)) (node (lf 62125695688745) (lf 1144046255808168048) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 140754334122032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 8117306065240637866006) (lf 8523735119) (lf 8523735119))) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 131948911951916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65427317923927) (lf 7231862344203410636812) (lf 65427317923927) (lf 65427317923927)) (node (lf 2040053) (lf 828752495148040224) (lf 2040053) (lf 2040053))) (node (node (lf 105014032031887) (lf 136348502523948) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015642808479) (lf 14630469684) (lf 105015642808479) (lf 105015642808479)) (node (lf 9224371956382669815962) (lf 846754799298019342) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335877) (lf 3211559) (lf 1153049059767681072) (lf 335877)) (node (lf 3959808043) (lf 638983) (lf 3959808043) (lf 3959808043)) (node (lf 5167996939) (lf 9372026973210245202010) (lf 5167996939) (lf 5167996939)) (node (lf 136904835899593) (lf 1153018271562596372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473615) (lf 3342681) (lf 1153043563685855302) (lf 3288473615)) (node (lf 12550856883) (lf 837765198806204462) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579145) (lf 140754334220348) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 7010609507207108591638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 3539327) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 136347495546924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804250415255) (lf 8191183108030599725068) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 846773490995822624) (lf 17114783959) (lf 17114783959))) (node (node (lf 19327623184) (lf 1026916381478387758) (lf 19327623184) (lf 19327623184)) (node (lf 140750240579768) (lf 9298122883533751631926) (lf 140750240579768) (lf 140750240579768)) (node (lf 1826911) (lf 8560117990604973473806) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 7674692301558441803812) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 1153049058962374692) (lf 155659)) (node (lf 92370051022980) (lf 136347495333895) (lf 92370051022980) (lf 92370051022980)) (node (lf 125907840311491) (lf 125356808634426) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1153043559927758862) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646737) (lf 3178809) (lf 7231979464182001549372) (lf 1646737)) (node (lf 26941189316623) (lf 15301640197) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 846758100450377748) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 1153030366190682132) (lf 1941675) (lf 1941675))) (node (node (lf 3422740499) (lf 3228009) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1080966175754420282) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 6493920523659648335884) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 1153049058022850582) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 119857371734106) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9298077843139431333934) (lf 68723570810925) (lf 68723570810925)) (node (lf 1549304248486395928) (lf 8560226075896518934540) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 136904835801273) (lf 999902477677985824) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335435) (lf 3178773) (lf 1153030367398641702) (lf 1335435)) (node (lf 11745419427) (lf 1116992772072472630) (lf 11745419427) (lf 11745419427)) (node (lf 14430036163) (lf 136353133035596) (lf 14430036163) (lf 14430036163)) (node (lf 16577798311) (lf 738671705165398036) (lf 16577798311) (lf 16577798311))) (node (node (lf 10403045515) (lf 3178821) (lf 8191291220809935880252) (lf 10403045515)) (node (lf 105015105904783) (lf 17046683655) (lf 105015105904783) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 17181925408) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 792716001010778134) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220755) (lf 3539313) (lf 1220755) (lf 1220755)) (node (lf 135801968320663) (lf 16912728188) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482261) (lf 1153006176397639692) (lf 16443482261) (lf 16443482261)) (node (lf 2056371) (lf 7231970438291049119770) (lf 2056371) (lf 2056371))) (node (node (lf 14832279693) (lf 100064618266668) (lf 14832279693) (lf 14832279693)) (node (lf 17114325179) (lf 1135007169977434164) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961242) (lf 6051207674188580175886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675347548) (lf 972891874627551264) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 122887) (lf 3211553) (lf 8117450194722365145136) (lf 122887)) (node (lf 11879653543) (lf 1144016568994218042) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 9298140915524447191126) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 7674584206371291693076) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961593089371192508422) (lf 3178833) (lf 1153049060707205182) (lf 9961593089371192508422)) (node (lf 11216124826914795094032) (lf 1144050653854679160) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 140754334187576) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 7305658333195195957270) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 918834384642424876) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 1153011673955860492) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 936838887815544864) (lf 2023543) (lf 2023543))) (node (node (lf 122606218043535) (lf 95666437521454) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371806279240076607646) (lf 16643981364) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 191323345494106) (lf 7010501416418004992014) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304358953199) (lf 7674638258362913259556) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 598033) (lf 3326247) (lf 7969840217733447778360) (lf 598033)) (node (lf 11745452171) (lf 131950455947342) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 138553766936676) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052578913616040) (lf 8560117993903508357140) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957261) (lf 3473755) (lf 1153043564356943952) (lf 5435957261)) (node (lf 12550824083) (lf 1116988375703683118) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823225868432) (lf 140750776721478) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419347121) (lf 7969840199041750106134) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14563877015) (lf 100064618266629) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124557991190806554) (lf 1080983764853276716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804653068439) (lf 7231970430594467725324) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 999895880608120864) (lf 16577650871) (lf 16577650871))) (node (node (lf 2617548835) (lf 1144009971924451374) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 131953610063926) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 7969840194643703595022) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067249) (lf 1153024869706203172) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 6936804525309719674918) (lf 548883)) (node (lf 125355601207428) (lf 837769595309211702) (lf 125355601207428) (lf 125355601207428)) (node (lf 15369609413) (lf 139650460008506) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132933) (lf 6493929535256949604372) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7379454317793767374980) (lf 3309881) (lf 8117423179721670639676) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 16107044869) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301387) (lf 855766399216762902) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 8191345242015231868948) (lf 2056395) (lf 2056395))) (node (node (lf 12013707411) (lf 3359083) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 13691502668) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352149) (lf 8191020978444014092300) (lf 14564352149) (lf 14564352149)) (node (lf 811091) (lf 882790193923620890) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 1294471) (lf 14698373275) (lf 14698373275)) (node (lf 2072765) (lf 117659421818926) (lf 2072765) (lf 2072765)) (node (lf 136903762043081) (lf 1153042460281896972) (lf 136903762043081) (lf 136903762043081)) (node (lf 9187586568371679461560) (lf 999903577189629984) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597603) (lf 3293461) (lf 1153049059096592422) (lf 1597603)) (node (lf 1384489) (lf 1144014369970962486) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 14362001486) (lf 5436416071) (lf 5436416071)) (node (lf 135255904026822) (lf 846758097832902676) (lf 135255904026822) (lf 135255904026822))) (node (node (lf 13624369291) (lf 3293509) (lf 1153040264479834172) (lf 13624369291)) (node (lf 7010555477762724118670) (lf 1117018059967332359) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 140754334023716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 891795194289324054) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256632912558071889926) (lf 3473779) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076626847213796245654) (lf 1144046257351671920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854691476) (lf 882782497342226444) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389599349) (lf 7305766421785276301338) (lf 8389599349) (lf 8389599349))) (node (node (lf 120956615032972) (lf 119855693643820) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819226783) (lf 1135009369000722484) (lf 12819226783) (lf 12819226783)) (node (lf 122610379350219) (lf 6936651389728249266190) (lf 122610379350219) (lf 122610379350219)) (node (lf 114852565098911132447113276) (lf 140751447654432) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3326241) (lf 8117504237917893689392) (lf 1171591)) (node (lf 12416524453) (lf 13691314252) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 138552827412566) (lf 14564335817) (lf 14564335817)) (node (lf 16712081641) (lf 8117315071340380995604) (lf 16712081641) (lf 16712081641))) (node (node (lf 6420178585566483398790) (lf 3342673) (lf 8191345268403510935620) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 10603626540) (lf 16174686377) (lf 16174686377)) (node (lf 62127843434569) (lf 936852083230507068) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 7231916392896497319958) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (node (lf 136901614297241) (lf 1026922976333217836) (lf 136901614297241) (lf 136901614297241)) (node (lf 103367511432038939215151174) (lf 7674638245168773726220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 140748494503968) (lf 8523800663) (lf 8523800663))) (node (node (lf 999886538786652302) (lf 837765197262700590) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819308721) (lf 1135039055815114804) (lf 12819308721) (lf 12819308721)) (node (lf 1810651) (lf 1153011674090078222) (lf 1810651) (lf 1810651)) (node (lf 141304358887615) (lf 6936804524210208047140) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 79791760605869320014184452) (lf 3522861) (lf 7674701319752812838968) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 139647037456462) (lf 33538393350181) (lf 33538393350181)) (node (lf 981896882577490058) (lf 139654083887216) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893003) (lf 8191201126827155750932) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 3277149) (lf 8560289170271767347292) (lf 9731956877)) (node (lf 33538930286613) (lf 1294388) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1130531064717836382) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 7674701301061115166742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972878684850667668) (lf 10604290092) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911276699) (lf 16912449580) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061571222) (lf 8117414146134136815628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 855785088431357984) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476983971) (lf 8926117940) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9298239977124063477814) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 7674701296663068655630) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249018097) (lf 7674728330355460833316) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 7010609516003201613862) (lf 1204357)) (node (lf 10846892702916925472774) (lf 963870384741597238) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 9372026955618059157562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497435301) (lf 7674521155976508391444) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5033271307) (lf 3440955) (lf 8117450201319434911804) (lf 5033271307)) (node (lf 105015240155307) (lf 16644087928) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306155323589) (lf 96763667415072) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 1153049057888632852) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 3506539) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 131951999451214) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836805) (lf 6051207673089068548108) (lf 14832836805) (lf 14832836805)) (node (lf 2023669) (lf 6936714446720102334490) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 136350046134392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705583) (lf 125356003328046) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117012018962432152) (lf 666610812324053006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040507) (lf 936856480001851424) (lf 1040507) (lf 1040507)))) (node (node (node (lf 172037) (lf 3227927) (lf 8560118009296671146032) (lf 172037)) (node (lf 7046766631) (lf 12483338298) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 1135026961187029070) (lf 5973286981) (lf 5973286981)) (node (lf 135255903748262) (lf 936830091722489876) (lf 135255903748262) (lf 135255903748262))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 1153043563014766652) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 1144039658604183652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 936845486160740400) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399366860) (lf 6493992586751244533782) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 100615985504407) (lf 3375481) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813353) (lf 1144009971319816236) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 140746883858444) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1153035864151556122) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896734348) (lf 125353251864620) (lf 120958896734348) (lf 120958896734348)) (node (lf 105015911309471) (lf 639028) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029675210) (lf 1153006176531857422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 140752387293216) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 204807) (lf 3260709) (lf 1153040263674527792) (lf 204807)) (node (lf 15637881001) (lf 117656670355534) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 131956025983066) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 7674638249566820237332) (lf 16712016041) (lf 16712016041))) (node (node (lf 783713206178758790) (lf 3211609) (lf 8117504250012521594950) (lf 783713206178758790)) (node (lf 3691421747) (lf 1294380) (lf 3691421747) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 1130525564877914172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 62129454063665) (lf 7674674279463350894614) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 13690830892) (lf 1531963) (lf 1531963)) (node (lf 122610110881991) (lf 1153018271025725452) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040055) (lf 936839987327189024) (lf 2040055) (lf 2040055))) (node (node (lf 8191210140077751713934) (lf 981880385204600878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248526521) (lf 112162400469046) (lf 17248526521) (lf 17248526521)) (node (lf 16980353229) (lf 1153018271159943182) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106334) (lf 8117396144929766834212) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1384583) (lf 3260721) (lf 1153030368606601272) (lf 1384583)) (node (lf 90671650296583557193433100) (lf 14362402902) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 8191210134026410508308) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 837769596852715574) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107586627) (lf 6493893502061884063756) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 1153029266813255702) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270046982567772170) (lf 10604306484) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 11677368366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 8191210129628363997196) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 1044936275599491104) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1351717) (lf 425989) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 12482887738) (lf 1613893) (lf 1613893)) (node (lf 139652943790294) (lf 8117459183229922230286) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227907) (lf 1153030367264423972) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8191345250811324891172) (lf 155655)) (node (lf 88255274378863047984037892) (lf 125351036878855) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755716) (lf 119859250413626) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811075) (lf 1153040261392826382) (lf 811075) (lf 811075))) (node (node (lf 1646725) (lf 3522869) (lf 8191345261806441168952) (lf 1646725)) (node (lf 1433647) (lf 14630821978) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 846754801915494414) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 8560172037099036901396) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 3506533) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 918836589168787514) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 5682263784414951669772) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 1153035863883120662) (lf 958563) (lf 958563))) (node (node (lf 10671579275) (lf 10604290126) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 102266258800686) (lf 33539064504365) (lf 33539064504365)) (node (lf 1549304248486510616) (lf 1153029266142167052) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956185305) (lf 936852081955274784) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1153024869840420902) (lf 1335431)) (node (lf 100617059377319) (lf 1026920779524898870) (lf 100617059377319) (lf 100617059377319)) (node (lf 118210990497987) (lf 119860458373196) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099005867796758692) (lf 7674539170375017906196) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10403029131) (lf 3277119) (lf 8191246184813662093372) (lf 10403029131)) (node (lf 131403519221903) (lf 16912539772) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 118753900298272) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 7674539171474529533974) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243006692703223812) (lf 3441009) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 100617327796375) (lf 15302115428) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443449493) (lf 8559964867118130970636) (lf 16443449493) (lf 16443449493)) (node (lf 2023635) (lf 1153018271965249562) (lf 2023635) (lf 2023635))) (node (node (lf 14832328845) (lf 95666571690028) (lf 14832328845) (lf 14832328845)) (node (lf 12819325111) (lf 9298239972726016966702) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905947) (lf 8559955861018387841038) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056411) (lf 936857579513495584) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1351813) (lf 3244315) (lf 1153024870511509552) (lf 1351813)) (node (lf 7046832169) (lf 1116994971095728186) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 17046683726) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642281) (lf 6789140490831622602772) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918813498284261508) (lf 3408207) (lf 1153040264614051902) (lf 918813498284261508)) (node (lf 62125695672361) (lf 1135043454465704056) (lf 62125695672361) (lf 62125695672361)) (node (lf 100949364581849158054887438) (lf 846777891659677752) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 8560027923010472411158) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 94300641405253634983526424) (lf 138546787024940) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232775720983) (lf 7674584201973245181964) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549861) (lf 846766893925957664) (lf 16980549861) (lf 16980549861))) (node (node (lf 122606218076303) (lf 138547391594540) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551833775) (lf 1080983764853276724) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810525) (lf 855761998686978062) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 6789194542823244169252) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598021) (lf 3227943) (lf 7010609525898806263864) (lf 598021)) (node (lf 3959775243) (lf 1105998) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 9372081016405773746266) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899561) (lf 6936804515414115024916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3359067) (lf 1153049061244076102) (lf 5435957263)) (node (lf 12282388643) (lf 918829992099020846) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 936853182742134846) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363505) (lf 7231970436092025864214) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155865) (lf 10604306437) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 14362001452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976631447) (lf 8560117989505461846028) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 855780690384781344) (lf 17114783927) (lf 17114783927))) (node (node (lf 158331889188880) (lf 1080959577006932014) (lf 158331889188880) (lf 158331889188880)) (node (lf 140750240579760) (lf 119858981978166) (lf 140750240579760) (lf 140750240579760)) (node (lf 52232909938767) (lf 1153022669206519822) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067261) (lf 7969840206738331500580) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 6789194543922755797030) (lf 286731)) (node (lf 1026913085091496068) (lf 138547391594548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15369543875) (lf 131953878499386) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 1153049057485979662) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1384601) (lf 3211577) (lf 7305766440476973973564) (lf 1384601)) (node (lf 34637904994319) (lf 15301910628) (lf 34637904994319) (lf 34637904994319)) (node (lf 59929625468941) (lf 936830092997951508) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056431) (lf 8191291198819703324692) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 3260777) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 1116994972773449786) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 6789068428839538032652) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 792718200034033690) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 1294341) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 11677581358) (lf 1548475) (lf 1548475)) (node (lf 14564384969) (lf 1153035863212032012) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 1044938474622779424) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1597579) (lf 3195157) (lf 8117504232420335550502) (lf 1597579)) (node (lf 12282290339) (lf 1135007170581987382) (lf 12282290339) (lf 12282290339)) (node (lf 963880284776317062) (lf 138552156323916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15637995687) (lf 747678904554356756) (lf 15637995687) (lf 15637995687))) (node (node (lf 11476787339) (lf 3195205) (lf 1153035866433257532) (lf 11476787339)) (node (lf 105015105872015) (lf 17046757502) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 846766896543399972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 828744798566613014) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253525) (lf 3359091) (lf 1253525) (lf 1253525)) (node (lf 7010591510958326464662) (lf 17046945918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443285653) (lf 738667307118886924) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 8117414153830718210074) (lf 1728691) (lf 1728691))) (node (node (lf 14832607381) (lf 102263507337260) (lf 14832607381) (lf 14832607381)) (node (lf 12819292335) (lf 12482723892) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 6124994650483552600078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050675347516) (lf 990906273405468704) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 188423) (lf 3244321) (lf 8560172052492199690288) (lf 188423)) (node (lf 12416524455) (lf 13690830853) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 125358687682646) (lf 14027399365) (lf 14027399365)) (node (lf 16712016101) (lf 8560027921910960783380) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961593105863934074886) (lf 3211601) (lf 8560181070686570725444) (lf 9961593105863934074886)) (node (lf 11879702697) (lf 1144052852743716988) (lf 11879702697) (lf 11879702697)) (node (lf 44535523156041) (lf 855787289937690684) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194287) (lf 7674593214670058078230) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 12214255660) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 7674593209172499939340) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 990882084149297184) (lf 8523817079) (lf 8523817079))) (node (node (lf 122608365592727) (lf 819750798618968110) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819341497) (lf 16912449588) (lf 12819341497) (lf 12819341497)) (node (lf 191323345494092) (lf 7674584203072756809742) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304358953183) (lf 8191147092427720228900) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 335897) (lf 3375405) (lf 8117414170323392626744) (lf 335897)) (node (lf 12550758563) (lf 136348502523982) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 139653278580836) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1153022669609173012) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3490139) (lf 1153049061915164752) (lf 3288604689)) (node (lf 837769598262853778) (lf 1144009973467955246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131955422757008) (lf 140751447810128) (lf 131955422757008) (lf 131955422757008)) (node (lf 132507057660081) (lf 8117414151631694954518) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393365) (lf 136348368306183) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 15301640236) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 7305757406889440149516) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 1044931877552914464) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 100064484048948) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 136351656640566) (lf 4765294659) (lf 4765294659)) (node (lf 1576312102422495310) (lf 8117414147233648443406) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 141304224751857) (lf 7674701308757696561188) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 7674674288259443916838) (lf 548899)) (node (lf 1368103) (lf 918834388467810358) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 8855464078357723643962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 6789077440436839301140) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1138699) (lf 3326265) (lf 8191210156016643063868) (lf 1138699)) (node (lf 91277957943850287122169894) (lf 16107217008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 846761398985261082) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 8560280123490093989908) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1080976071359070284) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832787653) (lf 8559955859918876213260) (lf 14832787653) (lf 14832787653)) (node (lf 811059) (lf 936833390257373210) (lf 811059) (lf 811059))) (node (node (lf 102815008776339) (lf 125354929856612) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 136903762043033) (lf 1153043559793541132) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 1044939574134423584) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 6936804530807277813808) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 102263507501114) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1135024762163740750) (lf 5973286983) (lf 5973286983)) (node (lf 135255904026790) (lf 855765297221861396) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 1155085) (lf 3342661) (lf 8191345264005464424508) (lf 1155085)) (node (lf 8781505959783715651750) (lf 1117018060974129252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784587) (lf 846767996055027750) (lf 52232238784587) (lf 52232238784587)) (node (lf 16980484325) (lf 936831191234117654) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651826838) (lf 819750793317302316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070428668052) (lf 936825693675978764) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 8560145018799807512602) (lf 8121131109) (lf 8121131109))) (node (node (lf 120958896783508) (lf 360453) (lf 120958896783508) (lf 120958896783508)) (node (lf 17114325167) (lf 1144016568389681204) (lf 17114325167) (lf 17114325167)) (node (lf 122610379350171) (lf 7674521152677973508110) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445872513900345131228) (lf 999920069864292384) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1237127) (lf 3178789) (lf 8191291214212866113584) (lf 1237127)) (node (lf 15637749925) (lf 1026932874152804428) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 139652339056726) (lf 15638077641) (lf 15638077641)) (node (lf 16175145161) (lf 6789194534027151147028) (lf 16175145161) (lf 16175145161))) (node (node (lf 711647915559436422) (lf 3408215) (lf 1153042464039993412) (lf 711647915559436422)) (node (lf 16174686353) (lf 100066161770540) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434513) (lf 972880880249536572) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 7674638250666331865110) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (node (lf 16711622825) (lf 1080966172666970156) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 8117360102938608271372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800631) (lf 792724797103849504) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581552459926) (lf 95666437734446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248542905) (lf 1144052852273938484) (lf 17248542905) (lf 17248542905)) (node (lf 139103053766861) (lf 7305658328797149446158) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304358756543) (lf 7010591500505180471332) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1106053) (lf 3408175) (lf 8191210153817619808312) (lf 1106053)) (node (lf 26941055082509) (lf 981902375437156438) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 138555109113976) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 1153024868632461332) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3162463) (lf 1153049062720471132) (lf 11879456911)) (node (lf 31339638464533) (lf 125354929586228) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 140754334498910) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 1153025968278323222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 95668115906606) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 17046683692) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 8191201122429109239820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 882806686598234144) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013854883) (lf 9060335668) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9372080996614564446262) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8191210130727875624974) (lf 122610245099679) (lf 122610245099679)) (node (lf 1157564759124410608) (lf 8117450188125295378468) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 7305757421183091310630) (lf 1335429)) (node (lf 10846928731713944436742) (lf 963870384875814966) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12027628456416746422278) (lf 9298276008120105762874) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 134705543946405) (lf 8117243013746342936596) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812062219) (lf 3473723) (lf 8191237177614407335996) (lf 1812062219)) (node (lf 97318524510351) (lf 16644104312) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 101161713991712) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 693636808134836246) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3539307) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 14362591318) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482329) (lf 6493929530858903093260) (lf 16443482329) (lf 16443482329)) (node (lf 2056437) (lf 1153011674895384602) (lf 2056437) (lf 2056437))) (node (node (lf 10403094669) (lf 138549069389948) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 131953073193006) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 6493920524759159963662) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 972885277557686304) (lf 1007707) (lf 1007707)))) (node (node (node (lf 303109) (lf 3277079) (lf 1153022671488221232) (lf 303109)) (node (lf 3288670245) (lf 12482723847) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 15301640270) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 999880487445200916) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483268) (lf 3293511) (lf 1153049060572987452) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 1144039658738401380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784527) (lf 936845487771353136) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 6789140491931134230550) (lf 8523751535) (lf 8523751535))) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (node (lf 66524279136309) (lf 112155286732844) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721043) (lf 6493992581253686394892) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564533) (lf 1153042461221421082) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 131950321729580) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866551) (lf 138546787237940) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675162) (lf 747675606019473422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 140753058463776) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 335879) (lf 3309861) (lf 8191345257408394657840) (lf 335879)) (node (lf 1400875) (lf 119855693643854) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 136354072559706) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 8117360107336654782484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3227993) (lf 1153035867104346182) (lf 1187857)) (node (lf 3959857203) (lf 138549069316140) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 1044938474623098940) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 8117396137233185439766) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 34638710399003) (lf 1117004865827602476) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653084887) (lf 6936804511016068513804) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 1044926379994693664) (lf 16712130775) (lf 16712130775))) (node (node (lf 158331889188880) (lf 11678031918) (lf 158331889188880) (lf 158331889188880)) (node (lf 17248526513) (lf 8855355989767643299894) (lf 17248526513) (lf 17248526513)) (node (lf 1810637) (lf 6936804512115580141582) (lf 1810637) (lf 1810637)) (node (lf 9445881521099734106302) (lf 8560118002699601379364) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646727) (lf 3309873) (lf 8117504242315940200504) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1026938371710943318) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688581) (lf 138001326563388) (lf 51132458688581) (lf 51132458688581)) (node (lf 811083) (lf 1153025968144105492) (lf 811083) (lf 811083))) (node (node (lf 14027202705) (lf 3375461) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 100066161967158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761491) (lf 6936615359831718608908) (lf 1761491) (lf 1761491)) (node (lf 9445818464107209818288) (lf 7674737329858134196246) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064574753816586) (lf 100066162417718) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 100067235512366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526426882121) (lf 1153025967607234572) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775325369) (lf 140749836845088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29140078338083) (lf 1089588) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 1135009369000886330) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610177982622) (lf 1153030365788028942) (lf 122610177982622) (lf 122610177982622)) (node (lf 3260675) (lf 8191291207615796346916) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p35737 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202a8ffc84f03d147f60828136a3f717f48fbccf70f4a47dc8fcd1f9188e179c62b51f98bd217ac61a51f78f4e1e948facc63187217b46244b438caa2d0a8b1c16d02912fde0ef8817a2c6205a5c4c39f17112d565ed8b5517ed47ce16f82e11759222e4a1888aa3e31cfc8f7c943126724cc38d48df9276237a8f6c84b19f3251c4104ceb83c2237c666c93b109d32d61cc8bf6989b252440b4c37989a17a461b4c4d989a17b461e4b8187362d561ce8b8096872d0c5aa87250d1e1c7c37d86f90f2247b407f8ccd008e012467c8cb50c1a33aa8f0c38b071226a2666d14b0c6d2d0e5aa87250d1e1c7c6668b430cbe1bec37c86210f22188c12c80ff00920254013825904192d56392868f0e3e19a437c84550f1d2d0e8f087a918da33945a18b5517612d0e1c48b4317a533368f087250f521c7c8f6865f19ca0d643c98ccd02e2324417a8bd317622d0e1c58b42a3db1c9438f878f02e61e425aac38d16a947ae40b894910754796027883b026d478638f872523ca4782549ca8f15260252429c87f03d223ec42951e990b2202a8f2c65523c9203e4078127124220ca8b4c07522d223828f3c8df127623428f2c68f07b61bea42dc93b10b52afe55e8abf0129478e07c8094a3c319543c851df82e6025261bc5eb186d477616b82d50129476e3d185e1220d14ee28383f9085d14ce29987210a7547661fc83f30a6146e63d287630da21f7a8b8c7a70ba645c288cc7a30e92446287dd1b90fbd23664a188d8922f140487d48fd8d82134434289170989232e47e88caa2231afc2f487552221475e0b9825923ab03fc04a48a39156228a8b9c18b03ad25663d0839b22e51f164ac88990f3a1f143898364a3a744cc4a551d18dc20b0415b51ab8fce46aa8e7c38f2365473639182eb0a62102c01b51cb81ee035a8e4c6b30fe61ee28c9c4530129441623685010ba2170a881c7a922060e0488282eb05da464a8e3c84b108b251c42251c583c210dc8e1c851238345a403a51038f521a5c1378271220546fe4278891927622428dec38f233d45d61729174922f245c4a788c6912b23ec44a51bb827a02528dcc72906f546de35f87c29237246c34251918eca1f724a6c7a90e5e0bac17691910b892006400894ca36b1344371517f8f3e118c355917e900f201c4a587aea3671ea413583a906fd46c61358698a35f1054255519f8312467a8d6c7230e5e14d2473c95b11cd1f263ce87c8a3570e4c3d491a98e9217843dd51a78d8a1f22897c7a9225d469636687e2a3471d5c3e3518d8f5246328d0c7490a69467e3d482e5077a0df28cec5030a0a00da8cdc7a90336462a2bcc76d028e0ce22b9c5790e4e15ca8ccc6c70f3a1d5c1cf87c4a32f0f1c3ef519584a2092c3115111a2221f0a48ac807122a1a12477c6851296256c48a4803900623ba893c6ab0b921c262f5879d0e121eb44a5880711ce256489347098bd6119c362879d0e0a1c243e184ef0b5523a64a788e8a32711cc8c8c471006d463e237846b006d13be27788e8a31b0e3c1bf518b8a0e17dc2e251898eaa17b43e148c39256230a8c3c9610f8546163709183929a253c4925181a212248a8bfc95d100223a44ac8807129617243d687090b5545f63ce87c4a2f71db40a38332a2f345b44ac487b85ca0e3c8ba4805900a21ea8bbc26105860a5a887d10f0d0945d6349868f074e0dea8b9c2e106c91f0e3ce87c2a2e31d243db516f91ce45b64ad894a90f324ac43c516b869201d444991699242203a8b3c04901561264063420f808e092c10742a180b209341508232a2cb20bc8b1c9491099060e28385be8303060c0068180a2c303a40ef4117822e0454398515f82921db40a550ff8ed643fa8aec7290e5e15c28adc5590abe1cc28acd1591ec609247b75159848a091c7be5157808a05bc04a51558c621a62107c1ef041d454602d9150a2a70e2c1b3514fa29e3e8c21d8fb29f373e6c21a84331f393e6e7d3843b1f3545461fb842e86ef0aa41bb81f504e5453e221843f1f393d7e11c82471ebd453612382431e85452e02c824f012938d60cf81a51c6945262dd8698a28f11b434c5145889213c28a1c05b089a02527dfcfbf0dba3ed28a0c7a50ec61cc242cc94910b122e64a388b8a27f1e943ad913d8daa0edc3ef513b8f461adc3a387b8a2730d5c1ac8094a26f115c04a46718ce219dc38d8365226b24cc4a1889c918b23143428803123944ce4ad8898a2031e74170875706da44843e244ef90022572274c4e9011a13ba846d1010b8935ae8468d6b090e4242898c79d073a1b1c13287c922420da288bc6050e7e1aa488b512f86fa0dfc391868d0f7d44b63b68730a2571e9c23685c2a253051c0eb51278f3a1b1423387c30e2216aa892c7a30d7611b43df87210b85448e228878ea23b105431451158e7a1ab41c687ae91371e7488a43678f3a4474403894b06ce226c400895d222b1f1c3e487050cde1eba1b3c3670e164452890c95d223f253c44d511d8f3a22644ac83670e261f1a88dc2df06c944662f087b6a22f080c309511586d219dc3d751138f3a239c47488071002252c4ae87ad0cde1f0a888c68512ba443e4a78916a21b1cd435587aea2170b841b5510992b62562883c7490f7d44162e1872f0701440e2e191018a1a143c01b50ff8da608c431e50fd8ece1f9287dc5d30b79) (ReplayFast.packedGroup 6 0x1ae43a5927d882a188293dc765227949e639a92778d5617248e6916f0f5949d616f91eea47f178c35d87bca44f15742ce51fd8d76178c3db51cd89ee17248d1c4630b55465e1298214a2ef119c2d5511b82320522888c5070b79442e35287b4a20309941b650fb84a60832846c0f701b53d46130891a92b7422c3b990f2929f1cfc91f494985da47324a3c03b244d250e3ce911091fb117c47e46738f4e4232338c6730ce125063d290fa92770e6c88049398f4e3d4249bc7a5232d24d63d0911a925f013c8fe45ad8f3a16b2495c6c322ed24a63ce91a29243115427543698f420da2307c6050c1d081e01f8206841300fc1044205807e0812201c041080510060208400880b010420240bd807602f205cc03b017102ee01d80ba817f00ec05f4139809e04e209bc04f026d04ee027813a826b013c09a4129807a04a2065c04d0195033602680cc819f0134067421d80a2087210fc051043d086e028821a84470144111412b807a04aa203c041080d08860288220824f00f409349198f42442a20fc053083d10860298420883b014c20e442580a61092211c05308451f1e3ce87c69203253c480490f92b6246200cc921003122ce49088b290d32484434485d9242217240dc92110352436490890e90fb248443e48279242209a469c92111a522f649088bc8ffb24ec3fe48b192762432455c93b1161219e49d8866907b24ec41e4831927620c2443c8ab110d21d64558874923724ac48d4913925624a2481c9431281220e4a18882916f250c48148a9915222da488c8a91225239645488e491ab22a446a48c19152230247dc8fb122121fe47d887e90d723ec435485f91f6217a3fdc9490ff523ce4a488f2915f252445747f9928e1fe247bc94711ed22964a388a490c7251c431471b92721c6a48fc9370e35247649a871a923324bc38d4685923e1a12409c91d0d09204648c868480eb204c03a480b902201d2404c80b00e91ffe404807480331ffc00c47fd8ffa00623fdc7fb0031469e3ce91a686cb1e841b2436d8f420db21b5c7a106d51eb63cd87ac8f6b1e6c3da47b38f361eca886c79b22191f2e3ce87ca8b5f1e7c2d745b38f3e16ca2d5c79f0b5516c63cf85b08c23181430846138c0a184a8b1c05722c548ee3d2923aa44b1e9491251cb80aa472a5a1c7a3168514ee02d853aa34b1e948d251c98f4647228c8c7a52321457e02b915ea20f1e8c88351a98f4646a28c4c6c52311462e3d3918a83071e9c0c1437781660dda89ec7a5227908ce02c8232885f016c21747e18f4a1f823efc7a50fbd1f8e3d287e28fbb1e943ee47e58f4a1f9287ec7a521f917063d385c08b7f1e9c2df43838f520e0a2e2c7a70b8916f63d385bc8b871e9c2e149178f4e245a892c5d722491eee3d187ba81b3015406c40dd80aa03720a5c0570295053602b814c82a3015c0a8414f80ae053a06dc05501b5035602a80d481af015406b40c78086031a0a4c05702910836023820c842b011c10a4211808e0842109c0470425105e024841686f71ea41bd437d8f520df21bfc7a906fd0e063d48380a22b1e6c88a47bf8f461efa3dec7a30f791ee63d187b88f6f1e8c3db526b80aa49aa933c79b24cd319e3cd8c66a20b1e9c882524b808e492a90cc6b1243144fe3f5913ea4e722541a4527184f209d46a647f98ff20062937c0b10d3140d681a86dd2061142e832905d0ee640fa284c27104de1cc4284850b006d49b60de81b7014e031a935c0f90162035a934c2312469499e3cf87a1181549963a192638cbe1e3a930c6a9040609fa633c79f0f3a319a92fc05b0ae50d563a2859b0f250d4e1aa8352a4bb31142f68c54a4b743d4803860d21a9448e3a191230c4149663af85750e421e4a92bc75f0e8a49562c88792a4a73e843068f4ea4a313fc29b4799988a17ac63047978f2e1c743cc524f889611441fd4f7b82da05ac3c94f518e8a1404398435386a6025271fcf511c7e0bdc7bd524d9c7a367425e8e3aa49701f40138210a4931d142cc878e900f1e6c4035247875e0fa2519c39d073228ca922c9ab134a0e644d7524384ca4902911c761244549061ce86c70f8b1e6c3e24fc382be45aa6e6cfc3051a373291fc60511fe220430882ff0c7e0cec3c8523d8e761a943d7c79b0f5d48ee3ad92249f833f54760830b1f8148e64428873925621ca91bc2031fc11ec63cd87b0a237099488d52358caa1d7491052338caa45b636586fa8b5b13dc2f485ac8f8b1ebc8b687c4919324ac46448998bd21f0a403c807113148c61778730a45f1e84132839906c948b6280853880ef195403b522b85fe2416482892b110948a6481894310e124ce4a184f5126544d689a871aa403480403a522780ea480405f52258d9a1f7a911c35107620cc203bc74500ed48863658636a43f14042ea853880ef01dc90ec6cf05a61bea03bc077003e02143ae86cb0c6e1e441a88232a4370d443b08790a4331d0c32f86209fe74334860860d1fe5485e4958904904301344a388210199485642881e6901b24ec406807490ab23540f088a910a947a603a91e90409484e481894312a148460b58094a41f15742b181daa41b236c41cc947107124c64a789310e35203e4078074a4170784666cccd1079482646e882f929220ba903c5c9186148161c48b5296932d241c48b5aa40710f42c65201989a)) (q (ReplayFast.packedGroup 6 0x19caa1ac4f70b6550ce89c80950cd61e5aa18c75722f94f769ee893ca85f11b42de542d84aa0852a15c6cb0caa1be2948c1c90c0147368e685c9252150a63569427a58a1f0a381c39123911c0638186870e0150963d6916f22ed508e3f587dea8431d9c985541f806208caa0ec5f50fc9506e0b5814ea833254c48986de929b1714239894c91331d5444c54178ec24c2aa0ac6410ee9504e1798610a8231774883540f87224c22a06c7f50caa486a985c7a92615502e451896522f944763a5911ca8134f843085407a7c21dd2a02d17d0cfa0d92a01c7771206249aa00c7690c694ffe32686cb0df14ff63669190a7f7080c48e92170c214fe648d891ca7ef095c10a53f585ba243a9f9c64f0f294fc61318364a7df18fc9f6c2c10dc14fae20a9218a7d307bc11953e788da11c420b53dfa7be2582480c90112494d0e9a1895ea7cb190430893e10eed49f62ef841524fa14cc29c845927c713fc2ce460f8c82183a9f0c901127d199635c84ab0966188407e86670cca02529efc9130dc14f7688487c2a7b71cf41c487aea30346043e153d9882a14e29ebc50725ad4aa632e92a90c791df63c1877d0e611e1607181de8eff05ac3c687850efe18dc18f93d5829a4f4e08e811b0e614f4600a800d097a033420e93cf918220aa9e6c269045a4f2e36982b6a79305b42b1814a896b041409444ad896a1a2c256485581e2215426e53c785d609bc1c053c582524f0e1a293c1912a20d29dfc43307de049c9c78400a77b00b406353bb81e247fa9dcc00501754ede0b5824f063e0d6a9dac83902694ece01d80ed0ffd127630a849d082d4ec6074803b009e0414407537b84ba05cc3c6937aa75f01cc037806b275b33ac2c253ab9182210a9bcc6d10fc9215e9bc8856a7531004454881ea74f023c2ce53a58a221cc29d1d053098237729d0c0ff09e54e7e044859ca73b03f4278539b826a004c10d53998e8a1e429cbc5010baa4e560c585bea50b11b494253938e3a1c9c29a53918d0e1a44258538f915220da9c6c6dd21f14e2e049808b09e1461634f9184a71310e440653878ed61b4c1188636a70b125c2528698866f090401f804f02b24702197c3370e520cba9c1c25d08b21e34336538183da01ac435821ea6ff144c2918730a6fb0b0c56e537b85ce0d6a9bcc86304394d1e07a9346a6ef047c3985375806610ba9b9c105024d4dc630c8210903b186c336420580e201b4039820510be20d440e8129001a02e29b4c07100da003c0099368a6df158c95d536d86420c5c398536b903202e29b4c0b91036049a9b3c107024d23e641388f8a6cb196427853638ad610ba9adc2f726b54d8641d882f024d4d7e00680baa6bb0414093882d107224ba9adc07100e60824095935990be20d29abc30b03da087a9a9c09926a54d566268822a6a703349a98822908f042c0bf8137107a211a9a9cc4d01754d4605280f501ad4d3e3878717269b45f49a5d12106c946168c287aca693095410851938092464a9a3c0a5018d4d162838574a687240c3bb52d58bd24b529a0c5e918b54cfe3898364a67b042c09a533b81ca038c7b55339813e033299bc0f101ce3702725c03d008200fc72553358636053a999c72f0ae94cc6481895ea65f07b4102532d8bbe14d2995c7a905ca44b2994d1790f614c9e094882f10754c9636387caa647220c1805321867e0c0298fc2e506654c7612191c0a6370e441d3c2e5074e0df298cc7330f614c5e1d6838f06fa0dfc39486930fbd206e40d8832a62b1d3c3e345098a120dea989c23106714c4635587b2a61f04640a5530d85ba0c3a985c2e50e614c2617283a706f54c1e22c866ca60b080c39f8610a6070b748f746838d060db2980c3a706a20e3c1f252ff871224d297ec6c70f9124de3b386d5126d4bee10182fea5f31d141a88792a5ef1da439851958e864652977c73d0d5a4bba97ac6ab18554bce1c181a906f54b6e36a92daa5231aac94852f182d20522977c38d0f693d463648f50a5db09c41bf52eb921e252a974c0f12387470c0ef52e787e614da972c16d029d4b8e0468416a5c314d4299874b082d4b7e27f8534a5bb102c2985299a5321f9296dc3b70fc94b6613182df06d54b5e23685d90b854b563a787350ce94b4e352873b0f59178e2f187bea5a302bc06e52cf84de09c48ce51958eba4652966c64f24f91f763b186d10fb9444e1d492968ceb444c2d586750cf61eb48bc87c2a59718fc20c8634a32b193c8ca52bd872a1ef28cac6350c761a1c3699195257a08ca964c57d0ee94b1e2808530a58b45e43d752c383e60832960c195071e440a95fc6bd0d314af60f78622a5770fcc21752b98ba21404946927d082a11642ce81710a714ade36887630896116431a52b58da21d8c31e863504a219b2959c4ff0a614ac61db91b8a55f3ed4956cfab097a372a955c25104654aa60fb8232a54f23a42d552a5880222a403a52a38d6e1d1c3db51238cca448a48fc803123d4a8605680d4a53f1d142cc8792a53b200449f529b82d6052294cc69306fd4a5e135837aa52b4a442d75293815a037293ec6b924f921fe405887f0599256e4ad90f8a52345bc3da528f872a46a2946c5010ba21054298528b8ff6208a8d7c6b9235d4a2605680d6a50f0b441678094a50b1744941c5010b791f8e1db86d50fc54a0635587aca4ff) (q (ReplayFast.packedGroup 6 0x55f63b5863caaf717ec9bc55798da24de42b5863ca3bf09648ef5577882e00bc06355758aca05322c3c31f0ab605322c1c58300e2161aab9c44101e61ffaab8c74b0c4d55be190835b0ebe053228dc51b0a5e1cc2944c1bf251155b62a1956d045308a42c2556d8a8612ec20e556b8ee60d22ab4c04f02b62032ab3c23d0c1a55960f68206aac71d0c311556181ee0364a3c926eaabf03e4aaec1c7251105860838161024d556e12481671019556602088ab101a002c200536981ee4a82102d3690409555e17b812a9043212c0068820aaab3134a8c5553851a51c2aa8c47709d552de038806d296d547607c80d8a26f03f4a8e40b584b644da059c0b501661a62aa7c74b2a3d553624d81bcaa9700d4108554981f213aaaa3c6b50d31551621d8485116722cc20055438eca4892aa0c6d507961f7a248c45f092154fe39087270f254e7e0068134857b02349cf42b5857a1a4c15a553d8c9e4e1aa9dcb1b0bf630d23dfc6b70f7d54e64b287c8aa6f1fd432a8796a52f0b9494b55358a0e17d42de55338e460ccaa98c6b504b61bd48c984aaaa5f1a7c9ed552d8e6a509aa95c265127544462fb9110a6c304149b0552988760fbc25d831caa4f05549b9515fa2be159c39855258ad6052aa91c7ed244923860b5831b0291162e470858aaa433134a79551f8d62188aa8ec49f018d4dde0909376aa371224a8cc0992a31447635c911caa33038405d54ef87de53baa8bc4bb29dd54560f6821aaa27010421d91c097ef2fdc05d551188960252a52c09f2949543e01d80f12a1b055ca5e550b839a4d42a84c8c100e9541e21f91c2aa0b1b5c27454ff806653faa81c0f901ad540644a834aa9ff158c21754fd8c360842459c8b30b0953ee0b9878d06b5524e2109493080953e6224842ea9ef113421748f9893e13aa2f8c0e7097e168406688f90be153d60768487017553ce04d80baa9e30574a695497890a525aa77c435083953b62d08b22a9d7055ca74d20b026d539e12e8094a9cb1754a35c5010b854d860aa936128d5538e04c80e10199538632f86b10df5537e2ea85fea9bb4f4c0a551bf83be46fc1a454db905e5352a6cc32506561cc291dc7e92475535e225842ea9ab21340f454d3820a51daa68c4850801533e0df949c863b153c20e4313863a0c4c39854c9989a22bca6454cd8ece1f824d1c5010b7d26864d189a10129532e9b6814ca9931234200801101754e260299388a98f07cc17754c58036008c04a54c3886a12ec26e54b1838652c29e0d3c10255530600a800d091a4ea405d54bf891a02eaa5ec04f238552ee1fa8416a973014c1f792a4a96f01cc13b9369040e216c42e8819106602e40068126a96b30a462d85c918d952ce0ae9366815702a40558698a9631584a4e54af8c36105aa56c4bf019952ae07880e71b8552a614a80caa94f092ca2254a5897a0332407c03d101d528e01e81610882203aa50c3ef083d527e3a487baa93b05b4987549b89fe15eaa4cc45509e5525e21983ef083a52562009493915e22ea14fc29f054e1a62a48c1c3261d523e2a48136a91b03f424b80ab018d0a1608382f7025109f613e867705092076229881c8c331864107548b82da15840a554899016521e44a8344a90b00fc0ad804f088a4c72a41c1570216482c09a520982c2049c90485848acf159c08e814aa90304648b1547f846e07b4104547d89fe16443a28536a8f705549ae5479815e0a7c06c547783c245940935475888e4aea89bc0ff226d51ce020843d238151c604f80caa8df0bd40af8128a8db0554a35c10502694cbe17d932ea8d320cc093546781d2026c05c51e983da47a2a32c809105e04aaa31c0a501b1518648d889f06d5483609b920d0b09517e07091c0a8bb03a404d8bf70171516e8998880a8b3055c09b5457989a02e2a2ac44f082d51362fd944b88aa4e7c2785169889e03f424f84f29c1f03f42754c8b8cd21be255ac8630ffd28362f68b1a940f115c37a89c381fe13c23dfc7470f7d225e0c9818f006d1dfe35f874f22f918ce2f48c0080c3013c0308dba8c6345a42c245898d0e1a3415d4229917a2382030cc8b00a601446ff8dd90c5e18c4319944b00c21e3c3c885630efd018664580511bb2014c6ff863328964f4c31789c300c2381ca27832704524dfca22862680c3270c30580511bb24edc6f38c8b00a637fc319944b27a618bc707805d00c2017c3b9864b1222243444b88e10b1251340a683050691270e0288dd9276e379c0298dff0c5e383c1078dd5140e381c3b98a0d156a080c4e1545383ee0bba503c0511bb2083c6ea8c8b00a637fc319944b27a618bc707944f064e1cc49bf8515140d512e0298dff00a237643178e0f0c66322c39187450e964edc1078de71baa512c703937f0a4e281e6fd8a071b51512e3a5874528961dcc6fd8a0d0a5e514617b8da8a89f05b42b1814ca89b0174030816d0b1a381a2c4c0531bfe0174030853d0ac61624703544b8ee6183455a48b391662382503c2f70c1a281aa24c3b507d1511e0f3884d105e04a2a22c1ef041947f63a491fca8870b943b58332a8830bac137837aa55718f49558634a87f18a412b86208c1f1cdc307543d9aee3fac13b9042a8770f9437b83e2a8731bbc374869883bb015c02a81dca86f066c4a6819b0ce60e0a4a6c72f129919ce34b826f04e2) (ReplayFast.packedGroup 6 0x4d32b5ac2c327bd0bc630882f10eed5ace2f58c22ad631a8c3508b5ca7f71d3c3ce86050c824fea3dec6b30fe61ef2b57c36b2d5b44cc47f541da83a1a44a9a56ab84da0afab54c95d223e4fc2b53c84b03cd5a9632686faad471b2422f8914ac1f119cb0756a18bfe1f82b4fc2d305695a76172838f22255a6e666813aad331764a1756978d8e54b2b4ac6b10c415a4e36296918d5a54b2098c13103a55a3ea3181d8881b10341fd568d900244522e2c19308e61712b45c5e52a5956ee1c795baa4830e2c13186ad24815a262f48b1ead0f0654b42c38f074d5a0e132836aa5d70b7c97593daad031a7448d567f8d5a5672b3ec1b7037a029c0ce567b849a0b62b3cc7670766548ab3bcc2f188a1344639566facde2ee2b3ac1f30e6157e617395f8ace7062cb34563baa6a1a44b1d5671a16a42fc3b99072acdf2f2c2688bbca7fb17d49fe566d833659a2b35c7650e6159a62fb8182accf16f40d485c4accb09cc34c566389a230d2b30c6d5283b1d94a0e55af82d256bab2fc6c7258959764aa9280acb71aacace534f8f3a4d3ab2cc393233d58de3d0911f2c6d595e363917cacab0f14ad84a0d941a2c7ab24c6c72c91594e35f869f2589594644e9650a69f4d3c38d91ef114659464af9404a69f1a049a7564f8d524fe2b26c1db03ae592e05680d8ac931b145c7564783520694258564588ce3d42994d32922f9590e5978b230bd62c6ab20c5eb17f902f604c80e1017946c63d286d5236158fe2fd87e0ac7b06242ff563b8bea4642b1cc3c90ece1f7aaebc5f90786066caeb56378e2e24c2894c5fb225158d60e987d703a9580e08281552c0558ceae392aaac6308341738338a7eb1d4c9fa48c58da218d2248c8c5092147963fd815523c958a63b286d52c5158be2fd87e4ac5317ecb14562d8092011c314562b8daa58a61e587e4ac4f0f240a385fb03b558966998f87090e3e0ab11c7731f1d588623684b0ac3f4d1c0d9561d8c9a4e1ab0dc88712ad1c5e340871706c915162a291eea7df08b49f756198e42170ab0bc44309b958563ae8634ac27058c8e1561188be246ab07c6c9123521a64348850ac1b016402d863cac17086c434883eac1312e448d449389b603a4371867b0925581e0669605a3da07825fbc09b01d22fdab01d3270269511e083815d288d189635c8624a46300cc01a9230ac030f1498955ff827a05d28ddc1d903ae03448dd55fd8a0e1cc2afdc035081a56e2afcc2e9006d57de3b5863aabeb1b04af755f384620cc2af8c0f129054f9635182030c824f943088713245557be26886de9203240436f55ed8da21d8c31b55ebaaba0afaaf4c80d27750f1e36a83c721f911f623e86e2abcf00cc0ce55e5a6ee06728a3c6b5228d4c0e3a99302abc71da491055e181f6031aaefc6af1235577608c88e087eb0fd423a55db88ce16ca8dac6c123695766135837e8ce719cc4a68380abaf0e0c34986970fca1c9c2e255d5893212a434c53e58d3a4f92ae9c6870d2212aaae8c6c30dc1573e32795cd8eba18da94bc1bd01f649b21ddc3bb252d572e03a88d509b9572631f81fd0c45571e02d842d006d571634885c4ab8705b40a553cb84624f2a989c76b2625570602b805503b556fe8ae91630af556f60c4837eab7706241be55b98c5250fc10655b784d60f041c152a7913213dc2f492a712b956d690b89130c2209d437055b382d6052aad8c2310ed64e1c198863f06761dda9f7c6d3056e4fbc31b55af8222052a44bd38721fe113429d91510b851706352873b0c21143e28688970b7e17042878473006d143628684710b7956b634e8641242e244c30784850dbd56ae9a1877ea8c31e84a3053df8d7e1a743bf864127bd47463699387046218fc8e85583929619f4ac155a9a1fe53dc9c355a78e7e1904acc529588c6172494a55a58f7a1eec343871d0fbd500ea0186e0a7c31aa439f86412b324f8498255a38c820e7cacc93310efd56861c6826105864454930959f90ea255a962d2c522f956769ed91d325fd566e1da83e6a7e30b7c1c393f090930064424817eab330cfc3a98776a8671fd4a1946658e861992284c7a90a1125263978948ab0b1a7cac248b3887a22caacbc165275952e621994b8ab2b0574a3b53c582be4f12954c729255149f63a5927c91fb1a8447e540b8eae502aab5c1672ad5556e222955aa9d7042ca7545f1813e17c2a96c74f2a59532607494c8ab27055c0f046338c66301a9e8c0e727a14ec60ab93b0ab23058c3c2558f889e13aa9a7c679269d4ae63a592b8ab130b84ac455878da2561aa18c6bf286155e63b295788b0f05b42c3556f82d655baaabc15f2aad0a160af8284a94b039ca5254ad81ce52b2a50c43f2941523e0ad948ea65f08dc997558d82ba049a9a9c0e126a5562e11e821ca5f31d8497c557b8ec655eaabac16d2ae953f612b94fc893b115c24e537184ae4dc240ec257103953ee12e94faa95f114ca57460f8d3a183a9ffc6b127fd4d8e2249362a677039c99d533781e64cda99ac16b26694bd634f92f4a59b1d0c966528d8e964a32497c155125d4fa612593e8a8f303dca3c4061809a0182a31c0f528c54de63b19378a8231aeca084b438d122d0aa05c39b28162562ac4c26307360d92ac3c763255556169629430ab0744cc1b255818bb61efa337c66f0cee4d32abfc1892365)))) (q (q (ReplayFast.packedGroup 6 0x521e12085c09083521c42056558e661c8cb2a57cdab5a4a9a998c6a91ea12f961ea8700970b1b143638b84956b1d3c2d693312829088655a8220972f2e5c9c38be4a2f345e43e456ff87165bfa99fc7c90f8e19f499f57cb875a548abe4c18b25ad4c9e0828155264d5f1e354891aa26b1e74170913512b15cce302838b2e66254c91e57c58d7e1f22be1c6a528495f063ab96feaf7f0edca9157bd889a5eee12b866cabe71c8c38e95f2af731bac34c57b78772548abdac6cf2f670b4c37e57b188aa270abd7c6c50bd61f0a9a1c74f268616b25c9c6c10d862e4abd6c7450f25448e3a186cd0eb6448abd5c3b72cc15ea63af8794922f17544d1891703425e9e34591da90ff21fc12282470eed475e3f8928ea2471ac432f94e124ca448c37c91d70f215e962c885feaf4702ccaf257a19036549abcfc1192f3b02b40ce579b897a3c1abccc49f0a6553361d994cca9cf115ca7357978eaa46dabcac18b22095e4e1e494ccaf23179c93b578f86a21d843c9578d827a0d3c199578b8e9e1f0abc4c39528215a6628385f72d315e1e2ef8530af0b1d2c31152638e961d7c2c887f524c544663599118af071acc3f99118af0307e4177577f89fe16442ba577d849a07d414d8232a3d308dc8f4539b907a219c9cd577b8132032abbcc14f02921d7c9e9577784063fc2bbac95325015bde977838d04065bdc4a8565d900659728bbc4f70bce45dabb9c5c124264b4abb8c3fd024a14e2bb7c913113d000e90680030c615db68b2812aaed70414407576988c6246a42bc23710ad5b161e196c4abf71ae4afd51478f4e451aab5c2492ad5554e0729552a7a310d49e8575f8fda5d7ab8fc7552e3d58fe3b2963eab770eacadd53058d524c122c3c11d0b0d4d260f99348a4571aa4982820324555d9e35a86faaecb193493f5763ac9a03dc0ed5761829a00ac06c575f877217e48d2442b8d6219343b486cb0df61be431a82d7085613aabaec68d057d23163b188c491e323ac47891ef11461a041b555318d6a1be4a9886fe96f70e1c5bd575b8fda4692249c0ef092558b635b962c8923117c248557b877255eabacc7a50eca1cc42bd915d2eaf05b49e98148aeab1d941dc963ea45f0b84917575384ca0d928dac6a123695d4648b868b220d5d3e2ed9672ae9b0fcc20b4683a23e23a4341574b8bfa0752ba4c6bf0dbd5d1e07491c2a5931a845b045318e9649fc20a863f259214c2ba2c5d513455d0e1da83e2a41b056c90656f989ae13129a7c17703711a0e34185b2861f0c3c9a783892df22d02ba0c18b036d5c960f794fcac231aacb08430f861e5c945ba57378e624ddc1775729882e14e2b92c30f07361d4c62286c522fa257488f9728adf30e2c9a7430f8f420b843a9972507361dfc4af8961242e1d242f09737061e1efcb7c8b6eae6f240cb9b56f9861e17843df839b2e4a5aa45e4873707361dfc4ae911f12c21afc35196f8ae4b0c3c2f087bf23521fcc1cd8c6916e25cecb92573f8d2212cab9ec7a10d8e099448d573b8e6e0b8419f820327e20e1cb9cd6f711395cde302873712665cc2b9ac6b723b5566639c95988b531c542d497338f42098c351891aadf35be4ac457318c1e50541fe857d0a61505639b9414ae5f174ca4f572dae522dd2b95c4510a715ca69f88bceae4f05dc0ea572597962efe3a491c8968f1754b39430f870a4d3c1878395070a2d1c1318bbf28155c8e45189651142200c27b85e90f9619ee33d85b2aca31da42ba534f8ea61cd4b7f430f8e720c3a42bc1ed10ae0822187c3850ea60e6c170934f2ca2240c4458883067e56641808779061e0414222854124112efe3628bbeae431acc3f9921cae37098cb8d571f8d8a17b43e54b918d8e2e42b8ec3b503ad5bfe170839b0cde1ebcb7f9700ae371afca0557198ed21b4c31b5717811602241ad57158ed210ac2b84b918d8a2e42150c3eb05420f92b89c6cb0c715c46a3a8638ae1f195c3b486cb085618d2b86c33b07d5566e169959aae1707540eb83b528c554ae363952aae13061c06981d8921f06140a181d685c71824171890eae0f030c0c381b8ae0b030c23784b0adaf0224b6b570382d20532986c33f26195c0633792c4adff252c33e913312b150063699400adfb212c0f156dfadbe0d92b7dd11112c15b7e8e987b4ad4b1b2cb524cabadbe32aaac2c6bf2b095be632095b4adef220c17f56f596a644545d753fd8fda4ff2b79d5c70c795bc62ed92c0addf1a7c3d656ed871a2bd2b1ec1952c795bae12c91568bc71aec2f156e981120b62b73c6bf0d8a3102b72c05700aa074ab71c049008612ca991d32312a15b868849189187156061ca9580ab4b1f9cad256df82f205ec0f256a9ad521dfab6ec50725ed5b6e1018fd6adb3098ca0556d7827e5932b6ac3950f795b4e2688bfcada317b45fe52cb88be1b7c96584c483cb006442881e383c601a40f256cf929644248c48be0a7df09a49f756cd871a4b12b65d3512abe12c2b64c16b02995a9635896a4ad8f0994b5154078c82501c30755bd872656f2888c7a104c6577a2ebc46d0bae4442aefc45f2bbd5b162fc94368b5b1d3c8db44ef8b5a13bc44c56c38d7e2262914d22924c15b0616f8302ad7f0b04b5ec33b07d15aee10193052d732414181545b85be098c101836b28b60c0ab5bc2df0e9e4d361ce86c704ca) (ReplayFast.packedGroup 6 0x2dcc3df826318d6181438c86851022258443a88b70e1a2fbc3b68731179a0b9c1c3873f0406084c7f48283091a184a2f1cb730b4a31dc2f1978318e1178e4028c1104c6175c63c86bf1132257c3aa84f70b4a31dc4028c110f420e5435b867f08c630b42f18bcd0e6649d235bc5d718f21afc44c89610b4a31dc4028c110f424a9c38c85c70f7e31aa2ebcc430b4a31dc2eb86bb185a118c35b8c6b0c0a20146088b7304c61acc638869b0f421b0488789251142314c595962917420b0c8da48a18bae1a6c2d28c770d6e31ac30286bb185a118c4028c110f422dcc13186b318e21b0440888b70d0e179c47e84190ec6241c31a47198c0a5a022ebcc430b4a31dc3f385d718a65d5459545d78b4a31dc2eb880322ee171c95e45b18c0a1a94477923c8b4b169425b8a9f165516965b988a118e212dcb628c2d0b62169459583b90ec646e4abd871926f116c64028c110b622fbc1708b730d5a0e2c131836b1146255c4b145b196e61ab44028c110716098c5e682df0e7a16c4403c80706d516c65b985b1096e0ecc3b388a118e25b1461685a516565f4c2fd91b90e33310c360880518222dcc3e9973318d619463a5911d24fe57eca538651085e18f22d8c4b707661ab44028c110716098c2eb88030b6205dc5958c4322ee44a462945b18bae200c4028c1126960dac38c85b0914312dc4028c112cf22fbc1709701100a3044131838b06ca228c4ab86ad11415c0625b87ed072e46e2b62cb2b0b922a7e54f957b18a54d2e45189570f652a7e2eb880322ee310a25bc4b70d5a2dca25bc80518225fa425b8c7118f220146088a9f073a0e6c5d08bef2c3a4e1c5b98c6b0c7e48f45e691bb92a6485c9824a9f98f25b1463c880518225ce43e24963900a3044450d3db179912de63c84b716e51f163e289630e164d2a25bc805182222844028c110716098c35f869f12c60e7425b8ba092c745f438287c4896f5c045f783af100a30441c582630d7e1a7c54f8a9d1656258c4a9894b242e244c899938721fe474431f844d096e46dc5e685e505be4c141b58c6b02ee194c8dd57018d7e2014608839b0eae45f4450c95d10022282a18c38b2b111c361cd94308baf175c63b870d18e225544b1c80518222286a978bcc8baf2f34bbb870d2de24a3c6388c790d7e5c044b188a1100a30445b993f1070e56241cb839d06d62fbc5d08b2b02ee175c3e185e503ae051c621918918a55dde4028c112e73098c5b956f18fce4a3ab22c69f0f5d487616f9404920f18fcbbb470d8e1a59144838b732de230b435a921d0c7e5ce46359777a60a2f32b9cc70d2c8a0b4cb5256f1ac8a1c346219739100a30445b9826305a61e84b7896a518d55ce636292b118f11c36450880518222e84b9c8bef07321c32b9cc8a1100a3044b3c8c79073a1c363868b72ae03201460882df17995bc630286a708be204ab62c6c5188559165b987f318ee255488a8bccabfb18f431b83f729ed250634f959c8f731d243dc492b85be4bfc1c4873d2e71201654f8a9d100a0e3c8d983a7128231e41d691ab18ee4aac495518d84ba0d6a4a0d18d2bfa1f04402838f074e4f1c8d98a9f153a0df41bf872905da1a4c1388bcd125658cc63b8c53188617b44a096f10bf957f6402838f074e46cc54f8a9d231a4aae9e3837d06fe1c8c39482ed0d1a1a4c13895b925560fcc01b558385d609bc1c1518d87562caa888c40f0a7124ae635944112562dcc5e68213071a080c7f1494192562dcc63582132eed19ee88488e709ee17a433d889892572f344958b2a925b231495a861707f524ae4958c7716e61ab43cd8397153e2a74add87230e520b9417582ed128231e4b62952318be31c462184670d8244444a9892d04be1a34349827104d6246c01b92ab0c0a0fccadc8c6aa22344545b9496583124c5a496ca9f153a5b1462f846716e631dc356879b12a6252c49688e726f217942d9817723192506add892b18860b945f7875718ee1cf45b9838d0d5a2a7c54e86c512821b141728bef0eae31dc39e8b73071a1ab462f85eb284d25060cd894d0bca509a33ac5e90eaa19d2496c4f718a61c54b148ba12c8a310a495d1ab18f224ac5d0839f17de46f4595492b872e09acade8b2a90ef1b341d687ed128116c62d88467188520160c48b2a8f931e9cafe45d78eae2fbc87f9387089a1b4c118875518a62a7c54e85d7075e0adc1f0928702820cba2ebc75717de1d54629874d153e2a7434985d7174243fc118826904da10b4b7995f9028a0ebc98945d78eaa314c3878705073a1b1c386889f114625943e48c430bd644449208b2b18be30b42eb8c768e1b4fc45e644b78d261d5c5f7875518a61d3454f8a9d096e2e8487f823104d209b421695c72bf2051419c44b78d461afc131874d0e1a1c3c1ce82c32b06085c495887710f220148878961125a1f2437184b71885560e3518637179a18fc9f8976f0dc119be33797012b061ebabf4c38917995ef631e97bd0c6d5f9e8e9975280bb20c43fe805d025147a602891e8ab8b57143f257e5a3a648f2bf1c6052d8e248caf757e181fa4512af7c6c12bdd5f7e36592aaa663181499856c78f425b1abeec4ab036212ba37dc6f90df603fc27557db8d2e12aabecd0510c1a3f4abebc4bd1f095f560c58602afa70ecc9bc55ef8c8257babe8c39d27bd5f3e14180eb04fd)) (q (ReplayFast.packedGroup 6 0x11402480870e9217749f1581b81060114024808727c714cc9f18538af87011c024874b0d6218a2bd5c501008a01243a49820953b2a7455547ef8102010c02480870bba47f425687ef09e147c630291f09f9f09e47e7562b8106011402480870e3a606a54ed13f153a608c39397ab0bca58ac4c857abb03a2a8c39a80450092020c89f8087304613fc2ce85330b8e5eac0238a79150e5f0c93c911d14a1608ec11913f0106011402480870a6e1674b148990b0475eacc0e8aa3227e020c0228049010e1c74399874b132258a4b15859d0bca14cc2e397c394f22a1c5318a8f09ee5f0abd5d13f008a0124bd585d50a655eae04180872f561672c10c5d30a71607e0228049243d1ece34f87b2b03b44fc04180450092021c3a487e7227a606e39387650b3a14da94ac6ab252960667a282fb1ee5604e3978538a7631c743938538a4a7090c21f93b09f73494c7dc581184f626a2c07c4f1095958b65218747149158065138747145d2a0e35286ad137921be302891510de49824c5c98b012a604c91485e513160254b1683c53032051c541804700925804c07872330225442c0cd81313160254c0bca63302b17b453c5813931602542f283c7155548a69148a86b0234e1c34586970c524f2c169866cb01f4e1c118878d065d48a62f58a6295071db40a385750e5e580253bcabf0bda29a2539d305070e48a252fca770bda297a52eca5d0bd229ca52eca830bd62972539c5e714e558b64c5899101291d1e3a3962c931717941e3898b00aa015cc0789a0931b016402a86970d220afa4c5c05500ae17944c6898b301f0f140ed498b931617b44c4498d80b6016402b85e50eda15ec397850706720f144c485eb131959ee07b967aae9b111cba6515581b202bc0589154a8bf00ec026945ea6b34d64142580d81ce544ac05c5150a4e1cc2a09c6410d7e1a943a791b712c254b49a19217282551fe0f6806d00d621ac42f88fb043e51fc19f864ab0130fbc20e560bac1604d2bfdd7fb2965601ea6a95bf989a20bcadf80bab00b03a440dd4b3103653cac01c4352bd160060839594afff10d48e057fd88724702bfdc82f2ff321340f157f7a9b604aaa90d52110115fd607b955cafe7041c40757f184ba464abf7c5490b095aee39f96baafdb110426e91e70b095fae2a48630afd30c249b0520d82164832bc6c6f109e15e2e12e9156aed70554bb5482990d620a23dac38b0f69287e1858a1eaef720e4b7e5555aaaa2132bbbc0e929d55d3e0b8973988aa1672aebc1112bad5c8e070977aa54306fc950570181e20782429c23b0616086a165c0ef10a60b2ab71c0ef03bd5b7637091832c8931f634f86a518f95b160718bd7ac0a032a5bdc0e32c0a51c25a4cb4918422dec5eb56ad90ea0a0a5dbd3052d5a4fc25a4cb49071a0e2c5db5681a40e31eab36d305116e58664a89114ac2b10d440755db8afa14da9e2c2f72789481e9038c62abaf0734a4555c585be0e2417f55bf801a5632adbc45509e15606074957f82ba077a8f1c45523c553fe7aa8d3d04ee3dc2a1bd05b200609dc6c7534b89fe4d2a1dec189077a0b940a395b70102006c06c81d2a85f16443c7512dabf244b296ac4f725a919ae334866b012943868748e09097a438298cce050982437a6bdd0ed21ca12f47064d4f8a0e50ba62fc7f30f6d307619782ee966b1b14bc54b218da21d8cb064b1d8caa5852536c44b29fe513a094cd4f1af6358c18c824f0465004e09480130411253602b805b0af519ce5368a6b006d07760ee8c1d181e19cc59085ed163919ce2f28ac51586317a1e0c7292b7d07766078c1d0bca07741d58b3483bb303c0cd85e50782077454b94368783303c1e083bd03361794abf895d10022a5c54d894d0ce60e1498c557f973e46645f653198f4e31042f68c512cda5b742e39318a5174a2c06654cb8eda0b9c3984c1d983a0ee4a6555118316462aa65cb0d075a307660e8b28a6971d149954c1d8bca303c0cd95d70e521cbcae24b35983a2cd45628ac3286d11a623485b2a5e31d8449c52bd8a86152478552758132581a916c1710222158428a85272995476624484bf26a545c6185821ea2530444978512580b6544263cc3fb228a12aa63bc6970d1a5b8a638d71707c531ae1c7872f06f9317e0ca838f0ce5314e0e09480988705aca484c2da1fe30468ec95a897df177c0de4ba191be16325b9c70f12352cae1c58263073a2a7e36387c492c70e3cabf490784b20b6247ec6ad2d9923be2e4928091430e34a13489787625e32341c33103820cd21b6c5e909ee5c8c341836d100b257433e87ca8e1b13dcaed470b85be1cf4b6f46bb8e161eba2d2c5a518be201459585a518be17542d28c5f0e1a1aec63b470d979a169462f870d185a0e54892880583162caa386c70d11421abc5b9470d8b4a317c2ed870d100a30443f38c7907360e745958bef1742062cba7889691432dcc2d28c5f0bb6201460893f1113e227490b88831142560463548a1900a30441c382df0b4a317c39f820311411c363868b2a9143184c18183fd024a1d249164811845e55f2386c5a518be062c2eb8c770baa1aee4d185f9096d1ade9f885e3a2425c7a2ebc5db22e20e5434596190f7516962d28c77072a178c62984ff0b4a31dc3a485d718f21e8c4028c110f4250448e48c2d18e2118c35f86a10bc2) (q (ReplayFast.packedGroup 6 0x12431246a7871212da2eec045008606240d944b7873a1c2203bc07714a2177c2ee407780ee1afc3e0804500921a9c25b874528fa29e452e981f150d1a9e0ee89df0bba171c03b87352dde252c884877f23320e745108991237a28f22eec0770dae1eac3e080830102021404388d708ee13cc2ee87f730361d2c33686a710fe16922eec8d7008a012403b874528fa14e428085dd11de5e5c53c48efa2fe2a1a46bca5100ee1b5c04080430092021cc07487f8c822a4a342d57114ad01de03b8a9688ff0e343558605040621fc88b847f25de254c4398969123511fe23f848d2d5a1a1243fc38d0d5623fc48488b7122a21d44a8828309064bba03bd7c313b601dc0ee887f11ae23bc4ee912713ad23be02280430baa06541c781ba91af26e44ed887f00ee1aac022804911de285c1c691151296442446b874f0eaa2acca3e8a7e91af466451386c70f82020c0408085010e509c4cb83bd11ad23be13086c700ee1aac3ce860513a60e344f2910f123625744a9919911de261a4f2c45f13e9274e13086c700ee1e7491e85b112a6117c90b89d30902445c4fa49d3a47a252c884919912a621cc03b82610d8e1e742d884630d560a0c101898793f65a1c4f7487f80ee1aac43f89d3135e261c52149d3a3c2490a4c3c6050d8e1aac3ce826114be49044a989f3242e21cc48d838d0406445c4b4c481050521fe03b86ab03ba00e44b489cd134a27944e98987071a4454101826312620b7c4a98951242e21cc4418903222e4c1413f97cf2b8a0c0c1ff824902be21fc8b549db8e761cf450b498783ba0114024874f0eaa27a4a3e89da80ef01dc4dc47c58d962c72384c265153d0bfe1c587c480ef1ab40ee80770eae0bfc4f38a09073e1b1c39e96cc85ff02140ee801f060a08cc91a81dd008e012454785a513fe445416e833f071a25444a588831206442417f95992332080c31f957113c901de03b8a8f13fe294488a894b22121ab42d2898723122cd453c85e524521c246a74987871a1ab40ee89d70d8e4904a968a37130e605a547c7350e7a282a50bd7c3140901de54b87f500ee1ad450b8a818e8a5032535c38f261129a61ce92fe943b0b748f84a198c7e5d224fcc7430c4d26c60a3832e9317271c3a389bc92631d5cb7f4555808601244d889bf095a1334ba444758d7e1b821ddd2ef2426445a0eec1dd14d62a8c4fc855512621a7c0248475008a51f42aa898b07761ebc39e89fe93f3155423a8049008a51f44c5923d07770e141dd91e1135d262e04280830102021c4c58a9d129644244fc9797136527e623a9269137d155623a8049008a51f43568475010a020c040808713162a74934953d270e18fc2aa896112ba200488a8a09140a1afc39d95b5247915562aa966d14125e5c4fc455595625e5c53f41dd8aaa28840ee8747151d077602484750aaa011c0ee8a19157107760ee89b8926311d402489bd243226fa0eec555126228744ae8a9d03ba1b140248475008e286453441dd953a1d5c0248475008a51f43e080830102021404387c311ae2a743ab917d07361f0c0248475008a51f490c81dd0bb9287623a8049100244545409219140924c62aa8931143929de027976a943b11d40238049140a2866327957092632a7435f86ad0eae012423a804528fa1f040418081008e0214043838d0e7a509c498957111ad24c623a8a9d0f82020c0408085010e193c46bca7714fd1fbe3ae86550f1d155650c8a21009211d4022947d153a29e42aa85c725a62a8c3f797ab14a22a1c23192a70d7e287454b4555809211d4022947d14f22a743ab87450a6614e42be84f50a02177449888d712ba15543e184190da62c7435f8a969263012402284750e8a14e427a8a9d0eae18143ce8fd915461cec49882dd13fd3f6688f88e90092011423a87450a7214045438a9d28fa177427a80430fde294423185b302ee06ec1c283931372562451e4a81958244545044a6ba3ae11d250ec6552e41286654e8a190eae11d43a28049008a51f44a59109143a29ac35f87c3243e1772535ca9d12964424540918914d528760248087004211d4022947d0d9e10bc58e4a1988ea0124022947d1296442454e8a1d231228626b0c6bf0d3e509a63bc75722692ad6021804700923f646b082772071297e88a87af071627ca52ec4630b924a9a2eec7c114ba297a23ac5dd08ea2942541c33f05ba0bfa353c0430092366486d848721dd11d623a8a870bba2a0c2d297ab1546020404384eb14c61b4c353863f0c824e1c54b8a2113722ad44ae8801222a27fa55aca9d061e28f459a98151322466c34597b28d4f2a74bd58aa30e9e1a9c59a9815168e2642353c737008a01244af895d120620043ba92d30afa171c299447595061a9c2d28a9d0c0a17743ce801b0042167c2318c770afa48a423a8a63156a1b1459a9127152e258455186cf0d66246c3d1825f0d3131de54e8a63008a012429985c708c61b1489392a7154629e43a49250930f261c1de8a189507169454185dd153a1f040408043008e021c5478a510e8e1d2cbe187f71546606c54b84f30e6a171c4dc86bf230a0b04a1b84d114c52a0e31f8049008e55c454745dd953a4f8c36785a50bba011c88e8aa31506298c4dc86c50e1231dc8a389ff24520e34a9647098b8e17443848a86a7c7021c04080430092177cc0745dd8106) (ReplayFast.packedGroup 6 0x117c043847709da27fc13c8045008e32fc72e8fcd197a0bf417d910f2bbe24944a986e30f5e2b02144c01d04f226fc14489c6898f134454b412983ba0114021801f008e344c6a38d5505ee0a3c14681288787007413c8ac10d5627fc39e879b0d920204043847709da21bc00d81dd01b2010c023804919623fd46e78d47091a2664940895312965844b638293148a0f0c7f743198d420a3c14991b52d46248a144c4d10d420204043801d08ee13b44ff8045008e01243cd873d05121ebc3d68319091a3fd417d8e828633011402180471a260bec6a3428989a21a84364845f0102021c00e847709da21bc4ff89531296232448986e30dbe18fc14484c708322312144c4d10d420774022801f008e02141478289051a5a8c65c8ce7191e32c4119831905ee33221dec73d2ddd020e1cc959c80ef1d6ca114039a7e2080c899894e803b00e400e838f077a01dc0418081010a021cbe18abf0ec65edc4cb43bd877a21bcb3c897f2c565eda1dec5dd0e7e00741c281dd003e021418282dd04660ef44f4833f0e1648ac4d2470b80ee07744f5863f2bd90ef60428083060a0d6c2ee82dd0e7e182c00e838504f21d1c4b78ac7148e1a94132922f07321c2c4e0889f113a0ef4101921710e6220c309830312560a0cbe7843f02be0cf4a60880e8e8f0c1413c80770e8e2b3c52586a5146656723a3c2790e8e1d8cbdb899e8e8f1fb419f8047246e1a940ee8305248a56744d745dd935201dc50896790bba09e45078a8f141627bc0ee87ed139a00741c286ad04c21fc43a389f3075a46e23a3c75304f2283c3cd81dd139a0114024922f05c20e6444e96df142e171c30289330a71177603b85dc803b00e400e45dd94221d6c3a34039807259e4437403983ba007c042823324690076023827900ee0774041801d003e021401c8acb1416270456387ed2cf20e34119835b145a5f0c55982031f820534baa8148807301dc0418085007228443f6967906b627bc13c8a0f00ee284443f91e113e617744bd487f810a077400f8233010600748399027060e0c2c84c8ef30772052201cc04704f20774041801d003e021439c886f2cf208cc1ad97c32c565edcbe580390292290c52489af14260e341018fc090df01dc55543f1867e41ca01cc1dd003e1fb491283972cf2020c00e97b7029202141198279007228bc4e7967f135500e600d81dd0102035419f875312ea0b7c3d08397008a010c01c804700920e1c9f88fc11abe41a47338cc7202a377c76d889d03fe47bc0288099020a0fc43fc882d2b1a3dca3f8c71d00ee28443a3d7b712f5190e3b383b30fbd09e6b7882788aab411c6ae827b1fa513be34e97e289031cfc97d43bd9566291c5db89c084f31d1c03b8abd251e1fc456587f3158619040ee89eb010a021c3368a11139207740408047010a0b0c10182d91fa101de321807704f227043f884ef235109e6384848104f215543218077077a080c2d287f110dd155650482c3135109e6240864300ee02040ee808505b2010c0238555141626a43f88fd31aba09ec13c4555810212040ee808505b201dc3218045008e15544e087f11fa6399417b82fb207e411c1e783510722491482445558e1212043218077077a02040ee808505b2011c1018fd30fe213bc7e48387148e17744ce44ef872a190a1dec08103ba021416c8747008e2ac44de8ab3140a0b0c3f88fd311fe09e61ca904680ef190c3a384810e12077404180810086011c042876f00ee0c141ad82d911ae0e4413c8ab1137a2814161833f206e3f1c13d8d5084f312043848737077a09e416195a3135109e604280830ede0c141ad8043008e28244df8203067e3f5413c8d40877b020424081dd010a0b64384919912be240c041876f060a0d6c1cf874f27be28244df833f10fd01de1de864311de0e440428481010e1d1c3b7866d0e9e1c24363807703ba020416c84ef0aaa5804b2c899691ff0114021827b05f634322aac043008e1cdc34e86411fa2500c6ad904505e66042277c48109dd0ef64778481077a13be51589992cb2190a1dec64311de120438486c700ee0b0c4c589ab0c0a1a74320940f2636097c0bb8975077a066c4d989b509de19ec4a184630b8e248c2aa48ef810a120404386430e8e1dbc336874f0e1201dc022804711fe23bc161898b135e26a439b8641073a12bcad582f305ea393a47fc74f09021c245228a09095e0e1c4df48ef89021c2403b81dd0102021416c88ef13165f444d748ef810a120404386430e8e1dbc336870900ee23bcb168a05073a5aa2477c0470c824f7c7e8839d040627ca46bc4810e1201dc1cf830f148a26bcb5a962c8eff122482544818902190e03b8aa2890312043bf80430fe6190c46b8277072a35e246bc77f09021fcc437c643008e0e547f646438086011c938448189020e145df8077141e01dc24083850efe0e1c52485dd133d120603b978309025f0c55c44af85be4d32240c0772f06283c4b887090efe0984363879d008a010c01c80470d52080c930886f10e222dc88b9305087e12042578fd31ca235341ed8fe11eaa057c1249746895f01dc4b880430072011c3fa83dd07be2b1c7e38f431a7e190c1a1974689031174021804700923fb47e48d430dee1bb424084af14b521fe39b8047156a3f1c30687768eff01dcbc189c68e1307744ef4625808e))))) (q (q (q (ReplayFast.packedGroup 6 0x178453490378bbe13d427f8c55209a171c81b895d11d24112826c5e918c1411663091a3185d40de8c48c4494d3175427f8a691892177c2ea85c7206e1cd44ae88012502309a81bd1890baa30e2534c73509fe1cbc2ef85c725aa2c7c6128bc1250225444a59109226629a4add8c0094d3240c39a874f061e29a41c4921d17c62e541cb95b09fdf5cac29a4fd98b22169202ec27728cd002e08393c48013002c0048007000a01749b5499f933e47fa7eac15b086e5fba459c165116511f6350891308fa246a7e4c0ed29e519de1c486769133118c35f88992f9a25827e0d4f5090e4ea27d0c10b02fd3d663a187309d0b0924a434e67807a057407787fe801f08e49cd882501960034007960a9bbf0c2409d4dc38216151c09b4d91897e033a6c1c0e11abf5814b914d57873a4c926a9c75d0c9e1d0c3c84d43889255226a0c55d0bf910aebb2842a9a7f0d44664c3b107c932fe3f585a4997b1794be94cb982ce5222658c0ab018d225e44b8a62878b115c27940d3878a051c87f82310da64c4c2168a9f01a65aaa10dc4fd1052086a647c2c32ba12efe3cf976897270eb491d4acf8e7a2b3a276c44f09d92b1e0208ac721392c763c683ea959f00fc01e83892d812b2eb5c9116958f00ec020803d1b0606ac7424ac3860648e414146138d4a48f4909861295830ec41f14613807e010439d8612957f0a3c27e4abda65e0bec42e88330969006e00d91e29573006c955466b803619aa55ac01b22492ace00d912c9563006c8914aab803658ca551c01b2de52a7e00d95f8953b006cae34a9780364a5a287c01b0a1d2a4e00d91de951f006c96040b5803602d2543c01b286529fe00d92ce8ccb006c33245098036142253cc01b250d29ce00d926c86a7006c1a94a63803647724a4c01b1291297e00d910294b7006c8c74a598036467252bc01b2295294600d9142806f006c01b4095803602523bfca510efe4154243904c8eff12343bf4a519aae35542428d52949705644e94a499af209dc7f64a478e76442a522c7a52cd5290e8bc9644947b006c22a91d4946f056409a4a3381ee31c202ec03d00b927ce35489f289271a8424949c980a627224cfc30d133d28be07495be88ff1e6c23f4a2d81d2564a2d8c79b0b610db63aa836c87831cbc1e04a2b807e47a2513c69d2bdd288639e96f6942f1fb49584a138d525aea3a3c4d10e8d2846026980c941f098c5394a0b8e7a57123dac6ad0f69282634895fc93bf0e1c4ef44b582aa12d21e3c6d5078d2816219980893ff0a8cb3d49fb846e545227ec0e328e111a627e846893eb1afc5c949af89fe26ba113c3af059e089c15a49f38e724fea4f7c1c72d9527ae39c93e493d31b04b7c49e78e7e48aa4f2c737280d277e39f945a93bb1e7cb0749db8e724fd24ebc7392605274e02094b8939f0fcca7c49cdac0a52b2010c4872ab2206405d8005002200824e4c0f12ffd271e243887e8cef200488f82df27b619dc1b243c785ce0f24134822b078e0afa4e0c7692c1926fe27f859111ad26f63019284937304140aa93be936b121c7d049b3943654ac4ec49af80b6015c2c889ab8ebe15da4d4c3250e6126960e7814a933f0a2c11c939a933b1584972499982ca07a20a7c16b0ace4db40a4814f0ada4f4a1e3c3c70ece073419c4997803657e42bc49918d6a1f1491a8b43246650ac021977d22a250e24c5c65922d9261e00d9138815f49ac06d80d709e213ac05786cf2a8d260e00d94e692ff153ca75497b88a24dba4bbc03b2a4125d6071980092e335a46cc87731b21107641388bd019a004420e434582be0bdc1a2496f87de10cc2024969849e07dc17791cf0465253e21d804101e2058c404494387de5342499c03b01c21ffa492c0e901e2363a47fc7610f2923be3b685710aee051c30048d78e8a14d243fc0e929e521be21d8443219d1fc6360891311921344965474788be1b04262470b8ebe1d14a1747098d460984161827e8dbf0e1c13182df04061cfc354895312a2252c90b8873110644cc88b827f2f9e5714181836b087e1a16122862582be5fca2eed1152c36131e16e833f09010f0e21e840085fb2cbc580839b16110a260e095dc84f300fc98e41dd82b604da094cdc31eb20a347b14087833e3c4a042c01b012a477c12d8790810306840e940498036015c908404781ce12f40674045861251b2021c6b50d96139432b86f880430104243843b2549007ebf28364803b48bc8e9910c803721bc01091b910de09e41dc899f10de0eb41dc898300361a7c00f801d010627fa00fc86f077207744bb401d90de0ecc1dc897e803721bc010801b0c7e077400f8085237257b41d982328037007400d8ab10102021c27880428037006c00e8a59008e4472010c01b003a0204023808709e2011452c80210086447455840438092010c00d801d14b212b42e38279158227fcbb98203137d0086043801d10de0114010863f118a10bcabd8998808b21bc3f585a50036011c02480450c7e1904342886f008a190431f808700421894462842f2af6265a022c01b14a227fc39c8a630102021c00e84f104f2010c02484ad1546171c36081dd230a277c16189b88037298c3848289003a131c040801d03ba021416c808708ee13b400d80d913fe010c02282c3078609dc0948d00808b1abc1308081003a077404282d90d92) (ReplayFast.packedGroup 6 0x3c94751933729e156ae22c859c96cb2c843688b65006d568e34f87352db955d66ee8f711cca25d479355559a7a390c9658ebaa26f03f489b554b877217fa5b2c0ab016606d2258c6890d2a12c25afcb5f09a22d92aa3c6d32c1954868cc8b60a783185435e434b82be4f041a5526f84da49bc15c519b8dae466c5c5551581ca3722a83cb210129540624f94aea9eb1af465854e780b6111c04a54d180560532a19c55d07f13a0e70e8e83009e055ca1954b99a263874741803b009e055ca835487a90e3a42a44cd251d8601747535487a85e3632a3ec15d29b550f60b5943ca8b7071cbce545181de03cc7d9543d863e053205fc277017d267e0ab899e9cf7182cba642059a7603ac1024e5581ca03ac67d4d9b9b362dec7084139820a04e270fce1f1cf6267c72a42059ea63ae469d823f04ee081453b43f9a8ea10bc1fc8538a8670104a8354319d3a4efc7865137a98a44daa17c15d2eda5602a15c0532ff9508e2a3947aa81f346c69a940d887e29daa05c1190299501e0958a77106a1914a8054038bbe13a29fdc28f17ad4fd60ae97f6a7cb0f8c1f583b70fed4f0e0af93c302554f8e7208a771d7118863a18620a39f473c5e853bf8b3a14f4a3d53a98896158c9cdc16d0b39435e6ca90d71e7e026c1f78fc0a0330444195901922510cae1959574a0330c94c055011897a52949e78a049b7f01440268dbea01f4044807824704724062807d011201e08f481e5011847609241229010a6df0c6cb64536b887602647e04fd785ea0bec7eb534f8d3216ecbd15349a71e25ba6cdcdb50356366a997c1c30ae14c96151931d849a08ca98dc1550612210402252eda5da00da981c2ed07814bfe3b48576a5f70e44b9a52eb8c822eda96ad0ff2b5251d401a95b8a5a70b7c1c38a0f2d7e279a007c28d001d26a62ad89a8a59f51acbd252cbaf4202e2960c15f101d434e86992c11b2a12146c352c1890e122486b50d3a1a6363c24690eaa563377425e9052a4e335ec25f84bb1bfd3a366d484bd1d19292621d80208aab15549388a48a0d309948344ab188361312548c40b006d27a609f8174920f038c6f547e980aa4d1c0528a5b07f600da35dc0fb120d19fe1c582630d5a1aec1b246798fd22ac217fc26305fd0b8e4a5913305c631bca18830f18da132e8eb85a485c7098c171838b2de231b2171ca91151a252c8998953119225443d0836506d648bc1cb817902f62c9c5ce9629227e313c2d284f70eb25bc4636873523de0b8c33f86070cf21d8c46293790ffa30fcbdf84190bca209463489e928e2132a920d11512a6485c39e93050c7e1b7c9588aad12624904511938713c11b7e4a992170dbe4c12958d11512a6485c98287ed0fd616943208a990dbd4aae23386c10b614a9e0c881b8a52f48f45b7911517914a1e35f926c96571ab4595526d84c60e2ca05401b80aa006a18ec435063907c60f8820ca4d7110490652699a6a09dc7a5401382be0bdc00952458c36552ca5748f981fa113c47c524388ae5e3291cc61b269248de27f8730918303e402a81731305207e460881ea46b0464ad9522b820a5162914c79b25d547d604796e8967300b48fa4b37966e2ce2912caf516122b745db8b26a43f057c0b18e12a3d33c2c184908aa3bb07dc31e51aba3ba2daa5cacb950bd22e62840d53f0a6d401e2fe81d696b70b7c8f44b3996722d6a7ffc4410b193a5607b80949d1f46ac5974d658c364fda6a4cd151a92359417b8e8f09123a526b2d087091242026a4cfff0912401a68acd151aca0bdc6a4521d81ee0fa290cc05700b20cba908c1f904e647d601582eea3d30b745ec51e380b2094404a51e192c25f128efc1f3042500e616f8387007147762f48b66a3ab07141f351cf978a17a45e051abad122c8a8ced43d1f9f3f3c13a827b1ab13f3e7e78d48a3372e7c2688b8ea33313445b149058902241488b518f84f618345b75185811a024c16c517d8ebe5dfa8bccc0f22db5b4c5fc4f419e4e3cf436e8f4096972f841cd8c46967b3814b918d8e96732ce41cf8b4a966f2cdc59e4d45808200fc01d8d44a2d745ac60a8bf307322e928b5d16b170e0e7c5ec516b873a0e6c5bf4aef87362bba582c39d07322c128a5d5552b0128365068b2e9eeb47e48fa4f499eea3d2417b8e36a28700bc01a8272a27300cc01a82ee96a30754b8e80d8967b2d441cc8b3c966f0e741cd8b36a26b02dc9a747038e921c0a7f1c73d07125f02738cfe320ce0bdc738512d88e211cc01b5125a8a23752891c24523850da6132839d06d1442e23185b2a20717e49cb4c49989246ac5e850db85da065c1be4c4987225cd46244e759cea0bdc7f550cf867e1d4c3bc4ab9a3662ae2624d1d718914276346904ca0d31b0c48a504d875656f2624c5e1189140de63880c6989346ac5bb8c49235631ba624c5a518920e443de91ab18e931261c88c49281e1a348834c498c824c1490b89452356569c5f94a699e0e121c6944675a06e3124534867509fe177c2ea8c3118c630545e8873d071247e48e650378bc219d463d4c498cea1cbcadd8b2e94d319d427f8c5694bb10f42024675a06e29a42ea851709fe13d42ef85a50b8e31248268bc5177219d452e873b0d7e2f2490c8bcaa09b1cf433a8c2725025b844a54c49984a31248938c34a06f17542f09036a08b0b7c8f84a698baa)) (q (ReplayFast.packedGroup 6 0x52cc78747cd85ee4f0a094c6d70fd61f3440e96f11a3e148c22885130f4a4f043688cb10156022c03c82bd0cda29142078a9f2e2e3d743d286d72de21f349e087eb0a26148c3688cb100f21144045866d081e02ac15e8a45153e5c5cabd80891a3e45a49a38e2d103a0b0428e852515fe06dc1f193e51c7607dc7ab93470582466c09482c31456466426a8c2295ff1e9405586d722d211441e9941d26f20fd42ae869903f22d940818f571c9e2bfc75a8eae95ff4efc71b924d1c660c2457f47cd9a3e1f34123823f1ebe529c7a94e3b8f4a0eb43e883b32e6d1f3636b91691a3e147429293471c7629cc1ee87cc9c77148c22885130a3a14943f5808b057a38ec3b28a450aba5d342de92c30c4516f63d286870d161f942de83ad07720f4c7cbc1b726ee59f23e6cd1f0dae45a49a38e2d08a2147429287a5018e29ccabb80a707a60e3c78c94a70c3a0cbc0558b390f9a4dfa78ccf191d6e38f47d98f791e9a056417b94069e330b0436e8ecd9fb63b3475c8f531e323e5c844c30900153d7611f82451e893ad67098eb5243e585271dc0891c5a38ec7abceb7277e38f271dc6dd1eb938bea6387309c5b03cca8a4d1f8fd61b5c68f82350a46114428985250f4a45a47178e2d103a19b47a1840f0c2a2c843689141048202ac54f94fb1ec538be28e852507be2a5a716c06b1ede3d5ca53914c9aab096ca834a2b9456384c6e9921f2bb928ae0ac8a771c5a352c5158e2e9a3f355429287eb0dae45a468f8e311d5a3dacad98a77103a13647a18bb905ee0bec7b183dd1ec9347e28e852501f6347a6aac6d701be526471d8d551ed538ee06f851d0a4a347e1ef8a728c1b02b4a8140bf887e183471d80be8023556468f80109fbf091c11f824521123f7a9dcc035085d4e0604c916117ae21341619456a4a7456436b925302b23b342748f78a4a729dc02786d7004200442748e3d0a423eba008c041101a206424694bf00224a92827c0df01de03cc07584f11a6d343e8278d0e9dab34c47b48ead229e52f47b54d1f90324ee2266c4cd209e3cdc53b8ed51a3d3ea606f84f31a013b5653b80211da93d769f184351f5139b67ae8e6ca40302cc01b51b1899a03b4ad94ff9a3be1cc277dcff91df600fca865089846a5114807504f8876110c8274e839d063a4283dc04123853fd611f8fde9fb738c436e8e409f8f13349f186dd2b653d7607894f11da539b672b86dd1cd93c8e0788ed31f8e40f4791804f0486110cbf94ecd9ec61b747be434b84820d2a735d1591c7a3d341a5c2f70695358e76e8e6b210641ec7ed92531ac5351e0b18d469b5f2ce40ce4d479d8639346a38ff52002013c08280e9087e09244074d5f99f6357c6d14c1da29e29dc75b429d8f4a1cc48d88699053a07e460e4d35a8ea45a47d38eb71c7a3de47d98f4d1eba10e4a938a7706164e0441a4d2f80a6014476644db80a201346d7406980d23b147be82431e8901a6266914f1a6a01a426d8d2e9a6b13348a793e31b925034a078a771a693f7621d80f1090a55649dd4f479fba090c8444ec7890a30a2759c16325d1346e68d8d3580423aca697cd2f1e9603b401044db81da136c69d8d350c1a30a2762c24104923d4a760c2532cea0832727c04f2ba138d602c824d0129379617b94f11dc1374e7608ebf05f63b6a6d9c4cd229e110c21a94751f5136b6c0c82f505ee3d1a6cec04d2385359e6b38e6d0486391a6b3c2410492393a68bc4d9088613546d393531a2d352e71a8e3305e638b2690c0e701e2367268ecd1d0886135469082f71ace49d46f24d219a9649d46e94d1d9a3a3484a698ee104863afa690c24104920cf49b08ec69a3b00f453b8d1d05ee3b7c6d98d212a3601349004d1d94ee00f468e8dad1d8a12240268a2f10113b0617a82f71d8157be29e94749c7738ec40c532fa65e15da71dc8ab080d34266848e3907de38eaaeeca7728ca57460268daaa8cb00f4a324f579c623d5c7b7823d2b65571e05681c50339571622c87872a0e1fdaaaac0ed01e234f2aa3d54714f152b689e908ca6d70264a56533b81e24cea684ce3d1a1238e49b58d9c9f8310ec7e0540d82be05740aa8eaea09733143984ed79cba4164825903b281a3b5aa5ec159004140e61af90489b1b372c69e80992aa936066c68d81281a349274ac0551d2935466a890390876121c20349c79e4e35744e39050a85753140634f379cba398c6868e571e6e396a687d059087e412a682ce171a1e34446828d170492010421f94bca81b0924a06485383da214a79bc163049210fc0104dc99c7a453c7198e131a12390471c81591b913cd679b942b1e69389671389c91c492e0e5778b82a1df418c2a38ed8868f0c2c1a350e7a1ce43bc21c90dea1cf110c21a90e69b9309240104dc19bba4d4c6ae4d5589b6135c6114d019a0203a40788d549a0334c40768f6a99fb33f46e080e11a6133ee6808dc901da039c67d4dc99a6e03846e44d0181d203c40718d00ab7f16842e555bd94b214e40918a90ab6b3aac7838dbb294a3c02ad9cf6b1ede3ab42218a769cc337846db80451be9357e6af8d129cbf055c6c14e1782c6055c70b4d9f80aa03d404a45f19c46397c72e8d9f0be2398299dc0e31c09376e99d93371bb544de227913699fb03a40718cfc9ab73dbc731942f1ab53c9670a8ead12ea36c2787cf0f1c46) (q (ReplayFast.packedGroup 6 0x1b5c07d95b72de2387c0b884ef28c603ec36b82cf05465714af64b03960641d477a830b20510b8e5b78c6d1792316c5f58c0d05c64452581cb031dba0c1c7674b0386120c3480b44ef9c3e05c40d680fb12821f4c3eb800b0dae58d427791051c22386c8c28d551c6a57b257bcb6f16662bdc5758b0316161a8c0414e1b857e38d42c785fe89df25043eb96351c3e145429387d30f9e5bc400587eb0dae389c70d8e2309dd36e658a8db91645387e1ef81b70bbe4d1c36b87eb00165bc44a087d70fa60f7c0db85df0a3e389c3e796351c3d389e1ef80fb0f4a46cc71194f49c3f06dc288851f0bbe175407d8e1b1c3d388e07d95e1005a43ec8c291f51aaa189a70fc7a50bfe164c2c78d551d8255c42774e1b8f4a578405482bf0e6208c459c4e198e46604a6e9c031033936e62e48b2c8a0b1414280967c928325041eb937892835bc43f586d71b72374c1f193e5072e0eb41dc8af516122ba44a08b2c89df169458a8b0915d22c6c2778b269c2f2c5457a8b0915d22cb4350959c9c231a34bed4df582ae058c76e4de1813e581a6e7c82f10a536de03580f101c6241c6f08df51b9e36dc6d182fb2635376e9be919a9ba70f649bc4dbfa30a47d42ce4db987a64de26d9c455273927960d2819f13c9366eabf884d105e549ca598ea89a5f44e48a04a2ba966549c75341299c9625d40f0884d10a220bc4e48129009e549ca898e80825325d40f0884d105e04a470d4a119eee38cc4f7c43b14ed0cde0ac9513066e3d2a4b9ca111b4d214ea93897289b7013c26d4379901e29dc0838e9e85373f1c60e424b809e34ba005c7a50a4a147428984510a46002c06280c3093212a451587d70f9e1f4c39895d503f20de4139824b02e6295c1f083dd056a27bc0db424b8016030c1fe87a514561f4caea85230a261f3c39881f90a4a14741bc8273050e10548ef82db0fae092c20584a90932127c23b87eb12ea0a6c1f18385034a44146cd805505562a7c01b810307c60e144ba85a503c6212c4268863105e23cc093885301de387c2e792970e6a254c4a892171106183c5e4932117d5214e7298e571c8a214c70a4d9b850e1f5c15a8d3500b258d401b81df0206212c4268839105e049c6cd81371b6314f42ff429b8f4a1cc41ef829b053a047c0db4d4b81de03c482c4d3581de376a515c00b0a46144c5159378920f03c44834bd7853e0b62515c7a50faa1f441d983ad076e575490887308497002c061852308a2144c28e85250fd61e9412587d70f9e1f4c39895d506f228ac0b983dd0b3a06dca0e85fb2bc928ae00580c30f4a148c289824b0f9e1cc43e995d503f2149428e837904e610548ef87d70816127c22887eb145607e4228851d0a4a1b5c047807b0b2619b401b811f036e0f7c5eb8aff055651d431e4bd7a2b22f5a1bcc38f06f206da68fcfdb1c7928ae36b859d129b157495a437380fa2a7a125c00b0816030c29185130f4a092c3b28a4526f2253454f87d52baa0dcc1db92108497002c20a852308a2144c29287eb0afa1b5c2ce808f02e619b420a808f042a054c03d840b09521264061849f018a0ff41258a2b07c645640d281d726a22bfc5ebcf192b6638c257fce2d1bb50aa62d28b1f0ea20aa2515c7a50dae0b6496d829f0e9a076c15449e59b5a352a154c5a513ca2c9a125c3d9075a45643d286d70faa1f44aea873103f209cc1548037055a34d46df81031fb636cc99b880e825352cc9fa8ea505ee3a82060d527105a20bc41c884d03be03c40718e608017148c289851d0fd61e9400582c10496030415e8765025206949bb8a2b283a0f8c9bc97170bf64c2c0ce4a2bade2148c28987eb057a29141ba83b707720ecc00e49739ba604aa094c5230a261fac12582bd148a1d9429e80c100f2022c094800b01de4d1c36b84510a3a14940db838507ba0f4c4ba93790fa6157495a840f0c7a2a7c0fb8233006e0a1c0818a2b28ee366a2dec97515fe16f407781df109a20bc68f8973058a2f5a68fc00d013e049c7084aff945604140858e290dba389a515c97501de53a2125c129001603bc9a386d722d2148c22885130a3a14943d280c714e6459c1258097014e51acb1a83dd07a60e3c9bc87cf0e622ce418285ff0a7a164c2ae942b046a17c42de897312eb057470b497381de077c5eb884d10a20b0c147882f12e63cd4a598e188be3055cb4d81de8b7b36dc36e8db880174d1c36b91690252148c22885130a3a14943f587a50016092c045807901be03ec06082bd0cda1d94522840f153e5c5c2de81a526ee1efc01b957b05d64f9400ec5a5165a2ba456e8b1515ea2c24580838d003916f629e8f0f29d63c92125c4510f4a55dc30a86d11961002e9a386d70252148c289851d0a4a1fac3d2800b00f203ec06082bd0eca092c0db93770b7a50741f197172616589c0ce45bd8eca1e940db9377148a1f5c1ba857b07e65d3454f94c70b7a188a125c7eb0dae04a400580fb01be02249a3916908a2147429287c1034a092c3eb83dd0be238546d889751d4517c69df8aff1cb20c2472b424b8be26004787400ba68e45a429184510a26147429280c714e6459c9de802b014e51ac1ee83d307be0e3c6ed8a2b0b262914a1582ef046a0c14197824b15fe3b4c70a8ebd00163a8a57fd3bf2906388a515cddb2c6a1f042ce815303be213441785ff0be2) (ReplayFast.packedGroup 6 0x1b84a5994831c2927be7b18f431d5a3da4718824113dd0aee3bf95aa840b1b5c3f5801d0012347c88e874b08b20e3c1ef87cf0fae002c3d282050a2a14940b8812d03421cc46a2886f2b5614f42fd82bb209e1dfc5a68df51606077c2f8884d189a5222581c30528a62c0a5a6cd171f363e9c7ce8faf1a6e3de475b83ef091a09140ac92a48eff17ec29e8b1509a254ea2c4cd2b1e223c54122802085771dfc58a42058dae1fac00e80091a3e44743a5860b0c7e0e3c1ef96f1070a1f4c3e787d700161e940da817726ee08143148e190a721a6c3f483330a02054ca2d858919f60aec5a68b5f16c203049fa8edd05ee3b0a5b0cda31abe0a3c73c4b5f869645b48cd82df058609948cc8b5f16c21ce44034b4d99f62d3469b8f791e9a3adc71e94b7048a29da5a6c34b22da466c7a482c3073246645a642bb99f61f5c15d81df109a20bc3708e5d1a7640ea370c34b22da466c16f86c304ca1b84bb7836a85773d8c7b38ead2fd238c2102cd1f0e961e940da9377081e18549bf8d6716c900261ef96f1003a1f4c00587eb0f4a1b5c6ce9571040a177c29081a90d7a048c6988d4b0012342c6cd8fdf1a3a112c2ae9151057a1a64af687a505760aac8aa40099a96002476b8f37099a09247914205803a1fac10281711a4f21bc4624d1d9a8a191c77d80212a1a349a68bc053009e3bfa102c3df001600746ce84ad0246352c6988d450fd606d46d380091b36352c69882050aba0af4aae834b1a3a345a1a5c6d72cdd002612386dd1ac652e46a38d8106960bdc13b80090c8a51926d3cd4b1a623b5c68584cd049239b26cec01d118a359e29184510a3a1494a194205840a352c6988b331a16366c6b382451fe9366e748948721060bdc8004d67a42a1b5c4e4966f1d1637947fd4d1f88b219b495a808f10dd2d968ee8b64853729148a7829b1a3d0c4e29385150625356e1ee81bc9aab52ec95f4d4b9bea055c0b18ed30dba3b82008c159091a004269dd5272aae3b0a686ce5b14923432698c0ef1a01291668080f301d634da102ca4522b2347c10286dd1a6e3de475b80eb1cd6191453b4d179ace345c6ce8da6803b00749bc497392ea33ec0ef884d10a220bc4298d671d2225cc7434d0b9ab640f47e882f71cc52cce01e803f0076342a102cf531efa3dbc72082f70409048e8a7812316661b747ce8d371d6e03ac9294d21805e579a00ed6f1003931e61ba8730966745646808ed51ec52bdeaf69141064707dc19182ee8247453c7b78fa31a763ae4a289252803b1f443ea812300161fac3d286d707660f4c1d683b707722bdc292852103722ccc22c866d0116490c256801c9667145429395ed228207dc71d4af7837a06cc2ea85df0a3e1af4bd1412382464de254bc84d105e213c01e952727123bfa522d1591a3e3dac8d88d308247002c09187d10e961e941d983d3075a0ee40fd8515025a514c39841fb8e9606f454b93a482471f443a5800b0fd61e9409195710c521164345868d07660f4c1d683b9148a16740b881bd03662a5c28881fb1c7529163a587a509fe291459c8a970a4204b40dc953503392a5e3a581bd036617544a0d3771b5d048e00585250a3a0f4c0de400b8fd625043eb87cf0246002c4f2c17304aa0d6ca53963080171fac4a0812302e621bc36b800b223a25369c188c490df112c91342bbac6a53942ff400b8dae1fac4a0812302e61f4cb78800b0f4a0aec127835b062a1fa435e8cb1011a253415e47e98e9655c48ad95aa85774d1c09183dd07c225043e987cf0fae5bc400587eb056a0894ab882bb033e069c5398e1906725c5a15dd3472c6a0aec593422582e656ac2ae863c8247250409187e90449191e21a886e844b08940a9808f012225043eb800b02461f4c3f581a507c603ec36b84f1034a067c0d386d707c603ec16c8a9708ee384415f94a71c964474336864713ca077c426882f10a6359c7418af7088610ec7434b0b9e8e0904124900895ef077c42791c32ab201346d049e5a94e36da323c6d7294e4474336819f1c9611dc727914f13ca2bdc3238bcc95ef01ac57b8e3d1f263adc98d8f788c8f2c2c76286471ef92c2e404946527c622bc71c8641080d2bde0358d212956039c9e18dc7061236aa3f4c1c726a113be4ba87e8844b1fac4a087d7024606941f1822509dd1fa68e181df1ace373c42644ef8dae067c0d381a5152e46146df927d1299089636b89410fae048c0d283e301f65bc416787e88247048ca3187a5001625043eb84ef07c606ac0d89635044a048c3e78e1906665bc41f19635071e2bdc15dcae915ea2cb4ad08adc844b38643a5853922b614042ff412392821f5c27783e3036206ac3e9800b0fd61e9436b82bb01ea048c048808f02a613c43eb83e3268e1f3c0d581b11c320ccc3e98e11056e1b5c1f19347294e44743369105071e06c40d596f10b4a0b8c32082251a96366c74b8d671d223f7474342259f664564766412392821f5c27783e30dae1e943f5800b0fa606ac0d882bb268e03d470c96f11b66384415b8b0b0e42048c11287e9956a57144624225812608942ce855d0fd12c2e27789410fa61f5c00583e303621b5c3d287eb03560aec9a38db31c220adc05280551c3208b4ade42e397922d6c17142bb9c320ad42c482bb00b21a5c054826914b2048c01b83fb0aba0af463c8cb089df)))) (q (q (ReplayFast.packedGroup 6 0x2bce0ab8d952702382a573cb1915e62c1cace8ae681bb342468295af0eb600242cc85251a4a349ca35869108e645443ef81ab00222d343ad905b227a0f3c06e8d139bea344a693cd25001243ac8eb8d051b71349668289e49a3b43ac83086dd21ed2d360088b611ed634dc3c6803b1699346ebec90649a2f471c0bf4d139b1e4e047024d1184ae4b0a687c3971c2d34361618b8a9a1703dc0424d09801234142ff85d70a021b5c2cc87450eb61e942ea92cf0a721a5c3488d550fbe0f3c6a94d058772340600491b8983b197404a4b65a7a62a7c0a64b619f7e3dc2370c6e10a3e4e925afcf0320fe40bc700897582b225d2581c1c129392b6e05380c6929b0ecc4a64a97a7a64c2c0a643f787f2535c3a5802f006a0fdc35e9664952307dc8a04a5b83b2075c06c816d29a1291652d8a91053528aea2090db25d92846088970293cb2c542688b1a92eb0c2c007497382da502a4a6d2b7118a57b421780350465214e0b9835a8fd3024c9d347d784b63a523e8c5010a1a4a14b9444db94b2136a3bfc97516c91b869bf84ac8c8f098ca3045bd8d3a16f22fac08b04a2035c06d86d324dd16f639b9409282916263a5911089df098c1c592aa89b71d2c8888036899b0efc98f43799db6419c186901486e3144c9188416866f2b641c48ade857705748e1429b806e29641fd4009801205b414d856105761fac69342bb8f0e56aa14dd37900120a6c1d983b922510a6e00487eb27524de414d851f0a220ecc1dc975925c90a6e1d983d3077252040db4225a2ca52ca102d19916b907ee34f86a3259104a634f9419004103062ef84b30956031427840218e7a591200ec163237d002e0298051009a375a004c7eb0012002c0b9825506b61d9c1d989e4801700243d280210fae1f3c00585270a2a04b4060838f294e0cbc717400b8f4a002401087d70f9e007428f85110016030676083e28017008436b87eb003a177c27485110a3e1e9400580090fae1f3c0fd87d303520e3c1ef94a71ff20044197873103e64b0c59c95b90126022c047823504ae1a34437859d05360adc29e85fb12ea03542de8128803b1e943f5800b001200843eb87cf03f61f4c0de81b51c320f7c1c794a7003a1d2c060915b08b2081200ec38f003a084c2fd85f5024700b46e940c1a01e38643e787d70f4a1b5c3a5927f0a724ddc8ad84e90a061404091945b09b6535c4ba801100d2470c0ef8d0f0c8e2d840608a971e0908161fc863c83f7149428e85130a4606f40da873126ee0dc4a6394a7065d04a62668ed6804300849bc401d803a024c10a4021801200842938515025a1f443d2873107660eb4a634069807a010401d8d1080431f44004800b0fd61e9436b83b307a60eb41db83b903f64fa4af684592f7500762ce808f042900263f5800902e6007443787d30f9e1e9436b80210a3a01a2010c7eb001205cc00e886f0fa61f3c00587a50dae0084034c94d02e655c43f494fb062a0892010c5251ab500466988a44801300743eb86d700120044adb80ff07c5004600e87eb004205c4008886f0dae0812008c011001600743e780210a4a148400481b902521fac0b8886f095a1f4c3eb87a52ae21fa403484592b5614f42fd83e32a8e18f40fb9587060a17c47818eeb1a4a3be4761827b091a2b6a008c00b003a00842928521001206e409487eb02e221bc36b8f9b002201a4102cd1f118901a6004800b004214840dc81770fd600740b8886f0a4a12b409685150a4e1f4c3e787d70f4a55c43df86290fd218fc22c868b0d360f8c1fd82c11642551c31e820503ee4a9c01b40119f3a3ebc69b8f791d6e01a40084205869645b4370838707125482034cf7904823d32010c009003a1f4c3e787d700161fac3d286d7037a06cc2ef851f0a2214741f1812900d2008468f93770c521a34102855d0c5e0af4af58dbe840b06f428e851f0c521a2c2889141164225d43d281b30baa04a42ef863d07f607dc01b8187032217fc0fd8305057614f43bf85f11c3900860d981bd0bbe147c288851d07c604a40348b33118a157415e955d040a25d415d8d0503be25cc42894b908860084a2f8da08577536c429420580be01cc27740698dae08142ae82bd2aba01a468f862f0c525d746df4069aae201a46e48f791d8a3072102c7a50dae231468f8b210c7a45049bb862903ee27fc3458d0907f636b401b834b012e3e1c69b8f4d1d6e09ec965412981be557467d4009803a1fac36b800909d2447468f88c500bb157415e914480130e3c1ef8385003a1f4c3e787d700161fac3d286d70012116468f874b223a081429085110a3a06a439882bb209e04a42c483371bea077c6fa8b33109a2144626882f14560de47128d1300ba393219bce3d1f263de47a68eb71e2e0914844412988b20cdc09485898aba18bc1978b5e825316240948245047e3afa2c4c97503be2134417952702520de6122823f1c8d0cde19b843b09b249a45ae433796ca1624581810b066e3d1411f8a10866f013c122833706f220fc71b830902692d96a068e1302b238ca581ceaf048a346a15dcd0105763dac72e8fcd207627be17b93f48577340436b8d1f0e9618a434d911d0c16116431f82bb02a6164c4f781df109a22bc6a88b03065e18f45afd139085d2c0e0fb81df109a20bc1a58b0305de16940818341024e3432581c3050462) (ReplayFast.packedGroup 6 0x3b8a2ddca691df91266a7f8d8c86ef1e0c816431d89760c72189c49919f90ae65798f08853b05740ab8e2081bb05740b18e6e810b1304700405d80121f7406e805d033e021406e805d03460a746ad42a988aa12b214ec08500ba149406e81a30012068425685990dae270c58e86d701ba01740d180850a4a12b42cc89c32abe1d6c0048d350fbe07246c084b30d1a1e9429385150e62044c1ba832305724e2c961869b03421b743c8831315ad021602e8d0901ba01740cf80dd010a071c89f9292810b1b5c3d2800901ba01743ad86dd05521af468087db039202143c685990a2a149c0898171296213a42ff85bb164219748a080b30d32025463c837703f2040414e82728dbb068c0d0874087ef3c1c818830b21090aa602e85250f4a1d6c28a8f5901ba34041ba81a300124a8c0e483970b321b5c15493a1227e2b9a154c05d01ba021400481a11639021602e80dd00121d6c29387910f4a149428a8d451a02068c0d087410dae1af402e80dd0fb60724004875b0a4e1e4408987a50bfe58f449c934f06265e0202ec6d700120374042805d1b420fdc36887a50fd2347c6c086b9223a07c434c405d81ba01740d382a88c2f2bfc5b088f529e2357a1b7c6dd1e190aa602e86d71b660dbc1fb808524fe037415483972c7a3492154c08507ee49fc004836f0afa34141fe82a886df017404280dd00121b5c0e4944d07ee3414228859d02e636aa02ec3f7010a037400486d71b46177c54891b90da21d8c0de836f0c2e017468f863d294e447230bc7630da21e94256861728ea1df230bc4ad0d72185cb1097a2952302141fb85df0dae512c1fb84ad28ea23123bec459256918760f8861d0d310fdeb7883f68b73147c39843f78dae02146d180dd1a020edc3ed87d9169a1df43d285ff0b7216dc0c781931b3a347c22c874b09b60fdc548863c9b3b1fa46d34d559a7a3eec2448fb48efb03740ca8d9d0bfd0dc607880e31c010d5e07180e91a05021604284550eb6037400487a50e8a0d5c89f91b90fb60eb41d983710b723554954877c86e30374042800906ae1e341b885fe926f3134a5f478386163c0235dcba3173217245c5435780121d6c3a2879106ae44fc49b43718392281c1f4408581ba0dc42cd86bb0f061e3422c875b001206941f58b21010936ae0d283e486e3368c35d863f0eb603743d28d01075a0ecc1b88d810dc236ac2db91af072e48926d5c11f1b5d0dc668083b3075a1f6c6d186bb0eb603743d2878308b217fc2dc85b70a724ddc3be837105de18540fc934e9b3b062406e400f9ee2372c6cd8ebb001e3d8257bc19905d600da35dc0090eb61d143c88d9d01ba368c3d286d70d760eb41e79377034e141457b46bb8eb61d143c8913f034a1aec1f34da7801224da6cecda30eb6037400487450f2217fc2db8dab1b3a369a6d5c3cf0379369e3ad874501ba1e946d185ff0b6e4ddc2dc853926fe002490d92490fbe1a1cb1e94c72ac60dc26d1c0dd001236860e491b89b3b5a843ef85b72721366e7bf8ebb06163d826ccc1ab07cd08ce8f694a483eb07d41194d8188da17fa205caf915aa0e2c57840dd81ba441420585fe9ab75d3c56fc52509592b5e2aa8ad715a62b7c56c808315a912660778e5488170ee406e85df0dae102ca2687e90012126429295d3095a58e40d584a990a60f9224cc5df0f4a3414228859d036a05b40b984990952074ca31829f07d13416ae993b10fbd102e06e80090dae16642ef840b16ca13c46ad85251a0a12b26b1c15702c63b8a6afcf0d1db21b7636e8f069ab71b5c06e85df0012102c0db4b65818a06e2205c59b0b321d143ad8d5b09e20ee42ef95410f4a1f7c343869127225f74b82946326fe102cb728b6503a5356e2ef875b018a06d42928d3507721f7a69ac6872e7d2bfe69a8afe9aab0fe421785112461352e82d9031210a3c1c6a58e049aa30bdc98d4d4b81ca05640074d17861a0c2c83c494d9dee3b441838ee2926f25348dc47bb9f6a3cf47838e052676055c085809f1a2e077a06ec0dd00121eec290851f0a2217546a587e90bfe1e941dc81b307ca05cc1ad893728c64db40e94d4b8f76175429080dd001216640d985ff1a0b0ee4b7283e707ca03ec54947bb81ba06dc0b887bb1a092c666dc8d1c8f771eec6a5875b127251ac0048b1901ba06dc0969317064628226a5c7bb0bfd2d7e700905501ca2d7a69fca55154e172454547bb87721d6c00480dd2a82166c3a287a5037206dca31811703a634fc0a647418e821eea6a3c1712b5535166a28f58810b03ec0424d45aae209549614d3ba1ae438a573c1fb21a62b9a698cb611e8234c469bcc4d2ff134c669390d310fd34ae8698bf69a4f35746cc86dd1b1d0af68698b1481bb037415e8d0982e2341695b859c857b3414a6f82bc969b01fc03d859c91eb342473247b781e2544c24288f50b9d0af600482bd0baf0f448dc42bd81ba00245a6874925460af42eb872727623fbcabb81b48baf2d343a480090f6e1a1c3ef85d72a9534962d28b2715ba2bd49758b08969b03745a6871d0e4e3fbc3ec80090b3a05cc1f44d0f9e822d8469a98012aea342674e86dd1d252d366828009163244f498b8d0e96331f7cb50869128d503766848009035e03743ad81af163251ac34883d10fbd2c663ad8b0707a25a82583c3b92371037636b84e901b9)) (q (ReplayFast.packedGroup 6 0x13a469a863495ef53b47a048479632167c5b081571e82026c4234a49a7164c1a3ddc59f225606d44f293510f7526a69e989a9029103b60768a48939b03c44e64a438d7e290a4a0c15d1281065e0cb8af69a270b949814aef87322bba687c0e71b2133360b28dc2991f055c6ef49698d46323a08ac11512d1021e0d5808692670134499434584820d125c6c43312852aae11b9356954706fcbcf413982aa04e22c4c5030b1113363b384cc945f095c92249f5846e5592206c46b081927be12a820c8007056c001497781d225da4cbc73928252506074927492731da455547d58ed22a8a342cc4709a230c230bcd2d04ee3c7a2bdc30500390ce61c781b51282456a117d4172ef104a62ac912b0c01003e29e8385001e08bc0d081ab079e0f741ca84992dca58fc2c785250672004425690d31a6218fca7d978b060a051c0688e1f13ea2d745dc82c3233604a45c643398d0a1262117c22f001e05cc27f858f0c2e0974a7d87691b3e051c0da81c7067218bc2bd4617801e08bc1ee86851a3a2d8430b81a503c645946e446858dae385a1b7c8f5277e17942b0836f1db1185e47a8b610022349cc00957f1e8221340df8a2f0912380219cc76d09fe01540c381c7038a15ec4cb833907e63862117c5910b1e003c0b983dd045e2bfcb398395079e12649078061034a040430b8a57199a1a145b088f521ce40d401e815d0472470a342c1730dae4e0c12e927d1a7e0252117c00f0d0a003c0da8187030a0f3c11746dba4fa13a2117d20f0dae16442c784f109d201e4b8b8a45006a08bc4cb4685834a1a1236cc1db2b82046401b4685879e126230bc3132192365474c8fbb20c2382c0ae8e028647353c27442b986260ae2007c3230356003a1b7c8f51b5e4efc2b0836e801f1f5419189ef001e1f5430b849915fe343c6e9806112721b6cbaa838f076a0ec468981d50aba1a146e386d91d1a2ddc5a993f516761a9c5ba4d138ac2158c53486d916c5343e30b85910b1e13fc3ea8323001e1b5c8fe92a30e9214e4abb808b260e343a686c1cb07d12b5e029804d1bf927bea2494628fcb3a4c84289ef20051f56191800f0dae0e542c887e50fee1f5436a8a4ba8c6126230bcad70647185c29283231aa2384cbaa8a4b21a615842b183e9039629a46114a4b801e59a41918d510c2e149470990d307d20ed45258d4521a62d746868f7105863792686d0d31ac634346954a4b8646354430b85251c260044869855d03a2292c6898dc09a8b3eec6ca8f3f1a8a2fda6a8c32315be185a191c6d709d21b5c70b86170a4a1a5469a86d7001e35442c887e50a4e13fc1f483ab1b5a1594088856306461cc26d6c5250d2a34d429381d50abe15748ad812d06470c8c31e47e58fee1d942fd83d30fc91a563448695096535462c88e0923f933366e0905b0912357240ecf711aba3994c028f268c8b1d94b174617801e06d224cc1d30ac20762007c00f1c2607141f4400f834a003a1fbce93200642148628d511e0d081674d8db32115003e709928f1c265d540d08e131c4a386c0ed8e130626163c2c986d7001e13a408086171b5a478c10283f6801f076c1d883b50efe06242c8831300c2163c2c986d70a7a333424c808b046a4e2c2568617103a478c59983f7001e1b648e184d516c51266189877f0a7a333427f8da300c216442c785930dae08549838b332862091c24c91c30c8a1692689c2051a25370682d92b11b8138960e083e885733eec15c90609c47418c9d18dc0999b3b646ae8e651ee248ac6668a2c9c3f3b642f88f709ad3077c165884b048a33e46b497231bcd38768248ed9061240fa70dce1303920fa270bc0f92b6d385618485f09c271644704c6d700120e543fb40bd817a0b0cb914e0381324fea102c395071e0ed41d886d90409380674994f11e0d375e04f8fa09aab35546eb4df59c863dfc75d97e91f3136b63c18f708db30b0c36c8dad17462e1c9368b7e9bcb3ef478d85a1173134ae6ae8d2b1e4d292e7bf8f711d763eac7d282451495375e6e593531a79374e82d8f271ee239940838dcf81e256526e4cf41296623d249ccfb51d2624e479e4dc780c21dfc34281e1109633e4ada94f11c564ce46d446859f56390c7bf8fb51e3610d43424dbf9d323eecc008f3e9b6f11dc69384ad300a149447a4db385ee402a6d7d0ed271a418a6d6cb7705862e926d5ce93218a4214bf48f069203110c3254611920218426d3d1ab16ed368e3a593d89b2736148748d93090e43526d0cf5d1e8609047b1437386e64b0a6cecc4f268231ba6c5c52522d206d26c2cd9d1b0a12146c54d9d891212348684d8d8d0e1a3415b4d7ba94e4b0c1984d5b9ab603c407790569ab73db40798fb09a9703c40718e029a8b058c0ab8ede9a730c4c704905f1b26421c7db816327013496a089346963b038c0748cfe88f71aecb4094b5163a181423d8c792e7a0e748f0437586ea0f32684c253294e4b0c9114d05a25a51aa4dac9b51a71340602c81f7148933f601e8fc298f3301c2e48c12963b30bc5dc86a717f12bee8c086e295f31a743518b6e95ab2bec56a8af915e22cac5704af3ab5e5e4c5084085810a4372573c9e521d52b5e22a8a9181fa1b5c2784a7793ca0fda534d271263235ea1fbc3f71a9524e607798008f073b643a0d4f11cc91b765b0801130023d0232eca772582) (q (ReplayFast.packedGroup 6 0x439c59982b92aaa470a075d21d00aa075c2b2816d028e29e4a3180d91672177c258980b036902068b58ff305c500462c7800b07a203ac2af83df01021f7c3488687227a1e942ae85610ab211dc1ed80dd0a7a5f740808143002206bc0d5939080231b5c8fa877f025203ec16c8e35046a096c15c83f721ce004442a412999f6162409441438d221a1cb2341019d82187c8cb4011a55e135c00896a6810303ac2ae85610ab211dc00583df07b6037429e80810c02176496b81a5034233ec3bf8100810303ac2ae856108ee002c1e883df07b6037429e808103a61dfc0d281a919f6040624a81df1f6a4ab46aa40eb80160f7c1e8815f01ba03ac0a1810082bf1d943f041438a0e11b4b33410180160f441ef83db0a7a076cb218fbd21963c2c8458d4b1c2903ae00583df01ba158c0758a69163503ae00583d10aca05b42b1814303b206940d481a1030e12c49c886d70b221b8457b8d010c6d037636b97b10015003e577839f15c9002e00781a9001503061878b7e8017384c00781b101ba003c00580c10bbe0ce206ec6d72806003a060c565001e147c0058591275215842c984ff0a42089c05ecc85193632b4648806981d26002005c00f0362002a008c29d19f220e4ada8137125e042c715400b8182116400785910a42002c2c980111c864efc75d4011801e147400580c10a4214f403483cf29f6126418288c100220a741b785f10b7501a60608591001601a436b800f0a3a164c22c852107d2074418980bc80d3116400785210a3a1b5c2c981d7079e01a407780bd89b613a43bf853d0942077c192884b10720f042438efd277e3a22005c0c1001e164429093a9028e1474a7d800b1ee23c6c7d58e431efe34f47d2810700a6057c12280eb0866203a005c0c1028e1644a7d800a80d3148436b80dd1e4e39947d4980080171164007852102da147436b93a90ac2015c1f481cb062601a4274810123c60254005823504ae02f2034c47700d1037623b881c817b037459983130fca0ca4034c0dd1c4601a416382c51ad101a6034806103be470c4268c4d0bea10cc6fd80bd1b0d17d679d94f31b1102f6425884d19f2313405e4589892a077a26dc47709431dfc29e84a11ee234f407581288943128476c84ad9aba5ddc79344a181de12b425081de895b03bc7108eab103634a2250c84b107224bc09b81f70216341a24ac84b109a20e462683c12a3207dc6dd43c19a3224bc694436f80220c9409481df1096213441c8c4d06de38840fb8d1886df24bc7558fc91a510ce629e89e5064b00447838fb529d63cf2191c8b908410af636b938a8253390c69e8f1b02523aea15cce431efe3aec7aa8d9b05ee580a113d3d313521cc41e0831707d10306007822708aa1b5c27484a1092a126c0604227801e06c4709800f0a4223d40d486dc83ef212c4268839189a4d7c09b419d821653a2094c92f23d653ca05fc10b28b1003e0ce81a503ee04a40ce80bf0b22384c00786d7030606ac1ca822705724d1c57f8db91b7d0ae69d485650b261164062927d23c64e0c31e83e90d1e574c29189a8844f060c2c984591a6104a60ce80bf0b22384c00786d70ab215840d281ab072a07dc0948ae70f7636e2094c5591b46347c09441f7833a02fc22c8a90833b02fc2c88e13001e1b5c1c781f7067213fc2c982bd03420ae419180570aca4ea488d819d2cce143c3488810833b446c08c8459154606740808a69298a097411383e9064a0dbc2918375a1a6308a1b7c7312096376c67943238dae003c7098591017e07dc19c82bd03420ae400889e506450ca626c91c28573164c22c8d4f27220ca48c8964305710af60da8525095a0af219cca490b2618ec5248d8b09d21d2c27f911d0d2a07e612b92c325ed07de1ca838f017e11642c88e13001e1b5c2b0855f0aba0dbc2c9884703422bdc19c87a70326063c0fb866d27061af412885f514ed07deb1d89950f4e157c2b085590e96162426d85390f922acc9bd81f703f218541f4934f06ea0acc53b43398dae164405f836f001e384c1ca8847034218042ae855f0f4a46e43be83b30e960ce257bd39124fa19b4128863c908f15742af8559036a14940968527095a1b6c6dc85c30f92265434891dd1a091b6e87590e3086a34ea1b7c0bf0b221b5c524859306de18ee0d086da86df29246c584e90e96447434a82572586456a194c4ad0a4a15942c984ff095a12c46d1852313524e0c1f443239c023ed205fc0bf09fe163c709800f064615840d285bf1522347457b8dae864702fc2c984ff0b1e1644709800f034a06ac19185bf1a610c8e05f81ab0b26163c2c88e1306de02fc2c78a90817f164405f93a90ac2159427f8e13001e0c8c0d085bf065244a480c83b32c8633da191c0bf0b26003c0da911b0b224ea42b28e1306460ca61f493b70c750c8e194863a817f384c05f800f0a7a0e545b080111abe055c42381a10645211e6938b611e8236dc4234323a9a623d205fc5911c26003c1ca8b19017e068436b83230b26163c698c2b91a571f74b2142b99d364efc78540bf8dae362c36b8323017e52646dc80f9057102fe36b847724fe34d48c88e170dae0c8c05f938b042902fe1899643201643e48318d97017e436258ccb19001e1b5c274855d0abe18ec46286350c021a3c69a8193031e34049bf4b198dae15742af8d8b0dae) (ReplayFast.packedGroup 6 0x319c0bb85cf0b96141416682ef0b490b3658c8cdb0e6a0b3462b8c15188e2f4427b875108ce0b7c8f78c20859b1cd436b81e310a221f458c874f067244c428682d320865d0c07782cd0676091c9d787770cf624f2286cb192c922cfc59e4505811a3e348598165064a1dbc901858d213e10c421b92bb214d0c963fb90bc85c7023415c82a905c50bbe3fa832513210b8e23b8b191f1a42cc0b2817705c60a1c17787450a0a044c0cf979d1aee360c6f842ef96320bbc2d242e396323e34859816502ee4a4c31d8df10b4a038c3a281e90a0a21340cf8c4d2a3235da15cc2a9011a3dd458c8177216e42cc7c6816503c6213c46f82b909d242b4171876f1ffd0ae60f1885110fa0fdcb408b190dae2e0c35d82d3208603bc1668239047e4094a538fea8553062c154808d02ee2c64941928514be283485691792cde59dc3f082df25ea1cf415c42e38fee42f487691792cde0e24b3b42a982ee02342808a0d163242cc7c6816505c61d2c963853528ea104c0cf95af025e429c53182a91de233ac7ea42e3a5062834942850d0bea0b8c2d245f58d221a2c3fa866d2976515464542e396320b8c58c85f4811b02345778a490bf90ff62d287bf0e921414963812507fa32145b085ad12c2485c3078b26990b303c5e58b7113be31a263cc7370c821afc2d6934312c20cec48993ed07c5317e62b8c1518c62f446188c6f0ea213dc23186e1184323ac2d94be998a231746158af789ee442a407d6e70f851f865ae919916e118ee58c82ee86330c3c5f343138762203c1f1408d811a2a3c2fe408d811a17f20fdc2272d020fdc5f4830f0b922f9a046c60315de06dc0468a1103721794882863b268e074c1cb83b516320c4c0fd83188c7706dc8828a1103724d1c31d81d30b4a0e5c1da822715ee0c6618c8c14811b02342fe43258fea4be2046c6030f4e0ec457781b9036e51ac882812d1a0a1a2c348847305ce4bc465895e1011a0f8c8a887e083f72c640fd83250e0a290a5f4cbf918620c3c5ee4ba9a3ea0f8a5c8c3e30dda0f925c1cb1922612d8660a8b7717a2277c63742e385c6305259fc74f06721f0c898895d16765a345d14b3d96322f3c5d78bd116822df435684b696672f142e48bb896332ccc58c838d24092cce5e78baf07162d0258ccb75070e304a57bc74f06492bbebea85fc95cf1cf416f88068e5b022427844e585ea4fd21a6c1b7037228440b495af076207641f1834d06a21fdc272934686671c94396833295cb042ca474aa3873a440253bd08721ea1dcc87845058a0a14d252fc46d09d12926bd3946a937b2d5c1c68bb2935308c419748f58d1a56e2460c0e32c0d211e5c18ae4903b46149d0481b833e14ca408c389095d037635680dc83eb093c0fa480f869e0d3404a47e5af2a26f23f0c8112e2d1f7e1c4838b167d1eee3a793dd0eed1dfe39b87768efb066c52f46ff838606e2370c7a120891b76281853325c629ca36dc18b0b851a163428c748cdb1d14963463b8c765234a3544e78cd61e3a272c4e709ca025231dc745258e51ac8b3868b0d22023407d93e70cbe1bf21b8c3712385187e0718de08c2b18cc60a45f595ba2c6cb498b2c844f089c60945c59cfa41dc17b8ff08b771a2c34886fe8b732ea465a8c208b1331bc606830f17d5089e1138c7a8abf1da4bef455998ea303c1878bec89b71acc62f44d797722d749f88bf889632f842f58be689430eac0eb4495913a220c24a889e8933257c4418961092b485c101847ba22e5dc418140af81f202ba1fbcc7917f10f060918d2102324802171cc7b17a20b8c5bb436f8d5a0ae219ccc1316a65a4c5fe43298d8a54b2192c7c712ba447c40083252e5a19dc33f8b40864b5bd4609431997a22ddc5f98ba50d5a020a189cb7518f62e4460996d917e10bbe5968af516122b74171c7350d5a0b7c15cc263100d0aa607780e91ab10a7622a9548849711441544227861e2fc20fdcc7316e2303c5958b9e8253228ca9c4101aea60d941318ad281d744846ab40dd8d4a2dba01cc6a9007102f6604839b17d1002e1ca800a810354649aa972280230154685400b80160f441ef83db0252487400891cb211a0b3c2c785932989004600580dd07b60f7c1e88011071e04a49a380eb0dae27fc90e805503f602042f285610aba5fd42fb832f0b1e164c3eb8a791d2a03641298101167206bc293852522b6189c36d847b19e5020600583db07be0f44008838f02524d1c075921d00aa243c2c784ff0b262d1c3eb8a791d2a0364bb18253005a061c2b2814705de02f429385250c4e020205ec1b5017a16e2094c01100160f441ef83db01ba14f4094824b0ac2057c113424b93ca42147da90c51e0e4cec70a422793ca42147da90c521da33bc7028cf102c64cec0ef96431096213428385c519f23134af08b3d1b1e050ea8c831929c504a60fd838f00160f441ef83db070a14f4baa920f093206940d08cfb025217942b0877f0b2236ac6fa85a50b121a1426886bf2a5a3112094c1db14d2051c6238b6317fa5c6c5f040118b1e0042075c7652eaa52b2008c011001601540758129211903ae00583db07be0f44008838f243a0154b4c80eb2fea2a8cb2681298b2629e2075c00b01ba0f6c1ef83d100220e3c36b89ff00aa03ac2b0855d0b26177c53c8e9528c62b7c080c77f049608d412d825307ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ba5fdc3ef0841243627d94a28df31a3434986f88b1724342c54199a88206625efc73d0e762eea573cbdf061e2fea3c9c7230f25267e1c48ae682531b1c094434782b20d1a18ac0ef133d045618a81149aa317248bf91b70e0a118c388965d0b551b6636c81d89a9f10c420042ff8d5a0bfa1a3c23b068d352e3a2908080270904009432386461ffa6a2c02b2bc134f607f8455152534ee1c68b6e9a73473c6d383870c652e2603f807909d52d560e7933495872d545618b8889e701fc03c84f2859b071c1664d35839e56ba698c83f03b9340637297b8929b25341848d009a531e9c8a44d278d6256e268bd02b1a2e3bda692c09101260d6a690c59302e927964f28b289a3f002c02e4d1d8bfe550c30047278e3a1c9a0ccca2b033200da685c24104924032683c03d00823a22680c30d203533ce078951299d702fc799437999d60de4772830b20391c8627f872125ce15ca677ccef20b50a66363829899e3164492c47b98d661ee2677d0531bba41448088f2699d70de418483071d9532d6020803f1fed14e627f8538995b2e3c5cc85eb1749326e1f78433292a1082648c72125bd322e24397ec990b16148f384e098f313fc2bb40ab8a6e1c7c055450982de46320cbc1970a111c8638e87210ae9000e0278002810b021425d84bf1bf9317e07c9144986f051c1d881da983b30747d6843d1f393076220843b1f3d165e3b68c368b2b165c2ca80948c43193c310465b8cb6307261bc147266645ea610c5a517a22eac1878bae98073f5c72482f31cd12e0e5c1906c97d337147c082951eb518c62208630970739cc17b8fe68a8b140429a453f8a7e15124c8c2030d520a0a330c5fd0cc1225e39f849880871ad43ae8655132248cc021921b0e46225a59ecb3d176d04a61ce81292ea52e0639c90ce8c231a743084a1d8eb228725b0c6ad1ea12cfe3a28a59282d2cf61cb92d295ef1a8c1618261050116f632085bc95df1d540754ac3970216e2551c1db28160762543ca1127aa1c9e39385368eeb1cd43ba4a7782d64f5252fc74f0eaa300a524c74f2cad0da61ce836893bf0254531898a85e3240c39c869d0c820bc48f8498d8e965a5249ec6b9127913e630384f923dd1e4e394879291e323c42d949758e7a4a5249ec4150e9656e249ac641260923fe2398471131a00da47ad0b51de6151c85e47f18d421fc2478c7a111e121f636782d30fea5382437d23d0f5e1ab45b747e1881e23d23e5c73d24511ef639e873b17911cb63ae874327e512ae2c684aa8dbb05c443742b5a76e0ad2075c39d01d624d21b4c3692e3d199620a86648cf7355c8908aa28cdb179c62046639cea41c21b4d12106d119867ba90bc8c770e7c5f646158b36166453c45f5a2d6432a2e9c0e512e9163634586910df1143639487908a0b1c84393879089af174c524440ba2d642621fed6e72a590ea61f994ae86d70244396434d8cc6198404a43398186102a19bd3c706fe09c45224325865e18bc47f431388a6478a177d503005e53e2166c2d326d1048e07f86f5078900b6af0802d21f5048607d8cb081870cdc1c3838d1621023606191d70b4a04840469751220e1a6c6d387bf1b3a1cdc17781230c2a473c0928263070e0b7c10189df226a2b0a090c0c323ae16943de8121151e0b3489783ab06250b360618121011a06240bb8a8f1892475c2d287bd0f7e5044a4f8123033e0c941eb83d9059a29dc85b93f71f9e2b72192d1070d3650448eb85a518921d3c3de87bf101e25744748be918f20c92166c39707524c544b0895d11d22fa419286bf2b5a4f7c5c582c316b90486061808d059a04840db81b9067234940fd4339a3ae16943de83138f7e50445978b1f16462c9c59488991629048616680c323ae16943de87bf011a05dc09081852822441ca4f869b18be048c092819f190a16b435f896112ba23a488f832518f2571c1eb83d9062634e2192cc4f18b62bdc6144313872e0ec426b95ad0b11048ea0887bf0dba4682090c2cd01860484089979d033e0494091817723ae16943de87bf011a5044883949f0d36084c62f8c850d7e16b44b0895d223e2c9c63c83d707b234e41cb83d909ae4674ad68b6e824359f409091a0859b030c52480c323ae1ef40bb818b07f9030e04680c3059a0bbe5478e8f031246f40db8a1109410b8e52c92dd006d0b36061808d151e319c16691b3074e06dc50884a1165e2c7c5918ae916021d5427b86c7073e1f2c4af8b2d15ea0aa439e82dd19b647ba166c0c3011a0b340c482a9216d0b36061818903222a3c6dc82cd1292444a166c0c303122cb45978b1f15ba2bd457482a90eaa1ab439e86c7284d0ae61c68b7685532cb4b768adc8187023415480c313463dd20fdc1d903aa0ec450840c3811a2c647c690b302ca0aa40dc81b703c6213c46f80c30ede42cc0978fff0b1a480c8568431213e03f45439168818706dc0dc8f311f1a0ae44d181e310a2234c85b85a5064a1b5c0fd847701860314b858a110762076406c959b05a60d3418990ad1ab610c427141fba68e07ec1d881d88573059466d95af1de2042c5968b2f163e2c2456e8af503c61cf42a08263109631dc9da42a9855205dc58c82b90c2a473c6d382df04c60dac4518957059a445463d42cda22a30da15ccb19011a3e3417181e3109e237c42688f3216642dc15c84770552) (ReplayFast.packedGroup 6 0x3994aab882f109a4d1c8b08d5c850b094412d901300a2097481f82571fa608d4047808b00fa217442f883308a60d341e285251cca0bdc14284b51e4e4a2476c43c584b6097481f816304ae3f4c01f82512026014411a808b20ba0f1482d844101e2202a229c85d106621844728163007e5d3482995571cca149432c905d00da03a42c28d5d0a92150c76c950b20c5081e12d825d207e095c7e98251202607b411a808f0116081c10482f7268e39942298d5c8cb314948e2905c8c2f06ac1f544538c2e09dc1898453016e01543eb80952fe215547b89013207e06840d7805102c63c9c8308235016e149482e8659286e110424489768f7314f4ad746598cb213b423b8bf68c2f0c4c22980b700763d547e280e90f7201442aa8fd30342185c3ec8dd500aa0254bf88fe102c61494802912308824d9480147d98f723f4c07483131f8a0a3427e8cf91096266429290048f73096c8c994e700ae3ff47648525200a10dc2a48d5a8f63152490647a38f2e256c2d247478baa2a3a34cc5912f51195e2448bf68c4701b40f0453b8a7616fa2dac10b061a04d214bc28f2d8904061ec87dd07b20f443118b2107aa1f6c1dc83b707660eb408082d7052e195cbbe87a50d3217fc6c08d290b6a0fc665881b8852f1e949fe970f13be04bc69083c1036e06cc2ef8cb08203188c1ec83d10f721f6459083d50d0a1bac08082972e1e298c150c12f1a410a5e2b588c482030a841dc83f1076e0e5c1d686b102022bb45698ae12e762baa080c2e10672040444f88790582099432b8217052e1b2458d462385420fc41e883b9076e0f641d683970e8e0b848c286228eb737641858dba8c4742342ff89c32e5e0ce408090af1be6338444f8b2d15d22b7458d84b90c451d1e15083f105c20f541dc83b707b20eb41cb925716525bc4596869f0672040445189570e2b1ebc388c7350b491656071959687e30ee41d98b0085430ee41d983ad15fa0a841f883d507720f641d692570eb62c3402e97ac85432c841f883d907660f441ea82d505ae1b3432a95cd0f8a54dc150844b0b2a4ee232bc7630d9a1e94af6863d1412195c21791431a010fc61d683b9161e0f6438887ab07aa0f44578833907e11c46b7883b9075a2c42383c38912f91a161aa929f14c518c67bd94dc8c471e6c5b045af871a120213fc6ad122e567c13f45ab80ae497a2d4c43d2b2d0d0e1a186308a6321ec32144db9fb2132620a85df256512660f985fb0b4a475c63d84990e7a2f4224cc5fb188e126463a86c103e616948eb8c7b0d3e17dc63184670bca2f449ed8d9d12a650942d785a916ed12660f985a50e8a3f643fa87ee83e717ec0f9849909922fccbc18c7517a20cfc2f0839516ee1efc1c389eb18dd13263a484ff0f461db45e885e1072a5e245bb87bf09b60e1c6378ff90d0a13a41018fe489331d3c0f985e50e0e1d2427f84c9177a0b7c2f0839516c61efc26d8387187e126440744c983e617942fb874909fe2cd44b089130a620b7c26485e1072a2dac3df8387112e316a298c7490bc20e54bc487bf09b62ee45e48a27179513262f28b35061e07cc2fd874909fe0d7416f84c90bc20e545a787bf070e225c2c444c985be119c2f28b3512c2244c90b86c5061e07cc3a484ff0a7a051c1d885e1072a441c3df84db0d1a1a6c264853123a22dc46348387112d14c65cf8b9d126a2cea264c8c90d8a0e74b9e8c95194613242f841f38e0e1794298830f0e9e07cc5328be1188a2ef41c484af171e2d8c3568917284e1b7cb73961d187d07ce29885e50bf617dc38381f288330d741d883b518422fc44088b7e83e71da41ae8b190d8a1d3c27f876f166a25844af895d1192244c48188010b561d2c6d187f703e618fcbc386c508324bd4a134419985e31cc35095f483e71da43a58da306ba2c6436284ff24fe07cc31186870d3618d43d78419185e1d1c63941f38ed20d7458c94a70c6e5c64347873105b607cc9a690fb13de2e8c35d8d568b571e844378c6116ea31b423382630c0a5f1a298c5fb18f617ec5e88389188e17dc631846709fe1c1c2f287a11b3a1ec44a989511296240c47385ab0e221c542988c311b361d2c5bb82632bbe1b0463a87691b47193491094a72a3d366e5e88aad0f6a31ba298c5df1b3614c46374d9d97a22abc27f835d0b8e481c6cd8c6f0e96368c20a911d0d7249fca1f840d025e04b495994c708b202548ad80c50d29366e1c48aad247a1ed636f8b76881b13fc3a58da3082a1ae493f943f025e4acc22c80950aba03142068695096611bc55945af8b5e200c4aa87b516ed1c1e39a8739179e1cdc39c87070e661dbc2fd85e506ba1e8c27f8bbd17a22f2461086c529962d0449e8bb92df62cd24f9c7bf16dd132607180f10991243616f83870e721afc3aa86410406283c4f589f3142616f43088245059224326cac3950e9247246154d918e6a1d3cb294d8f873e1d5cb2f4d8b8ebe1d1491b4827904e51c26c4c73d222a0e349914d77a372073c3ee482990525c8a48bc6ad0f5d1f463a489170fa1245636089148e57445490989348a6b1c7c39585349ad3039c25e841c9ac7056c9ae4b13ab5e06ca582ca79248d211e4238b051625357e39183309ab703a4acb4d598d8e0bfa23fc26108fd355e1f583e9070a0e5c9944d55886e565a117c4ff0f521d1492b917d02d6)) (q (ReplayFast.packedGroup 6 0x8d42a4905d13a641443158525105a399467c865d08364ce21a9cf711db205fc19d8235011e024c084835320c6071c0e48ddd1c3a038c00e85f10ede14f42ce43539ee205fc0ac854f06a637740e290492ef6323a1a9c0e30f0a277c0fb881083db3dc40f68d5d007611dc829805302fe08d40b180e906a6416c24d9051086625dc79381a3057639921a9c0e90076414c029843512ee3c9cae59053256212ec6ab41ed88ee414c0bf84a3094e416c8288f7102c603c411a89d282ff08d4047808b012640fc52b825504ba404c7e9906503da3dc40bf8783103e416c1a990530c4e11dc31c84a720a2346c1f78403116a22b443588b92b1652841439463256118e682d80f11fa600fc8098051238605940ae905d1cca1494ae986388c4f416c078825d0f0609547e9803f0116024c0478a572026014411a885b20c2470c0b2815d20ba3994292852720a2346c3138ec690b708d40d38f2710b605740d68e6490b703c401f80510ffe33e4a528ae086a740fc7b8881f20b603c412e817f0f0609547e9803f0116024c0478a572026014411a95e9011601f4049815702ca057476c905d1cca4ea40888353289d207e0bf80931c1e4e74252898a902b067c7934783a0ca110c21f905b11f241420bfd03f1ee2357407482551fa600fc0458093011e295c809805104ba419411a8d6320ba205421f90510a4a05fc28e81b482ff14940bf8f711aba03a40e08782902b08d481f808b0126023c52b901300a209547e9803f1ee23574074817f23863dc4038815702ca057476c905d1cca073c144831b0396044429290631e4e2844a278ddd20a214f48298d210982207c211417f9ee2357407482551fa600fc0458093011e295c80981ed00a2097483282352092328c6ee8d291db207340df8f270136358c82e8d9b1ace0574732852520a2348440c881510b62114ab38555035e4184a60817e9b3710fc21c90511b0325ec8294d6781d2404c02891c29ac7059422291c29a5308d40458093011e295c12e82551fa6404c0f68f711aba41246518ddd01d241940ab830d1a524174a42883f027616d46adc5471e4e355e0e390629a53055c8248d5d01d20974832808b0126023c52b901304aa08d469494d31cc934a67e9803f00a21494828843f2382202441f88590b6a559c79381a10aa934866ae809b01d2519ca5f8555035e4182651c0e92026026414a94a9104a219c10e4c958a161e5c2d24ba1815e37720bfcf2720c616840bf4b61862e0c84c054b0d88ae478a578c84f06822e82576d3511bb92bae07480e31aba2b869a38ddc94cb06bc1f344ad834606b425648c78a5641423edcf710f7339940828dce815b02b4a8e950328ea07140c293cd1539081e10390648c571494a938e648567067c3a042ad83ae0754a3182ad05664e122cac62b1aba4d442ca8ddc8c57356c7b844c3886e1524acb44838a7a565a1d4d0611aba059407481e1109a130c828884f11be212c67c85e5198633041d48f270cae2fdca2e905b08ee123c241844f2a9237745bd94e30d92098488788c7098a10dc7ea95970f723b621d4c1a107523b64ad7853d0ad61f6c82944c3887a53221d4c1651aba03a40f0884f11be3f5482995ef02ca357407481e1109e237c7ea9053109a313442588392b2e07dc0ee844508ee003483283a909851276084905d02ca418c24e8ed90a8e2c7c6b185731cca06840cf8d5d01d228b4acb884b109a07dc222843d1072313423b906520a251641d4800d0987155405c449da0ba04244ca8cc5098639940cf91292b5e357429e80e92b2e1114220843d086e419482d905120a60fcc2b4862b093a02cc2978ab2898704242618ddd14ca2b4e9a88d5c94cb0424830905d098637740b280e9300e1224306905a89870494299905d20c6059407187852b2a212c0068cf9139a033482d84c1089e23e48298d5d28ea0fccc0384ff08ee4b82084d05d0212067c7328a651bba038c2614a65838e06fc83194231db1130e084819f1cca0694a788ed9025707041f34109a0c241740b28d5d01d20784425884d19f23134095810920c6130c6ee809929c65464a5f84c108ee414427490532d4a5d32084cd5d025641740b2906101d207844268c4d109620e40e1955f03923b646ee90490212026481f94bf191e4144482c53d0a9251d482941099aba042409544c3909e237c0df8ed91faa151c82981f708ee350a095d05d02ca418407481e1109a313482d84412a36565c6ee81c7037e43ba084c33b209241740b290611aba03a40f0884d105e31344258cf9031205dc66083e7070a0684732958d0256601ca78800d021211dc2478483091a3b6405c8905038606fc8318ddd128252a42619393202613a432393b724ca30324efc84d12fb20bca93487b81e2038c82d801b1bb921860d38d5c90bb00d4a7e48119cca067c6ae480f888210d421d905d20a6359c82847efa85e39923eec1a907d51f6e02983c5033e357401d80e9275e47123ecc43d086e414482983f326c5114e06f80d6878b33140b2816302ae057482e903f1db2399489495af06420c5c293855b0e610a1612e8a50840f11dc12d820720a212349a38d5c840f096c23b8285078a149482e825b04ba40fc0b182571fa600fc128901300a208d49a38d5d01d247141038e7b20a50f1623b825b04ba40fc0b182571fa6) (q (ReplayFast.packedGroup 6 0x45400b8ddd039a418c7b880c91cca05a402a817f01f20254218844920a608462a19596822b005c6ee81cd20c63dc40648e6502d201540bf80df01e203a404a905b1aba1124227905320a2150c1f788b308ee4d1a064cf7103c63dc400b8ddd037e08947934017802e3c9c7b880e30422070476c82ad1ee2005c793821103823b6407180c903461d02064cf71002e3c9c10881c11db2038c1598f71002e3c9c10881c11db2055c3c2884d189a0324071811503790cae29290508423005c793821103420f9a108c0171e4e0cac76c81c320c603247b88e650422213462683e706a7038c0d481a520c2357404c94bf128241442608d8086573dc400b8f2701c60ab41f341158346067c29290611aba414404c94be8193005c7938f7101c6417408481650192418c0e18ed9022a14f40d183531cc906764978e64830b0414ac64115802e3c9c7b881090192418c0e485b7237217f2064cf7120ba059400b8f2702121e144258cf901924dac43040c99ee241740b28785109e237c4268c4d109633e400b8f270212171c0718cc31982069c6ae8099017602e46c194e30d5e09843648491087a161429e85471db2062c6bb8f74802f3dc400b8ed902ae05dc06481d5022a038c0c283b903be17f4425859f108a375a0c2c0171db23dc40ab80e30a7a067200bc115065605dc0648f7102fe015c088801702ca058c82e903f06364dbc29e818522ae1644b8b4017822a073c83183970656005c0bb8f7101c6133c83089a30f0a1684425884d108a23cc0c095bf0b9a596c5e244cf822205a47b88cc50a5a1464290852b29b24174828814d090710f424141158656005c0bb80c9198a41240e9829520260fa40888115287a362c9db432b9ee2038c10dce6528fa3994a598f7084233dc4071957e802f3dc427e80171db2055c67c806f90961e1200bc0171ee213f467c884b02ee3314108806f043640fc08a832b20ba0fe60b2878486570444293858706561cc210dccf9109656447b8406f8422005c7b884fd19f2212c0bb80e30192076403781111ee250f42b0899920b908467b884fd19f2212c0718210840f0c2c0f640179ee213f467c884b040e3dc407184fd002e086c1828cf9109605bc7b8817f06b6077c0ab81651db241742c88a10843733e44258f71042355fc7324207ab2240fa0f5d5931db101be81f816303bd005e8098f7109fa33e442580e303be3dc427e882510ce27ec7e988ab02fe01bc038816502ba086c82e8e6503d6005c292821120a2182c20241ed82ae4cf20c2c45508a2112c677417f830a5af40bf418583da39940bf818520ba059c1038f27038207240e28f711db2418c6ee854701c60d4e905922a83db06141038f271ee2068c0844185840e3c9c0bf81851aba0694b86418583da05fc0c285631db205640f681850aba418c2b18ed90a7a081c7938f7101d218e40e28ddd0132273482d80e90116024c8b0955103ed061605b87e90ede06141a98ed8830b081c793818503da05fc11a81bf289e3dc41ab857a86a705fc19d82071e4e3dc407483eb055b06843a042079ee2081c23b817f02c60ab45fb8d5c855b0ab40bf833b06a63b6430b833b011e022c03e80931cca4efc3ae865b27310d4e10382ad03da05fc19d80930ac64ea42ef87450c2e0fe2156c20708ee05fc19d905d02ce0d4c76c84cf1aba0ab4426882f02c2185c73244cf97ee3dc2156cf71055a26621a9cf712ef605fc085833b146e0c2c8098251192908ce25184a720b633cc828420783da05fc04580931ee2058c1198d5d01d2081c83183531a86416c5fb865703c2121c830884d20a220bc29594b31cc90d4e7b8809b1bba273432e4207840e08cc6ae8f7103da08d46a181cd20b63b64407950e840f3dc41198d5d01d200ec0bf8163046a01848e18ddd1ee2022c04991610c3e213462684eb040e21fa119c23302fe3dc40b181ed067608d40498e0f20b603c4b808851268e0184a8990512e9a51d492b855d0ca6142c2d2423382fe3dc40b1817703da024c831862b20c2168429d8a851512309c11a80931c1e30e482d84d3099e470a103c4cf20b507b67b8823502fe414c32c8d5d03da014c3c180e90076584a0f6c35302fe058c79381ed20a6022c0499061040e3774119865d89d6416a103c6591aba03a401d835302fe058c793905300a608d48e18bf70872081a32cc1ed15c205fc0b183531e4e414c071823320b623e482884330cb108ce11997008cb305fc0b18053046a41ea315c1b1035a411c73282f515d6511a1a9c17f06760d4c6ae81a507d50d4e32e817f20a618ac76c81591ee20d4c8308053046a00ec074848d20a219643a0465d8c56414c0d3865d1ee11e0e21b843320ba1474828465d9aba3b640bf833b0cba418c0e48e1d03464d84732465d81d23b642a78639038a377426094e3104a20f491581a31cc918e60bf8ed9067638742f8462b82fe0cec71241eda0a605fc19d81ed0c563894793462b9ee205fc0b18477067608d41568f7117ee07846ae884b10a233e4469862720a223e482d94a5298637740e690628c4f014c020843323850ab67b880e31a1a37720f6c1ed08ee414c0bf8cc51db205647b883531e4e189c8318bf712fe357407882ad20b5189e0bf833b08ee3b640ac8f7106a63c9c3138ddd03a20fa2313ced901c653ac76c810b00a6) (ReplayFast.packedGroup 6 0x3c9c00d905d002e0f1404c80c91db252c408c93c920c6414c26088c08193030c6ae80af1e4e04240d180c91cc9042600d905d08aa030c6ae80e9002e0f1466281e1109a31340848e65027654645d0413ba0c2030c6ae801b20ba12341954109818635740748017078a07844268c4d015e3c9c00d905d08aa331409281bd02123b64a58906306a62e82084c0c31aba032607494f08187005c9a88017018603246959062818704240578f27034a411c0cf8e651bba038c00d905d002e06540c7813b08aa383c91f80c327e904ee7328ddd01c6006c82e801720b64ac49e4817e8213005c58d40c9815e3c9c0cf8e6500364174a588ed91bba038c00b83c529a502be00b80c90036417400b83c5043602bc6ee809f021241842929051027607840d5884d126e357209dc109002e411ca4f82a8822b0e3456e410980364174290821a815f086c00d905d0a4202bc82d8017078a418432b8ad2815f006c82e8017198a1154057401b80360454732406985120f9a00dc01b002e01a40ce8f2680d304ec00d8109002e0f1403483a91332213c46f920320a223e47ff905a80d306b46ae810900d2411c00b83c502ee077c4268c4d28ce15541f589ef285a4f1c89d8338827701a40c181c51e4e04ec1f341c5822a399400d8017033b068c0cf83a8830701a41f5413b822a39943b78109002e0f140b7813b1db2263c0f094eb2906213c2bf83052ad208d41ad413b8222238208ac10902760454c008f26827701a41f3410981d204246ae4115822a0a240bf411580d2411c272903e80d3006c00b811500d206bc1d440699cca01a42d281151aba03a409d817fa9e23b6209dc1151aba03a401d801b002e0f144c99595300e4fd40838f2703524184244905b0fb2565c8e1853d068248d481f4115835604540d29574822b005c9a84109802e0452034c01700d2042408ac0e31bba0294229410980d2042479381ab043501a66ae80e902123c9c08a81af00d1045600d8017075206d2084c57d002e33140d481a11cca53c476c9393137e1d14318401b802e006c29e90630a8e3b64ad7857d021235740348f27246a1f7424e4109a0c6005c1e2801b0a7a150c829810903c2213441785471db256bc732857d055a069c24e4109802e03c4071905b05de377200dc0170036414c21b8594819303a40718aed1ab9006e2be8017163e006c1e2804501923b642b481091cca045479381a70352357482383e7051240fc17a87ee822b005c58f83c5008a032476c856902123994083811500da482208ac017163e0f1402280c91db215a4084821a80d301a47324109802e331489481af034614b499594d9208e3c9c81c8b08819312b40ce4045908620e4472884b0c46161200dd063002e418424e818329da3c9a00bcf71002e37740648ed90036417408a8d5d01d204ec82d80451e4e071c08490630a8e05fc6a1849b0b5241420bfc01b20ba032476c80171bba011479381c720c6151c7b881151aba03a46aa9052808b005c6ee813b20b63dc408a8d5d01d20114626801b20ba032476c8157021621fc23b8d4320a6482ca47413b822a0114626801b20ba032476c8f7102763c9c4e3890524d504ee00d905d08823dc408a8d5d01d2032476c80171bba071c83185472b2d045608a813b20b5045600b8ddd022a14f400d905d01923b642a4905328ea414402288af1a8653e423b83ed078504ee08a853d002e377400d905d01923b642a3906328c60a1c0e89049038e3c9c7b8815700aa03c43dc81e1035606b44259047011a22941af87c1074504567b880c91db2055c08a88391096071400b8ddd0276045442188e5003641740648ed91a863f54829413b822a210c472801b20ba3dc40648ed902ae04ec793926b20b623e4828843d0b0904ee08a884311ca20fc00d905d1ee2032476c8157009e042411980730b0904560648ed902763dc2022c0c91db23dc441d8045022a04ee49780bf102a399208ac83b022a41240648ed902760c348098045109a006c82e8f7102ae005c6ee8cc50a92414ca3182ab056205fc0e2d70120b505fe9c28d428277006c82e8f7101923b640ab80171bba07b46ad813a822b006c82e80c91db2005c6ee8f71038a07447938ccd20c501167b88d5d01d2213406481ea8037032476c80171bba05fc662811520b6006c0b881731cca40fc112804528da41241859013055e0acc49781d120a6153c83142b381f2350c62f86b522a908960648ed91cca041481f8f71107620e4417884b28de411c11280e91aba0694156d4b31e4d08960648ed92b263dc208ac0c91db21f6c7b880f101923b640ab80171bba045483181c703a214940f0884d189a36644e34115802e377408a8f270342475208ac1711ee2032476c8157022a35745fb8487065504560648ed9002e37747b8817f01ea367c55a845120a641442a79529275602fa064c0171bba3dc40bf81cb039a418c0648e6502d2045443d801b20b62994830822501ea367c55a843108a2414c82884bb07de121426e88d11156353a112c0171bba06fc79381cb0192399408a8f7102d205fc00d905b14ca41846ae84891a6e21fa08ac0c91cca005c6ee81bf1e4e3dc482e8165044a416c08a8d5d0cae2fdc8308487118d045682e822520b6110408a80171bba07347b880c91cca01540d695970a7a2bcc0d5808c844b)))) (q (q (ReplayFast.packedGroup 6 0x2bd434f93db129644248c48b1a83072cb41c482df16521a7c3b383b316361b049ed89531296244c89986d126f217943f88b15220a05dc403968304be4744574412796522bd45968109022a049c57a818307661d9c591811516120e2434f899527b6254c4898cbd0da24de46d88b1f2a761b043f88145162a2ba42ef840d04ca4aac593419da27e16920c1cb23022a2c2434f8995165e1afc9ed86a712a6252c574891322120ebcb61817f963e05163b691d1046243fc36993ef04da10b43ea8a9f028a4c4a093cb2d16120e245948b01024e04ee17e9585165d049e5918b2d16521a7c093813981062ba2093cb2d16521a7c89f83b70daa169419f93db12a6254444189031416569c0fe8b27223a4de43b18b150bca1fc493b953a822b2bd456e817f160204e48eb8b2d071a1ab40c18b29022a049c3f591b8824f2bd439e8127032a2cbc3ab86bf0275060e57a91d7165a1cf4093819516461e7c0c88177132a1fd45c98183164e067494a8b150bbe071458f84f7143a23ac3868b1a838b1dbc3d48d8b1fb225220cec5e5045e3a3a0c1d1d7165a2c8c9f59263162a3a3c4ba4139871e2b740bf8b0115ea049c0c8818d132a169439c875302721c0c596838d0d5a060c593818f05d609bca20911310ee0e5c574965f165d063e3a58037081e349a0c1cb2d071a177209cc38f02fe2c0457a8b2903064bec09c8b2683072ca40bf8b0115ea169419f82dd024e06440c68995165a04541c68d89004251044f5812512a2296401b8b2712061d2c20795db170105fe57a8127032206544ca82e5071e444c5358ae90d1a09bc53f91db167e2cb439e838d0d5a05fcb3c942116521d2cad08b2682ff16945968b2f0e9e1b1c09dd643284d049e57a8127165a0e4cb9a91db164e1a343598add07022ca41728b010273475c9f085a4824f2bd456e838d0d5a1cf40938b230f3e0e3c1d391b3278e2c0457482dd04c204ec2d28139164e084c30282031e3a05fc2e385a30306221448e83030eb204944df8b1e8307181413089dd163505fe10182dd071a1ab439e899325de0eec5108fe912a6254419e85df10e6220c58a97cf06060ffc3124139824e0e3c09d85a5074e1eac09c89950eba2ae46d18115165104ee56e91b315d20e9c58093c70f562bd4591899502762c9c49e8db925de252c8848ab9072e0eb45248b2e82770cfc16e838d0f3e18143058203144216bc10988811e3a168c4ed4139824e2c8c39187450e961d2457a85a5164e2cb456e80dd04060e341c783a723664f1c1be8b0115d2084c1d682dd067e3c745978a210b425a5a093c9950e8d04565968109072e2bd41d68b2f022a594cac28d910eaa2c042d2934b163d042639e8af481932c2458082fd073244fc57440af815e03246f940af815e372a061d349024d02be013807d0276015c6dd815700b637fc02c8dd900f601f401f8237018637ec08481391b5202bc41991371392381209cc05b1bfe015c6dd819f02fe14946de87b11c0d04260618dfb00b2376411b803f00ae36ec0ab805b1bfe0184681835704f62af46d4817f0a4a5fac70340c380b2376411b803f00ae36ec0ab805b1bfe018421980c31a060d5c13d894710122af42468c4d1b52382ca3381a31b79030e0848da9033e01646ec823700f601e403e807f2856015c6de805b1bfe0fbc2198dbb02ae030c6f380591bb211dc4e9840101de22b400b88390b6a0f546fc410980ae36ec02d8dff00f601e403e807f285611dc4dc40c99b96030c6f380591bb2015c6dd83cf07b637e418a80168187016402b8dbb0eb6030c0848139019236a209cc1090186016402b875b1bb208ec6dd81590272067c6e58dbd108202fa0bfc433086e37ec2928e068213009c03e8109027708346ea41399b96030c02c80570eb636ec1ab85f08213030c02b8dbb05ee0bcc6d48df3035606846e5835729d636f2061c05900ae1d6c51280c30272015c6dd805b1bfe1524703853d0676009c5a6876f0ec24e640848dfb0a4a53f489240c380ae36ec02d8dff0a92381c29e807b018504e602b8dbb00b637fc2a48e070a7a01ec09d80c300ae36ec02d8dff0a92381c29e807b00fe381409c859c8277016402b875b13e1030e06197388273016c6ff805700b236ec6ec823b02b21dbc1a3889312d604e2084ce0500ae01646dd805b1bfe376411d8159008204241a38893027327246e541099c0a015c19d8059066a0b94520832f072e008c014810905e60dcc6ea410985b604246888dd48213015c6dd805b1bfe1524703854d0aa601646ec823b02b2322403082f705f236a433885210f96382c3db8dca8187015c6dd805b1bfe1524703833b00b21d8419a87230f2201e4490805b1bfe015c6dd85491c0e01ec29e97390ede01646ec84770186379c0ac823b0eb604246fd843307de100493988b4821301ecb9c876f00b2376402b8dbb0a4a10546d49527106a22541a382f724963752064d3270271030e29e85491c0e1e34b9c40af85f612d200bc0171ee1006e90c8980802f005c00d905d01863574064905b021202bc2e38489162a2b7c0de40afa0c2006c82e80af1e4e068c73280c920b6030c6ae80e9002e0f1428e9051090e601a084c0af1e4e068473280c920b6030c6ae80e9002e0f140d490610912601a064c017015e3c9c064860d1bb903260618d5d015e) (ReplayFast.packedGroup 6 0xb62025c07b00fa01e403f8b210d8204344d0801b02b617941cb91a712c2244c4b3822102b20154057805b00960f54957801715fe055c11c828d0596470c35184d51432439a086c01b04420564590815b0bca0154057805b04da4abc99d815703be212c67c8839046204241d883b5021a0c2c0e483d5002e0a34aa980cb13da2754050893a821b055c0ef884b1072520c2f88135146a28544e88755021a19ea118c30d273e52a20c1c01b1642056c2f28055015e016c02c805714ea262435f826d1472060cb7281770462286c90c89f706760d445378739268618fcafb4231873624ec77b8f9904ce055c460418384da28e41d883b5143627641878a6f23ae29c434f808313ed056e03c805b0046015402b8a6914ea26241368a392b822d441d883b502ee26ca063c0c70306056c5908a7504620aac4ec4231873a26241368a3882b7031c00d90c50306056c73f805b218610d402a80af01ce1b5c11888d109c108c602b8ef71062549a0adc0c70036431402d90c3086a015405780e700ae3bdc0c186d704be08c48608525218e15240ad8c8484bf039c26f88cd119e33e462693392a323ce40cf8d7e8463121424390c9035a35fa110c055015e016c02b82208307031c00d818284435e6c780418382b20154057805b02120a5415589e28213431425e90c2818f006c063805b00aa17940c140c7818e0424590801b22322b42084c10900b61f120acc055015e016c02c902d097a40c2084c0c7072e01ec03c807d00fe2c84566873513420ed413683b10211031e00d9119018e006c02a80af072e016402b8a67234e257c4ae890304f6097c13a8159046212f4783903106160882118c05b00b2015c1bb8221846228c20acc74f0d8a1e7400d8055015e016c02c8057044218fc3ba82310d96270414484bd088233b48168377047628a44b686a502b10a2602d805900ae437c78390310a92287a110c05b00b25c4a0acc055015e016c02c804b00ae039c25e84b91e0240b41bb910f02b20a4411042758036031c13d825f072e469c4ae880112c2485c5648ab7247a016c02c97130c7e17041798bcc84bf0e5c8d3895d1002257c4818961242e1b1402a80af00b601640e4825f15922adc91e97130c7e0f542e089c504ea005a12fc74f05121cd412f87ba8513016c02c8abb0efe18fcb89427b80364ffa12fc63f17c9072684284bd20f9031e00d805b00aa031c0c1ca6914cd031e3e080c70f82006c03d807900fa01fc15781830b8e265428081c90b8616ec1e8825e8307006c3e082af00aa02bc02d8057135e180c0e485d51e7e438c7848fbb21d6027c0ab84bd1181006e1448cbf155e060c13d82a915361eac3fb801b018f031c157c9af0bf9031ebca899480371afc2f282af018e5f143e183970eae0ac44c0835100350ac60c596e4818f01e401182b10b8e26540c596e507a6031c0dc42b192ba20041de899500b2015402b818b2dca0f641eb85d506962d7a157c5e5135e0abc4ae979714f90abe3d58d3f10020ef450142ad84da2652154c2890fea1692144c27b0f561dbc1448b210fed0a260c182a9132a1fb402a805703a6062c0c482888557016402a969e85531fb413d81830bca0e5c4ca83ab07620ed439a81090e9e1f1c4ae911f10022904187867f1359042652689ed146a272c17086ad021109ee13d8aa70fce0e54bc4818300f2008c2f091db132a031c346904d0372062c144c5fd03e6290213dc4cb154d09b61d581892dc9097ea1581b8846f440c06441839642015402b8a67046e119c0c185e704be2aba0c1caaf14fa16ac02a805b00ae060c4ca95c103aa0624a4d8fd9135e29043a6830f0831097e8c484f712ba23a44ca97270b6508de54585d51346062c4ca41838fce299c1ca807900b6008c014805500fe2abc2f09789038a060c3e88085018e295454585eb1b0908ce39e88a08463016c02c86cb2af908be9c992df0a6615c43a5974c844b141c3d3875f1eb1021604290e082130e2c084421b92ae54ba109c7390e6e2f4a106d3db253a2e020fec6190e6107ae27f9650838b0e54b9a4183a8225cd420b417f872a135a09cc3170ae90456bab856525c90426bf387ae8193032408a8b091326263c1ca91d7235216943f987e72e6a2ca45978add164e1afc320874f0e6e2bd45078387040627ac48682c7059216f41a1861081932bd408a8b0902122cbc0648ae9165a0e2409c84b6819303240bf8b26819303240848b2f030621f42d24183822a2c24187961d160105fe08a8b09165a2b74352899315ea049e36f93da82130324b3c8af516022cb408a8b09019204244ca8127164e1d2c33c85a5142e0cfc574892b03fa1934a8f41279602049c2ea8501165a0324084873d022a2c241c482e115ba4fc4b9d84950e8a169209dc95127b5049e59680c9022a2c2409381398d5a2b72093cb2d02721fb41db8d1d0fc5042608a8b090732285c57440c9965a04545848b290d3e042457a82df0712049c2ea817f160204ec9ed80830306254457483970192220c48196610b4a017419f95a706022c9c092874b0a89060e1c487a127b6020c33b895112962ba4444893f226644fc1db96610e2e169458f89d70ea62e042a0930c827704ec580417f824e2cb408a8b0916522bd4084869f132a060c59786bf27b61a9c4a98ae912260ebc0bf81151612)) (q (ReplayFast.packedGroup 6 0x87c43288af064e01546684327998e004c65b823b060a182410f886510b20c9c6468209195e001c66b886d1222029c6b28cde8413182430282f704110c9e0038cd7198e0c143048013196e08ec10f886d1222029c66f8863109605a41288cd119420d34b7181e91976037c12d805a84a30c143048013196e087c43288af000e335c02ac6070c0a2972009c00719ae31fc3038605063e0c9c1968cc7002605a428d8cd1087a101445a88ad115e23ec45c884d014e337c02a86190e6213fca6e862f19a610842a18cdb039a32841fc8c8680ab001c66b831f198e18143038327065a31fc009851b19a210f420288b511f6029c66f88af109a05a41a68caf0482328402a80df03bd01561288a51161a334c66a8053129d004e18f8cc7065a0c9c0038cd7060a323402a888f1216004c66880a719be5c941a28cae814f18143b98249088a192a009c007063e32346638cd70c0e181421e8405116a22a442f88370026529c6574055991a331c66b8c7f0c0e18144178859115e004c65781ef041e1d2c3988055014e297466840a7991a335c28b8161192e029c0de43498c0e181420243318ac6334c029834d06ae10e4a8441fd81e203bc66a8cbb023b09340ad400786a632341828c7f0c12328400385230a264db4663811d27860bdc65781fd043e0dcc65b972519bd07f643196fc800f32841a98c8d060a18243028cd1000e0c7c1c98cb70722087c432882f115e56344b781032792334a003ccd1000e32841a98c8d060a18243028cc7023a07f438e87230e960d2465b8331043e219441788af296625bc64b8cd30ac62c0a1a4c305041e1f3465741fd99a2001c08e830518fe18241b6816d069a181c302886510c622bc446896f080a0d24669843f0ede158cad58cde823b31fc11d8249048232dc66f8caf064e0cb40fe4007994205b41a686070c0a04742ad95c30726331c003823500e609142028cbb115e056c426970119a9001e2ad811d2b86140c6508353191a00f41a686070c0a0e9c20288af115220dca59958d192e001c0df880901c6321a1d3c43b08663354a7c8cd2872732841a98c8d060a1824303860506360c7c6678cb70722087c4328867105e22bc41294b32b1a101464b800d00da06fca548c86872308e41c0ccbb06ef0f846704373860a31fc30485230a264db4663824906db087c65b8327065a1cc21b3d367192d0d5e303853d0ac6334c21c842086a70d4c1b38ca086a70d4c6638c7f04760d5c65b4367860a0d3463f86090c0e18142928cd106ae32dc10f886510c622bc425862308090d5e193832d30150d4e63f8b60869b31fc650815d02ca058c0ab8c8d19ae331c6498b611942055c649815d191a04440b28cd700e2181c3028a11289e14f42928cd3292633421a5c7eb26010d1e40b97008333436c0cc43438f3e119c48a4019803251a219ecd2514ad0cde138819106fd0cd62f080c907224274883432ba6121dac03c930a833b0cac3f38c13033a30043b287ab06561b5423b83b7227e1fb496d96610b4a2ff460785e507ee1cd43f89774833b067439a80c917fa440cbc88c06865744fc19583cb23710cae19a832b076e0e54ad2432b865614f42ed85ff0fc50cd611b8c070b4a304c5fe87352f220cae93d8c00862b1c74a99430b8716098c13f42fb870a54b217cc7390e9e23f217ac2d702190b8e0b6815a828b0e1c075401b80360512165c01b0d090ace00d8746831f006c0c740d38036034a158c01b1609066600d8198855f006c69e42ad8036196a0cbc01b032d010e00d80428557006c30a42a98036199214dc01b066d0a4600d834c8513006c3be427b80365baa13ac01b05c509b600d84e6811b006c046426780360f0212fc01b1a0908c600d8a2a8443006c14d41c9803629120c1c01b2fe1056e00d8a3c82b3006c4c1413580365e2a086c01b0cd5042600d8ab2818f006ca9840b580362a7a04ac01b0a1d01fe00d8a9280fb006c547407b803602d203cc01b14fd016e00d919280b3006c53c40578036298a02ac01b14b100de00d91568053006c01b402780360252012c01b130d008e35f8afa8037006c1568a408037006c512802314fa00940138a8b0f82015402b839b05c203241b681772e95006e00d835124320ec4064401b804629f40128027151617a43e0802300f6006cb9c807900fe13c42fe807d018d009e01180250f8200a2011c0570046009402a80c904da30dc0ea95c1148228940bb83b52a56278a011c01b00f201fc278810900462a9c02c802714cd01660bb85e5004a06540c5898500b21c1c1b34059804a0e5c1ce82ab12f1009e012802302122a9c0bb85e50f824a4430082ab0312009c520839d13c5009e01291a712ba447c52082ab004a01648a9802705b60b842bc8a24804f44044d340238046015402b81d3076a0ec400d807900fe13c402d80270abd04263f98108804700943e0802327ae1802084c01b23fa1d241ca91c909e5031e02d8057015f43cc95e90e480fb016c02c86f12e25012e813830b20e500a600d807900fe1f94275402596422aba011cb8900372c84063801b158a009401180270052266c33986c50219006e0c1801b00aa02bc02d86c102b20884086804b02120a54186897921fe2602025c07d00f21b04086801b0442056402a80af018e016c02581c90616174c4c08017075e) (q (ReplayFast.packedGroup 6 0x284429e80132926334a009c0071422328400980ef01e232ec66a8449043d004e0038a110a7a0004668800519ae10f4128400582da001c0028a11191a0534081800119a201ac1a6860501850016650800119a2181c302853d0ac6334c2198bfb117622e4457884b080611dc1a681e12e02037c4908cd48003004c65d834d1942000442896e2800300140008cd5000e181c45e802b25ca267429e856319b6545c669402b917a001c0029129191a328401e800119aa004c65d834d0c0e335c22080a719a600ac2108cc70a7a506a053c00101a900160098cbb00023354079834d000a06fc0e081c31942321c6678cdb051e58146874005802632ec0008cd501e60d3464b800519b607340e78ca1190e333cb028abe800b029c6698001000a035666b8013194233542208cbb01e60d340f3884f11be57bc2c240a7800233540028cd708820d34303956c800b029c64b80050115029e0008cd5002632ec0038607296204646298973037e336ca278ccf0a7a321c669828f2a2e4f3c0234005807a3284228816d002632ec0008cd501e60d340538005013e026c6438c811b3e08d48e1843512f6334a053c107194200f40008cd5000e0d3430486072e02212c3fc805300d729b466940019942000466b800718fe01ac291811480d7000466b806b01171494646406b80d6334c0098cbb01de000466b834d03c22134417884b117205b400386072b2a52cc0818c97029a52c40df853d19b6321c260842480d7000466b8563139d00ae12280ef00a610dc04591c10a7a20cc0a881032b190006227802b00d60004064408b8c0e10dc191406b807a00ec6468c8102d203f401340018002337c22280131976091c0158ca101de113c0538cd307e653e409f802701f2321c0268d62800332840098cbb000e31fc0358001196e18bc669808b014e091411f8cc7195e05ac0f793710c5a48e49ea408b807e022c42e8cae814f014c0778007069a181c8e087ff10a222e4210853d142255fc646408b807e00ec65795011901000611c800080d7004c65d8ca101de0d34039843719a618bc65b80550c12029a015c01319763284077834d0c12022c0478235005601ac66f8b0d196e079c4258863014f0874145828d199e072c643406b846a03bc1a68445000232dc1278cc7014e22c48ff400181de0d343048001190e072c667828b043a015643481e680030144304828d043a218c43387ff104a0004065402b846a023c0458ca1089e004c65d80070c12181c88d81492252325c0158103191a015401e8cc70306295c66f8cb7088a014406b8e67190e027c3fc4055991a00ac302805519be095c5868caf196e0bdc42b8287051a03546434055991a325c053890b105e0582009cca10026001c02a8a11191a0d340358477093e3204074980680d7004c07f8ce10dee13b202ac0130412331c227805500d6335a02ac0ff02da0b8c03d8e35046a094c66f8cb700aa32ba104c259064101ae009844f043e14f40358255088a082466f4255869a1612104cc8d0c121814104935b195d082630d919680d715f4009844f043e14f41a688e311b6237c42f88fb1172213c0538cdf0c463234009860704aa108403580e919a6082464083f32a0232ba10fc53d01fe0d340b4827b00f6009c71a8cc719be08d41298cb7195e015466b8773088a162c0534013843e004c29e8ca119aa335c22080f104ab335c128cca1069a4eb2009c013190e01340038a11191a00f46508cd5043e335c22080f106ee331c1a691ff069a556c4068cdf048208ec6579725196d004e0038a11191a328466a821f19ae11040788377198e09440a880130445094601e800700624c9465b805104760aea111d47519a5087e6508377198e3354003834d0c12181c0b68451043e337c12d87d700b6321c07d804d190200ec04c8223029a284408180191919088e303853d0ac2158c66d8cd326d64f3ca8b421f82da03c4003834d0c12181c1248443043e32bc12980271d2a03ec6438c81009a00ec9d9809906621fe4081814c843f0924003803f066225cc5088c97191a4d641044055807e18141ab833128fe22fa009ccd719aa03c40e6821119b5001e1a68013196e01540b5831b199e088c6688007046a08f411c8cdf1976016c07b80fb1942321c64082951b05001e1288c8d007a088c6688055002632dc028800719ae0c141a68609043e21ac12e825504ee32ec1908cd50882202c0788ca08643113c07f804884ef015412e8255060a18240098cb7043e218c4258251191a00f41118cd100a2001c66b834d2ae633542278049194203f4ac08c8084bb0c143048013196e087c43288590446334402a816b000e335c3028caf13ea0c84220844519aa337c03d825d197644dc13b8c8086430c143048013196e087c43288590c0a32bc4fa805504a221b4488886b191a00f41118cd102d601441a6880b01be060c66f864905920e02128c22319a20154190831718fe146a111c0550636333c0b58013196e001c66b83050c12181c302843d064e32340888251047a08e466f8cbb080a22d4456886b1172088c14a8c870fae113466984210a8614f466d81cd02950c9e0038cd7087a015418d8ccf002632dc182834d0c120d2445a88a910d620dc10f822304720a1c14a8cbb190e03dc950836680ab004c65b800719ae0c143048cc70476) (ReplayFast.packedGroup 6 0x284429e809f215e029c0f080752b2e213c854843d088a237c85090bf0b0614ac47c807b0ede35e40dc80ad0a12022a053cce501de03a407190471af237cc9a39463092e129414f409f81e2025e0b284412759018602f90bd098229b4854405f81863e4467280d72152017c6218b551e66426403080df1be6025c0ae922d1ced025e5bd8295204e0c7c53640619f22030c02f8c431e662d5484c80a7216a05940f0884b19f201846f9809f16f62afca548287208e409c12c831f283e50f2030c1cd26a22c4a02fc0d72152030c7c880a720e6058c07090b5012e01840e6947505de4d44ad790a1215e35e406a805f01d9018606b90a901c242d404b8f9120e6058c06180a700c237cc06a81691a6a2844a489099060a3ccc0f08b7b109e0a5444890272ad618bc85f40e181ae42a4061816d29ae00cc4d283e481bf112c0e693752915035e06b94b11e66037c73b81071f22029caca40dfa9623ccc0b680c319ca34d4aeb90991be648b404f8f9120e6058c30f96c5052e12f414a9047215e047481340d781863e4405390b502ca035c0b495af1a6a2844a4881cd21320c1479981e11be6212c4278b7b19f222441478295294a411c81390af063e01ec839956b217d035e85a84371f22014c06180a71cee035462198011e65035673b80d52169019e839824100cd03567c8803d02ca470c8398f9102ca07a457893f480cf019c7f640c39f22029c29e8561216a15ac6aa90a8814f03a40718d792a1637ca04bc44100aa4d8c857408b9be63e448398099016e005c0b180ef03be5b14426828d189a409c05c94a70aa901d621b8210800f038c6f9934701c637cc05280ef208e03c485780df19ca125c252800680d7069c85d4067a0e608ec12490272e4a42fa032d4752151015621b843d21520fcc850402b87de10cc2004013989a242a003c29f01b1001627f822e800300046498055191a04140028cd700ea077441d8001192601544be8c8c800b01540158007190e01940028cd12a9a0a72003c6070c1200046498055191a0414003804f00ca320404c87fb1076208c3fc806719a600ac1a6806b125e51b4b91841b060a0a1c4998219196e4fa46578013048232ec1578cc680d700046498055191a0414003804f00ca320404c80e1012d019e0328c810002324c02a8c8d020a001c0028cd1009e182430383f329ae14f40338c8701324792033c06b000a33441f98065190200aca6b853d01f2563c23b806680d7019464080e91941019e0008c93069a07dc5168ca080cb001466888f9005501560028cd10a4a335c03a800519a20004649834d00ca320465080e900aa565c2f881e119a61114182884b109e07dc1f98cdf0c5e218c46f8477295e32dc2c18caf15561dbc2848cc680cb01d40008c93033e325c6508063a9d601b49064055886e08a402a4007800a33440008c93007a01940338063191a149466b8007000500ae0028cd10056335c035803d011501ae66a8ca101e20014668800119260d34303806b19b6030c646810503c2212c45c8839063a029ca2c40c3800a3344015852519ad01ae03580c3038e0322035c0c3190e03546468001192604146508c8719aa0014668834d2e02212c45c883928b214f4111843500d503566508cd5069a067c0d18c8119b20d1ca8d40c399aa00046498c9702160354643809f0185035665080011926325c66a80f1000a334406a809b190253aca41853d04463354650834d060a03c40028cd10056335c22880011926013cc0182350026367c65d946302e60a94151837881ab0004649810b009e182430387fb109a32840008c9319aa03c4ac9402b80563282061c0e7000a33440008c93009e0d3430486070ff6025c41d84bd026e029eaf78cd2812f1824303928a80eb00146688001000e324a015ccd501e211040028cd1000200ac64940558c0e1524210402bab2e001e29e8549044500160038cd70c0a181c0028a5c800f32840008c93000e323408280050c0e1814aca806d0809001e00286070c0a001c66f843f0809001e00286070c0a1014039806d087610cc66a8cd3194211641a68007190e03e402a802a800f05c403d8cbb08b200046498007026a478c66385d3196d001e30480fd190218bc65b828d10520872002c8b5115a22bc4358cf9109a3284002843100e601b421e843b087e10cc66b8cd519be334c0038cbb2afe323401580f901fa321c6409723051a18bc65b402b8002324c3048171026a478c6639171196d001e002843f19be10ec66a843d19ae22a441b800119260d3403d817126e63232002cca1115a20e40008c93000a335c0158c8d02e201d407780f103fa001c65d8cd5196e325c1578207198d01d665088af109a0004ac98c9280d7181c25e841e805722a441b800119260d349b94013848a091c66394fb19bd001665088a9106e00046498005030a3232003c0e9033e3202002c041115a22a46508005192e3284457884d0002324c0cf8a2d1901001641c80011926013c1a686090c0e02fc0858ccd0a921fe466d8cd3012e027c04d8c87190203d49a880d903a2333c2da8cb7054618bc65d8cdf01de091c03a40018192001c64b81bf190e0004668800519ae10f4650834d069222bc4268784800f0004668800519ae10f46508007191a0d249c794b2800f0004668800519ae10f400386070c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc00194f11ced011621a8d68800f017c77980031cee04140aa8f91000e51da001cf91000e000c29e8045215e012c8508525012e42d2025c045215e000c7c8800d000e017c779815700d242d4290855d217642a424283ef00a90116001853d1f220034003806100be3bcc0ab804f01fa012c850804100d2011485a81710b1e009c11a87ff1072067c675404b91f20182022c43d086642d42ae90a88007000c85a85212176149485081711f22001c030805f1de6055c0f0819f109a214479988af11a6011411a8073009642a44a190af01fa1154013404b80e608d402f8ef302ae112c55a8d9f01f603f46f98017215e2dec24282c509c501167c8805f1de6055c00381e1109620e4030819f1e6607b400190b50a4a4284020804f0c4e470c02290a880073e44003806100d242840328003088223e4857400380be3bcc025800280cb019485f80692142019c0b782350a5601840c180fb002e08fc7f6819f16ca4912034cf91000e018402f8ef302ae10f4034904701f601b4037907302de01c41428159215242bc2a483ef241a55140358f3280e342fc032c243047a0192037c24104760192034cf9101de01a4036c05f1de63e440ab804f28e64852034c23f047201967f694a7204d018603081a300c214ac8508d7900ca121c8578521216a10f429685191f2203a402f8ef302ae3ccc085920d0136520c0f0853d0a920c142ea884b21522114224817d0cc210bc1ae8d2e80cb01846bc805f1de63e440ab81a317ee3cca030cf911af203a400685e500be3bcc0ab90bb00ca42d40dc81e1019221340e38c4d1be6546c03040659af242ec29290a1091a3e44074800d00be3bcc0ab81b903c2032442681c7189a54646f9406180be3bcc7c8815719c600046f98e5f01320784425884d19f2313406695190172117c364848f04c2204c46584c30989015621d8401115e5352025c54900c90036006852521421484a4f8515217a3e4402f8ef30096153c2a8854b2152001c85d805f1de6055c0f0884b109a20e46268055033e35e4a6494bf008a4e7a02ac84d11e6212c42290bb217a000479985bf0b4256fc5e28c610302122c3e5404b9f22017c779800729d6012c0cf8f32809742ec02f8ef31f22055c6bc8a2d091a07da022c30500be3bcc29290a1087e42fc31794fb0095003602f88f5216a3e4402f8ef302ae027c02290af03ba02fc0068f330346067c85d8d79145a03a442681f72b2e313423b848d088a015405c90a1217e52bc091855480bf339402f806900da01845798a11011a14b428c80d480c301bc73b8f9100da42d40b2806100e237cc3c288212b2901c67c88e7700de600479981bf019101be0038f9080db01a47c8806d142225cc73b97fb1e6501b63b58f9100d2001c03681e100e201bc73b8cc92b5d01be426882f109633e403480611f225654a59800d1e66033403740719f2201a4003806d03c22134417884b19f2339418f83170636409c84c980b1cee5654a59800d1e6652a4037d4cf1be501b67c88ce502c605748398e77062e602a034c069214201bc8578f9100da42d4078848280df01b485a8f9102ca14f403490a1087a161446f884f00e242a40378d430f0a37ca037c06f00be42f47c8806d216a059429e8069214210f42c288dd11e611dc25190bb0a66067cadf8f3280df3e4403690b502ca14f403490a1087a161446d8cf911ba01c485480611af203a4a6490bb191642bc03785df1a8501be03094e31be501a603890a90ade3e4403690b50a7a0184037847700ea42bc24f849b1af206e40de816900f60824034407baf5a1694b38807b015a022a03ac16501e25fb2037cf9100da42d40b2853d00de42bc220858511be213c7c881652e0101be03890a907e65d343a58f9100da42d40b28d431be601bc02f90bd1f2203240a38df301c601c4854856f0a7a018467c88f72672033c2f98f33050e1f040e08197081501c629e806100da42d421b8f9102ca161446d88b9084501b629e80611f22158c8548071215e01b40ae8e770a42149485d9497214101b67c88071215e03c40368563215214f403a80c900c23e440df97011e66212c42688b9105e53bca5990a10a4a39da03ac0611f2237cc20e88510f0901c67c88075014e01c203ac563215214f40308f9102ba39dc29290a1140a22e4b7e40718ac642a429e80c902da01847c8807503c242ec425851d11722814850406d8ac642a42b2816d0a7a017c672806d00e210d421990af2142149428e937f0a4642ec08d807522c6344c17380951f2d001e07480071af101d60308f9100be42f40f0884b10a233e447b85ef0b423ccc0e081bf213237cc20e80cf08720a3c85f807b208d018603a8e771f22018479981070186373c85740c39cee029caca406180c2032402f90bd038204640df818b1be6198425f9793234a42bc1b5814c80c3032409f853d1f22018485a80c3013e42ba061c0751cee3e4405395972b2a111408390bf1e6601ec0954061828e01d473b8f9100be42f42b18061215237cc25d81bf215e3ccc053980080eb017c85e8111019201d429090bb0186051c2b18061215237cc25d81cb037e42bc84c815f1e66268c14e85a105362f9c603839b18c5030e02f8af3018503569b694d907c901d6064805f00ea051cbc980c3a72e198203acf91216a05940b4805f217a) (ReplayFast.packedGroup 6 0x1d20c0c5d525e20ba4173825e82bb05745db417f84c221cc23e8af682e3062ca72416f828e45f20b5c203242e21cc98287090c7e4e1c5c34161832602d20aec2030d521cfc131838705be227c44e921710e6220c88b92612f9e1204181843f048a33f20adc39b2b124484494415981a643fc9c395ab1821055e31f938682ab080c45b888308f50526095889c818f031c7b94139ae3250041168a9c826f034c96a41358c0e18240f28ca48257240c44195992b92035a091c53322d206f208ec76d0f9103f60ce8b86812f098c04b40f3abc2129424b8bd6819b068407e4041866a03340209783181d010606681230e92132c1ca978923b65cd46ca91c90d3631a45e58b71070e03240208c5d08c65b9c09540cd8bc20e5409194112d621efc35f8749026e0c14265874f0f3a04e40668c2913e62f2413183870e720b7c00080c90082316c2318bbf27f251844b085a70b590336b58874f0e6e19040668a0116822ee44fe8263023a04d445b9217124e251423a9749282a1ddc07982c709b232e209ac6410d7e1d3c3ce97310c1e2514489871908f25d2208ec50109fe2f1444c8bc0819b1d3c3ce811d16ba052445b8903026a03320a4c927144e2d8a09cc6bf0dae2ebc6068b530e72190410191790c2104de09187c123ae132c19a839518421d2408a85e12e6a47242c48559023a4f845ec413589ea5cc2095c26305be181439c874f0f3a191c9fc891b0b4e461a091c1232de231242658395038a178460a8c6f16ee2f4408ec2630c820b7c1c38935023a284c4848177024a21d40dd80b71321048ebc196f118e9047e4458310823b0b7c49a8263070e5aba08dcb77022b16945a7830f16a504466f18da505ee3742086c37f21b61a4c13889390299041e47f918a81832e1c0608ba48083062c0bf403f8d2e09c41378220807700f401f80411a0e3944086861b24fe00f401f80411ca2341c086861b00763464016810711f21c02086c03d007e01047288d07151a083c0868a2f020e5d34b89410d808200f4683803b1a32129c8fe8aa10c260e140884107949e00f4020803b1a32341c54a91691d2613445304041807e00ec0868d4d0082361c0838d650a4a1e5c4b885a4820f041c086c9fd035606b40864107807601046c3852b020e04464fe810d800e527c550838d136d041e01d89fd067600f40d08d2d079e0e3c1ca8d7f136e28ec55083611b11041636b836a82031cbc09c40778c8601dc69240ff831206e207ec1a30119035635a845108b212aa063d6231f11029e0ec80c8810b1484064808507be0f643f680f9018e467c16b82d305aa05c455a815b00ae10c42288459019202141ef83e107b21b9c3f686ed01f201c48cb80a701aa092c7089147033e009206ac0d50f4e062c1f840d5adaa040406a80ff0d75035656b8cb5161603f406a8105020e32a47a78faf1f7232c417989b51775041e0b18370820b332c8438cb10dfd04065a49681158e2b5c58580fda0de42ac7598f8a814f029c0e940c782e22844551809f813e074a042c17105aa056c02b84590b1a032404285150db5021606382d502e2056c16b8ab500ae11640648451001a03e4038919701fa3dd42fe808524b630fa063c2d702e20b540ad805708a211642c680c72daa0324169800d0d7603e407f80fdacf20ee407e40ff9eea17f4b4081fb02ee2b6c0c48d9307ee2c6461283691845031eae980c681fb28440e981a11a4a0f9207cc5930b1e015a078c1012eb503be00687f507d103b63fb800681b749fc20a86b9235e12cc22b939c812f1ab44cf408baf9e02ec141407ba7d64ae203ac46d0552166c9464033ab5e4c3c0d9400f8c7a53dc31b400d801a040491d400d85ae0b4c3fa91d700ea003403d8097006611dc076808b0c060f341f280db036206bc2ec800f1d1e3e546fb8e7d229635f2045c0330d6a025c03d87f5001a0b4c5a1808b07a206a42ec80ef0f2e1b942fe956103b103be169803301160f4404b81a90bb201ec16b80750bfa296a076c0c9071e022a019c7f505ae0b54006803305ea02b43cb40358e461432007c39707ca0e3c0078b37108e00d45718b2b15f900d656185b880670244076807b0fea0b5c03a82d5001a0b4c5a180ad1a961e5c3c981750cbe105ca5d802f006600d468082732b760542076c7f505ae0b5400680ad0f2e04bc17a40e18f4241a206fc74b09b501c63a5807081af1ce454140d58f8234e2066c8b705e1030e18a8324817f187410a40438fea010a05cc7a9152d022e8eb800d0fea0f941d5808a812f0b5c16a8097015b16642cd8026814f5d8c04fc18b0bf9025e3fa82d7001a1e5c086953f025e235a012c5fd03b100363fa82d7004a19a400686f90b1a0d641ea83db012e51041bd837f0e461ca4397811f04da493c04cc1910051025e3fa83db23ae022e58c8006801b0b5c012866906b20f541ed807b00ea1fd45a182d505a6475c0ad86ef0dd2113c0469561011602343a29249150e1c9c0d181d30c060ce4006408ba4921c9c39481a306f901ee3fa82d700f60094334870a80f71fd492b407586a21fd43b082ca80e72d3c1c68baa80e3104c148969480df422c183903280db47a4865406b929a345a007c305001e211a034d079218e1dcc8664067980639c2032c71d1abd01861d990fc80bf5ed43fb40558ebe4952025cf9100be)) (q (ReplayFast.packedGroup 6 0x5d8c064400b800a0f7c1ed83d1029e002c169838f058a01bc8b582e5019101be03782e5141a432a037c2e70181002e00283df07a201bc8658a0d1eea002cba2406f819202444e183df029e00ec2d28153000a0f6c1e8838f00160b940539745184227fc7ba806f21e6422c7de90ed14462f8c2bf834125d1053e1ef83db0eba0d52066c1fb03fa0e6c104400b800a0f6c0d280cd02e900161e8800500160324034c13f03ad002e064838f00160f441ed8597000a029c1ef925709fe1694b8a80688223308408d85a505a601c48b580c1232e162419f96da80d3053c3eb806880170f4400280a701ee0f7c1ed83850b22002c2d280f90b1e164c1148c75029e38d439a874f173e2dc406486c70d5a26c431d92c4800b04440c9838f034206a407c8c91000a14d40d286b50d96099a0c9c193019206960df805883270f7c1ed83d119e2169406481db071e06840d489ff19220cbc005855882230f4408891730191044608880f702a34a24ba24111819201661e880a7034a05441ef83db070a0e3c0d481870316068418881111eea029c0e185f5027a3424165805882230e3c1e880a70342062c0d281a9062205441ef83db05a60b3c11581930222529c0f886d3057d064e5518091138504460c9824b1eea3524088424b840e473c5e58bd1178a35445dc4193850e11dc7ba819284570b4c1c781a1030e062c0d281a906220f7c1ed83d1027a0ac402c859925f1070e053818b038604f416582c5022211dc40e8d48838745ac73e85c51f2a50bc6be415187a2029c08c83df02be1f8ca66830302a104460888d151c7e34dca8c4059827a06fc0e1805927365ce49d48451049629a41ba4059862a14cca53822b00b20c6c162422ba30a102411586d88597533400682d305ae015c16585a5062a14cc7ba831312b50b2e228824b2e723dd46c982ca8623070c188858f0a661044002431187be0f441ed81c302be04fc02b8059037e070c162830303b646148fa8311186e45ac8658df91afe43248ec89c321890c46a05831106373dd41024315a72646b4341431184a634246bd859d27250c0ebaa80f1299a47d4551407380e60822178c2f103790bde2f58b3485eb0e2c1b7424989f65f3c12442f38eb22472154c263055100d63c9845900690bc65ae85c916d50bbeb83827485cf1694182833f22d641e2060c5a50182089c08d8bd916562fca172c12f2bfd0b8e1108aad1376278451f8d59155a27841ce8a3e85972e2c6128c3117722bbc5fc42c5840e2df45d78bd116562d02033d16b00ce3082161c26f000d01a68b5806885771884a3a919485530e6c2f18958853319dc4ae8389267e474c44d4249840622dc4419305222e12041818249087e4b02146c6d7047909ae1d58199005e510486d81892b7603fc0db837f0e465784708852504e905fe1d581892d1e03fa009c79d04c21b0c16186a3222a1cf4ad08953258a09fc439887912261c3c1008af7053225a4371817f2a32004c4804255854a5f2a0eac64d0519053e02c83e880f309dc0034061ad3a0efc17287a5069614c41c795bb14d65a148ba806128821a5c138818d0052053c03c83e123ea4614266915f0ace5494496414f877e0b94add826a80f329ac1389685031a0efc1c7944100521a5c8ba806105ca56ecb4387a503aa0f8c1a78079029e159ca92852907f501e6195851f00f10756b42818d077e0e3ca20917500c229ac17295bb2d0e0c140ea82a904aa17fc4f284e90a7a3ebc7818aff0be10aa62ff8271153a07220eac34b2d0a0efc1c7917500c2075462193b72af107561c783bf07c501e61df944104e200a48ba806100f207542ff42a58e520a8a135c26b25260e0a151d5bb0191047e16e91151b122544a3d811e853f1cf439d8bb0853b1b9cab041818316060214bc7f524650a463e2875d0e8a164491894d6851b1b2c358874b2d2a5e149f495e32e21065e3ca81970f1d082e333820b2ac50a2e0388056850b560caec837f06fa1a4c13882ed05ca24e201fc03f06fd090612081fc850731743368c5084d709ac96841d5885a4bfa0c2c7a9031206140ea417388b205cc01340ed8f4e053c2fb8a76808b37a47729093211e01148484041808203b202fc04100bd084e020821284ef010419c42278082089a139c0412ced09be0208b1884db01041fb425d80825a0212cc04115a909560208db884a301045cb42478082499a122c0410f31090e0208c668483010492e423f808247ca11ec0410fed08e60208c6c846b01045ed422f80822ffa116c041183d08a60208c7284470104630422180822a9210fc041154108760208c04843301045da42158082302a108c04117a908260208bf0840f01045e741fd808231ea0fdc041182507be0208c5483db010458841e9808230ba0f3c041188907960208ba283c301045fa41df80822e9a0eec0411835073e0208c3c839701045d641c580822f0a0e0c04116d106f60208b74837701045ac41b180822de20d7c0410d7906ae0208c58833b010460c419787ba03240ce87eb0f1617dc0cb419d87ae1dec3c0819d03160d443d381d714ee1754b34419d8f4e1e2c3f5877b06a20d643c09779268a065e2ea808c808b152402293d11a6102ce37386ed0165064e6cb80811c19014e101873f1595013e029804f0aad045e08b8e2e830b05b49ea40758ba2) (q (ReplayFast.packedGroup 6 0xce03280330fda46e2019c077001a00cc02b806d01920224011406d819200cc02b80770baa01b4044c34f05c901b62fe82d300ca09bc8b58f75212d00ce03b85df012202240198097011a502c036408d80ee024404685df011200cc1f082d700e2465c2ea91bd013617f4169806503b2068c7ba826f0cc60b1204dc09b05ae0b4c06c409b80ee177c04880890066023437386ed012e1bcc16b8071232e17541698065030e06cc29585fd03b23dd40479560812f17542ef8065034e4d1c01240338296351401940898112024a046c0770baa02342fe809381920b4c0329762811b024c046800d00ca0f94692809105ae01dc33a85df012e060c37286eb0a6e1c7c65881b300660624161409780ca0f9418b86f925e60b0a049c08d0dea1ba4224844f0e4e18d2046c00d00ca0f940468d24811f33d46748cb319ba463c641408d80ee068c296806507ca19d42ea808d23f64db2046c0650112075c064408980ee17542fe407780ca02240978057011a1fb4366807707c902269c99523011901ee00682d505ae0f844298173055e1be498440758bbe0352037cb832962198a036ca110365019606483d907560f44161405987ca00141f440558bbe587a01dc3ab0fea00341f34035824240da011c3ab03120e3c1bf82710d2e08c4add82ed05d61cbc394872304aa258c00e81d903a6008c2b5813f07f6177c0c7852b081206ccabb805718e1008e2fe80ed142217641f195e10365007651980d8802303743d6400580aa0e3c011801d05a6003400880050bca0f4416083850b4a03243a781f300760b1407581e5173a00d459d4055871e008c00e8011000a0f7c1e883850bca00341698b870d8e01643ce80550bee014411681bb045e085459a846712c24cc4215819c80a301443568b5280b32b64587969103d901561698b870d8e00342f28a5f0f862574400805515b2096488a81ec80ab0b4c5c386c70bca003452f87c312c221cc02a82d3170e1b1c2f2800d14be1f0c4ae880100760a7c437405585a62e1c16081bb04320984930803b0339008e008802300b20b0402a8b7718de00d45e840598022015400e8011000a0f440648499007717f40c587a70d620b5c169807b0baa539434895611962074c0da81690515008e00881fc803b004401181fd00220324011801d000a169401d8c570932015201dc005002214f42fe80c9004600ec16083850e6a59144a98913188e5e548da8c3080ab0e3c60a403b802231d2011c01d004608a41c280050bca16943a7873516e25b9ca144023800a007400885e5070a0e3c01180550b4a1d3c01d40558d7e1a7c028d52d0b4900ee2d281bd040e07ec1138145270e0792011c63f0d7e179416083850046568c2d24023837a1a8c23a8923221216b42d2401d8192004400285e507be0f6c1e882c100a2007435f838f0076008c2c880550f2e1e4c3a1863f22f62be423a892322121f0c3ab8beb169e08d459e81ca80470f6c1ef800500220324028801d00760e3c1c285e5058217f4bca96b100b218fc03282730045019638987570eaa0874094825080b31afc23a8927124622dc88487c30eaa07140e08d53260a06aa01dc5e505820e1434f805900ca00843d996450e0a46dc0118961122611d431f850500765f24b37403b966600ec3de40658d3e179416089531296244c88484752f2e18fc2828065184a46d461a4065af9217f202cc69f070a164402a87970e6618fcb22918308e9007602880050bca019400e83df260207741ed83d1070a084416f812900b2077a00ec3df0192014403280050bca0f6c1e883851a122f2c98083050ede0b040368b57222a254c90b88731aa6305c1018fe11eaa09f474280e9003901b6036805985a20162036c299073a2e7a032c38f000a179403283df07b60b041c28bed0eae01ac5ab8bb30d5a445439e8953284e21cc33e92611aa6305a035c15b1fc62d12032c1e1070a0e3c0d8815b03b901663b09387135257cc7bd82ac80a300441ef83db070a31d41c78b7717a230540fe82c1006a0084637894b0e8644cc32793f10f2e486c155916a806b1cec01a403b80ea17f201ac203061500c65a981fb175e11fc606401187be175a005c8a52df900161ef83d1000a057c07887e3299a0324bb1830323ea03dcbb0400581920f7c01d801105ae002c02b8071232e0b4c1c782e3086201bc00283db034a0164a3c946301b247dcba280b11eea50e4680908b1f7a249468596128023002c00283df07b60f441c280c9071e01ac0d2805901ee27fc0188151007600440498431230a5c248fb8f7521163ef4819816304760144ba392e91b2e03cc876401193fe019400887d70b3a3dd43d14011a4461d84bc78035002100c64ff82c1029a2844018810321f601b4044808f17a22ebc5a08bcb250e081a047c03b16b608140478c152da23002047c08f037a3f8c5bb408f811e07f4b8d8228811f098c3d0873d0d5a44547f1827f12a625445568c5703fe21cc3ac828109f247e404d884881132eac5f98be3040a17b45f0406d9e423ca47158f391e3e08ec18393c480d703241c783df07b60f440ed81d713fe05dc197806b17b208245d58097169d002e064800b02da01bc044808f000a0f7c1ed83d1071e076c0eb89ff02ee062c1978f75015a1694610811b044e01b439c8b5b05ea2f62037c3d105a6) (ReplayFast.packedGroup 6 0x84a01ec003052d006601e801880a346f4064404985c20bca013c027019255ec01380c900de31d40248bcb0452303c3538fe3173e034c5f640498092258c5cf404980de2f2c63a82290e7a46f43638bed0eae0e7c962838d16e1009e01380c8803b0a941dc804b0f4a01840c4896512c656ec1c7837f0e461cbc138801d2c6a02e453b8ba8804f01242cf822918a213dc0138c2b0b92014463a85e92346200c4aa92810e7a092a028c2290092009c61585c918a213dc2cf82832346200c4aa822900921724940804b0e21009e6288a990452009c634805100ca303c0358bcb0dbe2dc2035c06f04524f6c5e54065804e31a402484f704521e6c0308bed16e22f2c50e961880a331440248c750bd201445b88189004e31a42ef82290756258cadd91bd18d62e7c39182db17962fb41cf92fd071a225a028cc750eaa08a40138c690c0a012427b806f181e1f2c5e540498192014462e80490b4a01b41828229220617540c5974518ea15641448c410bca1b1417d405198ba0acc02882290d562c5c0248c5d0b4a01b41828ae7220630ca028c051004e3174942910504521a9402485a500da066c2fc8c17061e31f2028c2290d4a01c2024c05105660122028c0c90092062c028804b2e8a17946078c7500da01ac114405180a208a2024c04900ca08a2024cb25009631940248b251812258c5cd806d04522f1c39e8b6d0d5a363a024c0751896012403b8c65178e30ec35b8b6c80ef012c592404986ba01b418280bd0732012203ac06718b901b60368c5c80e3009c598406f84521a9497a802718d101b60648bed030216940369687181d01b6036822922065e545e592f518ea0e241fe406d8bca4e5a014c5fb07720e3c0c4802880cb2f1c1c68b6c80971fac5834049973644fc6324027804e019402586910091012e20a804b0ca1019601392cd2572447493f84150e9611dcafd8d11294e53dc14180570bfa08f467b90e521b2326c032876b1422351c05740658e962824398851901b5015e3b186d10ca101464de838907162d12025c5df2761009e01387a909fe49fc88e874b03f1009e27f80268093177c06d40278e961ae488e927f082a177c264825708b214e42c980270ed20314259869508de11ac0848116808b1814b27403f8c9e4654ae79475294e27e201bc1a7103500be59c801c805b01540db4029854a4a62012d1bd004500363a785a480070014012970f0006009407c84ff05aa0b5c0328057001a01240b483e517221b9c37981b3036e177caf0802d005e02acaa78416801b015c16a82d700520f8401b800d000601940d981b70bbe5784054800706fe09da014c2a100490036001802501f20b4c006802900ae518c01f812f13d100fe16a82d7006e06ca014d70f004900360018065004a00cc07c800d05ae074c0ec813f028e15ac02b8d2507ca50ec379845b08120664088400385a60b5cb258065004a00cc01f83e100060114161400380ca0b5c16a800d05a6009407c8033000600fc1f0806d005207ac03781192ade012494d8447089a040429986f9033e0dec67d804a8053068c0d385d519f601440259441031a0644014842700921c82025c26f009501beb6b8c3706b501b637a86ef0dd2112437d80370bbe5e645f7403f804a00fc033cb47019100fe032802500660b4c006805101920194012803301f20b4c00682d703125b5c2cb803e80a316942f28601008a07cc1378c1503f62e14028400385aa009427f80f900ca00cc001943b00da0114033406d8ae615c408c956e80cf01940128033000650ec37b86e90dde1bd407c800d05aa0b5c03c84ff0bee4cbc477871d1a4a1bec01b932c80671fb4aa14003800600ca022c2b303121802001c06505ae0b54006802501f2000c37983e1022613fc097805708b614bc20480450222510404c404591de058408e400389fe0f9401b8d2511de5a1c1378002806700cc01280f909fe01149978c790c0216dc01280f925be1d2c8cb853305a6003416a82d700ca0654539841100ae01240a08066808b00cc01280f905a601943b6856d272616dc300818904de45ac0224033804a03e427f82d3001a0b54032915d0ae615c408c871d0e4a1db4ab783e50dce02cc03692df0baa13fc019932d07ea02fc151806680db0b4c00682d700ca44a40b481a302fe00fe088805680674acc0d19250804b0b4c00682d505ae0194019857d00da0324044808d00ee4ea40b6939b00e211448cb803f004a062ca6780851eea01ec539807507c201ba03dd4b11eea4e6c22889730afa144428f81a7011e4db4037c26f00de0b12012c033001a032403282d500da01ec0db85d500aa009203dc03305a6148403f8084807f062486d803e80ef00cc04680c9001a019403b807b2886008c13540778066022403282d5001a01b403b830510a60244290851d131a0194006830505a6465c033409180ca0324169976300ca003416a803300ee0c1442983e50dce2e44064806d05a617f43d397412ac2021203bc03305a601dc290808501260b3403fd463037101de019808d01920b4c16b807701220f8403f807514e601540c380d88123024403b806505a60f945c8833305390246019806505aa003403682d30181023603282af2875022616a82d700ca05cc37983e480ef00cc03282d5001a01b4064809f03b501b63f696790951)))) (q (q (ReplayFast.packedGroup 6 0x2f484d802b2145002e00580c9038e4de2005c0ab0016003c0dc81b30bbe14ac00895051ad5003e055800b1e5600248498f8126f203240e68ee50fd61f4c32287a528c64d1c2ef81b7025a018c00785492122423caf894751c2204bc02a400b801606e49a380090fd64de43e980c90c8a002c05587a50372518c0db812d001e0a1c09781cd0b4a1f0423b801528ea384402a83a5114a212c0f18f89183a00ba02ac099060a015204cc3e301320de202ac3e106b6093c15b402fa8ea212c45681e31f060f0c20383ed0c8253dc7c7401588ee002405587a50372518c0db812d001e0a1c09780a50fd61f040e483c704d2575400a884b11b6078c7588f891faa3e1200ac1b901ea20e445283a5005e00547588eeb1dda3b9c7748165277622ac5c6401586120c3402a801520da0cf48114015802a523a02ad06b067a407a00ac015021604cc78988b31e5900be8528eef1e5e2b94858400f814a5414058938504d20722005d37901921fac2d280ab003a177c0088019221a254c4a588c3122601542ef95050022171c05581ad0a565894249800b0f9e14643d2852d0e620b6c2ef9505035a0044055852b2c4a44cc35081cd0fd6000400e87c1001e00bc18283a507425a0c070948308c211947758d231f823b9a007c287074a0c1400740098012001c055c01d04dd024e012916a811703bc0de406d89aa119c558405d803207f2024c6090c0e32ac64c4019819200643b380dd002202aca8280490bca17e4123805d03ce07ec10f822103de088c27b86d10fe223b42d9817b02f2081c16f804b0b4a1d4439c8135123901261e49378803308dc11180dd003207bc2f381e6803303740f782090022024c07e808b048e1fac170875909ee004423185a50442079406483b50daa081c055950503ce0cfc39c876300da22144768945009250d43bc86070c12339c1af817b02f2160400c83008127022c27b801108c6091c35086c304121d643f585a503f60b841cc8265040e032439c83b927f202aca828ce681172c1c064405d88be118c0e7401183d20044064805d00cb1d8c049405d8192004488180c900225414025810300ba1a7c612871100ca2fe41dc85a50ea204342f28c2709ee293c5298bb9184646e41c482df27b61f2c23389530d02181c304800111e221cc00283dd02f605e45ae87fb0ffa1fe4426881903c6022c6538c9d193e329410081672ae50436008810981920ee49bc410380220376abd80c8802330c4064801101ba1ea40c48051071e0eac19b837f00761a343498023006a06e2008c10d021207a40818bdf01ba009452197c512ba20040088b33071a0bc2086c2b301b9040e06e8101819206243a5838f07564f1c0cc87e106fd037606e80c90206034c0804109ad66309a080cbf902020e745c54103984a07a40818bf90b4a2ee41c4810918461b14a9686ad16b904262f68c228207037408080c9072e07a40818109184a051c2c884ff13560d4406141098eaa0374064818103d22ee439e80bf1ac217a461341038fbe2fe2080c1e917f204040818c252d66019c613410398462fe40f485ed02030a645dc40dd97f207a45ee8fe3177101ee3a285010f4e1d7403d80dd032d03e639e83890f3a445413186ad12a62dcca1340f3871e00ec06440a98302032204fc31918c501f6b318c24804b03248de838f01920e5c04f800301e60f9c03c837f04e21a4c346837d05da1c8ca20808f00ca1ea401281b900fa00d4177829b1a8205fa04fc09f072e510404780f306fa0dfc349872901524c7431b40a9872e03cc1bf809f011e0f8c0fa839706fa1ca41bf86930c6d027e032808f01e60e5c064809f07ce0f8c3c4828c813f5104054809f0fae04340e94091a7aa29dc05483e2811f258c064406d8fe207a2035c0910191017e0208002801f071c02a852d025e1464096852b0baa177c0e88a33001e017c692850904f6552452b83e700da1a2434787a5051a01aa036c1d107ce00bc1f3828d011e17f2017c1d10f9e00bc398405f83a201641f1800300de0a3412d82530f4a1f4cab8806d2ac1003e0e8805f00b20f8c0018099054e0a343d287cf0bf648c4007405f94663494284827b2a92295c1f38d8d00be1e943e787d30e625e0415b40f7856a074a014c963005103ce0c480c881ab083c06a40f1844e1692077d6d9041103b61dc80c8804f050cb91401d8dae0072012c025004d008e0118026807700ec01340338066009a001c003004d03ae0ea802681d3553c01340dd8522009a01ec03d004d036e36b812281ab1b5cbde40c181de009a020c6d7008102fe5408026817b1b5cbf040b99b46009a059c87d004d02c636b8c5e8087010c01340afaeca009a056d75b004d02ae36b827281531b5c8fa409f8dae461204dd59b004d026636b89fe812f5d9c0134093af6e009a048d75f004d023eaf18026811b587401340898dae45a2042d233004d01fe326802680f7195401340798fea009a03bc6cf004d01d635a802680e31ac4013406f8dae0b62036c6d7035d01ae37e802680cb095400e4029831200a43d483ab2b760e3cb4280252b061c8c39482ed066e0dfc0db80ff0d1a1a4c01a80c505de0a6c06c8a4b0dba0612014d1bd071e0acc00e802700520eac0c4828480532e940f28b7f16fa2cec35f8b950d3e1d5c119401d819200a400e40618e6a) (ReplayFast.packedGroup 6 0x1c0808c21002601c43a585a50e6a005c0108bd90256254448b811480431cd41878be300125b3c3d74017800e2ddc00385a5020230845f98c1516b6004c13180c90042005a013c12b12a1005e0038c571eea17f400b4021800e000c3a585a502e21a5c3488021245e0d945d28397056e529c03f80e8804301c40a44017800e032439a9397013e473405780108027001c0098bd118ae005c1c782b90081005e0038bf305ba169419f8aad051a1a7c39a8c15041a0e24a97857f0b0201044a8894b000a220c899811b002e0c0496c82c705925fca009c0070d3e169435f874f020230841378d912a5a00bc2f681151696012a000c00f006e001c023869f0ede00fc0098bd116ee0e34010808f071e2e9400086c304c20acc631802725de254c5df80df00210086003801317a22ddc0238c1500424fc4451821a804f001c06f825c8043001c0098c15007e0e5c8b582fd0932243cb84864f0271004e0038013007e011c34f87570d7e0404137804d0e7a3f8c0109585284e252c1cb916b05fa1794884804f004e0156bd78bfc809f243c3a182252a22062c08394c70d16029c034820b0c52558c068805a809b2d049368bae8027001c01f80470ede2fcc5a7807317560134012808f00262dfa026c00717561cf40238bf30d7e2d6c5ec82ff05ea0bf40bb8be1009a03e422e84672a222f9a026c00717e61794ba284b080971afc34f873d071a594ca1380252da100fe15d8687007d011e001807100f2021201bc00717d600dc6378bc9001e03cc7f18c0c806f001c01b8c6f1792003c3de8d3b2b0900de0038c6f004a0e6c606402f98020e6c5f1402796d62f9c9368c06801f08e400381fd001e009c35f81010057001c0fe81fb04de022a007c02b2a7a001c01583af004e081c0fe828d0b4a1ce406480590676055c9a1800f168e0912015c1e5000e07f402881fb005616941a8802f0eaa07bc019c5910e5900be003805103f607f401782068057001c0fe839d040e009cb5481bc804f001c10381fd004e02fc02885a503f61d3c01581e5005f09bc257402b811a009e00380eb0166023c078401d800e169415982268033088c1048207047e08e40f7800f0eae181439f84f72c6e201463b4015893205ba007c0070481002e988916f234500263568b4e800f03b4003806b006602b42ff8065000f032402581090b4a17ec2f280ab0da21d8c003953b16ce07bc5e086a30e561c54627895300ae1fc40084007800e03241dc91b907ba1d8c368804b021217e42d285fb0bca347c00580ab003a002402b80110032443493c89530fe230e2004c751048e018406a8009037a07ec10381e7044608e413182df0d82119c27b804480132be41238715001e00245d78b530e563032007cb63177a1cac61f4009801e2d040048bc4801f25444418751159e003c5b5872b18b5003e4a882df09f21b044a588e711b2254c464846709ee01b4a1a86e123de013c0bc817b16de18243fe87f9109e078c6538da1193a327c0b382c90ffd002e0028006801313bc5e440078156001c07687eb0b4a4de42f2800b001202ac000801d019217e42fd8247001e00ac0f189071096213442288f3006e005438a871112a2252c47380271bd237b46f58165088200bc42a959700221d442ef8def0b96119c1a184f7286a0d8c05191ef021e05f2013c0ab0fd600049bc80c90bf217ec01581e3109a23cc01b80150e2a252c473895111b2003c00589070b4a179400480470022177c0139093212242540b284410b962154acb8467097a1d4427b94350aae05dc098402781561fac0009379019217e42fd802b03c621344798037002a1c544a591331096229467c800f0016241c3e0802728e2032c1d283a301422462023c0ab0fd600049bc80c90bf217ec01581e3109a23cc01b80150e2a16944a9884b19f2003c00589070f9e1f4c2f2802f2122009c3f880ce802b00743e0805d08ee005201bc6a10d3e0052013c02b03c6212c67c884d189a02ac000801d26f203242fc8247004e214446988f3001e002c48385fb0fd6179414386c3051e0a4c14a80371ae2410481080fb049a01ba01bc01d048e1694055802f002a1a7c38a95a312a65824b0b402b801e4de406485fb0bf21fac2d285e5001600240558dc51f0e3e04017802b0d862fa41478f6507c2031c31f862f2b463e1425e81e6805f007423b84d1003201f493c8c3880573e2422080e7010234cc015882b19f2235401797d709b900ae0739471008e3c4c7c29475006d003e3f585a50016002405587c1057a0414a8284770bbe036c0078dc51f0200ac1f18f6506b60a3c072830501020e9469988a7104e021a015c3e1140e031a007c7eb2a0a177c23b8105003a4de406485f9048e17ec2f2800b001202ac00081e3109a213c4288c4d115e23cc46f800f02ca005434f87151296239c0158def0b9601540dc8b1d19fe05dca4880bb1b6a0274a1a81f6805702ac3f5869f0e2a252c47381652a0a177c23b810526f21f4c2f287a5009a038ca8c802b0b9601540dc8177292211a469183c31faa35b4a3a8d6e80ab541406280bd24862312015d505057a35d49c280c5152207c492184311fd209e485c4015803a091c2d281e7044607bc10381fb0b9e13dc3a891770e720b7c48f400fa12637b4a8284770002212c4268cf9189a22bc0138d730112)) (q (ReplayFast.packedGroup 6 0xd740008013072e0bf40498499121e5c245e89241167a18fc09c4013800e00340fe838b04c6000400582e1003d003600680010e76002c4988fe316810036005830f0b4a0c141ae800d00f21afc015400d80160c3c2d282070e8a0e6c182835d0012000430581bd04de00e43af80188017001c1ae800b03fa082410382df001a07941ce8265002a1dbc137801306c900561ae85a504de5ada006c3af040e0b7c000873f06ba032413781bd001a016400a80110bbe034c9c390ff2b5226a4af98c2d08521e1c9cd4015800e098c004822303fa090c000846301a607bc0f3875509ee1b14022400d80020cec0ab89e68017002c0068009178a0d74000826f1682098c5de84670d8a16c2006c00717a1002e0068015002e2d3c0068015002e288c005401780360ebc00b401b8712000491e86a5096e278436f8b3a802f0e24000923d002e1b7c53d80d30191005e1c4800916d6000491e894b2212032400b85a505ee2d8a00bc3510ec22d9c27f81470b22030c2bb4015800e2ab45bb800b80160002006c00700021a940068aad024e2dda006c38900021a9400486050eaa48f43e5894b09ee5b82004c0070012006c131835d002e09bc16f80010e7e005400685010baa1d140aa8871113a25444c892d927e202dc0bb80cd036a4414523812500221234029401b800e00241ae801704de000439f800d037a2ddcbe08b4e802f001c006806700120d741378bab17a22f045a082a917790056003800d00120d746108007001a0074004835d02360e2c00086a90b4a1cdc03382df0406005445b8883260a035c24087150ee22f8c5118020802b1aa409d400d800e002400d82df06ba005405f826f0baa14042d28067002e07f40f781bd001a5adc0f2802712be46240f34027875e000439b890302aa1c8cad840218406098c35482df12a6254443982490dc1005e003801b00120d7400a80bf04de00043528715002e2ab43da401780021a94004835d002a02fc1378715129644cc88489511206006c16f85a50e6e1754001800d280a0e5c064818b272e1794a1380172c91006e003800906ba00542ea800300ce0b141d793cb279a1a5c04a81710c0500560038009000202a400a8bd1040e2d0435f9733019211740b84015800e00042d28641051a002400a8b3d03790056003800905be0d7413780010b4a190439b869d00ce1e8430287150e5625445bb8b671206265c3a7853f0ee9004e000822102ba06f2005c6a5024d002600485d50a02002a004c00700260acc60a80010012007435285a50bca09bc1948bfc80270acc009800900f5004e003800917b230543ab800103f61cec064939704de17946b0400980a22ebc003800100a230540048b870d8e182c0649795001f00c4008400ba72a0322004c00100a207ec39d860b02ae09bc43791bb16a500161c6911502d6254a000c001000a02a40078001000a02fc34f800b0e7a0024028826f0f5e252c884895312261afc0098c0d16de316c35382ff2d862e741cb801b189d004e00080510026301c00080510012003c00280bf0d3e002c39e826f0f5e252c88496c318020d440194013800e003c0008005017e1a7c00580090d7e1a9c009802116762e3c656801480430004a9e8004802b119c07c40138012003c0008005017e1a7c00586a72a7a2e62005c007000200140288bc92a7a0b12004c00717a2001c000800500a230540648015000e003c0008051182a0014637800918c60e2462b84f7259a004412e8f750015002600080a9000b001c0008051000a30540078bd118de004c5d285a50e6a0b7c5bb82f5011a0a340bb91151296098c3568aa9155a03240048c6300920d0c6234013800e00145bb8007000a311c00380050002014460a800f0d5a2f4488a80c90012318c2d2873505be0bd40bb895318de1d2c5548aad0f36119c7a880490ed60a3405c4009800e0014637874b00021e9c28085d50db611cc23880b50ed61cc2002c00f0b4a000402880090d5a09bc00280c900264e5cb24968a80270004028800f0b4a1d3c00486ad0e6a09bc3d7894b221200140098b2b17325ebc5c74013801e002435685a50e6a0004028826f0f5e252c884874f0041001600083af001e002435685a50e6a014413787af12a6244c002874b0192023409b86bf0d1a4742004c5a5000201440048007058a2d4c13796b71675002600380050b4a1d3c0078735000200241c280c9011a35842f2939701a6369a004c00700a209bc020808c800b2dbc0008051181a2f2416f800f0b4a1d3c39a83890cde03241cb96b7173a445417a895102ee220c4818009000a004c00bc0072caa56c49e680d302b20ba412f813d200d004e00785df0baa004462d9127187d0026003805f15820cec07b8301024a00b2000c007001e00042d280090b1231bc012808f173a2dbc36382f9179100260078001000e00245e88101182a0e242d28bf3067e1d4c009853d0e961cd408d86ad0192005cb2280410106047c4a88005174a085c09583b51b19005e003838917e61d2c038802722290026003800902023082004c0070b4a1d3c0098735002e0d74187838905be19bc00482fd0f5e2d1c4a5809f22125ebc5f04017800e004c3a585a5002e04045ec802f00221ae40959619023500be3a7910d0192252c5a39109004301546034017820209ba009c10104de) (q (ReplayFast.packedGroup 4 0xea000c007001a002c000860b182a000c5c386c7001e001403a803c8007001400680bf00162ebc5ad8079019200440018009000201dc1da809b01820e145a9833b13ce288431f809704d90036005800d175e023c009400d8b4a0324008800b000200340148b8716a609bc88a895312a2485c4419305098e055c5ec400d800e169400080110d4a0034005828700263054363826f2c8254b2009c0c9000a000c3d48051071e0eac0c495bb0046436c19b944107c60dfc39180ff2e2e1a34349803501b209d414d8a6d03a5004600280030016000430581fb00a20094047838f03ca032401d83ab031256ec10381bd066e0f8c1bf91df04065c5c0fa8fcb01b23732002c007001600445d78c150d7e07ec004800116a609bc88a872b000a254c4a8894b0b4a2f645ad9217110644243a2875709024c143e1833b0c7e1a643194011800e0324add87290e460eac1c78189011e01443d48009050a17f404884a0801b001c0048c630016301c0478b990d8e01445f38757004a000411186a50e762dacb668bc48017001c004800b001a088c6318fe3178900360038001001a07f4352873b00160b8400482430c0a2ddc131838b188e119c0098c571eea1d6427b91cd01921c6c9fc8011110e1b0402185a5098e2f42009c007001a2ddc0fe800b060a) (ReplayFast.packedGroup 0 0xa03240068001071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35737 : (runProg 6 (evenMask 217) (s35737,get4 s35737 0) p35737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112 h115
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s35737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,Z7555,(R u1 Z4 1)⟩,⟨Z875,(R (R (R Z4287 u48 48) u90 90) u112 112),Z875,Z875⟩,⟨(R Z1734 u42 42),(R (R Z5552 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2451 u103 103) u112 112),Z7023,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z164 68),Z3563,Z7720,(R u68 Z164 68)⟩,⟨Z1100,Z4606,Z1100,Z1100⟩,⟨Z1931,Z5989,Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z7145,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3776,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1311,(R (R (R Z4959 u15 15) u48 48) u112 112),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6725,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2910,(R Z7277 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4064 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,Z5220,Z1498,Z1498⟩,⟨Z2252,Z6857,Z2252,Z2252⟩,⟨Z3091,(R Z7444 u80 80),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3382,Z7591,(R u65 Z23 65)⟩,⟨(R Z942 u51 51),(R (R Z4342 u48 48) u112 112),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R Z1789 u51 51),Z5586,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R Z2607 u113 113),(R Z7052 u64 64),(R Z2607 u113 113),(R Z2607 u113 113)⟩⟩,⟨⟨(R u1 Z187 1),Z3595,(R Z7747 u64 64),(R u1 Z187 1)⟩,⟨Z1160,(R (R Z4665 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1964,(R Z6309 u80 80),Z1964,Z1964⟩,⟨(R u53 Z2756 53),Z7174,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R Z5025 u15 15),Z1377,Z1377⟩,⟨(R u106 Z2175 106),Z6753,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2933 121),(R Z7331 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4118 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5295 u48 48) u112 112),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2299,Z6893,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7464 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,Z7646,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4396 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5734 u48 48) u103 103) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,(R Z7080 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z256 78),Z3651,(R Z7775 u64 64),(R u78 Z256 78)⟩,⟨Z1182,Z4714,Z1182,Z1182⟩,⟨Z1995,(R Z6489 u64 64),Z1995,Z1995⟩,⟨(R u53 Z2809 53),Z7205,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z529,Z3860,Z529,Z529⟩,⟨Z1409,(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),Z1409,Z1409⟩,⟨Z2193,Z6795,Z2193,Z2193⟩,⟨(R u121 Z2973 121),(R Z7397 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z743,(R Z4178 u86 86),Z743,Z743⟩,⟨Z1593,(R (R (R Z5383 u48 48) u90 90) u112 112),Z1593,Z1593⟩,⟨Z2345,(R Z6934 u80 80),Z2345,Z2345⟩,⟨Z3211,Z7491,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3496,(R Z7684 u64 64),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4525 u48 48) u103 103) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1877 53),(R (R Z5821 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2704,Z7115,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z335 4),Z3729,Z7827,(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),(R (R Z4921 u15 15) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2055 u48 48),(R Z6565 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2881 u64 64),Z7246,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1459,(R Z5136 u86 86),Z1459,Z1459⟩,⟨Z2222,Z6831,Z2222,Z2222⟩,⟨(R u121 Z3029 121),(R (R Z7422 u64 64) u80 80),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4227 u48 48) u112 112),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1650 96),(R (R (R Z5457 u48 48) u103 103) u112 112),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6986,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3260,(R Z7521 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7562,(R u1 Z10 1)⟩,⟨Z888,(R Z4298 u90 90),Z888,Z888⟩,⟨(R u106 Z1740 106),Z5562,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7031,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3574,Z7728,(R u68 Z168 68)⟩,⟨Z1132,(R (R Z4623 u48 48) u112 112),Z1132,Z1132⟩,⟨Z1939,(R Z6097 u64 64),Z1939,Z1939⟩,⟨(R u117 Z2739 117),(R Z7151 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3783,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1347,(R (R (R Z4972 u15 15) u48 48) u112 112),Z1347,Z1347⟩,⟨(R u121 Z2123 121),(R Z6733 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7289 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4080 u15 15) u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1507,Z5233,Z1507,Z1507⟩,⟨(R Z2266 u42 42),(R Z6868 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3096,(R Z7448 u80 80),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z7599,(R u65 Z27 65)⟩,⟨(R u115 Z952 115),Z4348,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u115 Z1794 115),(R (R Z5687 u48 48) u112 112),(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R Z2611 u113 113),Z7066,(R Z2611 u113 113),(R Z2611 u113 113)⟩⟩,⟨⟨(R u65 Z207 65),Z3613,(R Z7753 u64 64),(R u65 Z207 65)⟩,⟨Z1166,(R (R Z4669 u48 48) u112 112),Z1166,Z1166⟩,⟨Z1969,(R Z6336 u80 80),Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z7186,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3829,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1384,(R (R (R Z5038 u15 15) u48 48) u112 112),Z1384,Z1384⟩,⟨(R u106 Z2179 106),(R Z6763 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2938 121),(R Z7352 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4126 u86 86) u90 90),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 Z1581 96),Z5312,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2313,(R Z6900 u64 64),Z2313,Z2313⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7472 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3446,(R Z7659 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),Z4414,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R (R Z5789 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2689 u51 51),Z7086,(R Z2689 u51 51),(R Z2689 u51 51)⟩⟩,⟨⟨Z281,Z3684,(R Z7793 u64 64),Z281⟩,⟨Z1198,Z4724,Z1198,Z1198⟩,⟨Z2001,Z6509,Z2001,Z2001⟩,⟨(R u53 Z2822 53),(R Z7214 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z540,Z3868,Z540,Z540⟩,⟨(R Z1419 u32 32),(R (R Z5087 u86 86) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2198,Z6803,Z2198,Z2198⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7402 u80 80),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z747,(R Z4186 u86 86),Z747,Z747⟩,⟨Z1598,(R (R (R Z5397 u48 48) u90 90) u112 112),Z1598,Z1598⟩,⟨Z2356,(R Z6940 u80 80),Z2356,Z2356⟩,⟨(R Z3235 u64 64),Z7502,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,Z7689,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R Z4530 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),(R (R Z5839 u48 48) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2709,Z7119,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z345 4),Z3735,Z7837,(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),(R (R (R Z4930 u15 15) u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6620,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2895,Z7250,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),Z3907,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,(R Z5163 u86 86),Z1471,Z1471⟩,⟨Z2230,(R Z6838 u64 64),Z2230,Z2230⟩,⟨(R u121 (R u115 Z3039 115) 121),(R Z7426 u80 80),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4242,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5484,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨Z2413,Z6992,Z2413,Z2413⟩,⟨Z3295,Z7527,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z7576,(R u1 Z14 1)⟩,⟨(R Z914 u90 90),(R Z4310 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u106 Z1749 106),(R (R Z5569 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,Z7037,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z172 68),Z3583,Z7735,(R u68 Z172 68)⟩,⟨Z1141,(R (R Z4651 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1945,(R Z6168 u64 64),Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z7161,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3799,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1365,(R Z4977 u15 15),Z1365,Z1365⟩,⟨(R u106 Z2163 106),Z6740,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2921 57),(R Z7296 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4094 u15 15) u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1530 96),(R Z5266 u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2271 106),(R Z6877 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,(R (R Z7452 u64 64) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨(R u115 Z961 115),Z4364,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1818,(R (R Z5692 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u115 Z2658 115),(R Z7070 u80 80),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u65 Z214 65),Z3635,Z7759,(R u65 Z214 65)⟩,⟨Z1174,Z4678,Z1174,Z1174⟩,⟨Z1974,Z6377,Z1974,Z1974⟩,⟨(R u117 Z2780 117),(R Z7192 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,⟨Z1389,(R Z5043 u15 15),Z1389,Z1389⟩,⟨(R u106 Z2183 106),(R Z6781 u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7359,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4142 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1585 96),(R Z5334 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2320,Z6905,Z2320,Z2320⟩,⟨(R Z3181 u64 64),(R Z7476 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3472,(R Z7666 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4486 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R (R Z5798 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u115 Z2695 115),(R Z7094 u64 64),(R u115 Z2695 115),(R u115 Z2695 115)⟩⟩,⟨⟨Z315,Z3691,Z7805,Z315⟩,⟨(R u96 Z1216 96),Z4732,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2033,Z6537,Z2033,Z2033⟩,⟨(R u117 (R u115 Z2843 115) 117),(R Z7226 u64 64),(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩⟩,⟨⟨Z545,Z3876,Z545,Z545⟩,⟨(R u96 Z1427 96),(R Z5101 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2208,Z6818,Z2208,Z2208⟩,⟨(R u57 Z3002 57),(R Z7408 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z751,Z4196,Z751,Z751⟩,⟨(R u96 Z1634 96),(R (R (R Z5402 u48 48) u90 90) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u106 Z2379 106),Z6956,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3244,Z7510,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3530,Z7694,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4548 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1914 117),(R (R Z5847 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),Z7128,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3741,Z7843,(R u4 Z352 4)⟩,⟨Z1290,(R (R Z4938 u15 15) u90 90),Z1290,Z1290⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6671 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2902,Z7254,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z587 68),Z3967,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,(R (R (R Z5174 u48 48) u86 86) u112 112),Z1479,Z1479⟩,⟨Z2236,Z6842,Z2236,Z2236⟩,⟨Z3061,(R (R Z7433 u64 64) u80 80),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z843 65),(R Z4256 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),(R (R Z5492 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6998,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨(R u96 Z3303 96),Z7536,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7586,(R u1 Z18 1)⟩,⟨Z922,(R Z4326 u103 103),Z922,Z922⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2601,Z7044,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z176 1),Z3589,(R Z7740 u64 64),(R u1 Z176 1)⟩,⟨Z1153,(R (R Z4659 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1957,(R Z6289 u64 64),Z1957,Z1957⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7169 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3805,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z5000 u15 15),Z1372,Z1372⟩,⟨(R u106 Z2169 106),(R Z6747 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2928 57),(R Z7305 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z639,(R Z4106 u15 15),Z639,Z639⟩,⟨Z1564,(R (R Z5285 u48 48) u112 112),Z1564,Z1564⟩,⟨(R u106 Z2282 106),(R Z6883 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3104,(R (R Z7460 u64 64) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z35,Z3422,Z7635,Z35⟩,⟨(R u4 Z976 4),(R Z4380 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5725 u48 48) u103 103) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u115 (R Z2662 u113 113) 115),(R Z7074 u80 80),(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩⟩,⟨⟨(R Z249 u14 14),Z3642,Z7764,(R Z249 u14 14)⟩,⟨Z1178,Z4686,Z1178,Z1178⟩,⟨Z1981,Z6425,Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R Z7200 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z517,Z3841,Z517,Z517⟩,⟨Z1393,(R Z5059 u86 86),Z1393,Z1393⟩,⟨(R u106 Z2187 106),(R Z6789 u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2950 57),(R Z7369 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z4162 u48 48) u86 86) u112 112),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1589 96),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2334,Z6915,Z2334,Z2334⟩,⟨Z3206,(R Z7484 u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3489,Z7676,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4498,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5805,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u115 Z2699 115),Z7109,(R u115 Z2699 115),(R u115 Z2699 115)⟩⟩,⟨⟨(R Z330 u103 103),Z3719,(R Z7816 u64 64),(R Z330 u103 103)⟩,⟨(R Z1231 u86 86),(R (R Z4907 u15 15) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2042,Z6553,Z2042,Z2042⟩,⟨Z2869,(R Z7237 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1439 96),(R Z5113 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2216,Z6826,Z2216,Z2216⟩,⟨(R u57 Z3015 57),(R Z7412 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4212 u103 103),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u96 Z1641 96),(R (R Z5424 u48 48) u112 112),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u78 Z2383 78),(R Z6970 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3256,Z7514,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3540,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨Z1090,(R (R Z4594 u48 48) u112 112),Z1090,Z1090⟩,⟨Z1925,(R (R Z5851 u48 48) u112 112),Z1925,Z1925⟩,⟨(R u53 Z2726 53),Z7139,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3754,(R Z7852 u64 64),(R u68 Z367 68)⟩,⟨Z1303,(R (R Z4950 u15 15) u90 90),Z1303,Z1303⟩,⟨(R u57 Z2097 57),(R Z6712 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2906,Z7266,Z2906,Z2906⟩⟩,⟨⟨Z618,(R Z4056 u15 15),Z618,Z618⟩,⟨Z1490,(R Z5188 u86 86),Z1490,Z1490⟩,⟨Z2240,(R Z6847 u64 64),Z2240,Z2240⟩,⟨(R Z3075 u64 64),(R Z7438 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4278 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5525 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,(R Z7008 u64 64),Z2443,Z2443⟩,⟨Z3317,Z7544,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7556 u64 64),(R u1 Z5 1)⟩,⟨Z882,(R (R (R Z4288 u48 48) u90 90) u112 112),Z882,Z882⟩,⟨Z1735,Z5556,Z1735,Z1735⟩,⟨(R (R Z2452 u103 103) u112 112),Z7024,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩⟩,⟨⟨(R u68 Z165 68),Z3566,Z7721,(R u68 Z165 68)⟩,⟨Z1101,Z4618,Z1101,Z1101⟩,⟨Z1933,Z6020,Z1933,Z1933⟩,⟨(R u53 Z2735 53),Z7146,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3778,Z387,Z387⟩,⟨Z1313,(R Z4960 u15 15),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6730 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2911,Z7279,Z2911,Z2911⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4066 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1499,Z5221,Z1499,Z1499⟩,⟨(R (R Z2263 u42 42) u48 48),Z6859,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3092,(R Z7445 u80 80),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,Z7592,(R u65 Z24 65)⟩,⟨(R Z943 u51 51),(R (R Z4343 u48 48) u112 112),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1790 u51 51),(R (R (R Z5656 u48 48) u103 103) u112 112),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R Z2608 u113 113),Z7056,(R Z2608 u113 113),(R Z2608 u113 113)⟩⟩,⟨⟨(R u1 Z192 1),Z3596,Z7749,(R u1 Z192 1)⟩,⟨Z1161,(R (R Z4666 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1965,(R Z6313 u80 80),Z1965,Z1965⟩,⟨(R u53 Z2757 53),Z7176,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,Z3826,Z436,Z436⟩,⟨Z1378,(R (R (R Z5029 u15 15) u48 48) u112 112),Z1378,Z1378⟩,⟨(R u106 Z2176 106),Z6754,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2934 121),Z7332,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4120 u15 15),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5296 u48 48) u112 112),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2302,Z6895,Z2302,Z2302⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7466 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,Z7649,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4398,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5735 u48 48) u103 103) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R (R Z7081 u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z263 78),Z3675,(R Z7781 u64 64),(R u78 Z263 78)⟩,⟨Z1186,Z4718,Z1186,Z1186⟩,⟨Z1997,(R Z6491 u64 64),Z1997,Z1997⟩,⟨(R u53 Z2810 53),Z7209,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,⟨Z1410,(R (R Z5082 u86 86) u90 90),Z1410,Z1410⟩,⟨Z2194,Z6796,Z2194,Z2194⟩,⟨(R u121 Z2974 121),(R Z7399 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z744,(R Z4179 u86 86),Z744,Z744⟩,⟨Z1595,(R Z5388 u90 90),Z1595,Z1595⟩,⟨Z2346,(R Z6935 u80 80),Z2346,Z2346⟩,⟨(R Z3232 u64 64),Z7492,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3498,(R Z7686 u64 64),(R u4 Z148 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z5822 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2705,Z7116,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z339 4),Z3730,(R Z7829 u64 64),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R Z4922 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2056 u48 48),(R Z6567 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2883 u64 64),(R Z7247 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1461,(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),Z1461,Z1461⟩,⟨Z2224,Z6833,Z2224,Z2224⟩,⟨(R u121 (R u115 Z3036 115) 121),(R Z7423 u80 80),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4228 u48 48) u112 112),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5474 u48 48) u112 112),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u78 Z2394 78),Z6989,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R Z7565 u64 64),(R u1 Z11 1)⟩,⟨Z894,(R Z4302 u90 90),Z894,Z894⟩,⟨(R u106 Z1743 106),Z5564,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2560,(R Z7033 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z169 68),Z3575,(R Z7731 u64 64),(R u68 Z169 68)⟩,⟨Z1134,(R (R Z4624 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1941,(R Z6100 u64 64),Z1941,Z1941⟩,⟨(R u117 Z2740 117),Z7156,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3794,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z4973 u15 15),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6734,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R Z7291 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4088 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1509,(R (R Z5251 u48 48) u112 112),Z1509,Z1509⟩,⟨(R Z2267 u48 48),Z6871,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3097,(R Z7449 u80 80),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7604 u64 64),(R u65 Z28 65)⟩,⟨Z954,Z4354,Z954,Z954⟩,⟨(R u115 Z1799 115),(R (R Z5689 u48 48) u112 112),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 Z2645 115),(R Z7067 u64 64),(R u115 Z2645 115),(R u115 Z2645 115)⟩⟩,⟨⟨(R u65 Z208 65),Z3620,Z7755,(R u65 Z208 65)⟩,⟨Z1167,(R (R Z4670 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1971,(R (R Z6345 u64 64) u80 80),Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R Z7187 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3830,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1386,(R (R (R Z5039 u15 15) u48 48) u112 112),Z1386,Z1386⟩,⟨(R u106 Z2180 106),(R Z6764 u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2940 121),Z7353,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4130 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1582 96),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2316,(R Z6902 u80 80),Z2316,Z2316⟩,⟨Z3158,(R (R Z7473 u64 64) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7661,Z88⟩,⟨(R u68 Z999 68),Z4418,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5792,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2690 u51 51),Z7087,(R Z2690 u51 51),(R Z2690 u51 51)⟩⟩,⟨⟨(R Z302 u15 15),Z3686,(R Z7795 u64 64),(R Z302 u15 15)⟩,⟨(R Z1203 u32 32),Z4726,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2003,Z6520,Z2003,Z2003⟩,⟨(R u117 (R u115 Z2833 115) 117),Z7217,(R u117 (R u115 Z2833 115) 117),(R u117 (R u115 Z2833 115) 117)⟩⟩,⟨⟨Z541,Z3873,Z541,Z541⟩,⟨(R Z1420 u32 32),(R Z5088 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2202,Z6804,Z2202,Z2202⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7403 u80 80),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z748,(R Z4188 u86 86),Z748,Z748⟩,⟨Z1599,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1599,Z1599⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R Z6945 u64 64) u80 80),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3237,Z7503,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,Z7690,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z4538 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R Z5840 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,Z7122,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z346 4),Z3737,(R Z7839 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R Z4931 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6628 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2898,Z7251,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z580 68),(R Z3910 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1472,Z1472⟩,⟨Z2233,Z6839,Z2233,Z2233⟩,⟨(R u121 (R u115 Z3040 115) 121),(R Z7428 u80 80),(R u121 (R u115 Z3040 115) 121),(R u121 (R u115 Z3040 115) 121)⟩⟩,⟨⟨Z811,Z4250,Z811,Z811⟩,⟨(R u96 (R Z1658 u80 80) 96),(R (R Z5488 u48 48) u112 112),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2415,Z6995,Z2415,Z2415⟩,⟨(R u96 Z3297 96),Z7528,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z7577 u64 64),(R u1 Z15 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4314,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u106 Z1752 106),(R (R Z5570 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2585,(R Z7038 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z173 68),Z3585,Z7736,(R u68 Z173 68)⟩,⟨Z1143,(R (R Z4652 u48 48) u112 112),Z1143,Z1143⟩,⟨Z1948,Z6193,Z1948,Z1948⟩,⟨(R u117 Z2745 117),(R Z7162 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3800,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R Z4978 u15 15),Z1368,Z1368⟩,⟨(R u106 Z2164 106),Z6742,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2922 57),(R Z7297 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4095 u15 15) u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),(R Z5267 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2272 106),Z6878,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3101,(R Z7455 u80 80),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨Z964,Z4366,Z964,Z964⟩,⟨(R u4 Z1822 4),Z5704,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u115 Z2659 115),(R Z7071 u80 80),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u65 Z218 65),Z3637,Z7760,(R u65 Z218 65)⟩,⟨Z1175,Z4682,Z1175,Z1175⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R Z7194 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z509,Z3837,Z509,Z509⟩,⟨Z1390,(R Z5045 u15 15),Z1390,Z1390⟩,⟨(R u106 Z2184 106),(R Z6783 u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,(R Z7361 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4154 u86 86),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1586 96),(R Z5336 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2321,Z6906,Z2321,Z2321⟩,⟨(R Z3182 u64 64),(R Z7477 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3473,(R Z7672 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4487 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R (R Z5799 u48 48) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u115 Z2696 115),Z7095,(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨Z321,Z3692,(R Z7807 u64 64),Z321⟩,⟨(R u96 Z1217 96),(R (R Z4904 u15 15) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2034,Z6541,Z2034,Z2034⟩,⟨(R u117 (R u115 Z2845 115) 117),Z7227,(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨Z1429,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1429,Z1429⟩,⟨Z2209,Z6821,Z2209,Z2209⟩,⟨(R u57 Z3003 57),(R Z7409 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z752 u80 80),Z4198,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u96 Z1636 96),(R Z5406 u90 90),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u106 Z2380 106),Z6957,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3245,(R Z7511 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3531,(R Z7696 u64 64),(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),(R Z4550 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1917 117),(R (R Z5848 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2723 53),Z7132,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3743,(R Z7847 u64 64),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z4940 u15 15) u90 90),Z1299,Z1299⟩,⟨(R Z2082 u112 112),(R Z6672 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z2903,(R Z7256 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4049 u15 15) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1484,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1484,Z1484⟩,⟨Z2237,Z6843,Z2237,Z2237⟩,⟨Z3072,(R Z7434 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),(R Z4258 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R (R Z5493 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7000 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R u96 Z3305 96),(R Z7538 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R Z7587 u64 64),(R u65 Z20 65)⟩,⟨Z938,(R Z4328 u103 103),Z938,Z938⟩,⟨Z1770,Z5582,Z1770,Z1770⟩,⟨Z2602,Z7046,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z180 1),Z3591,Z7743,(R u1 Z180 1)⟩,⟨Z1156,(R (R Z4660 u48 48) u112 112),Z1156,Z1156⟩,⟨Z1961,(R Z6292 u64 64),Z1961,Z1961⟩,⟨Z2753,(R Z7171 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3806,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z1373,Z1373⟩,⟨(R u106 Z2171 106),(R Z6749 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2929 57),(R (R Z7306 u64 64) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z641,(R Z4108 u15 15),Z641,Z641⟩,⟨Z1566,Z5288,Z1566,Z1566⟩,⟨(R u106 Z2284 106),Z6884,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7461 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,Z7637,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4393 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5728 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7075 u80 80),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩⟩,⟨⟨(R Z250 u14 14),Z3644,(R Z7765 u64 64),(R Z250 u14 14)⟩,⟨Z1179,Z4688,Z1179,Z1179⟩,⟨Z1982,Z6453,Z1982,Z1982⟩,⟨(R u117 Z2787 117),(R (R Z7201 u64 64) u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3854,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1394,(R (R (R Z5066 u48 48) u86 86) u112 112),Z1394,Z1394⟩,⟨(R u106 Z2188 106),(R Z6791 u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),(R Z7382 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4163 u48 48) u86 86) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1590,(R Z5357 u90 90),Z1590,Z1590⟩,⟨Z2336,(R Z6916 u64 64),Z2336,Z2336⟩,⟨Z3207,(R (R Z7485 u64 64) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3491,(R Z7677 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),Z4506,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,(R (R Z5817 u48 48) u112 112),Z1865,Z1865⟩,⟨(R u115 Z2700 115),Z7110,(R u115 Z2700 115),(R u115 Z2700 115)⟩⟩,⟨⟨(R Z332 u103 103),Z3725,(R Z7817 u64 64),(R Z332 u103 103)⟩,⟨Z1235,(R (R Z4909 u15 15) u86 86),Z1235,Z1235⟩,⟨Z2046,Z6557,Z2046,Z2046⟩,⟨Z2875,Z7238,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u90 90),(R Z5114 u86 86),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2219,Z6827,Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R Z7413 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z756 u80 80),Z4218,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u96 Z1643 96),Z5429,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u78 Z2384 78),Z6976,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3257,Z7516,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3543,Z7706,(R u68 Z161 68)⟩,⟨Z1093,(R (R Z4595 u48 48) u112 112),Z1093,Z1093⟩,⟨Z1926,(R (R Z5852 u48 48) u112 112),Z1926,Z1926⟩,⟨(R u53 Z2728 53),Z7141,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4951 u15 15) u90 90),Z1305,Z1305⟩,⟨(R u57 Z2099 57),(R Z6716 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2907,Z7270,Z2907,Z2907⟩⟩,⟨⟨Z619,(R (R Z4058 u15 15) u90 90),Z619,Z619⟩,⟨Z1495,(R Z5192 u86 86),Z1495,Z1495⟩,⟨Z2241,Z6850,Z2241,Z2241⟩,⟨Z3085,(R Z7441 u80 80),Z3085,Z3085⟩⟩,⟨⟨(R Z859 u113 113),(R Z4282 u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1706 u113 113),Z5528,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2446,(R Z7015 u64 64),Z2446,Z2446⟩,⟨Z3319,Z7550,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R Z7560 u64 64),(R u1 Z8 1)⟩,⟨Z885,(R Z4290 u90 90),Z885,Z885⟩,⟨(R Z1736 u42 42),Z5557,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z166 68),Z3568,(R Z7722 u64 64),(R u68 Z166 68)⟩,⟨Z1102,(R (R Z4621 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1935,(R Z6028 u64 64),Z1935,Z1935⟩,⟨(R u53 Z2736 53),Z7148,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3780,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z4965 u15 15),Z1341,Z1341⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6731,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2914 57),Z7281,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4068 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1500,(R Z5224 u103 103),Z1500,Z1500⟩,⟨(R (R Z2264 u42 42) u48 48),Z6860,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3094,(R Z7446 u80 80),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z7594,(R u65 Z25 65)⟩,⟨Z944,(R (R Z4344 u48 48) u112 112),Z944,Z944⟩,⟨(R Z1791 u51 51),(R (R Z5673 u48 48) u112 112),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R Z2609 u113 113),Z7061,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u65 Z202 65),Z3606,Z7750,(R u65 Z202 65)⟩,⟨Z1163,(R (R Z4667 u48 48) u112 112),Z1163,Z1163⟩,⟨Z1966,(R Z6325 u80 80),Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z7177,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z440,Z3827,Z440,Z440⟩,⟨Z1379,(R Z5032 u15 15),Z1379,Z1379⟩,⟨(R u106 Z2177 106),Z6758,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2935 121),Z7337,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4122 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5297 u48 48) u112 112),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2304,Z6898,Z2304,Z2304⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7467 u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3441,Z7650,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4406,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,Z7083,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z269 78),Z3677,(R Z7786 u64 64),(R u78 Z269 78)⟩,⟨Z1189,Z4720,Z1189,Z1189⟩,⟨Z1998,(R Z6492 u64 64),Z1998,Z1998⟩,⟨(R u53 Z2820 53),Z7211,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z535,Z3862,Z535,Z535⟩,⟨(R Z1415 u32 32),(R (R Z5084 u86 86) u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2195,Z6798,Z2195,Z2195⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7400 u80 80),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z745,(R Z4180 u86 86),Z745,Z745⟩,⟨Z1596,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1596,Z1596⟩,⟨Z2347,(R Z6936 u80 80),Z2347,Z2347⟩,⟨(R Z3233 u64 64),(R Z7500 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3500,(R Z7687 u64 64),(R u4 Z150 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4527 u48 48) u103 103) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1881 53),Z5834,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2706,(R Z7117 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R Z7831 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),(R Z4923 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2068,(R Z6568 u64 64),Z2068,Z2068⟩,⟨Z2892,Z7248,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,(R (R Z5145 u86 86) u103 103),Z1469,Z1469⟩,⟨Z2225,Z6836,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7424 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4230,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5479,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2401,Z6990,Z2401,Z2401⟩,⟨Z3263,Z7525,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R Z7566 u64 64),(R u1 Z12 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4303 u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1744,(R (R Z5566 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2576,(R Z7035 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z170 68),Z3581,Z7733,(R u68 Z170 68)⟩,⟨Z1135,(R (R Z4649 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1942,Z6129,Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R Z7157 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3795,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z4975 u15 15),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2919 57),(R Z7292 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4092 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,Z5256,Z1518,Z1518⟩,⟨(R (R Z2268 u42 42) u48 48),Z6872,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3098,(R Z7450 u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨(R u115 Z956 115),Z4358,(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u115 Z1805 115),(R (R Z5690 u48 48) u112 112),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2648 115),(R Z7068 u80 80),(R u115 Z2648 115),(R u115 Z2648 115)⟩⟩,⟨⟨(R u65 Z212 65),Z3632,Z7756,(R u65 Z212 65)⟩,⟨Z1169,(R (R Z4671 u48 48) u112 112),Z1169,Z1169⟩,⟨Z1972,(R (R Z6348 u64 64) u80 80),Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z7190 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3832,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1387,(R (R (R Z5040 u15 15) u48 48) u112 112),Z1387,Z1387⟩,⟨(R u106 Z2181 106),(R Z6778 u64 64),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2941 121),Z7354,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4132 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1583 96),(R Z5325 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2318,Z6903,Z2318,Z2318⟩,⟨(R Z3179 u64 64),(R Z7474 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3470,Z7663,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4420,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z5794,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u115 Z2693 115),Z7089,(R u115 Z2693 115),(R u115 Z2693 115)⟩⟩,⟨⟨(R Z303 u15 15),Z3689,(R Z7796 u64 64),(R Z303 u15 15)⟩,⟨(R Z1207 u32 32),Z4728,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R Z6532 u64 64),Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z7220,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z543,Z3874,Z543,Z543⟩,⟨(R u96 Z1425 96),(R Z5090 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2204,(R Z6805 u64 64),Z2204,Z2204⟩,⟨Z2999,(R Z7405 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z749,(R Z4190 u90 90),Z749,Z749⟩,⟨Z1605,(R (R (R Z5400 u48 48) u90 90) u112 112),Z1605,Z1605⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6950,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3242,Z7506,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,Z7692,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4540 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),(R (R Z5841 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2718,Z7126,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z347 4),Z3738,(R Z7841 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),(R Z4934 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2079 u103 103),(R Z6649 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2900,Z7252,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z581 68),Z3914,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1473,(R Z5168 u86 86),Z1473,Z1473⟩,⟨Z2234,Z6840,Z2234,Z2234⟩,⟨(R u121 Z3041 121),(R Z7431 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4252,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5490 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2418,Z6996,Z2418,Z2418⟩,⟨(R u96 Z3299 96),(R Z7530 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7578,(R u1 Z16 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4316,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u106 Z1755 106),(R (R Z5571 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2598,Z7041,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z174 68),Z3586,Z7737,(R u68 Z174 68)⟩,⟨Z1146,(R (R Z4657 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1952,Z6197,Z1952,Z1952⟩,⟨(R u117 Z2749 117),Z7167,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3801,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R (R Z4995 u15 15) u48 48) u112 112),Z1369,Z1369⟩,⟨(R u106 Z2166 106),Z6745,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2926 57),(R Z7299 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5278 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2276,(R Z6880 u64 64),Z2276,Z2276⟩,⟨Z3102,(R Z7458 u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,(R Z7632 u64 64),(R u65 Z33 65)⟩,⟨Z970,Z4368,Z970,Z970⟩,⟨(R u4 Z1825 4),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7072 u80 80),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩⟩,⟨⟨(R u65 Z219 65),Z3639,(R Z7762 u64 64),(R u65 Z219 65)⟩,⟨Z1176,Z4683,Z1176,Z1176⟩,⟨Z1976,(R Z6400 u64 64),Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R Z7195 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3839,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1391,(R Z5053 u15 15),Z1391,Z1391⟩,⟨(R u106 Z2185 106),(R Z6785 u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2947 57),Z7363,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4158 u86 86),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1587 96),(R Z5338 u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2323,Z6907,Z2323,Z2323⟩,⟨Z3183,(R (R Z7478 u64 64) u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3475,Z7674,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4488 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R (R Z5800 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u115 Z2697 115),Z7103,(R u115 Z2697 115),(R u115 Z2697 115)⟩⟩,⟨⟨Z328,Z3696,Z7812,Z328⟩,⟨(R u96 Z1226 96),(R (R (R Z4905 u15 15) u86 86) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2036,Z6545,Z2036,Z2036⟩,⟨(R u117 Z2847 117),Z7230,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3878,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1430,(R Z5109 u86 86),Z1430,Z1430⟩,⟨Z2210,Z6823,Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R (R Z7410 u64 64) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z753 u80 80),Z4200,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u96 Z1637 96),(R Z5413 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6958 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3246,Z7512,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3534,Z7699,(R u4 Z158 4)⟩,⟨Z1087,(R Z4552 u103 103),Z1087,Z1087⟩,⟨(R Z1919 u103 103),(R (R Z5849 u48 48) u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2724 53),Z7134,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3746,Z7849,(R u68 Z361 68)⟩,⟨Z1300,(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),Z1300,Z1300⟩,⟨Z2083,Z6704,Z2083,Z2083⟩,⟨Z2904,Z7259,Z2904,Z2904⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4050 u15 15) u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1485,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1485,Z1485⟩,⟨Z2238,Z6844,Z2238,Z2238⟩,⟨(R Z3073 u64 64),(R Z7435 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4270 u90 90) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5504,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z7003,Z2439,Z2439⟩,⟨(R u96 Z3308 96),Z7540,(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7588,(R u65 Z21 65)⟩,⟨(R Z940 u51 51),Z4334,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1787,Z5583,Z1787,Z1787⟩,⟨Z2605,Z7047,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z182 1),Z3593,Z7744,(R u1 Z182 1)⟩,⟨Z1157,(R (R Z4662 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1962,(R Z6301 u80 80),Z1962,Z1962⟩,⟨(R u53 Z2754 53),(R Z7172 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3808,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z5008 u15 15) u103 103),Z1374,Z1374⟩,⟨(R u106 Z2173 106),Z6750,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2930 121),Z7310,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z651,(R Z4110 u15 15),Z651,Z651⟩,⟨Z1568,(R (R Z5292 u48 48) u112 112),Z1568,Z1568⟩,⟨(R Z2293 u112 112),(R Z6886 u80 80),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7462 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,Z7641,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4394 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z5730 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7076 u80 80),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩⟩,⟨⟨Z251,Z3647,(R Z7767 u64 64),Z251⟩,⟨Z1180,Z4690,Z1180,Z1180⟩,⟨Z1984,Z6469,Z1984,Z1984⟩,⟨(R Z2805 u86 86),Z7203,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z525,Z3858,Z525,Z525⟩,⟨Z1396,(R Z5072 u86 86),Z1396,Z1396⟩,⟨Z2189,(R (R Z6792 u64 64) u80 80),Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z7387 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4166 u86 86),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1591,(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),Z1591,Z1591⟩,⟨Z2342,(R Z6931 u64 64),Z2342,Z2342⟩,⟨Z3208,(R (R Z7487 u64 64) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3493,(R Z7681 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1016 68),(R Z4518 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R (R Z5819 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u115 Z2701 115),Z7112,(R u115 Z2701 115),(R u115 Z2701 115)⟩⟩,⟨⟨(R Z333 u103 103),Z3726,Z7819,(R Z333 u103 103)⟩,⟨(R u57 Z1239 57),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u48 48),Z6560,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2878,Z7242,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),Z3882,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨Z2220,(R Z6828 u64 64),Z2220,Z2220⟩,⟨(R u121 (R u115 Z3027 115) 121),(R Z7417 u80 80),(R u121 (R u115 Z3027 115) 121),(R u121 (R u115 Z3027 115) 121)⟩⟩,⟨⟨Z757,Z4222,Z757,Z757⟩,⟨(R u96 Z1645 96),(R (R Z5447 u48 48) u112 112),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u106 Z2391 106),(R Z6981 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3258,Z7518,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3548,(R Z7717 u64 64),(R u68 Z162 68)⟩,⟨Z1097,(R (R Z4596 u48 48) u112 112),Z1097,Z1097⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨(R u53 Z2729 53),Z7142,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3763,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1308,(R Z4952 u15 15),Z1308,Z1308⟩,⟨(R u57 Z2100 57),Z6719,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R Z7271 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4060 u15 15) u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1496,Z1496⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,⟨Z3086,(R Z7442 u80 80),Z3086,Z3086⟩⟩,⟨⟨Z864,(R (R (R Z4285 u48 48) u90 90) u112 112),Z864,Z864⟩,⟨Z1712,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1712,Z1712⟩,⟨(R (R Z2448 u103 103) u112 112),Z7018,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3321,(R Z7551 u64 64),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7561,(R u1 Z9 1)⟩,⟨Z887,(R Z4291 u90 90),Z887,Z887⟩,⟨(R Z1738 u42 42),(R (R Z5559 u48 48) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z167 68),Z3570,Z7727,(R u68 Z167 68)⟩,⟨Z1129,(R (R Z4622 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1937,Z6061,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z7150,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3782,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,(R Z4967 u15 15),Z1346,Z1346⟩,⟨(R u121 Z2121 121),Z6732,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2916 57),(R Z7282 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4078 u15 15) u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1505,(R (R Z5228 u48 48) u112 112),Z1505,Z1505⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6862 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3095,(R Z7447 u80 80),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R Z7596 u64 64),(R u65 Z26 65)⟩,⟨Z948,Z4346,Z948,Z948⟩,⟨Z1793,(R (R Z5680 u48 48) u112 112),Z1793,Z1793⟩,⟨(R Z2610 u113 113),Z7062,(R Z2610 u113 113),(R Z2610 u113 113)⟩⟩,⟨⟨(R u65 Z206 65),Z3610,Z7751,(R u65 Z206 65)⟩,⟨Z1165,(R (R Z4668 u48 48) u112 112),Z1165,Z1165⟩,⟨Z1968,(R Z6329 u80 80),Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z7182,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3828,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1381,(R (R (R Z5036 u15 15) u48 48) u112 112),Z1381,Z1381⟩,⟨(R u106 Z2178 106),Z6762,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2937 121),(R Z7342 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4124 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1580 96),Z5308,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2308,Z6899,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7468 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3445,(R Z7651 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z4410,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2684,Z7084,Z2684,Z2684⟩⟩,⟨⟨(R Z277 u86 86),Z3682,(R Z7790 u64 64),(R Z277 u86 86)⟩,⟨Z1195,Z4722,Z1195,Z1195⟩,⟨Z2000,Z6493,Z2000,Z2000⟩,⟨(R u53 Z2821 53),Z7213,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,⟨Z1418,(R (R Z5086 u86 86) u90 90),Z1418,Z1418⟩,⟨Z2196,Z6800,Z2196,Z2196⟩,⟨(R u121 Z2977 121),(R Z7401 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z746,(R Z4182 u86 86),Z746,Z746⟩,⟨Z1597,(R Z5393 u90 90),Z1597,Z1597⟩,⟨Z2348,(R Z6937 u80 80),Z2348,Z2348⟩,⟨(R Z3234 u64 64),Z7501,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3501,Z7688,(R u4 Z151 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5837,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2707,Z7118,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z341 4),Z3733,(R Z7832 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1276 121),(R Z4925 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,Z6577,Z2072,Z2072⟩,⟨Z2894,Z7249,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z566 4),(R Z3898 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1470,Z1470⟩,⟨Z2228,Z6837,Z2228,Z2228⟩,⟨(R u121 Z3038 121),(R Z7425 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4238,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R (R Z5481 u48 48) u112 112),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨Z2412,(R Z6991 u64 64),Z2412,Z2412⟩,⟨(R u96 Z3294 96),Z7526,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z7567,(R u1 Z13 1)⟩,⟨(R Z913 u86 86),(R Z4306 u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z1746 106),(R (R Z5568 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,(R Z7036 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z171 68),Z3582,Z7734,(R u68 Z171 68)⟩,⟨Z1137,(R (R Z4650 u48 48) u112 112),Z1137,Z1137⟩,⟨Z1944,Z6145,Z1944,Z1944⟩,⟨(R u117 Z2743 117),Z7160,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3797,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1364,(R Z4976 u15 15),Z1364,Z1364⟩,⟨(R u121 Z2128 121),Z6737,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z7295 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4093 u15 15) u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5261 u48 48) u103 103) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u106 Z2270 106),(R Z6873 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,(R Z7451 u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z7619,(R u65 Z30 65)⟩,⟨(R u115 Z958 115),Z4362,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R Z1813 u103 103),(R (R Z5691 u48 48) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u115 Z2649 115),(R Z7069 u80 80),(R u115 Z2649 115),(R u115 Z2649 115)⟩⟩,⟨⟨(R u65 Z213 65),Z3633,(R Z7758 u64 64),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z4672 u48 48) u112 112),Z1172,Z1172⟩,⟨Z1973,Z6361,Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R Z7191 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3833,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1388,(R (R (R Z5041 u15 15) u48 48) u112 112),Z1388,Z1388⟩,⟨(R u106 Z2182 106),(R Z6779 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),Z7358,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4134 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1584 96),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2319,Z6904,Z2319,Z2319⟩,⟨(R Z3180 u64 64),(R Z7475 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3471,Z7665,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4485 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R (R Z5796 u48 48) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u115 Z2694 115),Z7093,(R u115 Z2694 115),(R u115 Z2694 115)⟩⟩,⟨⟨(R Z306 u15 15),Z3690,Z7801,(R Z306 u15 15)⟩,⟨(R u96 Z1213 96),Z4730,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2031,Z6533,Z2031,Z2031⟩,⟨(R u117 Z2836 117),Z7221,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z544,Z3875,Z544,Z544⟩,⟨(R u96 Z1426 96),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2207,Z6812,Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R Z7407 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z750,Z4194,Z750,Z750⟩,⟨(R u96 Z1633 96),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6953,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3243,Z7509,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3527,Z7693,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4544 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R (R Z5842 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),(R Z7127 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3739,(R Z7842 u64 64),(R u4 Z351 4)⟩,⟨(R Z1282 u90 90),(R Z4936 u15 15),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6669 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z2901,Z7253,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z586 68),Z3963,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1476,Z1476⟩,⟨Z2235,Z6841,Z2235,Z2235⟩,⟨Z3052,(R Z7432 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z840 65),(R Z4254 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5491 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6997,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3301,Z7533,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z7582,(R u1 Z17 1)⟩,⟨Z917,Z4322,Z917,Z917⟩,⟨Z1761,Z5573,Z1761,Z1761⟩,⟨Z2600,Z7042,Z2600,Z2600⟩⟩,⟨⟨Z175,Z3587,Z7738,Z175⟩,⟨Z1151,(R (R Z4658 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1954,Z6253,Z1954,Z1954⟩,⟨(R u117 Z2751 117),Z7168,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3803,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R Z4998 u15 15),Z1370,Z1370⟩,⟨(R u106 Z2167 106),Z6746,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2927 57),(R Z7301 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z637,(R Z4098 u15 15),Z637,Z637⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨Z2278,(R Z6882 u64 64),Z2278,Z2278⟩,⟨Z3103,(R Z7459 u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z7633,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4378 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),(R Z5723 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7073 u80 80),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩⟩,⟨⟨Z228,Z3641,Z7763,Z228⟩,⟨Z1177,Z4684,Z1177,Z1177⟩,⟨Z1979,Z6409,Z1979,Z1979⟩,⟨(R u117 Z2784 117),(R Z7196 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3840,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1392,(R Z5058 u86 86),Z1392,Z1392⟩,⟨(R u106 Z2186 106),(R Z6787 u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),Z7368,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z4161 u48 48) u86 86) u112 112),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 Z1588 96),(R Z5339 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2325,Z6911,Z2325,Z2325⟩,⟨Z3205,(R Z7483 u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3488,Z7675,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z4490,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),(R (R Z5801 u48 48) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u115 Z2698 115),Z7107,(R u115 Z2698 115),(R u115 Z2698 115)⟩⟩,⟨⟨(R Z329 u103 103),Z3718,(R Z7814 u64 64),(R Z329 u103 103)⟩,⟨(R u96 Z1228 96),(R (R Z4906 u15 15) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2040,Z6549,Z2040,Z2040⟩,⟨Z2859,Z7232,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1438 96),(R Z5111 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2215,Z6825,Z2215,Z2215⟩,⟨(R u57 Z3012 57),(R Z7411 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4210 u103 103),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u96 Z1639 96),(R Z5417 u90 90),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2382,Z6964,Z2382,Z2382⟩,⟨Z3247,Z7513,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3538,Z7702,(R u68 Z159 68)⟩,⟨Z1088,Z4590,Z1088,Z1088⟩,⟨Z1924,(R (R Z5850 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z7136 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3750,(R Z7851 u64 64),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z4946 u15 15) u90 90),Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z6708 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2905,(R Z7264 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z599,(R Z4054 u15 15),Z599,Z599⟩,⟨Z1487,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1487,Z1487⟩,⟨Z2239,Z6845,Z2239,Z2239⟩,⟨(R Z3074 u64 64),(R Z7436 u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4272 u90 90) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5508,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z7006,Z2440,Z2440⟩,⟨(R Z3311 u112 112),Z7542,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,Z7590,(R u65 Z22 65)⟩,⟨(R Z941 u51 51),Z4336,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R Z1788 u51 51),Z5584,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨Z2606,Z7049,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z186 1),Z3594,Z7745,(R u1 Z186 1)⟩,⟨Z1158,(R (R Z4664 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1963,(R Z6305 u80 80),Z1963,Z1963⟩,⟨(R u53 Z2755 53),(R Z7173 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3809,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R (R Z5022 u15 15) u48 48) u112 112),Z1375,Z1375⟩,⟨(R u106 Z2174 106),Z6752,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2931 121),(R Z7319 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4114 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,(R (R Z5294 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2295,Z6889,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7463 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,(R Z7642 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4395 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z7079 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z254 u14 14),Z3649,(R Z7768 u64 64),(R Z254 u14 14)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z1986,Z6471,Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z7204,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z526,Z3859,Z526,Z526⟩,⟨Z1398,(R (R Z5076 u86 86) u90 90),Z1398,Z1398⟩,⟨Z2190,Z6794,Z2190,Z2190⟩,⟨(R u57 Z2955 57),(R Z7394 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,(R Z4174 u86 86),Z742,Z742⟩,⟨Z1592,(R (R Z5371 u90 90) u103 103),Z1592,Z1592⟩,⟨Z2344,(R Z6933 u80 80),Z2344,Z2344⟩,⟨Z3209,(R (R Z7488 u64 64) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3495,Z7682,(R u4 Z146 4)⟩,⟨Z1023,(R Z4522 u103 103),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R (R Z5820 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2703,Z7114,Z2703,Z2703⟩⟩,⟨⟨Z334,Z3727,(R Z7822 u64 64),Z334⟩,⟨(R u57 Z1242 57),(R (R Z4919 u15 15) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z6561,Z2053,Z2053⟩,⟨(R Z2880 u64 64),Z7244,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1450,(R Z5135 u86 86),Z1450,Z1450⟩,⟨Z2221,Z6829,Z2221,Z2221⟩,⟨(R u121 Z3028 121),(R Z7421 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4226 u48 48) u112 112),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1647 96),Z5450,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6982,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3259,Z7520,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3550,Z7719,(R u68 Z163 68)⟩,⟨Z1098,Z4598,Z1098,Z1098⟩,⟨Z1929,Z5914,Z1929,Z1929⟩,⟨(R u53 Z2731 53),(R Z7144 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3775,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R (R Z4955 u15 15) u103 103),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6721,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2909,Z7272,Z2909,Z2909⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4062 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R (R Z5215 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2250,(R Z6855 u64 64),Z2250,Z2250⟩,⟨Z3088,(R (R Z7443 u64 64) u80 80),Z3088,Z3088⟩⟩,⟨⟨Z869,(R (R (R Z4286 u48 48) u90 90) u112 112),Z869,Z869⟩,⟨Z1724,(R Z5540 u103 103),Z1724,Z1724⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z7021 u64 64),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35737 ok35737)
