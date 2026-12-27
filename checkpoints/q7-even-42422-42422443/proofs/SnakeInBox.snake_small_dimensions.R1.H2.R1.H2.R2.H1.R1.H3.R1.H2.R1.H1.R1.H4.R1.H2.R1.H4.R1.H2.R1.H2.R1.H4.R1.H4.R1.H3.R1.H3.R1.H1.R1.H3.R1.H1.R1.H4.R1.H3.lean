import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s40239 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136905641107641) (lf 7674692292762348781588) (lf 90117)) (node (lf 11208532131) (lf 13690830853) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8855464075059188760628) (lf 1564735) (lf 1564735)) (node (lf 1794263) (lf 1022431474555158548) (lf 1794263) (lf 1794263))) (node (node (lf 1646737) (lf 3326217) (lf 1153035864554209312) (lf 1646737)) (node (lf 11611234443) (lf 1144037459580928096) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 125358956118106) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1130506871703568422) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7674638256168252850316) (lf 3547567) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695672337) (lf 136347495596060) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 8486466157483194499150) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 6493893502061884063756) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577405095) (lf 112161863598126) (lf 16577405095) (lf 16577405095)) (node (lf 1777753) (lf 9298239996915272777818) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 1153035863212032012) (lf 811059) (lf 811059)))) (node (node (node (lf 1597573) (lf 2089211) (lf 1153018271696814102) (lf 1597573)) (node (lf 99517413531813) (lf 15436144742) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624713411) (lf 136351925076026) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1044959918186889238) (lf 17248821465) (lf 17248821465))) (node (node (lf 7453250302387237781643) (lf 3326229) (lf 6936768496512700645414) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1008905279020367900) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 139653278580836) (lf 13758980235) (lf 13758980235)) (node (lf 108807751456828358694338600) (lf 1022435874480783408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1135026961187029020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353741) (lf 1135024762163740756) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211023) (lf 1153002877862707212) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537051025429) (lf 3359103) (lf 33537051025429) (lf 33537051025429)) (node (lf 1405189058262794264) (lf 1008901980485746734) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043033) (lf 9372063008604333998182) (lf 136903762043033) (lf 136903762043033)) (node (lf 1728691) (lf 1153009475066789902) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1220741) (lf 14093884496544902529086) (lf 7969822186842263846938) (lf 1220741)) (node (lf 15503515811) (lf 1026932874152804428) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 140752723329050) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3195173) (lf 1153024870511509552) (lf 1171471)) (node (lf 6936768500368374268044) (lf 15301640220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 981896874993287244) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 1022435875286089788) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286629) (lf 1135039055815114780) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1117018059967332436) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 7010483400919983849484) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805797007) (lf 9060384796) (lf 10805797007) (lf 10805797007)) (node (lf 94905178115550791936065562) (lf 12080283700) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 1022425976460066828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16980549861) (lf 5903633724897170210836) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 598033) (lf 9482770506747171700960) (lf 7231916398394055458848) (lf 598033)) (node (lf 12416524455) (lf 136347495596039) (lf 12416524455) (lf 12416524455)) (node (lf 8486430125394151096454) (lf 15033172052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1022408385884373028) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731789) (lf 3260721) (lf 1153025970828460092) (lf 2214731789)) (node (lf 131403519221927) (lf 1144026463994478620) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 8486511192379956658252) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056431) (lf 140752723689542) (lf 2056431) (lf 2056431))) (node (node (lf 5972959257) (lf 3228009) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025317) (lf 126455380754476) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 9371954913417183887446) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303419314385) (lf 1153018271025725452) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237135) (lf 11678048302) (lf 1237135) (lf 1237135)) (node (lf 33539064438813) (lf 981883680853753908) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389402653) (lf 1022425976594284558) (lf 8389402653) (lf 8389402653)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155655) (lf 136904835801273) (lf 1153025968144105492) (lf 155655)) (node (lf 8338730055520019054755) (lf 1089620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564859) (lf 9298194940028278063156) (lf 1564859) (lf 1564859)) (node (lf 17114521807) (lf 140754333892628) (lf 17114521807) (lf 17114521807))) (node (node (lf 7379454317793767374980) (lf 3260685) (lf 6936768495413189017636) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1080990363332509798) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 138553095848026) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 1022431475763118118) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 3260741) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1008923970718318620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 8412724217184495861838) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980517101) (lf 5682263784414951669772) (lf 16980517101) (lf 16980517101))) (node (node (lf 14698111123) (lf 3375481) (lf 14698111123) (lf 14698111123)) (node (lf 16577257623) (lf 119858445107246) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007267) (lf 1153002877996924942) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204363) (lf 14020088513050675347516) (lf 6493974574551758274586) (lf 1204363)) (node (lf 8412526037914533249156) (lf 16643981317) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 9298077849736501100602) (lf 14161633475) (lf 14161633475)) (node (lf 17248821409) (lf 1130491477735243802) (lf 17248821409) (lf 17248821409))) (node (node (lf 80999653353768227677749252) (lf 3277079) (lf 1153024869840420902) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1116991671687872540) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 139653412798566) (lf 14698504387) (lf 14698504387)) (node (lf 136904835916005) (lf 1022420481854636088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840616371656237060) (lf 3391829) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959857203) (lf 1080987063388209180) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353681) (lf 1035947767908483156) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 5903651734897633214476) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093878299) (lf 3473791) (lf 4093878299) (lf 4093878299)) (node (lf 16711622837) (lf 9150548926545760272430) (lf 16711622837) (lf 16711622837)) (node (lf 1008925627905540248) (lf 124806381920304) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121131109) (lf 7674638246268285353998) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 188423) (lf 17249067199) (lf 7969849208440028119066) (lf 188423)) (node (lf 2751782949) (lf 963883579015348302) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 13825114190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022413883174158368) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961593105863934074886) (lf 3162407) (lf 7674737344151785357360) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 16912449564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 1117004865827668044) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 892971) (lf 140754334220348) (lf 892971) (lf 892971))) (node (node (lf 14429642899) (lf 3318163) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 95669054717996) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 1135033558256894036) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129454063665) (lf 7969714092754625363980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819112087) (lf 123154362794012) (lf 12819112087) (lf 12819112087)) (node (lf 103916399648923) (lf 125356405981236) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305309) (lf 140752723214348) (lf 6510305309) (lf 6510305309)) (node (lf 8523817079) (lf 6493947549655459119124) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 79791760605869320014184452) (lf 1157564758855909600) (lf 8560081971703559094304) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 1026938371845161046) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 16643981396) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 1130506871569350692) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436088337) (lf 3178809) (lf 1153030368875036732) (lf 5436088337)) (node (lf 105015105872015) (lf 1008919572671741980) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 8855464088253328293964) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859755) (lf 140752723771472) (lf 1859755) (lf 1859755))) (node (node (lf 12416393367) (lf 3391851) (lf 12416393367) (lf 12416393367)) (node (lf 6936804533563976614036) (lf 139649520484396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667287) (lf 8855473100950141190230) (lf 16577667287) (lf 16577667287)) (node (lf 9445818464107210014928) (lf 7969822179145682452492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (node (lf 68723570810925) (lf 1135006070466052148) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389238813) (lf 140752723230734) (lf 8389238813) (lf 8389238813)) (node (lf 66527500640313) (lf 8560009907512451268628) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 548875) (lf 9187586568371679461560) (lf 1153049057888632852) (lf 548875)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 113262180548666) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465285902542) (lf 1022408384944848918) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 1812062219) (lf 3244303) (lf 7674692301558441803812) (lf 1812062219)) (node (lf 26941055131685) (lf 94563637493788) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143177) (lf 131956428636256) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 140754334040102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 3227975) (lf 14161191059) (lf 14161191059)) (node (lf 97318524526737) (lf 1117010363385823260) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595533) (lf 9371981930616901648462) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676941) (lf 6789068428839538032652) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107986675349635222) (lf 136351119769646) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769417) (lf 9298240000213807661152) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023651) (lf 1153003977508569102) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597587) (lf 9445872513900345131196) (lf 8560009910810986151962) (lf 1597587)) (node (lf 10846892702916925472774) (lf 16912539772) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042054213) (lf 9298239979323086733370) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 1022418280818081818) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95117487743115) (lf 3195163) (lf 8560118009296671146032) (lf 95117487743115)) (node (lf 130304007577765) (lf 1026922976333217820) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996997) (lf 138555109113976) (lf 5167996997) (lf 5167996997)) (node (lf 136905372803301) (lf 1022435875017654328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 810731505810817156) (lf 3473751) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 1035953265466703900) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 1144034160575987796) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194343) (lf 7010456379322219577356) (lf 16175194343) (lf 16175194343))) (node (node (lf 33537319477261) (lf 98965106622492) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614280857) (lf 8855446057362144362542) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454455960) (lf 1022401787203895308) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566549) (lf 1153024868229808142) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1237127) (lf 141304359002337) (lf 1153049058291286042) (lf 1237127)) (node (lf 3288670245) (lf 1135020364855738446) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 125358150811726) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644037) (lf 1022421579755667488) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11745222795) (lf 3309863) (lf 1153035865627951152) (lf 11745222795)) (node (lf 26941189316623) (lf 963882476215304220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 8486466156383682871372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 614443) (lf 1022431477776384068) (lf 614443) (lf 614443))) (node (node (lf 1677910037) (lf 3375461) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447603) (lf 8264979109117012951084) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 1144050653250650196) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 6789140486433576091660) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1564833) (lf 138547391594524) (lf 1564833) (lf 1564833)) (node (lf 9224227824150620029082) (lf 138550545711156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389353549) (lf 1022401787338113038) (lf 8389353549) (lf 8389353549)) (node (lf 8523800663) (lf 7674539170375017906196) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384583) (lf 3416479) (lf 8560118000500578123808) (lf 1384583)) (node (lf 1400875) (lf 1026940570868416602) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 123159664394326) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1022431475628900388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3309881) (lf 1153049060572987452) (lf 11879456911)) (node (lf 8781442908838841073806) (lf 1117005965339246620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893198023) (lf 9150666036628746534988) (lf 13893198023) (lf 13893198023)) (node (lf 9224444023323630321834) (lf 140752723837016) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877013) (lf 3285391) (lf 14563877013) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 1116987273641623596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 8412724223781565628506) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464106941382832) (lf 7231979437793722482700) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10625756950164750401552) (lf 1116991671687872519) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021045) (lf 9298122882434240004148) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843419) (lf 1022405086275698708) (lf 1843419) (lf 1843419)) (node (lf 141303956299993) (lf 7674584206371291693076) (lf 141303956299993) (lf 141303956299993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 7674566193072293806102) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 15033491552) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 1022424877619511318) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624254603) (lf 3195157) (lf 1153025969217847332) (lf 13624254603)) (node (lf 33538124849165) (lf 95663149137948) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 126459138850916) (lf 6107553867) (lf 6107553867)) (node (lf 62129454227497) (lf 1022421580829409328) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013756563) (lf 3440975) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1026940568519524380) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573265) (lf 1026938369496236116) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 3391869) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279119913) (lf 9298077843139431333934) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 9298240002412830916708) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2056403) (lf 6493974567954688507918) (lf 2056403) (lf 2056403)))) (node (node (node (lf 172037) (lf 2089087) (lf 7969786158045244817434) (lf 172037)) (node (lf 11745435815) (lf 17046757502) (lf 11745435815) (lf 11745435815)) (node (lf 97926681115941660810297348) (lf 119860458373196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843875) (lf 1022425977399590938) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3244321) (lf 7305757426680649449520) (lf 918813498284261508)) (node (lf 103915460010125) (lf 688156) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8043708269816829296716) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 1022424880169648188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252013892092182534) (lf 3227993) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550824099) (lf 1080990361923141660) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1135030259721961556) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1153006176397639692) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329101) (lf 1105948) (lf 1946329101) (lf 1946329101)) (node (lf 34638576050203) (lf 102266661453876) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1022413881831981068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 7852433461) (lf 7969930266636251168782) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 204807) (lf 141304224751857) (lf 7969741125347505913888) (lf 204807)) (node (lf 7046832169) (lf 123154362794068) (lf 7046832169) (lf 7046832169)) (node (lf 127007486173379) (lf 138552290541646) (lf 127007486173379) (lf 127007486173379)) (node (lf 134705543946405) (lf 1022435873407041568) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1140973581) (lf 3457327) (lf 7969840217733447778360) (lf 1140973581)) (node (lf 97318524510375) (lf 1035940071326973980) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551622) (lf 8855419052257054507084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056429) (lf 140754334285892) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 3359079) (lf 2214797333) (lf 2214797333)) (node (lf 103915996995733) (lf 117659287601196) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 9371927891819419615318) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 6936768482219049484300) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819062927) (lf 1144008872278605868) (lf 12819062927) (lf 12819062927)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 8389402709) (lf 1022413881966198798) (lf 8389402709) (lf 8389402709)) (node (lf 16712130775) (lf 6493974571253223391252) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1384581) (lf 3211529) (lf 1153024869437767712) (lf 1384581)) (node (lf 3959775243) (lf 1035951068523839584) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 136353804124246) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 140754334023716) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940557) (lf 3473723) (lf 1153040265016705092) (lf 14026940557)) (node (lf 1450033) (lf 123151745450012) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1008919572671791182) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 5460875833932270125068) (lf 7584194637) (lf 7584194637))) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308711) (lf 9298167914032467279916) (lf 12819308711) (lf 12819308711)) (node (lf 16577650887) (lf 8486529214475047567450) (lf 16577650887) (lf 16577650887)) (node (lf 958515) (lf 7674728317161321299980) (lf 958515) (lf 958515))) (node (node (lf 10625756950164750401552) (lf 12483338298) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 9150566944242804670516) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843407) (lf 1022418280415428628) (lf 1843407) (lf 1843407)) (node (lf 141303956283625) (lf 1153018271562596372) (lf 141303956283625) (lf 141303956283625)))))) (node (node (node (node (node (lf 155653) (lf 141303956185305) (lf 7969840197942238478356) (lf 155653)) (node (lf 11476967587) (lf 13691297868) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 9150611980239078457396) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114554575) (lf 1022435872601735188) (lf 17114554575) (lf 17114554575))) (node (node (lf 1384601) (lf 3178765) (lf 1153040262600785952) (lf 1384601)) (node (lf 11745452195) (lf 1035953267547095140) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 126458467762266) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 1022421580158320678) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 138546787287068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 8855419053356566134862) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389500973) (lf 6789041407241773760524) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707979) (lf 3506547) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405079) (lf 113261375242286) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348821) (lf 9298276025712291807322) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 1153040261258608652) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1138823) (lf 2056411) (lf 1153024868766679062) (lf 1138823)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 138550948364346) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 140752723296278) (lf 15101272225) (lf 15101272225))) (node (node (lf 1155085) (lf 3162391) (lf 8560081975002093977638) (lf 1155085)) (node (lf 103915728511147) (lf 1026919677798285340) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 131956831289446) (lf 13893198019) (lf 13893198019)) (node (lf 108807751488355205487591464) (lf 1044959919931719728) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 83417800140907063963435012) (lf 3244369) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 1144034160575987740) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556881) (lf 1144031961552699476) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584210991) (lf 5903633720499123699724) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (node (lf 11511308765289616048152) (lf 1026916379263664174) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 9372081023002843512934) (lf 136904298930377) (lf 136904298930377)) (node (lf 9224480056518695862450) (lf 1153011674090078222) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1351813) (lf 17249067255) (lf 7674692296060883664922) (lf 1351813)) (node (lf 15503581351) (lf 1035940073407561804) (lf 15503581351) (lf 15503581351)) (node (lf 918844288368394372) (lf 136353133035596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 140754333941786) (lf 1876069) (lf 1876069))) (node (node (lf 43433863553039) (lf 3227941) (lf 7969849220534656024624) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 15435874332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1008918473160163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 1044959920737026108) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118207768879251) (lf 3473755) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286613) (lf 1135043453861691420) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1135032458745249876) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762097385646) (lf 7231844329804901122060) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12819112091) (lf 117653515763717) (lf 12819112091) (lf 12819112091)) (node (lf 105016045559987) (lf 117659824472116) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305365) (lf 1022431474018287628) (lf 6510305365) (lf 6510305365)) (node (lf 16980549813) (lf 6789077440436839301140) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 335897) (lf 1157564759124410608) (lf 7305703374689027883040) (lf 335897)) (node (lf 15637749927) (lf 138547391594580) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 15301640276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074083391570215076) (lf 1022413883442593828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473613) (lf 3309873) (lf 7969876248729490063420) (lf 3288473613)) (node (lf 105015240155279) (lf 113255335444508) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448523) (lf 8855446073854818779212) (lf 14027448523) (lf 14027448523)) (node (lf 1958091) (lf 140754334302278) (lf 1958091) (lf 1958091))) (node (node (lf 5973155865) (lf 3309929) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384979) (lf 8486529212276024311894) (lf 14564384979) (lf 14564384979)) (node (lf 141303419314353) (lf 6936804511016068513804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1564823) (lf 963865986829303854) (lf 1564823) (lf 1564823)) (node (lf 68723570860077) (lf 1008905279020630068) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389304397) (lf 1022431474152505358) (lf 8389304397) (lf 8389304397)) (node (lf 2023655) (lf 7305631310497920057364) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548871) (lf 9445854497302812360920) (lf 1153029266679037972) (lf 548871)) (node (lf 1351717) (lf 688135) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9150666023434607001652) (lf 17114325179) (lf 17114325179)) (node (lf 1761487) (lf 1022401787874983958) (lf 1761487) (lf 1761487))) (node (node (lf 1138699) (lf 3326221) (lf 7231916400593078714404) (lf 1138699)) (node (lf 12550758539) (lf 1135033558995271782) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 139652607492186) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 1022435873809694758) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 1026938369496236060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 8855446074954330406990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177933) (lf 5903624713299868942348) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550627467) (lf 3408249) (lf 12550627467) (lf 12550627467)) (node (lf 855785096216887446) (lf 123156980039726) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769429) (lf 9298185957018279116896) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007251) (lf 5682272792713718054926) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335435) (lf 141304224719037) (lf 6936696432321592819738) (lf 1335435)) (node (lf 8412526040113556504708) (lf 16644087928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 1008908577555513402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345441489) (lf 1022407285701640218) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000833945388945089052676) (lf 3293463) (lf 1153025969352065062) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 12482723868) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 136355548954736) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803303) (lf 1022424879901212728) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482931) (lf 1117015860944044060) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 1080983764853276756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735119) (lf 6493947545257412608012) (lf 8523735119) (lf 8523735119))) (node (node (lf 18143888187405) (lf 3506559) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 8265123225404600696878) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 1022395190134030348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131093) (lf 1153018271159943182) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 319495) (lf 9445881521099734106302) (lf 1153025968546758682) (lf 319495)) (node (lf 3288670247) (lf 1026933973664432206) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 117661569302606) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1022418281220735008) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9961593105863866925062) (lf 3211559) (lf 1153030368069730352) (lf 9961593105863866925062)) (node (lf 8707709976289488437388) (lf 17046683676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 1135019264605585484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 909411) (lf 1022424880303865918) (lf 909411) (lf 909411))) (node (node (lf 14429642899) (lf 3375457) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 98967589650476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369477) (lf 1144040757645852756) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 8560009903114404757516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1319063) (lf 125353386082332) (lf 1319063) (lf 1319063)) (node (lf 103916399583387) (lf 126455917625396) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107603021) (lf 140754333827084) (lf 6107603021) (lf 6107603021)) (node (lf 8121147495) (lf 6789095454835348815892) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1106053) (lf 1157563659344281824) (lf 1153018272367902752) (lf 1106053)) (node (lf 12416589993) (lf 1135024762163740677) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 16912449620) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 1022421580024102948) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436219409) (lf 3211577) (lf 7969930291925018607676) (lf 5436219409)) (node (lf 131403384938639) (lf 1026933971449659420) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 2056395) (lf 140754334384208) (lf 2056395) (lf 2056395))) (node (node (lf 14563877015) (lf 3457387) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 9150621006130030886998) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107210014896) (lf 7010609501709550452748) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 53328528777241) (lf 12080701492) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 1144013269855010868) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101288663) (lf 140754333843470) (lf 15101288663) (lf 15101288663)) (node (lf 13872496543863466164312) (lf 1153009475469443092) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 286739) (lf 9445854497302006923448) (lf 7010456384819777716246) (lf 286739)) (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 12482936890) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 1022413882503069718) (lf 1843297) (lf 1843297))) (node (node (lf 9597722763) (lf 3260687) (lf 7969840206738331500580) (lf 9597722763)) (node (lf 33538393350181) (lf 1008900880973791260) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 1022418282294476848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403111059) (lf 3260743) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1135024762163740700) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573321) (lf 9372081009808703979598) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676909) (lf 6936642381429482881036) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868939) (lf 3187075) (lf 120409073868939) (lf 120409073868939)) (node (lf 1107989974287171734) (lf 138550143057966) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 103971162662587912732344344) (lf 9372081019704308629600) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023635) (lf 6493947546356924235790) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 1153060609606975676) (lf 1153009475872096282) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 113263388508236) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214162190496) (lf 1022420479841370138) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 112711552835723) (lf 3244315) (lf 1153022671488221232) (lf 112711552835723)) (node (lf 103915728511117) (lf 1080966172666970140) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 139654620758136) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 1044959920468590648) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 98966046916740) (lf 3490135) (lf 98966046916740) (lf 98966046916740)) (node (lf 1532083) (lf 1080989262411497500) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 1026943867054456916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734831) (lf 7674539165976971395084) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214830093) (lf 229381) (lf 2214830093) (lf 2214830093)) (node (lf 1116994424494424216) (lf 9298167915131978907694) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 1022405085738827788) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 1153025967741452302) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1368199) (lf 141304358969585) (lf 6493992592248802672672) (lf 1368199)) (node (lf 3825541157) (lf 1144027563976278094) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 126457662455886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 1022424878290599968) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13892968591) (lf 3375405) (lf 1153040263674527792) (lf 13892968591)) (node (lf 34637904994319) (lf 981896874993221660) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027648652) (lf 9150548943038434689100) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 109412288176133264657432618) (lf 1022435875822960708) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797335) (lf 3391845) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740197) (lf 112161729380396) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 1144052852273938516) (lf 5704818709) (lf 5704818709)) (node (lf 132507192074417) (lf 1153011673955860492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403111055) (lf 11543814188) (lf 10403111055) (lf 10403111055)) (node (lf 9224227824150619963546) (lf 139650057355316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107537437) (lf 1022405085873045518) (lf 6107537437) (lf 6107537437)) (node (lf 7986798679) (lf 7969687075554907602964) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646727) (lf 3514795) (lf 7674692299359418548256) (lf 1646727)) (node (lf 3154485291) (lf 1135026961791287386) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 125358687682646) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 1022435873675477028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940559) (lf 3359035) (lf 8560226103384309628990) (lf 14026940559)) (node (lf 8781505959783715651726) (lf 1135020364117164060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714439) (lf 9298276018015710412876) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 140754334449752) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3375473) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 1144008871808499756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 8486511200076538052698) (lf 14430134471) (lf 14430134471)) (node (lf 9445818463007429755056) (lf 7674701295563557027852) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1297089471455658008) (lf 1135006071070359604) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 139100906021037) (lf 8412697181293080428596) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101255887) (lf 1022407285298987028) (lf 15101255887) (lf 15101255887)) (node (lf 136905775456473) (lf 1153011674492731412) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1138821) (lf 1007707) (lf 7969714098252183502870) (lf 1138821)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403045515) (lf 3227925) (lf 7674728330355460833316) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 1080959575597105180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 131956697071716) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 1022424879364341808) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3457359) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 1035947767908483100) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595473) (lf 1035945568885194836) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 33537319477275) (lf 3416479) (lf 33537319477275) (lf 33537319477275)) (node (lf 1405154423310975000) (lf 9371873826633658515502) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136904298930391) (lf 9298276031209849946212) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056371) (lf 6789122473134578204686) (lf 2056371) (lf 2056371)))) (node (node (node (lf 303109) (lf 1720444884832141422) (lf 1153018271965249562) (lf 303109)) (node (lf 15503532199) (lf 112159112200268) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115943860034904068) (lf 123158993305676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 1022431474957811738) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3277089) (lf 7674692308155511570480) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 14362001436) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448781) (lf 8412643151291691417676) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579048063176) (lf 1022425979681292348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10256777027746147745798) (lf 3277145) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824083) (lf 1117019159478976540) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1144037459110920276) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055))) (node (node (lf 4093878293) (lf 112159246352412) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665770) (lf 8855274923874838855732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569931) (lf 1022418279878557708) (lf 14698569931) (lf 14698569931)) (node (lf 16980582645) (lf 1153035863346249742) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 335879) (lf 141304224751841) (lf 6789194540624220913696) (lf 335879)) (node (lf 7046897705) (lf 125353251864660) (lf 7046897705) (lf 7046897705)) (node (lf 127008023044291) (lf 139651802185806) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 1044959918857977888) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731791) (lf 3178801) (lf 1153024871048380472) (lf 2214731791)) (node (lf 97318524510351) (lf 1080976068271767580) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551566) (lf 9298140910026889052236) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941707) (lf 1022431477910601798) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 3424615) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 119858310889516) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 8412724221582542372950) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 7010555458514021908492) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269903) (lf 11677319173) (lf 1269903) (lf 1269903)) (node (lf 33539064504365) (lf 8265069185507607035956) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510256157) (lf 1022418280012775438) (lf 6510256157) (lf 6510256157)) (node (lf 2040055) (lf 6789122476433113088020) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1646725) (lf 3227913) (lf 7674728328156437577760) (lf 1646725)) (node (lf 11745468587) (lf 1035951068658057312) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 138552827412566) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 1022413883576811558) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3522875) (lf 1153049061109858372) (lf 11879587985)) (node (lf 26941189365801) (lf 125351037141020) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412365) (lf 1135020364117213262) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 5534662810227242549260) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 8855464070661142249516) (lf 12819308695) (lf 12819308695)) (node (lf 14430036119) (lf 9298185953719744233562) (lf 14430036119) (lf 14430036119)) (node (lf 1007735) (lf 8560172032700990390284) (lf 1007735) (lf 1007735))) (node (node (lf 123156108083344) (lf 12483354682) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 9298140896832749518900) (lf 138551150198964) (lf 138551150198964)) (node (lf 2089185) (lf 1022420479438716948) (lf 2089185) (lf 2089185)) (node (lf 141303956283609) (lf 6936804515414115024916) (lf 141303956283609) (lf 141303956283609)))))) (node (node (node (node (node (lf 548869) (lf 141303956185273) (lf 8560136008302017871892) (lf 548869)) (node (lf 12013838499) (lf 13825515598) (lf 12013838499) (lf 12013838499)) (node (lf 174826577149998) (lf 8855473082258443518004) (lf 174826577149998) (lf 174826577149998)) (node (lf 1794255) (lf 1044959918052671508) (lf 1794255) (lf 1794255))) (node (node (lf 1646745) (lf 3195149) (lf 1153049058693939232) (lf 1646745)) (node (lf 12550791339) (lf 1035953267681312868) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 131956025983066) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126824) (lf 139646433132572) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192781) (lf 9298140911126400680014) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 7010402336126691033100) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404368996933625331722) (lf 3539315) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12013854871) (lf 11677630510) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882133) (lf 9372081016405773746266) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023669) (lf 1153049057351761932) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204359) (lf 2056379) (lf 1153035863883120662) (lf 1204359)) (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 139650460008506) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 140754333909014) (lf 17248821457) (lf 17248821457))) (node (node (lf 42333143965709) (lf 3211543) (lf 1153018272770555942) (lf 42333143965709)) (node (lf 97318390292621) (lf 1035926877187244060) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 136354877866086) (lf 14698537163) (lf 14698537163)) (node (lf 108807751488355205353373736) (lf 140752723509296) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 83418980732527781374738436) (lf 3260753) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 1026943867054456860) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 1008926169741606996) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735143) (lf 6789077436038792790028) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537051025421) (lf 3408255) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1116988373153251374) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930329) (lf 9298276037806919712880) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007157) (lf 1153012773601722382) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1613957) (lf 17249067247) (lf 1153024869035114522) (lf 1613957)) (node (lf 8486285992611741450374) (lf 1135019265209892940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 138552156323916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1022407286104293408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9961448974183116652550) (lf 3260709) (lf 1153025970023153712) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 16107044892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1026932871938080844) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 1130531062436134972) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1253527) (lf 3490139) (lf 1253527) (lf 1253527)) (node (lf 31339638464533) (lf 1144050653250650140) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 1080990361923141716) (lf 14698569923) (lf 14698569923)) (node (lf 1974385) (lf 7305631306099873546252) (lf 1974385) (lf 1974385))) (node (node (lf 1319067) (lf 117656804573212) (lf 1319067) (lf 1319067)) (node (lf 105016045559963) (lf 119858847760436) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305357) (lf 1022435872064864268) (lf 6510305357) (lf 6510305357)) (node (lf 16443547829) (lf 7969669061156398088212) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 598041) (lf 1157564759124410592) (lf 7674638256163890004000) (lf 598041)) (node (lf 11879653541) (lf 1008923970718318599) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489772093574) (lf 15435874388) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892455) (lf 1022418281489170468) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3424565) (lf 1153029269363392572) (lf 5435957261)) (node (lf 131403519221903) (lf 963883575726948380) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 9298167931624653324364) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059))) (node (node (lf 10268893333) (lf 3342697) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 136350985551916) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 7010591487311040937996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1564815) (lf 1035923580867362862) (lf 1564815) (lf 1564815)) (node (lf 68723570860061) (lf 1026919677798547508) (lf 68723570860061) (lf 68723570860061)) (node (lf 5704884253) (lf 1022435872199081998) (lf 5704884253) (lf 5704884253)) (node (lf 2023639) (lf 7674566191972782178324) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 155659) (lf 9445854497302812360888) (lf 1153035863748902932) (lf 155659)) (node (lf 55528894275619) (lf 1106004) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 2089175) (lf 1022405086409916438) (lf 2089175) (lf 2089175))) (node (node (lf 1006739467) (lf 3162383) (lf 1153018272636338212) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 1144052852877934716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 125359358771296) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 1044959919260631078) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914660876304) (lf 1035945568885194780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 9298167932724164952142) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698111115) (lf 3424633) (lf 14698111115) (lf 14698111115)) (node (lf 1107989974287270054) (lf 125356003328046) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426865737) (lf 8855473106447699329120) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597579) (lf 141304224653501) (lf 7674566195271317061658) (lf 1597579)) (node (lf 8412526040113757855876) (lf 16912449541) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 1135009369000935482) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 1022408385213284378) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017446539126980612) (lf 3326231) (lf 7969930279830390702118) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 102260219002908) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 138554572243056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 1022425979412856888) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 810731505810817156) (lf 3359063) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840499) (lf 1135030259721961500) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1117012562409111636) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735087) (lf 6789095450437302304780) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537319477269) (lf 3539327) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 8855419035764380090414) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1022398488668962828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8121131061) (lf 1153022669206519822) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 581639) (lf 141304359002361) (lf 1153035864151556122) (lf 581639)) (node (lf 3825541159) (lf 1026933973798649934) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 134706081112293) (lf 1022420480244023328) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11745239183) (lf 3227943) (lf 7969930285327948841008) (lf 11745239183)) (node (lf 1433647) (lf 927853678659469340) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1144026463994544204) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 1044959920871243838) (lf 909355) (lf 909355))) (node (node (lf 1761431) (lf 3490145) (lf 1761431) (lf 1761431)) (node (lf 93091568025198314593337364) (lf 8264952087519248678956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385285) (lf 1117024657037197396) (lf 5973385285) (lf 5973385285)) (node (lf 13577312605488510992432) (lf 1153009474932572172) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12819112079) (lf 126452897726492) (lf 12819112079) (lf 12819112079)) (node (lf 105015911211163) (lf 131953475846196) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389353557) (lf 1022398488803180558) (lf 8389353557) (lf 8389353557)) (node (lf 8121147479) (lf 6936669407425293664276) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1187975) (lf 3195139) (lf 7010591498306157215776) (lf 1187975)) (node (lf 15637815465) (lf 1135024762902249558) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 17046683732) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 1022424878559035428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731956877) (lf 3227961) (lf 1153035866433257532) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 1035941170838618140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448463) (lf 8855473095452583051340) (lf 14027448463) (lf 14027448463)) (node (lf 2056363) (lf 1044959922616074328) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 3506539) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759956) (lf 963864884029325356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 9298194958719975735382) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 7674692288364302270476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 53328528777233) (lf 98961684070407) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570745373) (lf 8412679166894570913844) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101288655) (lf 1022399588717477908) (lf 15101288655) (lf 15101288655)) (node (lf 13872496543863466164280) (lf 6493992585651732906004) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548883) (lf 2056315) (lf 6493974572352735019030) (lf 548883)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 117660227125306) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 1022418280549646358) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403029131) (lf 3326223) (lf 1153024869706203172) (lf 10403029131)) (node (lf 26941055082509) (lf 1080958476085461020) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 138553498501216) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243881) (lf 1022420481317765168) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 12013723795) (lf 3293511) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849681) (lf 1144031961552699420) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595529) (lf 981902372551442516) (lf 132505178595529) (lf 132505178595529)) (node (lf 16980484301) (lf 7010429357724455305228) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983751221386) (lf 3219847) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1107989973884518550) (lf 139649654702126) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048106303450790821912) (lf 9150621013826612281444) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2023603) (lf 6789095451536813932558) (lf 2023603) (lf 2023603)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609606910140) (lf 6936768489915630878746) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 17046741118) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926090784102505085681668) (lf 13690896460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130506870898262042) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 3178785) (lf 7010609521500759752752) (lf 112711552868493)) (node (lf 130304812916909) (lf 13690830876) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996941) (lf 139654889193596) (lf 5167996941) (lf 5167996941)) (node (lf 136904835899561) (lf 140752723574840) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966248267908) (lf 3178841) (lf 98966248267908) (lf 98966248267908)) (node (lf 1466531) (lf 1117018059967332380) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1035951066443415636) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194319) (lf 7969687071156861091852) (lf 16175194319) (lf 16175194319))) (node (node (lf 4093911069) (lf 1089564) (lf 4093911069) (lf 4093911069)) (node (lf 1531963) (lf 8855473078959908634670) (lf 1531963) (lf 1531963)) (node (lf 6107586635) (lf 1022407284762116108) (lf 6107586635) (lf 6107586635)) (node (lf 7852564565) (lf 1153029266276384782) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1630343) (lf 141304358969569) (lf 6789140497428692369440) (lf 1630343)) (node (lf 7046766629) (lf 119855693643860) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 131955220676686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1022425977802244128) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842263877932630150) (lf 3440941) (lf 1153049059767681072) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 1008918473160097820) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8265123241897275113548) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 1044959921273897028) (lf 1958125) (lf 1958125))) (node (node (lf 3825410071) (lf 3424613) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740181) (lf 113261241024556) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 9150566962934502342742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363537) (lf 7010510422517748121612) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819062935) (lf 11543830572) (lf 12819062935) (lf 12819062935)) (node (lf 9224218816401005428890) (lf 7600977391653600460852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353501) (lf 1022407284896333838) (lf 8389353501) (lf 8389353501)) (node (lf 17114800375) (lf 8559982885914686996500) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1187973) (lf 3383707) (lf 7969840204539308245024) (lf 1187973)) (node (lf 3959791659) (lf 1135026961925505114) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 126458199326806) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 1044959919126413348) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715085) (lf 3391803) (lf 7674737355146901635140) (lf 10805715085)) (node (lf 8781505959783715618958) (lf 117653516222492) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 9372081008709192351820) (lf 13893165199) (lf 13893165199)) (node (lf 7584194661) (lf 140753059471464) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563942553) (lf 3408241) (lf 14563942553) (lf 14563942553)) (node (lf 12819308723) (lf 9150548925446248644652) (lf 12819308723) (lf 12819308723)) (node (lf 14430134423) (lf 8855446081551400173658) (lf 14430134423) (lf 14430134423)) (node (lf 974965) (lf 7969849200743446724620) (lf 974965) (lf 974965))) (node (node (lf 1297089471455658000) (lf 1135006071204577332) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 139100905971885) (lf 8486484157588052852788) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843415) (lf 1022408384810631188) (lf 1843415) (lf 1843415)) (node (lf 136905775456441) (lf 6789194534027151147028) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1204357) (lf 1007675) (lf 8560009908611962896406) (lf 1204357)) (node (lf 125905692565667) (lf 15301927012) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 126456320278586) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401054597152) (lf 1022431474689376278) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11476885643) (lf 3277077) (lf 1153029267752779812) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 12080021532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 136354743648356) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642281) (lf 1022425978875985968) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7748434236364146507923) (lf 3490127) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328744) (lf 1080983764853276700) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085556937) (lf 1080981565829988436) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (node (lf 1405189058262892584) (lf 963865983540953134) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709622509721) (lf 9298240003512342544486) (lf 123709622509721) (lf 123709622509721)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795)))) (node (node (node (lf 565253) (lf 14093884496544902529086) (lf 6936804518712649908250) (lf 565253)) (node (lf 11745419427) (lf 981896877879017548) (lf 11745419427) (lf 11745419427)) (node (lf 112713432342723) (lf 125358016593996) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892579) (lf 1022435873004388378) (lf 1892579) (lf 1892579))) (node (node (lf 918828891447050372) (lf 3326241) (lf 7969840213335401267248) (lf 918828891447050372)) (node (lf 130303739076749) (lf 14630469660) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167947789) (lf 9298086866831360507980) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579048063144) (lf 1130512370738184252) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1252047977019793414) (lf 3342681) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1482805) (lf 1135033558256893980) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1035953265466703956) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 6789122472035066576908) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093878285) (lf 113258757996572) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550665754) (lf 112162266251316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 1022420478901846028) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 1153040261392826382) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 204817) (lf 141304224686305) (lf 6936768493214165762080) (lf 204817)) (node (lf 11342766245) (lf 125351037140999) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 14362001492) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229092) (lf 140752723378208) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473615) (lf 3211569) (lf 1153035866164822072) (lf 3288473615)) (node (lf 105015240155303) (lf 1117004865827602460) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758518798) (lf 9371927886321861476428) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941675) (lf 1022435875957178438) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 3457383) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 123156845821996) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 8486511197877514797142) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303419347153) (lf 7231916387398939181068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1564827) (lf 11678031918) (lf 1564827) (lf 1564827)) (node (lf 33539064504349) (lf 9298086853637220974644) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389402701) (lf 1022420479036063758) (lf 8389402701) (lf 8389402701)) (node (lf 17114783975) (lf 6936696429023057936404) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253521) (lf 3260681) (lf 8560172043696106668064) (lf 1253521)) (node (lf 11611234467) (lf 1080987064797626464) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 139652339056726) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 1022418281623388198) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 3309887) (lf 1153040265822011472) (lf 14027071633)) (node (lf 62125695688749) (lf 126450682986524) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1144027563506171982) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501029) (lf 5682236762817187397644) (lf 8389501029) (lf 8389501029))) (node (node (lf 32437539397651) (lf 3359091) (lf 32437539397651) (lf 32437539397651)) (node (lf 16577454265) (lf 9372080991117006307372) (lf 16577454265) (lf 16577454265)) (node (lf 135804116066455) (lf 8855473103149164445786) (lf 135804116066455) (lf 135804116066455)) (node (lf 974947) (lf 1153029266142167052) (lf 974947) (lf 974947))) (node (node (lf 1335331) (lf 927843783054671877) (lf 1335331) (lf 1335331)) (node (lf 138551150198956) (lf 8855446060660679245876) (lf 138551150198956) (lf 138551150198956)) (node (lf 14698602703) (lf 1022424877485293588) (lf 14698602703) (lf 14698602703)) (node (lf 136905641238745) (lf 7674674278363839266836) (lf 136905641238745) (lf 136905641238745)))))) (node (node (node (node (node (lf 90119) (lf 141303956054201) (lf 1153024868632461332) (lf 90119)) (node (lf 11476983971) (lf 688133) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9150620987438333214772) (lf 12819325103) (lf 12819325103)) (node (lf 2089179) (lf 140752723279892) (lf 2089179) (lf 2089179))) (node (node (lf 1646761) (lf 3244301) (lf 6789194542823244169252) (lf 1646761)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 136354072559706) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 981902372551442460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553310987325458780586000) (lf 9371927887421373104206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177957) (lf 5534689831825006821388) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550627475) (lf 3252619) (lf 12550627475) (lf 12550627475)) (node (lf 12819161239) (lf 117659421818926) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056437) (lf 5903624714399380570126) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335431) (lf 2072701) (lf 1153049058022850582) (lf 1335431)) (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 8265060181606887161914) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 1022405086678351898) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217805837) (lf 3227927) (lf 8560118003799113007142) (lf 42334217805837)) (node (lf 103915460059301) (lf 1080962874132037660) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 138553901154406) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404901) (lf 140754334122032) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 83418980840614172431630340) (lf 3342673) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1035951066443415580) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 1026940568519524436) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927759) (lf 7010438364923710062604) (lf 7449927759) (lf 7449927759))) (node (node (lf 1946378253) (lf 3441023) (lf 1946378253) (lf 1946378253)) (node (lf 12416622745) (lf 1135002771931168814) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570696) (lf 9372081028500401651824) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389599349) (lf 6936768483318561112078) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 122887) (lf 141304358887615) (lf 7674701303260138422298) (lf 122887)) (node (lf 1384489) (lf 1144026464464650316) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 139651667968076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1022408385615937568) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9961593089371192508422) (lf 3309861) (lf 1153029268558086192) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 16643981340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1035940071327039564) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 140752723607612) (lf 893003) (lf 893003))) (node (node (lf 1237139) (lf 3539291) (lf 1237139) (lf 1237139)) (node (lf 64325255864341) (lf 1144052852273938460) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698569875) (lf 1117019159478976596) (lf 14698569875) (lf 14698569875)) (node (lf 62129722695761) (lf 7674566187574735667212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805764239) (lf 123151744991239) (lf 10805764239) (lf 10805764239)) (node (lf 103916399648939) (lf 123157382692916) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402715) (lf 1044959917515800588) (lf 8389402715) (lf 8389402715)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543)))) (node (node (node (lf 598057) (lf 1157564759124345056) (lf 7969786161343779700768) (lf 598057)) (node (lf 12416524453) (lf 1026938371710943318) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 16107044948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65427989127207) (lf 1022420480512458788) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288604689) (lf 3473717) (lf 7969885255928744820796) (lf 3288604689)) (node (lf 96218744414351) (lf 981897974504865820) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448519) (lf 8486529206778466173004) (lf 14027448519) (lf 14027448519)) (node (lf 1859787) (lf 1044959922079203408) (lf 1859787) (lf 1859787))) (node (node (lf 10805780631) (lf 3359083) (lf 10805780631) (lf 10805780631)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384967) (lf 9298185951520720978006) (lf 14564384967) (lf 14564384967)) (node (lf 141303419117745) (lf 7674674273965792755724) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 855771900466610318) (lf 837768495663366196) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 33538661785629) (lf 1116991671688134708) (lf 33538661785629) (lf 33538661785629)) (node (lf 8389304349) (lf 1044959917650018318) (lf 8389304349) (lf 8389304349)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 286731) (lf 9445854497302812229816) (lf 1153040261795479572) (lf 286731)) (node (lf 55528894308389) (lf 14362386518) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 112162668904506) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089167) (lf 1022407285433204758) (lf 2089167) (lf 2089167))) (node (node (lf 1812045835) (lf 3211535) (lf 7674674287159932289060) (lf 1812045835)) (node (lf 1417261) (lf 11543085084) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 126458870415456) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498665) (lf 140752723427366) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013707411) (lf 3211591) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526761) (lf 1080981565829988380) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085573325) (lf 9150611994532729618510) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484325) (lf 6493920523659648335884) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698373275) (lf 3449251) (lf 14698373275) (lf 14698373275)) (node (lf 1107989974287270038) (lf 131953073193006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426865689) (lf 9298194964217533874272) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056439) (lf 7674521152677973508110) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 1153060609606975724) (lf 7969714100451206758426) (lf 1335443)) (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 9298167921729048674362) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441441) (lf 1022413882771505178) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 81000834017453136398098436) (lf 3162395) (lf 6936804530807277813808) (lf 81000834017453136398098436)) (node (lf 97318390243469) (lf 1008908577555300380) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 139654083887216) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1022431476971077688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83572884127876) (lf 3424599) (lf 83572884127876) (lf 83572884127876)) (node (lf 12148170915) (lf 1144037459110920220) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1135026961187029076) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449731119) (lf 6936669403027247153164) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214830101) (lf 98959536390151) (lf 2214830101) (lf 2214830101)) (node (lf 136901614280873) (lf 8486511175887282241582) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843141784) (lf 1022399588180606988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389566565) (lf 7969840194643703595022) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1171591) (lf 141304359002353) (lf 1153040262198132762) (lf 1171591)) (node (lf 7046766631) (lf 1035941172919189582) (lf 7046766631) (lf 7046766631)) (node (lf 47834058006599) (lf 123159127523406) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132901) (lf 1130506871300915232) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13892722831) (lf 3260711) (lf 8560226095687728234544) (lf 13892722831)) (node (lf 34637904994343) (lf 112155823800348) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062963875027697804) (lf 8043744298613848326220) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811051) (lf 1022425980218163268) (lf 811051) (lf 811051))) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 102266124582956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385237) (lf 1135043453861691476) (lf 5973385237) (lf 5973385237)) (node (lf 13577312605488510795824) (lf 6493992581253686394892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1319055) (lf 136348502523932) (lf 1319055) (lf 1319055)) (node (lf 9224227824150620029098) (lf 136351522422836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107602973) (lf 1022399588314824718) (lf 6107602973) (lf 6107602973)) (node (lf 8523800679) (lf 7231817312605183361044) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1253511) (lf 3326211) (lf 7969822190140798730272) (lf 1253511)) (node (lf 15637881001) (lf 1026940570734198874) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 119861129461846) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 1022425978070679588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3277113) (lf 1153040264479834172) (lf 10805715087)) (node (lf 8781505959783715651750) (lf 1080977167783411740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 9150621000632472748108) (lf 131405666967695) (lf 131405666967695)) (node (lf 1663147) (lf 140751984681048) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 3539307) (lf 12416393365) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 981879282807242796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 9372081014206750490710) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107209818288) (lf 1153024868095590412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1297054836503805968) (lf 1026919677798285319) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 103916399665325) (lf 9150548929844295155764) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603739) (lf 1022401787740766228) (lf 17114603739) (lf 17114603739)) (node (lf 13872496543863466033208) (lf 7231862348601457147924) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 548899) (lf 1024123) (lf 6789122477532624715798) (lf 548899)) (node (lf 88255274414891845003001860) (lf 15033171975) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 119859250413626) (lf 2089151) (lf 2089151)) (node (lf 6510288929) (lf 1022420479572934678) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476770955) (lf 3178773) (lf 7969849213937586257956) (lf 11476770955)) (node (lf 33538393350157) (lf 11677319196) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 139653010145376) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 1130506872374657072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833321) (lf 1008926169741606940) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353743) (lf 1008923970718318676) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484269) (lf 7231790286609372577804) (lf 16980484269) (lf 16980484269))) (node (node (lf 18143888236565) (lf 3375485) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 8855355985369596788782) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 9298194966416557129828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056419) (lf 7969687072256372719630) (lf 2056419) (lf 2056419)))) (node (node (node (lf 106501) (lf 1139548161054703804) (lf 7010555466210603302938) (lf 106501)) (node (lf 10847144907794660253702) (lf 17046683655) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 1022424877887946778) (lf 827491) (lf 827491))) (node (node (lf 774698310208405636) (lf 3211553) (lf 7231970450385677025328) (lf 774698310208405636)) (node (lf 130304007577741) (lf 13825064988) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448837) (lf 927853679062138956) (lf 5436448837) (lf 5436448837)) (node (lf 136905372803273) (lf 140754334187576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3211609) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1135032458745249820) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 8559982881516640485388) (lf 16175194287) (lf 16175194287))) (node (node (lf 33537050976269) (lf 229383) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638710399003) (lf 9372080992216517935150) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107521051) (lf 1022408384273760268) (lf 6107521051) (lf 6107521051)) (node (lf 7852564533) (lf 1153030365788028942) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 139271) (lf 141304358904033) (lf 7674593220167616217120) (lf 139271)) (node (lf 3825606697) (lf 123151745449991) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 136353267253326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134706081079461) (lf 1022431475360464928) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1187857) (lf 3457325) (lf 7674692312553558081592) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1026932871938015260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 8412697194487219961932) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941731) (lf 140752723673156) (lf 1941731) (lf 1941731))) (node (node (lf 5972893719) (lf 3457381) (lf 5972893719) (lf 5972893719)) (node (lf 103915996995749) (lf 11543412780) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 9298140915524447191126) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 6789194529629104635916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269911) (lf 1080958476085460999) (lf 1269911) (lf 1269911)) (node (lf 9224227823600260169882) (lf 8043699249423435006004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510256205) (lf 1022408384407977998) (lf 6510256205) (lf 6510256205)) (node (lf 16712130791) (lf 1153006176934510612) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1253509) (lf 3178761) (lf 8560136014899087638560) (lf 1253509)) (node (lf 3959808043) (lf 1026943869269082208) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 131955757547606) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 140752723410980) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456909) (lf 3440955) (lf 1153035866970128452) (lf 11879456909)) (node (lf 8781505959233624260750) (lf 119852807913500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 981897974504915022) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389533805) (lf 140754334580840) (lf 8389533805) (lf 8389533805))) (node (node (lf 14564139161) (lf 3441009) (lf 14564139161) (lf 14564139161)) (node (lf 12416606375) (lf 8855446056262632734764) (lf 12416606375) (lf 12416606375)) (node (lf 118211661586583) (lf 9298167939321234718810) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 1153025967607234572) (lf 958547) (lf 958547))) (node (node (lf 1297089471455625232) (lf 1144013270325116980) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 103916332548268) (lf 8855419039062914973748) (lf 103916332548268) (lf 103916332548268)) (node (lf 17114603727) (lf 1022413882368851988) (lf 17114603727) (lf 17114603727)) (node (lf 136905775325369) (lf 6936768486617095995412) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1335429) (lf 2072827) (lf 6936768487716607623190) (lf 1335429)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 131953878499386) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1022435872735952918) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624369291) (lf 3293461) (lf 6789194543922755797030) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 98961684070428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 138553766936676) (lf 14698520779) (lf 14698520779)) (node (lf 108807456308923179341512744) (lf 1022431476434206768) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1220629) (lf 3178833) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 1117012562409111580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 1117010363385823316) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523751535) (lf 8559955859918876213260) (lf 8523751535) (lf 8523751535))) (node (node (lf 15944730714125) (lf 3473789) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308765289616048152) (lf 981880382318870574) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 9298276032309361573990) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859763) (lf 7969714093854136991758) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1155205) (lf 1720444884832075838) (lf 7010591495007622332442) (lf 1155205)) (node (lf 127005338427555) (lf 1008918475643289676) (lf 127005338427555) (lf 127005338427555)) (node (lf 125907840311491) (lf 126457528238156) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 1044959918455324698) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401540) (lf 3178789) (lf 8560136023695180660784) (lf 918828891648401540)) (node (lf 130304812884109) (lf 15033171996) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 963882476215369804) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 1022431477239513148) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047976952643590) (lf 3391835) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 31339638579237) (lf 1117024657037197340) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1080989262411497556) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 6936696424625011425292) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805797015) (lf 5637373959) (lf 10805797015) (lf 10805797015)) (node (lf 94905178124558541550600218) (lf 113261777895476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14698504347) (lf 1022424876948422668) (lf 14698504347) (lf 14698504347)) (node (lf 16712114357) (lf 1153049057485979662) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 335889) (lf 141303956250849) (lf 7010555469509138186272) (lf 335889)) (node (lf 11879653543) (lf 126452897726548) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 14630469716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8707908163813707907236) (lf 140754333990944) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957263) (lf 3244337) (lf 7969849227131725791292) (lf 5435957263)) (node (lf 97318524477583) (lf 1135019264605519900) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 8412724216084984234060) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958115) (lf 1044959921408114758) (lf 1958115) (lf 1958115))) (node (node (lf 3825475609) (lf 3211625) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 125355869110316) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 9298167937122211463254) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057660081) (lf 7969786150348663422988) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819030159) (lf 11677319175) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860085) (lf 963869282075836468) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510190621) (lf 1022424877082640398) (lf 6510190621) (lf 6510190621)) (node (lf 2089207) (lf 7010483405318030360596) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1384593) (lf 3293449) (lf 8560226086891635212320) (lf 1384593)) (node (lf 12550774955) (lf 1117015860944044039) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 123159932829786) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 1022420480646676518) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14027202705) (lf 3350935) (lf 1153049062452035672) (lf 14027202705)) (node (lf 62125695672361) (lf 131948912214044) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 8412679181188222074958) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315693645) (lf 5903597691702104670220) (lf 7315693645) (lf 7315693645))) (node (node (lf 32437539397643) (lf 3391859) (lf 32437539397643) (lf 32437539397643)) (node (lf 12416508055) (lf 102266258800686) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 9298194960918998990938) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974899) (lf 7969930265536739541004) (lf 974899) (lf 974899))) (node (node (lf 2617548835) (lf 1135009369739460666) (lf 2617548835) (lf 2617548835)) (node (lf 138551150149804) (lf 9298167918430513791028) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114554583) (lf 1022425976996937748) (lf 17114554583) (lf 17114554583)) (node (lf 136905641238713) (lf 7231970434992514236436) (lf 136905641238713) (lf 136905641238713)))))))
set_option maxRecDepth 524288 in
private def p40239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac35b86b9101e486464f88230dc234cc90d876f1dd648dc2cd8a70a46f290437586e1246e02248af804f150a29a477184f708a2293291bc0f71b963bac41186eb099e12ec66b85cd198948ce30c8eeaa4371adc35c8a6f9046486c41185cd0bb248cc5374d338f0e1e3c460880d0d6e203c90c8c9f104601dc2d285a102e238246998d710a22112c76c85532437486c2e38d269ae3208c41086109a67208c7758a718c3235c42e68d3294df29c45378088a46b453c43c5233904614942948cdf0ba235c2460d219193e1b84460876f2466208c91a85c7243548d64118d26a467208c2f392318b9a2c62917c59910fb01a443e893aa44f0d741fd521b9a4e34cc2e8852119892306412921b243223043b28a410d6e1bac91384cf089548ae915887aa45b24e4915c987124548a618c8088a44f372c77586eb099a3b6425c8c3c94833bac3758045007e133476c8dcb09722902460d2190f1e1b843c387450fce1dac3b4880b04d603fc24681771dee489414782b3055a372c73c803704aa489c352895f132a230410a81ff1d22286c8b5522788e211dc7718ed900aa01140445225904a0ff2461c987118548663cb86e1104a1e1c35892190ed6197415683f8a44703cc044522193522574903521f82ee02228d6c72d0fa246b290ec5110c21486e15983fca4331e5c3c787bf0d6220341ad865ca42f0c4c90ac73705e523ee1df88fb0b7147a690485c10de2151c2a2828104fa00d2480c8210e7e47a247dc8fb1202251a909c8210fba1ce4425492f931e24ba48ec94f1239484607f8088a41f240447d495d92f6257241ec9a111e61dfe40c883d0efe0eea906c087064946d631c91b4a4171f3c392883aa4131b9c3ce85c0a40f114433552058d7a480e13583b2a3b7122c0445107904a44141ea910706720cec8ed52018e1221a2457c993115d47fe45d91fd90fa01a2882c8250dde0a241459104a3f722e4476c98711d923c64a488f0a3f319e436051f78e3e20ea8fac7370edd26664b586d290e321c44cc51f389fa1d3a43ac875132e20a28f8c2850de147be8ec86f0929b09fc2d5483f903220fa22ec45d220521ce439894ca227209488951cf8516062c8d7c409239d16ae4128333235d157e2c1855e8b4f2094199840907a10c862d380850b550c76190807f0639129e3f2814d0729128e25384a3006947b640c87cf0e4a20f2337c6390cdd47ae427884aa3d3103c42551e7882a212a8f2c26304ba19728f1c63d0c820912886d10d1075259e43a89670da5478636989971346259a8efc70d22ee0b0c1898244928b21cc4a251dd933624fa8edc4ab095200d28ecc4a1093a00d2298c531127d475e1f9871705854756344866ca3a746ec4d351d18c7e190401a51cf904a0ccc1eb51cd8fa220ea8e5c715106947268848972a38f1c648b751c5903220f28e1c63b0f821c3c32e51c181a60a1420682f2a37f1f940a6838ea37b469c4d051bb931e256a8dcc27705ad46de13982fd05ad25a64b486d2a36b114433751b392ba25ec49851b181ee0c8a8d1c84123460b5a8d7c409079d46b640d827708060604898d131108146ae29c855c9077206441d51a982ee0eca8d3c9a3132d46964bd88d8a34723644bd89a8a3430e8403488ef10fb25c443e519f866e1e8c08b838ea33b107c23042e180a619cc170824486e7010c12e820104510da61b4878d06e5466e07d81fa816f00fc15980b6a33322648cbc995116d465607081eea327044408787a2a3230cb41e7518f8e6e02fc05b870b01320a1c378518d86560e3a8c5c0410f7e04d2881c7e3220546262b185690f4541c6838905b04b641a2838c25704b241c28c3c04102de022233dc63d0cf61bc28c2c201044d460e1b683690f7e1f1413486c0a3030154212849b08bd45fe029827b04fa09128bec63b0c7e11128bbc25f04ba0b0a83fd17720fa11cc83f517b9caa11b472b517989e2109422f517788f611dc83d5175a2e245cc232846309ce107c264517388fe1204264517189e244028b7c82504fe1bc28b6c03f057a131405d516b80a60984044412d821a04b28b4c2570735459e2df86f0a2cb04340b7812ca2c709ec38c8579893e1bc22b9c5790ae61e8a8b0c48109ce14ca8afc055090a0222842d0850e9242028aec2b30649456e15c9152a2b304341af812ca2af454c05c87190585455624788050ec21b0a8a9c03f016d454646e914f932a23028a6c3b10d622f228a5c0f501f63d5a486c9931219147628e8088a29303dc05c5147903e1c3c3e08830a28b123c04451439302263c47b5141821604ca89fd117108144f603e85a8a27714e42c1855ca27306240c68034a26f268c479513583a60e52298c871134914ae29580810a6144ce40c84030e5a09dc41f9131a22e0efa888c6370f6e1c04888512f865a0dc2896c63b0cb544ae4538987112144a63f287a2a24f208c24f85c0a24b207c38a849f106e1e2c2e0512386661e8a890d1091295447e21f8034a23b0884044511b8f661c0c1f48828a233209419983cea22f269447ac99b11e9445619483baa2270ccc14283cea2230844325510f89161b0a886c6d3134a25a64cd8968a217107c23f87bd088d44264d189a0a20f17043d083d4a20b17042a285470069440e31e873d04861a12880c42508cd1af603e808306491aee35d80870d79) (ReplayFast.packedGroup 6 0x1a0232dc63b0cb522f64ad898f1231196e3de86b10cb5146e28d803f008a1bac2688823118222f453985cb14c522f641185e3117924e64bd89569183291451e85cd117b28ec2e88a54911b011c4c9888d018d21ee4c3887b00d1210649381f111fe22f240ac50b245601a228dd1490f0e1e3c8a689d50d721b8428d876f11822104524924b0d561a1c32188150f361d147758e5f127220246e580890b4205ac0b88e0924663b8c2369245007238940248eb702be3bac07486e10ede3bcc14783131db207f49248e7904a60d140349235042549263cd878f06e60e42922c7af0dfa18dc1b7836d04160f64324882912aa263c4ce4ef3904a3bca919c79b104a1e1c23180331db20c4c113836f1de70fe47488ec89db31e6c3c782450721372e75b815f1dd603a407b80f11b9637ac0468047018e22344c988b5246607da49cceeb0f0e1e3c9258e5f01d21f9c4078ef308f2058430d850b1246247c4c38993127222342cc85970aae49142318031083e3b642a88e0902de04ba922cee3009a15647128169011203dc0788dcb1bd6023406351498f0e1e3c8a689d50d721b8428d876f1492492c35587450fce13547758e5f01d249344078ef302c2186c8a48465249203c492251499dd63bcc23c84d50f321e3c2ab85971272261c491850d229249242bf80f102d202228a4c4af08c246740168ed9097245246e5524da49a168404480f10ace4922926c4d510462084232924901e202242d2861085bb0b74122524b949a29044075247926a228e4c988a2a46f25744a14a4182e62902524c6e10dd6013c02a84f7246e20249239249149125fe4cd897f0f0549267758ee309ae37aa524c79900a201543c7857f14923bcc2ac8ee2a48f014471249fb89ae1564524451b918227548a689fb0a353a467488b4f07be2d2a748c3e307d22ee228dc78f0f0e146c40787650d723a44922c3ad0111490e0f88a5194a2229a748cef31d4e1e643c786ed0dc20144027805300aa38946f58e9105e23b8c2bf82d10ab2278a920d23f024a24de49b8899932a22624fdd14d1182275428d80f901fa14a429289faa47f11d42cc49fb8c863bcc72f89fb1b9548f676288789ae322e40fc49fb88963b642a684bd0c2e330a28dc7650c861f9c40489fb01ae03f4294851b0a4a35c4225923d0ace3b8a91ec04d1d6e3a9c76c8e5f04ae00f4235923982be4682910c5c7247127ee40487650d7227ec91b922093f7190c3f389fb08963adc7538ed9246e095c01e8089029e05d40b581711cbe38947048105035e154c0928899132a23ac1d0523b9a4a178c66a52398ba2173466149fb8a2227ec91bc05300a21e3c3cd8390a43b041409d49fb9046208404485a10c2121064ea86b9229a208c410879b0f1e1b843c389fb0ede210440789eb244248e404485a1243a48da91cc525246f208c4ff519791da237a442d197110948862d28a758a520222420c6e113f61dbc4ea86b9229a1bb4420840114ea0eb404480f305e620844128c23151b32d42018b9294eb10043cd878f14db014402983949083275435586b91182453453683ad108129b637089fb0ede208c294852513ff32244facc950b8a3112420c8090c6e208c41088150f321e3c412808922be014453a8a8d13fe2a2c2bf87250f9e29b429e83a9108227d44d3832924371edc90cc98f13021e0a8d9c987127144fe45a8ebd93262232734c1f1127229464c388b893f72754460914d0f1e1e1c4fd880f075a1ae43c78787101e0ea45288a31011129463218825063208b4611882507f22d9c5e883db042239a24fdc9fb14a23af277bc7d30aba46cc3354ebd9042208c6c28d530b86364a528d14d13aa1ae441089fb151a1d942d280891aa603dc41088231b0a1bac26785cb19e927ee4ea88090eca1aac35c86871182190c31b914d0dd61d1475e86130b4a166c63d8ef70fa2205437586e1009e014c02a8a8b13f613dc39288412442294277bca4d0112035c07b80f1099e112c7758e5f1b9637ac76c8037097602340d984730a1a02ac490c9211d8b26544424ebd992a275440487650d7245343cd878f13d629349198e5e9d03078c1c84a6f829a0e42526c175148303ec04449fb8f361e3c200838c93d70144029839093ab23048a687970f1e1b843c3876b0ed22034526826b01fe27544fd808922d6015434089eb151527564ea89fb8086011477b8e790c8a3b624eac0ff0f0e1e3c4068a4d13a927ae77b8e910cd23b8a4eac6e10f2e1e3c8b5868104d6022402a882513f628844f5831313aa0f8c74083a907f127ae4108a390f9e1c9441289fb102a27842018277075227ac1ef8329227e0eea460d14d0f2e1e3c37088250f0e23045208a6f0d621dac3b4865b101a197413580ff008a02248b580550d0228c44fd8a211d020f8c1ef89d5044627aa740cec51d0219a475e514d8f1e1b843c386b70ed234ce246880a94e303f40444a6f91823b245378825183529be64f83e515812906460879b0f1e20943c38a4d0d623b24520880f1d6e05c41b68e0906862f22520c6b1193e1ac45204a4d8f1e1e1c4058177101929068a683df183523063c787871182203c5388a4102ea397a520ca710f0e1e3c460880d0d6e1ae490c8c9f1cbe29bc37586e10ede3bac52080fb0112457c0278ee309ee37ac26b8a4c94e31e1c3c788c1101a)) (q (ReplayFast.packedGroup 6 0x21fc034487790f201a2437c87700d10066437801890db21b400c513188061cb440c818104ee44c28eac71d0c72475249fc99b127e16e21ddc81d07750ef640e83bc878320741e045b9903616e2324c6370c91192e31b864a999718fc665451b9042146a51dc8211475230631e88c093431c2c4d0521784f6485a170c25f05c102de07b80b6a3cb18ec8f2519d80aa46728ebc27f23ad47063a091c0a397207c8e5524d8e5647328c8c825232145c602a9170a2f301548bc518584ba46128b2c04122c904b6020812ca2db03e48b6515584de4552925c09522b50916029824488c70154231446780aa119a230c05508c1117e02a845e88cb0154232510180aa4402425c8211095089e021822687af20941eb45c190461702419c81f106502f601f80bc817300fc05c42098c820822215c63f085504ce0208132825f010409740d5809e0352342c63d0d0945060209140817700fc05d40bf807e02fa098c0410261492602081348cbb18ec32e46618c761982341c63d0d051a0631e86808cff18f433f422580860892116c043045908a602182288457010c1154445808a1112221c045088511260228448888f0114223444b808a112a1e7c825079d0f4641283d087a720941e943d5904a0f5288dc8172235197e31d865e8cc718ec3314837903e20da41ac81f106920c640f8830905f207c4174f7180863dc232dc7070cb53bae3868eeaa413208c90451e380a6478a8bec04522f9442e022910a9ea70a5c1498f52972732b45c982fd16cd4906231863f084e1e8a91ec7a3023a45ba91ac6e905160a24919c7a3245715042a18034a34f41e4876861b21dd45be374916e8ccf057401e8666a2df1b9c05091d09d033a041c644ad885212b40148548a29b1c9433651498f121e444055143809e014c17851158e02084414d50ab8c821ba411482c49f673ecc16890aa9f9f0eb47e75099a07606647b04fe182ea07ea665c483091210aa4eac9d515be332c2e78cda9fbf05ac0b4880e9f9f0eac0444f7180e2009c1144f419e8206e47ef4ef3838a18ca4eac9d50bca174c69749d59606172c59049a18e6a14443b749818fb60eb40a2838e92d744244a8495784ee100c396883d902e20f248dc9a3134247b243ac7af0dfa20a640b882885af18f416b4021804221d228dc7d514751386270867a804300847758a2f008a196c021833d1436274c1f482110a364522473c8e711af25ec46b48f3a12a401c1a290da8a370084142833d1dd6146c8a14021804228bc373803f008a134450185e3141123560cf8e268043008443acdcb13d112c613b911485af1aac3eb88c08043011432d84b10042286c51786fd0f66205c4ee89f9080621d2010c2d7145e011432d851b0042286c4e9821107d20cf402183ff212912c628d82d70fb628d40e88a3a80d70a8c378402186661f6c03b8075003601ac00f802100f209fc204914d07ae09140fd86ab0e62063c3b4916f0a42145c25642d7808a196c16b8a1a87f33fac7a6819f20650b5e3ed8a2f067a01d403c851b05ae0c6c47984b107f2010c4e983e904224252258c07500f20c6c37e86370f660cf419984b1146a274c1f4821113ba287c39682730f9e246c2008ef30dca1dac343864912a225544d1898f12b2235433682cf0535246e0218409213123de39a85170edd23ce35584b58e621daa258c40b14750b5e517851b05ae12d425888f313ba100c4fc48f38dfa18dc3d98817007e01144ee89f90e5a0f7c13b8329077623cc47c89a312f625444b588f70c9512c628d87db0962105c51a44b5866609fc20483d7123626d2258ca3b14690b5e51786fd0c6e1f6c40b803f008a146c16b8a3b146a2774396895713f20f7c13b832908060eec47c897b12d61b4c24984d1140612d42588f7092af09fc4da833307ae246e0c785d5142120f641491a710791ca64bd891a85af0b5c3558a1f05ae1a1c2008a2f0dfa18dc3d98817007e01144ee8729130227e41ef82770652255c1dd4981807e010c13f82c50eca26d401f80450bd2134c50148138b6a3cfc0cf902a8b6b065c0d58f2e85af1f6c517807700f60b5c2da8a1f0e6219fc460876906f2204c5048433140614842b385a88b6b100437e87b3102e277450485b513f221d61ef827706520eec43a88f28b6b00fc021827f05920f144da81211f9d0b5e2008a2f0dfa18dc3d98817007e011416b85b513f227741ef827706520eec394895791e623e44d1897b12a225ac32388f78da612c424988d989a2280a333c551248116d601f804304fe0b241e289b51fc201044ab8fe903323f5216bc9d505f2100451786fd0c6e1ecc40b803f008a48ac4fc89dd07be09dc19483bb0e5223e447b897b131e23644b5898105ae1b4c333849309a21e0c50185b50bba12545088a150bda2812915c645007e010c13f82c9078a26d47e78fe1824228227e7c041008a255c7f081991f9d4536199827f072a06fc1eb514987f242528a1c333080e3bce1ff83ce9dd700fc021831304f60b12771c29b12aa263c46a4dcb8f7e372a76cc6e50edd3ade1fd82c89cf3450c3c14dcb8082010c19583a906dd29ce1088e6694c709247464a55a47a01a2524c2db05c60f5a522c069247a02ba51ec07500f20c6a51dc7331095275601f80430ed6256e37282c492af010401f80451e3e191478b48c18e62) (q (ReplayFast.packedGroup 6 0x21ea9b4c32b26394d9e3f1873d04861a029b2c7170f8620da9b1c4bf098a1bc21c9c253007601240aa91fc87170e4c3ca838aa6c30574082935f8ab204ea9aec4e901a94d6e08c8095079206529acc5a90a1e117a9abc1190f454d560828124a6a70cac3d14205840a08a29a8c269005e464c1b3934f8ca608a29a6c123001a02a29a5c10d025d4d261c287a2a5a34b4409253478caa111a9a2c4e70af6117a9a1c4610d4e14ca9a0c09501714cfe46488bea67b225c4648234a677228c09d5339811a031c055888f9d8a223a99bc7130de20aa432e5335992e311c2ee8cb4a667048c96f813aa6630d14091889d11122314055800f042d454619b8034861b0184033821922a20c32984d309112122ce08481850276229c459532f8ace117a996c651088d4cae45788828eff442489b877ea6531e7c3c8839091f32074993896f11f226a43bf53278efa1e04992d1c52647445c1dd532184ca08a298fc267044d4c763ed838ca637054c98681091122229c09d51db808a476a98cd1fd00d222a448b813b002a114a6b9c655089534a66b98d350b8e34a26b9c5d90b9a35ca494c92913154c5e4aa87ec9cf339e4258531591022622989c10902714c4606e80db20c94c3e0b7835d07654c3604880c6a61703a406f8f98a613229c09c4fef807200f401d8feea60f1f8c342530588f23b9a981c1ff04694c062a78124a5ff21e44a486a4a5fb160c2c48c68a2af11fc8ab52fba4b24be64aa89a6a5ef07fc10952f5855e089a979c3e115394bc697883db07ba2a3a978cb4f07ce2aaa977c3eb151d4bb6022803f09994bae412832d0f7e0f5437487a2a5d320941999128a5cf05c492452e58f1a0f52971c333259945d68ba82f2a5c303d405f52df9132229296ec73b0de14b6e07680bea5b31cb48e252d78f860fc419688310dba0f521a6c12106994b56199838ea5a709548fe52d191122272967c07d06454b36203828507ad4b2e923859497631cb45d852c98e2e0fcc41852b58fb64ad2963c24307294b1649080aca3d70ea48f552c38fbe102c42552b58f7e4ad2960c7db25694afe03e812e94931cb452452bd84221edc32451eb865647aa95dc7c310614ae61cb838e930f1f7c39fc73f130d4ade19a8244a56b0ea440752b386560ea41b552b184f60b1a957c27b05e54ab63e287a2a55709ec3784b7b8dfa1c0c5bd52a9865a48d48c852a787921e8a952c4a30de148763e2921c8fc31f843d152a38f8a44b2950c09300692ed63968bb4a53f088c32e529d865a0f428ffd1ff03dd4a6e43d8890a533021c94bc0830b61157e29c855e98631bbc1634c0d81ea13325ddcbbb181a0f746184bbb87d60f945dd52958d0e1972949d19706194a4603e8534a51f0cb41b642bb85761bc2935c53924d54a363898662a5171c44223528987e220da943c7410de14a1613f83cea5070cb43d1528184fe464293fc09722a549f610d82c2a4f7108c22152798d0e113433f51bda37a20a293bc73d0cfd49d607982f2a4e7107c22f52718e721f7424184910cfd49be4878905086d49b621a88ff00d149ae2c2855ca4d31c3c3e0882ea4cf120c242880aa4cb264c3f5926392b22622220c711088244b2930c97f1349497e1cb836aa4bb05dc2d8525b84de1afa92cc7a90d161fb292bc87911a208c292ac8e310f1494e127887aa4a305bc098524f850a0f3a922c87911c60c2a8aec6ff22b94876111836aa40f21b444751eb8f7e0db28f4c13b114621ba8f3c715105d477e132822ca36f09b435f51a38f56162c3f5518f90f2238c186517581de02228aec4330c8d456613686c292332464497855ca2af107c231514d8b0a1faa522c037148942ae40b92449def208c8f448fb903a23ea524c8192345290631d90aa934718e477b499b80a6477a4ccc03f231d265601f915693271f4c903498f80aa45d24c6c6392299261e41091e6930b209452445b5835a16d2258c81d0961260e024921c85bb014c16e497d84d629024bdc723236d25e641091ea826b00fc09a497182de45624b0c0f722b90efe40e83be8c8f18dc32341238072048a335c6390cd5085601d8214842f00ec10b42138076084a21bc03d086d10d601e8434887300f421c40ad806e02b2054c037015102ae01b80aa815f00dc057413b809204ea09fc049027d04f6024813c8273012409c41278072049a062c0470189031e02380c68197011c06540c9808e0322119c04b046508d602582348463012c1184129807204a221dc03d0875086601d8218846f012c11b41258072049222ac04d08a9115e026845688a70134229466d8c7219b2494c99b1251254e4cd89529103268c440495993462562496c9a3125924264b88908919f25c446748c592e22312444c971111123864b888e0912725c4449492592e22492489c9711225253e4c38960920f261c48348cd930e2332453c987114d226e4c3889a9223261c4884933929e24ca4b7c97b133125964bd897892ab263c4c648e5931e2392495c98f1255242e4c7895491ff23fc485496391fe259249ec8ff1279249e47f8926922f23fc48b49499292258a47ec94911f9238e4a488e291a3252446848c79292231a436c99510d924164ca89049163265445848c9932623223c1c9850f0525b64c18782910325f43c146d392de1b4a43fc96d0da501a6440806890f3) (ReplayFast.packedGroup 6 0x2f1c55f86e70c7618f40be86bf091e122c264817f98761794630417d8c7a323c31d8c8d142e284c36f86e90c6a091c131817d0802100c1778b8a82fb1a2437a87250f9e1edc194881923da26a44d389a51272259490c88f50c8e19243a5874d083a12c41de820d01d60c0c0bf817d10da2372a1dd43b1f7a2014a1f4a7da3f229f251fc63b0c7a01ec03c803f0d7e28faa1fc7910f1229e44088fad249250f60d781b31b5929f63c887891f4629f2a1dce5b1b663eb40d381b91c4e04b46f84a7d94fa07ec7d68810a873071c1c7543784c64ca2a1ac63b0c7e50ce2448446a86339943228eaa94fb3e8c7f04a7994f236cc0ce81af1b6250746d64a798366069c0dc8e27283a37c253bcb270d122ca251fc6e70c7618f40228a7914ee29f42688689147e371c25e8ed4a3f347e40b9807503f550be0ce81af1c7a45947014fbd833a3ef292ad255060550b607c852ca8571e249a4c717105d34ce3c88789091e34ca933c7910f12499a965c18d03124742960c26704514a7e7258e45068a37c28fccfa326fd3efe189876a9f7b38fc0d781b31c0a371c7dbc10d1f6b02548e84fad8c7618f404280830d7d3e8e03f80fb01ea29027d0c07f03f53e4664b8c930f121c5c426882e9f1303fc2994deb8f8220da543c71f0f92471253fc7c5253d295e2428a5694cb0ecc3f38a61a59604ea02cc04900b23e4243ec87d0b2527c636a86dd05e527b6237841b0aa2115c2ca891312750e16389912c80b3012c7d2804d1f6e01641bf8fad070a1efc3e285771f7a27c4242847f1f7e27b47da49f18f8a1efc0258fa5009a3edc4f78fb514ae3efc4f6c7e913e229847d1855106ce3e222bbc16b0ade120c2d6438580963e941bf8fad00b201347db91411f1215dc7de816b0ade120c2d6910b0f7a1ff47da8373070a3efa2bbd1411f12012c7d2837f1f5a01640268fb713da15447da847f0aed27b60258fa513da0d147d183730ca61ef47df87e914c115de8a08f8900b201347db910b083e27bc32885771f7d295e13191f893e31fa43228a8693df107c223457d921224ea2bbc05900963e941bf8fad0fd229844f88551068a3ed47d18659088d0e167d183450c8a27ba02cc04b1f4a01347db8deb00b205ac2b784830b5a01441c4838506fe203433c924080b301640e58fa080b3012c7d2804d1f6e37ac6f480590aee15f49a4405b916e226409140599f7a50ac0258fa5009a3edc02b805900b6295c53286791f7e0dfc7d687e9074223b445c81f694cb012c7d2804d1f6e37ac6f48389070a1e8c21385f908cd295e7de804b1f4a01347db8a6514ae161453f942d22ae3ed42a88f8925824502a16c6790cfa202aa15c04b1f4a01347db8deb1bd2186c7dd848109ce4d142bd8465084e19f49a4542984020892a13c0f722a5509619987e3071d508e19c8289079d508633182692259507e38c82c8a83b05c409653db8f524f6aa0dc0f701fe1332606c0fd1819506607a84ce8ebf1d7c3ab86f0a82f03ec7f053cfa79e2622964c7bb2591505638483f12575504e4a289ab24991dce8de883a8ee31dcc36a8770a8231c2c2908768932718e44c952c3909e4b0aa07c733258550363d085bd220a0f5a932c7210c721a44932540b933e25943a554098b7a441aa03c87b1ae150163ed9122a8071a5c3f55401812a0f4a891c82522454ffe4278830a7b34f6432453fd86561f941c753fb831e169a9fcd3d90fd54fde3f592630cd54fd6198919306e11b368e286cd07754fce3f693f192aa25da9f7c6a70e621da29f6c26904594fae42e91e6a7d3114492689a90e5213629f3c8210fbe4d4a9f2c71f0df214143a553e384ea0eea9f0c68705f21d329efc7e30f45497e4d489a71272255432487ed0416497a9e9d3d3135125d6196912f06d605bc097495392a625d298bd317134d4f7634b864927b21fb29edc6970c8d4f664a9898aa7af1c4426484d1225a03e435a86b301114f5616582c704360a0401a53d392ca1d329e8c7db075246329e7d10910754f363d983df10514f2e0b885a8a53f1c4c94f52a9904a4aa28e4d1c90e954f2635c802101114f1e08a811727894d669ac8442a78b1ff43f987a2a673069c99c53c385aa08c29e0c0db03dd4b76231845f23024b729dfc117022a1e8a9dec49b0e824dea9ddc91711294ee606f80ab110e244426b8452a76f1cf417753b5a74221ba9d9c5512763041409344d38daa1b8c26644cb89a61b6c265484181d2210428353af86720a241ea53ad82460e6c9d5c8f1113d4ea6235841b024a4de421a53a782da04ba9d2c2eb26f54e8e3348232a743228c09c539f806e0394437456d8cea15b4231539d8dba1bbc26740af835602ba9cdc107032e0492734c06700c6017c7348592a7330d7c0985397841e10e29cac7c50cc54e4e033806309ae114c09e9391922e22b29c7c551083610d29c6c11f068a15441b78be4860f21e44718306a71710d447f888aa71303fc29a538780fa16ba9c2c0f90a654e0e04380830b514b3e04192cea70304e40098230a6ff05cc0fd537d890a11929bbc17526ee2dd604081fa96e31b5437184ce96db2dc42c5858916d92dc65b8858316e94dee38c92aaa6f323fc450537782ea16ba9bac08700fe14ca9b9c689086d2236048888ca6e3042c097536f81f60c8c04181faa6db03d47f0536b88e2)))) (q (q (ReplayFast.packedGroup 6 0x18f4a46d48d191d47e6186863d23f2323aa47c48728b147e6a42871707ea47e40be87e72916396c186863b291b1a2c646548b8c7618f413786c1010a0eca960c63b0c824b02a44c63b0c7a3636593868b164929e60f48a79036637143f48dba9b1336246c386971b19362634586911b115216a42830d02fa18ec31e8abf142a28646468c8f0d163ef2a42c30d02fa1f9c31d863d0e2e4a5c360848f09161b9c264817f157d4a5e131826f17bf1e443cf8e80967300a405c430d82fa1f9c31d863d16720c342468bdf252e1b02a40c4e908c151ee3228e52a8ef18f459994718d222b0aa37c37326513fbe0a9813a97cb24244544bdf87ea18ec3208b39061a12340be87e70b62020c114817702d6053c973863f088e2f7c3c48717105e51bc5f28fef28623aac6fc8553035e2beaa37ce5b1c0a3b54a23947a9fdf18fc31d84471fde1b9c31e828f04b651dc26882b317ca51bca38851108c2521423b94872902520c6fb83451cc5521e02680491c35521612d8ecf1d360134238948381ce463aa40c63b28f637cca3fc645179151ee2a981af153d2f9631d8e531be2391494f864517c951dea2b86e90a6a1d9c16280b9012a1e7437385c11d1651d62ed8fa38b92317a745cab90b862af2186cbdf167205f43f383f50c7619041868085010e123c24383b3045249247d194770fd251d25d1c0b9005204c2186cbdf167205f43f383f50c7618f431f828f088e2e8c2c58e591da600f4a3d86bb28c61b04137826304da1d147398083048e3ac47458ea12492057c02580e71c06463c1a28431061951ee2c583f50c761904776947128f608a4a3f87671de151fe7768e730c8a1ba431d8717058a176c2e1855313962c647018fb7241151ee1fa8083249239462a98e02974718fc31d844717be1c5c1fa8b3928ae05f436f86e928f601e4041947f0b125204a3b87e928f251cc30b8e531c9645ac135826706f6391c7248e451ca20bbc32282cf1745520638b8b3902fa1f9c31d863d0f121aec3b0882ea8ff0fd4041924917be05f472c8e0328fe3bb4a31826f1ce63ac41a28bc0a8ff0fd404192491c0618ec31e81af28fb2bf43458afaa8f718fc31d84470fce18f432082290d8251ec7698e731dda1914631547b8b1218f431d87e70d8251dc3f4947528f20ecc0b49472a8f318ec31e8d1b0d163462a3bc6171cb551d630b8e4a97bf1c5c1fa8b3928ae05f43f3863b0c7a190431f91f91fc207ec042808302ce05b411486c1088e51cc7d185890b16346c5ef8d190d16511a7d1cfa31dd951ce3c8879d0c7a18fc2bf946d89ce11827d1c63b1da639cc7588e030c8a0d145f2c55317c92ce60be87e707ea18ec31e86410e2e2ce48fc94451f463f840fd8085010605b411486c10dce18ec31f8447099251b4a398ed31ce63b9470184b70c8a154c66254738fd21854757546d9dce1854776517b9dea3bc43f48eb4967305f43f38717289a2ce48bd87e70c7a18ec35d94711de945ee36f863b0c7a1da43b7831709221b0259cd44d02fa1f9c1fa86df0c7618f438b917b28ce51b4a38876d056629e459c8ac2a8e351bc31d863d19461a2c64d4b398d162b02599c63b0c7a2ce43458b32a8df18ec31e86910d2e3262a36c6191dcd51ae3c8879f0c7a19041228415071d519e31d863d09221b04041826f04c616bc2b59328a2f71f9c31d863d051e395ca33945522f63954026946b0d761d8ca3186c10e8a39247228083048e09bc075803b0b5e392c2b58e0d02aa463aa35d4670c7618fc72d84471cae1b9c31d863d0992394c25b8c3d0d1630faa34c84910d1519e72b86e70c7619040438491091208a472d84c91ca6391432284b718795136a32944d1cb1519630c86171dc9518e31d864104d208a2a30ced70aa23bc2a2fce530aa23962a2ec121086637f2a2dc3190edd516631d863f088d515e03a807f01f203fc5205453a8a6391a4a4c94910f1515631e863f0ace118aa29c6691ca951461688306a89f3bc4774861b1cb9512e2438444883b0c5c137876a82fb05f43c48717105e107442c944b158d27ae3c8879f13d5513630a8e569f6f01047db544b8bb631a2a24d4451f462f9e0fd808302ce2aa63c8879f0c7a19041c783910826091220ec71702fa0fd431d8641083a50fc8fc94451f4607ec041816d04522f9ca2485db1551512631e863b0d76511c2ed944297cf18f431d86bb1a9a35045f38d470d12511e73a8e05068a3acaa22c07500ee07eaa21c63b0c7a510659a8b3f0d122ceaa1fc63d0c761aec6528ac7145632746558689077910760be841d287726d42ed8a08883b1e2438b882f109a05f41fa841ca39305bc9244a7d8c7618f453e8afe9f2301a447f843a94fb2bf43448afa942f18ec31e8aa7154a1a2455148dd890e03e42618534883b107451c8a171595107653e863b0c7a10745618ac515821a2437a872511ba396c4018e590c2a3e4246ec7250c323e4220ec41d144e172446e8c849f234724905441d94fa107431a8a16947f04c40858390942f176c2e48c5f11bb4b2c90446358c7618f403980710d7d107631e83bd0bb610743448c64883b18ec63143bd9cb606740d78fbd1c7e3814037812c82fb0fcc1fa83d90c7618f438b828f19263e44a158859147e2afc50c8c8d191e3064648868914fa50ec159817d041b3ef472d417d9922) (q (ReplayFast.packedGroup 6 0x55c024847d25a554460a98109248604e2a87c107034605742a7950d824a24dc2c9550b84a60e6aa84c171025d541e27a845ea27b020489e5505849207fc10b5503a5be0492a80c91323fa001422954ff8a6614b4a7ec70b09a153ee0d794f983e2466409254f788fe13d4939514581fe4512a7ac03d08ea47f2a79c091018953c61b191c88b6b16d4784819b1e2553be3e187c104515326a6481b1033636c2a76c5591c4145de8bb82dd071d02be07080aea9d70ea48e454e98136474253bca771649539606d931a9f6b51dc7da54ad8dd25392754c4d7189d3996027806d05ee0c8a6fcd4ad1cca3aa41a48df8a9cf036c6f154e5859252fc16354e38e92395aa70c3a92581537e9b88e0ca9bb37c40ae8e589a7b1a4469e54db8686056c09154d982a2535e0828138a9ab1e443cf839514da051c8b754a78f221e7c0e681c7072933c631d863d193a47e464d4c078c7a529c603843319e233be3448ceea94f1a5c3458ced08663512a51d4a31daa11cc7734a63a94e298c73a54d38026084aa68c34925ed533e3b186baa99b05840ac8e02a99747f444e81249237246c0f754c99c6606646de54c7808600fc16454b58dd21e7c31d86410f120b1c1618fb729695316754819b1c61530e07094c1811e02a2a5fc63b0c824c82a5ec1710b6152ee097836c96eb02145ba54b981d603746f154b782763872a59d4b306d952d61b68228a9670e3c9b8c16526e152c607d816d03f552be0e782f6a95b52b46fd83411be552b61a183451ccd52ae07a81faa953020c110924882fb1c5c3c4817d106d529e12a824f1cc1529601e803b1cd9528e23d84771da15286a5081ad033637baa50cdfb032e38caa4fc16f2695527631d863f0891526e07080e91b854d3644c934c95af2b643458ad6a93300a40975497a8f2347aa45c039007a37f2a15d42b1b7a06ac6fd542b835a50aaa3bc02300da02e2a2ed4851c7d51561af92c0a8a33b9c30d8eeca8871834434543f8096011c6eb542f81260352a15c1b11b594bee3a494509d9b3b34751824b1d193b3612c824f1cf50c36241945482fb05f41868621285537d672981971c6d0c363c48717061a20ba6f6c76524b535ae6ff85591bd935a60cb8d47820e199a6a0c07f00fa0eca54cce8d1d460ef61688de6861b0c340be83f50c7a18fc42d83bd14f2118c2f9846094f3021404383b2877b0fd41868d4702fa216c42e88510c4a17d4a458a79258218ec31f828f077a391472d8e5504aa2a64723866903fe35a411a8559119638348a78169042a0ecc3228087088e394a54cd48b1cb60dfc1308e0d261e15646f8854f1a810ef6a458a79072e18ec31e8a991d9a15641de8b11161a2c2c58a87cb25f6482a1ded48b14f22a642ac8049077a45946b543bd94f211bc0b092c1051e50f401f82b3077a35a433481af0c7a19047008df71be637d407482590e9200ec1308245059a0c1a766cedf290a50bc0d791651bfd2a66a4586df0dd250fca428e2102d245041bf837b076638147468ecd04d6153c75182ef059e2a62a1fd43f22ca50f401f80952886014408991d0a88706bc6f6543f835e06746f791411c1550be0ce8e389ad706bc0ce91c91bdd35a631d863d1ac635ac34b8d68a3f31a4464c4a798c7618f472c8eed285e29e26a3c17d0c5250aa6a0d479180d331e318882e861b1e2438b882f061a18a40be4cc582da4922605c6891955301e31d863d1a9a30166a086891a8d30066648cc70d1633121a3c13b248e164a186c17d0f121c5c601830d1c9605f41fa83471d692cce3448ca4868f18ec31e885b0d763acc1a38a79a8862ccc512c6910d2e2cc21a3c1b3035e06746dd8df9025a38c2186c17d07ea1c5c147834704b647e4600815f061a1fa46029477180e29e415c82b3035e37cc6fb8e03007618ac700847b0e922894a414c0787ea0c341a3871702fa3014a3b8c0123f218ec31f878923ce381c22481ab1dae372451f82b9068a39da602c78918072174417430d82fa0c3442e942a861b47e4186817d07ea1e443c48c0323ce2034a2e4c0390b650fa600d1f9068e05f41fa863b0c7a39746f8885b10ba52140dc8db305720acc94f8e491802301c60186891815300631d863d0fd239643158e570e9230043458c04a3f30d1c0be83f523f2397442d885d287e1fa4a4ad2e71cb1524606c91fca3f30fd41a3817d02be47e442d885d290a0674a48943ea9270434099549194f21fa409692e71c7904b6096806f1f6d5216a3b9442a3f30fd40be86130f120a3c8f39249026601f4014810d017239046e4819923f1517631d863f08922b1c64e8bcf188651746344347861a0d1c77a4bbd956a2ae42198ac0947f2f045e4843317790d1e186817d0c260fd442e8851068e28fc8a08aa8a8933af406251f981c2023c0548885910a07c251fc041077a396c04181310206042c710815f03e6246e9d088b4868f396c3c8879f0c7618f470281af153a0d1ca23834506e62b045618acb158a1bd4324838d12a2100448d430d82fa18ec31e942b10b6217435d417d87ea1b9c31d863d0e2e05f43f3830d290a47e4a4894491cb628fc3608491091e122c72c8e571ca6132425b854d198528fea4294910e2e0fd48fc94491cb61e443cf808304c628fca42871707ea0c348fc94912892396ca31929f178d5246186817d0c76) (ReplayFast.packedGroup 6 0x4f7a956c3370f4519ce33982450e6e1b0a532c41b00ce018c53293b30aa2190c44e8909087129962ac806700c64ecc2a88897113a22844868909127a164c2ca87e7272d1ffe01491528afb15f42c9464d900a430202dc05b03e113c630d90bb0902139c22f44ef82ee555a1a9ce971d2a0d4c844824921420e0419b8029005e0074012803104aa42fc277867909c248ac3d187ff14ae194432687c1090a11842fe85f309ce13c426489fe89df0d4c844824921420e0412a90bf066e0e2480f806700c6091c0818e951d2e42e427783ad07521ffc4049193217a3fdc2ac8a650aa2562485b44efa1720d4c844824921420e0412a90bf066e0e2480f806700c6091c0818029004a007401780311d2a3a5c27781770922562c2ab922b02761e8c454932d122642dc20d84570cca1b04956955689df42e427790bca72f019c123841b08a6115c21a866509f61b0424790ba89df040c1c4901f00c6156409d88a5120a22641a99089049242841c08255217e0cdc9fa9589216e106c277806700c64ecc2a89396ab1300c474a8e970916111c32891930f463fdc08d9589206953be0cf956ca7eb0d4c844824921420e0412a90bf0712407c03180311d2a3a5c19e93f50f8a0d8c7fb93b3216e195e245844686a70e2480f8063020600c41a987e307021f94850824f217e562c85e84e12172156409d88a51132241432b833d06be3fdc9d98659a68e42da32bc067048e00bc11486430caa42dc20d84390aa213be8e48ff689c312142314353866e0e2480f8063048e040c0178e951d2e13bcac783530f4608a43de94ef0c86196485b84e10aae04ec8d488ad127a2294482855700ce018c85e854d0876164c2578613218227fc2ff886489c33a5c74a833709de563c3d1802f048e0d4c1148659216e190c3de90bf049e42841c4901f00ce018c08191a9217a564c85c8139005e091c1148659216e190c32b822500ce00c474b88a5120a153421d84b7097a42ec7ac84810552118c270845eab27106c2ac813b114a241421c855129e23fdaac7c389203e018c1238103005e1e2c088854302363fdc81a8139114a2264ac490bd2b26563c1c2c225070a08a2ac9c177091256462d688072181563e19e81a3024556262a78389203e040c0d194d689df5624277558dab063d62ac5c1771012562aac4ce951d2e4d447fb8031067a0d4c1d483a70a864d1c85b9589217a562e24885acab130e2480f8063020654769d986b3a742225a277ce951d2e4d447fb83370712407c1238103005e08a432986550f4642dc2a1811b206a13bc0bb8173217a41742a8819729ad13be1c4901f00ce018c123810300620ecc35488090d6642f42318551217215645324389848e3a5474b8389215e0dfc1c190a1049e092485f957b21110e262778e951d2e0934129825b2142422485f83892a39561e012801d090e29c2ac1c4af01ea02e2ac0c19720b95476a8e93bea33320049df44ef848e042cac08369005e04541b687c5044e0a3c0189587217e4d1c85b90af0f7e0cf47fb8113206a018c02f8103028213bc82e8197024646640f744ef849a428452b90b9048e560c012801d01121b1428480ef01fa1d147ac8fa72176135c2775581ab0e42fcac082471d2a3a5c1bf87e3214255ec1249088ab03560485f9587849e096cac2d0a106fe42baac0c33d02163fdc0338063048e040c0148e951d2e56149df87c50f7e56043605585821604543c2838306d9560e0338063020600a4ac0c081090a123c248848b217242ec85e90b70aa2049c44e8909271e55fe25784b92afb02e47ac557b822e00bc9df8353269d55e62a89577888642da956c32b255955d620f847f088555ce261852caae312242d4556f81ca12e4055556d811e02aa921c153248604eaab5c26f011155a60aa825b2acf04e4ab2c3a12a0723c445554d782a2540ca6b556389120222ab0c08d01b2031aaafc7070ed547ee0f791fb0741146e429851aaabb120c22f54fb820a53ea1bec09301da02e21bac37d06ea1e8aaadc26922bd555676289052aa9556631790c0aaaf09bc1d95555897a06cc21a80110155554e04a8994aa130434a84536b809a4daaaa8c01d004a0222aa7c01b004602228c5d18b025d4eae8c9812e86a70d841a987a2a69b3b149a64129a75604a2aa6c4bd0155552e03e80810b61552624680fd0a59551e2108444a65f1234273932eaa8b04c48c5d18b2325550e3ec87d708c55506026841b24d954fe13786c086ab04c41aa83630f4554f639d8680aa770d74928539b82b24e6aa9cc35d22c954de04b80990de154d6246816b2a6715ac2d455318caa11129a3c48b268d54be16a80c4a8530974a14552d89ae031aa65c039299554ae01c815d08f2532a558cab115460f7c59b5529883619a422a5527811a12e4056545b8e1a516a962c0ed22a5142601f80f5011113be23980df09720234962850889cb139427786f0a6cb12343158534a4770fd49b249ffaa4e27fc91d85d90bba3302a93d22113fd27564ea9525aa4a549c2f385e315a5549ea928af70bd23302a92c5d505cb17342e88ace85b70b6c17286f0aa47041c0d1855327515486234808112064e3c25780b8aa3f041c1a28122aa3b194c1b9551b809621e4a8cc8f10735545e02584710cd221e4a8ac8d10469544e040807f088e00cc11452d38076))) (q (ReplayFast.packedGroup 6 0x19d485e856d217211b485d80f3011205dc8579183868a542a33ac10300c6532c2348125006254ac8c190bb217213a433a8460a4573fdc91593de8b3b01242ce901ea4570d4c1b090891fee018c08180311d2a3a5c2488553216e4cb422384430c8648ac3f393c71012407c857815126a148ae257849106a60d848448ff700c6040c74a8e972af6407c0a8922b02ea05dc82e90af01c24cc2915ce971d2a12440148025003a00bc2d6922b0fca4ab2abdc16b2a434efca8ec5710b594fd640490af26a30d14091889f11e20e7a1a9cff706a64d44165802526c24f7e2a790bca6c31244aab43539fee0d4c9a8c1af20b9265601c806326a11466454813886a73fdc1a98389203e0d8428c82cb83723d62160c2c10dba0b2a28cc1512112018c0818029004a142407a915302ea05cc4ca828f217a42bc1a28127112e227445188c525ee42848bf867926c242e21c4c025022640d40cb819f20ba3d640b3850886a702042348485091e124424590b9217642f485b815d06a6407c08983892b0240d21a9c491217a057424290b908d2040c5328352871300e40318029022640d40cf8f59038e02e47d384af27bd0d867fb8361203e044c81a851903460e229efc0df2a81146601893470aa642da1c4cff706c2407c9ef859d0a3241740b3838900c6040c0148025003a15cca6590b701ae02248af848f217242ec9d480e5095e55f29efce951d2e05740ad90bd215e55ec32cc5712b151676018804d009642e4850814b090a19e42314519806219641b0901f004a00742ce85192176123c0a0c141011114661b0901f022640d47fb93df217a05ac2488518a7bf03a40cb81590206154430d94f88b3b3fdc1b0901f022640d40cb81590712018c0818031010201f406b8519217a1544a65804d008e42e47d3857b2a0d14661b0901f1d2a3a5c9e3856b0b590e261b0901f006211a41c490b90ae642dc23a8473217a42ec0b5856f2aa2117c28c85a886c300c41b090b90ae642dc2ce847508e642f499790ba8ca705d407e95508b3b0d8485c8ff702a2012401c80630ca64f7c2ce535190de228c96e459d82a2012401c8063003a00bc018915f02ee42bc96e88ab115223c48fe859d04524d0e19e839aa5bb040c09c459d82ea417424280e901b642ec7d384e908be16749a1465386c242e42b990b71fee00bc85e93510ca608949fa864f0c8615442428151009200e40318103005200c474a8e972a3a10ec4818905114621dca9082a901724b74ac7c557027554867ac82c701ca036413d90bb26ba3e9aa8ec029095e02e425e8f58a7eb0544024803900c64f7e08180d727694e4e03e850901fa3d6425c90ba8ca74d4432986431fee0d8485c8573216e15440a880490072018c014801d067a0cc411193b306da227448491fd0876035c257915f017605cc7ac80e120b94d462b990b71fee0544081802f04520cf4a8e534f81ca42ea919c151020600bc20d855123064ecc19e82290c8610e45328902a307040c44b8a6591464d7a1b0c361071311ac2b990b686c33fdc0a880490072018c1c490bd092215cc85b841b14ca01a447f83610c86154c21c4361805e0d841144a65804a007406b808902ea417407080e901b63d6485d8fa70c3e13b4a1681db095e548c81a436186623fdc1c490bd0ae642dc20d849102a2040c0178e951d2e089c1b0836d23061efc33286c50e1a1cc4ac485570642187c3f0c6210edd19de9c8845686c30cc42488029004a007401788092b160d84360922b0fc115ce0189346871300bc01883890cb10e6619e812687134d84452889902a227b49d98643067a08a21a9c1510092018c014848f091642ec85b939f2a423d62031c389203e0d4c857825b217e0e6424290b9092242f42ac848b216e106c24790bb00c6017c081813b11464e4c45a8fa7039e417430d81f687330d4c857825b217e094c844824d21420e2480f806700c6017c1238103005e00c474a8e97073204340889351206a1e1433b9397059a1f6c3f286c108c6190c3278655217242dc20d8139114a22a44828893086e53cc2578fa705ce0df47ac82c70972089485d812b01e655421ccc353215e096c85f8253211209348508063048e040c01780311d2a3a5c7fb9347216e4fd4114934f0c860e6412283370ae6299485c9233278a1e8c3f293dea4670b341a990af049a42841c4901f00c6017c0818e951d2e1e4c08d919f206a0ba47d38be5a61253ca532c029004a007401780310ada48cc270457386a642bc19b825b217e0e2480f806700623a5474b90bd13da42e42b984e093db154420d936117ca10e21ccc03106a642bc129908904b642fc9a390b71fee09348508389203e018c33286792172563c85e8a650ab20e644f6558f80620d4c85782532112096c85f9347216e093485086792172106c017824727ea08a435486770cca4d3c7fb8389203e017c74a8e972b1e16b419081750c264174aca87a30236564aacac389203e017c08c9593a06a065ca88558f8712407c03380630206155cac4c457122e22b409d555782ea14229fac03106a642bc129908904b642fc9a390b71fee09348508389203e019c0318103067a0cc41b691830f7e199433c90b90836299485e93df0aae115c48788990aa6049a9efc5ad064205d482e8553035e4ea425b861f21754e5e0178245066e) (q (ReplayFast.packedGroup 6 0x5067fb82cb022640d482e8197253608d485f81f9217a11f4032803900c6040c01881411eb2023c52b8487028621dca658ec505d655e20a1c025003a00c4026804721723e9c27480f308be050c0444a57a53608d485f81f9217a11f40328ff700c6040c85b8551137e532a0a0cff70596044c81a905d032e4a6c11a90bf03f242f423e806500c6040c012801d01f2295c85b85512996013485c84810281295e07c8a56a5370b2c919c1e11f4e48ae06d81cb20b945b624084e908bd24de2bd8650859708d485f81f9217a11f40328ff700c6040c018901f00920b2c49b90b70aa2532c8b685570ab242e4328c651090248ac85d49378596407c11a90bf03f242f423e80651fee040c49b854f22db04948b68896926f012401c8063020600c42ab8559217211fc22f865109aa139c43d94cb2176248c2c19579095e141a2cac125126e165252bc02923310bae25780aa8597407c0248235217e07e485e847d00ca3fdc01c806302060bac85c855914ae42dc16580d723d1295e0fc90bd046a42fc23e8ff72466422432289ec85973fdc0148a5721760b2c8ccc4c30171295e11a90bf03f242f40328ff708fa018c2a78a5685d7407c01482eb0102120423f90bb216e55fc8cc922b81d2298482e519983f242f47fb8551009208d485f847d00ca00e4031802f23fa21dc44e8905276610ec19e86430c8a08a48444a57809200e452b919920b9295e0748a56a333012401c8a6110de45b6451898294c3037c95642eb9fee06bc175905c94af186c43e42eb85d6155c80f8235217e07e485e847d00ca3fdc08180250a9e06e47ac850902e642bc3f48a6085d7407c1758031009208d485f81f9217a11f40328ff70072018c45491fd0ca3117c27395072176037c7d342eba03e019496e41f9846a42fc17590bb08f6194482e80e903f242e424180651fee00e403180310ace117c26a8a57203e044c81a84f51f4e011c94d930c94af03a401c899580c6040c1c4c04927690bae0fc90b900624cba0fcc065046a42fc7fb803900c60e2485d848d05d6407c0b5955101ae4dac45c81f92a690bae0148ff70ca241741c490bb035e12340328235217e018c0818025003a00bc74a8e97132a035c07080db01123d6409c8fa702ee22ac45290af11a22264091833d068a42248b6822505521394a1782cd23320bac52b5199891a4d8c297852d0c561daa4cacff7046a42fc238804d00ca265252bd0a10cd208da3fcd0c10d671fec3f893be8713018c11a90bf00ca3fdc01c865120ba03a49b588b9035e194482e80e900ca18640f841f98c26194482e80651fee0e240fc465180ca08d485f8ff70072018c32990bb06c242e40e281cf206a3e9c06f809109ae4dac44880c686c3120c0ba85670c4616a21a9d36b11224c32032cff7029e01940ac815102ba056c82e901f217a42bc089903506a63d640cf808f0ca242dc2ce90b908360d8485d8653891a194a2cece951d2e120c2b7859d233216b2328ce951d2e1224326c59d277e20040a585ac8b3b1fdca8e4361897255bc44389070b390d4e7fb8151203e056c857815d217a056482e8065029e08d485f8029004a14242418489091a42e485b90bb08360d4cac18361121e24142cec55308690d86a94837f21410d4e26b81e11f4d08d67fb80250ca208d40ac815d20ba4d8485e42358ca216741a9836121123fdc01c8063004a00743268235217a12449b0905d0d6602242d680d701da03e42ab8fa721761fe44c1901f022615bc81a90b9012211b494d952c8ff3228c45a81f10c2616c2359c16b02ee407c8578345020619d63598122846b193432883531fee018c081854f024a225c44e88c912121fe42578675216e11d49c7843b086a42e43218017090a295c36090a10cca08d23fccff706a61674328854f1672018c08180d701f254ac85d46758206153c09288a1127a16740318025098642eca95847901be185406b80e91f4e164c8ed905d0aae059c80f86598ab253dc85c464d86a60d848448ff70c9a4f7c3f3806302064fd2326c36106a619347fb9089215e0da41a28a9e8ca3196432887f9218119467fb83530b3a3d6491586590cea42f40ae934f0206049444e806300624d4499894cb2a5653d423790bb216e42e4328845f0d8a1444222534f80c6040c234848f269e532a9a8c5571eb248ac1a981031fee196433a90bd02ba049444b88a326a255440a1813b203d4d46081815d024a22742ce80630062035ca9594f5217642dc32886c50a4a111233ac103006212443fe932d216e19d480f8151024a225c451815125b919d6248859d00c6040c012801d02d6022406b8675299611ac2bb90b88ceb044c81a808f003a1244012816b011201940ac815b20ba42bc329939301de562c85d8fa70aae15bc85c841b277119667fb8e951d2e19d40a8815d02b6407c85e90af0cb24efa33acf590cea4cc607080d920ba4ab60e78fa68ceb3d64915835302063fdc2ce83612112018c01894cb08d219d425792ad08ea55da956cff706c242241a98f59245619d4257859d0206018ca658469024a225c4518031217a55dc23480311d2a3a5c23590b90ada4efc96e901e913f12bc2348643085e111485b46758b3a040c03194cb08d2049444f88f1113a2224012801d00623a5474b80ab011e023481a8fa70226046c08c901f0f46) (ReplayFast.packedGroup 6 0x42bc032905d06c6040c09f4363800a09bc85f8267211209848508087006222ac4638363216e1914a82833d19890d8e6628443088e0d8c173c7110cb9043e024800500fe018c081802900620b9c7fb810f022202941c4813b1152228c8fe939f00763d648a994a92111210615486f0802f005c10a42e780720124002806300620b9c462838903f247f485b847b217e098c134826f2142422485781ff068a085c32186568713037c7d38065039e4172173c8a9020604ea032c04900c6040c018815300ca40d408d8119021a3fdc01c82e7217603a405291e886cf22a409d42e780ca40d40868ff702a600140438103006206bc7f788a51d8a22640928553216e110c25784c31eb20384055808d03b63e9a032c1031fde22ac45188d1116a01947d3819d06ce42ec1c484ed01c23d640a982e703e519660ff823089e34d8c05c42e78c26001403f808700c600a40188e951d2e03549ba852d059a1cdc38584bf0de20b9c30b90a1217a43049978761046e42e433490be87130d9c85d804902a6040c7f788a9033a01947d388a51d8a001404380630062490c3098389216e00f48fe846b08ee42e485f84e908c21abc9ba43898c26001403f808709da14b425784c32ada3d621b3c103033a03a430c924283f300f423991fc80cb067406d931b09aa02440818fef1152224c45289051d8a054c0028087006222cc92180652172117c2b3861721790196309809100fe021c11a90bb0a5a12bc0558f59098642dc20d846b0b8610d2002c10300ca04340859035203e001482e815303f242ec1c48fa701b602441b390bd0ada03e47ac819909e23fbc4599243114a3b142e280aa89e3155c30f913c86cf13c4002905d07123e9c032810b203e043481a83672172036c0a981030062067430b81f1248622d42ab8ebd08be194e26a930c86cf001482e83891f4e036c0fc90bb00ca042c80f81530092018c081935f08de22a48fe94f5006e42dc7ac80f906cd13c6002905d07123e9c06d81f921760194085901f02a6012403181030902123424390b9217a42dc9af94f511510e260fc90bb00ca3a5474b80f306ce42dc2b690bd07123d6427888a5120a194c85c841b06fa11d4257854d0869194e079802900621204274837d08c250bc25f873d26f6454a278c06503f242ec079856d217a042c80f800520ba054c081803102764d7c2ab916d21710e2603281f9217615b485e8367216e042c80f800520ba054c08690350092018c081803101c206641c481f129ea22a409d935f0aae13c485c456d804a00740b8848d01110e261b390b7007a0194085901f000a41740a9804900c622e445d887b29ea11a485e81712aa10d9e0fc90bb00ca042c80f800520ba054c0869035005200c42438367217a067430b8443233212bc7ac80e1011e0bae44280aa83f3001482e80650216407c08690350222043c0318103006203a405282191eb20bac01e90b703f203b41b390bd0c36067492185570cb10d9e012801d02e2558a0fcc065000a4174074810b203e054c086903502063e9c0fc90b9261208d20fcc2eb007a42dc018847f08860bac01e90b708fe040c032810d206a042c80f800520ba00c40878111014a03a40a984af033a186442081f924850bae0188065021e0444052800520ba03a4085901f02a62652165c483011108d6048952c814b11a423d846d217e029485c4219806e03a40a98388814b3a5474b847308f242dc11a90bc800b0194088810f004a00c474a8e9702da029485d80052aa214247ac821908f611cc23c846d217e42dc85e90b9046b4cb42b687a28433043481a80ef1f4e035c10c90b909ae050a10cc10d206a042c80f80370092018c081803106c242f40ab886f1d7a228c986813b03f313542ab845e828712ec99c4005810201940b6800503f505063fb88012325001600295592179001623480a521760194085901f0092018c081803102ae001485c847f216e00f40a085570ca24ed20a0c03d0216407c0ab804900c6040c09d88a914c247f2002c0650216407c0ab80a52176040c2ac8141000a4cec085901f02ae11a40a1414180ca029485d81f9216e122c85f810b203e15640ab84690102012403181030052050449a88bf273e3d648a9828f198a185419e85970fd242bc1af90892b121a2c10c41f98216407c0ab84690206299401e810b203e055c0a1c04900c6298443740a580ca05b4085901f0092018c012801d0ca603f4ac390bd011242dc0ab8469091e120401e90bf2172156420d8141120621bc2a680a482830194085901f02064cea052c0650222043c014802f1d2a3a5c21a8439095e190c322908904520d7c1b390af0f4602e43f48f59014a2bd43ec8b0080cb018c0818029004a00747fb8039046a42fc03281f9217a11f41658113206a4a6c0a08167028642ec07e9587011242dc240855121720134aa094cb095e067cabe41439fee07e485e854f0596044c81a8ff703460b2c0a08167253608d485f81f9217a11f40328ff700c6040c0148025003a532c092804d008e001c005889d21723e9c444890901de022423f90b72ade563421a4141a5360b2c0899035046a42fc0fc90bd08fa01947fb8063020641740cb81412176186c0a190b70aa2199ca6587e9009656120a1c113206a065c23e80630206153ca65804d008e42e47d3857b29ed))))) (q (q (q (ReplayFast.packedGroup 6 0x49663e59258a6a303dc9a852dd84d24b7285fc48f217d3fde1f88ff68ffb12843fe53f58c3e54d29f7c48b2a614f7e3169548a5ef092497b53db8dae515a9e3c6f527b54f1636b94aca7730664a61539982de4e629b4c3a926d1264e3938992a73f1c1c9f7534589024d1297ac26525e94c4606f9310a61703ac9854b7b8dee2dea4c6c7cf1319260e0a8898285bb097c16e49798e6625e209ac16d026925c6020897092c309ac4b048db81ba0c2ca2488daa727216c85052c581264b129c3c16d26950166023805893df11fc4f7536181da50ba939c47f24e5467623f919ca30b010c8c253598e82034c17b50bd88164462198c33121794d5e0ae950ca5770fd495d52c38e664b0a9aac4910b61487e135921ea6a309941578324a66305bc99842e788860b9c223534f81f202fa99ec715106d4cee482895ea67312042738464a66353c49d5532f8ab2042409d53198fd20e821b3d3192a02000c1b3532d8092055c43d52a3844a4a8c113531b810e020418d873706490856127864503fe0852984c7bd0cb94c063a084f69ae7122c6b952dd8caa08a2956c10702ba068c980529b84b64a2e0b1887aa5071c343b65265825e492401495510442454a005c03d120e21ec0058434a46703dc4d140018002000c0c2522b81fa07ea8cccec5027d15b60b8856d025d451621084429643045458b8af70bb22c82890c0fd1fc1442e8c48320813f09b48a2409d813e027437850bf8eca456285ec32f006942ee27690b981e614b285bc73509361c2c3784a7182ce29c22bec57d086942d64129282a15f0cbc19884a2a1431eec8f3477d890211823bdd30d02124c2217ac081270d0bb617a86e505d91b4e3be877b0da5407e35493669bd71c3c6f54ff7a3221f0c7d3c6dd106d3e8641184c5012a4824a9b464d8c9a1322557c3e3155d3a5e94584ce97df47dc890861c97db05b4097934b0222170252bc0f5134702548a94115822a170c2e485c71605265658b8d250bce35da49bc7d30b0a499244fc7a70ee51ff6059828101411fe62f485e71985193638c915309951676398867e871307142e0423b88a21a2c4d14119820a535a08ac0a5165a173457c40a58baa173c69c406582a24d52031d1fd1276165a002ce951d2e0014043808300ca407c08a855700c642f43fc85ac80c7019480f810b1fee02942a78062814b11bc05290b880c70464032901f02163fdc0318103047642e402683892466532a11dc1150062167400280870aae118c11d8005010e00c408a855708c61f8c4ca459d8062019480f8005010e04542ab84630cca04640858ff700c6040c131826904de428484490af03fe0d1499e8126822b0464032901f02163fdc01c800500c6040c018864d2172029408a90bf04c609a413790a1211242bc02583450ffa049c2ce889c8ffb045485f864d21721ff485e8065203e042c2a78ff6822b045485e8065203e042c7fb854f0712045485e864d2172029408c8065203e042c7fb8039000a018c0818031024a165444e87e9215e0984850804b0b3b24dc8fe41178fd20d145f741158d0e193485c8065203e042c7fb80050106021c0188e951d2e16742b790af0b5a117c23195430e764efc340910b0f7a1efc12e90b7211219141a28bec814b019480f8115022e001404180870062029485d889f217e11f423b90bd216e15bc9ac489f8062019480f8117022a029485d80610232042c7fb8113206a001403f8063020600a4131826904de428484490af068a1ff485e854f024e227444488c525ee5414147889f29de11d47ac90b7098602ea3fec065203e045408b8e951d2e4f142bb464d80ca407c08a8117000a020c04380311d2a3a5c326846f08d611c485e90b7217e4f1499695208c9b019480f810b1fee044c81a81a300ca407c0858ff70072018c0268119000a1934850825d211209848578113206a547c44e923323f919363268fa700ca078480f464d80ca407c9158065203e044c81a8091009a04640858ff70072018c43d88912a5e078c85a438980ca407c0858ff70226068c81a411980ca407c0858ff7000a020c0438e951d2e05740ad90bd0c9a42ba032c0050106021c74a8e9700ca155c08c815102aa055c7fb90af217a05042d6411980ca0014043855701060e2485e85ad02321fc4860411994ae42bc0328557000a021c0418389217a16b43f3806302063a5474b811904d21ff484491931fee0d14532c39f274223a208cd0bf14ae01942ab8005010e020c1c490bd0b5a046412e8fa114ca01942ab8005010e020c1c490bd0b5a04dc8cc4fa1a11242bc0028087010616b40188e951d2e04343288ff706d21ef41a2844728fe42da08cca57026e3e8408c83909f43001409b80650aae021c0418389217a16b47d091998f161e343df924902393e860328a570aae00140438083071242f42d68a65901a18842d44a61866e047252bc0650aae001404380830712564485e499588be54f4231465182364d5a1c4c0650aae0124002808700c6040c01885592172117c32884e7217611e41c49035021a3fdc01c93b4918f12ec0dc813f811a04fa1c4c0650ab242e40188005010e155c22f95071f4e1354328810326124c32087c63103f50196087806520ba0e2431890c0910b189c0fd4389800a0d8e0418fa0827f0364055410fa176043c0a88ff702aa) (q (ReplayFast.packedGroup 6 0x2f489780990b8158f656a8433164925a6384884f105d0d5e1ab87a28f0323d43c08968ac77208c29f87e52c6d58e6021804106e158de3e19352ac6b02f4897828b235d48064199201106d58ce07a937eaac709ec38683132ac558c60c792ccac231cd4288876c8d97206436555418e2a1024199849f2bbe063c14582890b8218143c985450a8e5844aa0562f83463f9ab16c6cd07ed58ae4d3924cab8f4824ae385c0abe31444af8959cac53097412256278e3e1bdc8de56258d2e4f1c3c1c54d0fd51b36411873722c50eee3c68327106e0f641dd46cb8d961e0c90c920f134e1b32365c6cf0d95498e345925924c626328f8c73723e1588e87790e50aa2401aa80c7372a01588624485b0ac3f097c18d561d832606448e8561b8f86479ab0cc51f088d23ee0c088faac2f1f7c20b8a3aabdf57bc1eb561587961bc2b09c6a70ed9571e2a285472b8e1bc2b08c07b008a00fc03a94ff25d9567638585112b39583e288960d89361332225c4870895433630c90ccaa170fcca85560b9092079a33ac10502a219d2b04c36b26620dc2b03c09d2b6158160db8f28ab5f552c7f0524fa6aa1244ad7440f881e493a39cc7390cfd4c563e6931522994aae38b817d2555580e244844aac0301140218662a4bb29e492e405b832e016aaffc70b2bfb127c26755fb8bc6179c57055f98fd6153432345438c721c9c24c896e8297052c2a1811cabef1f8c1c655f58d4e4d9a537c7e514dd57ce3c88333081246bc0c58a6d030e474291ac7e5246957c696284f68b1f16342c79406abdf09fc1ff559bab360f02af6c7b1102e14e4ad347818d9e1e041dd55eb8d0e579aaf4c137045e0e529f0d37127a108fe11f93e0abcf1f6c3df83a910210f4e1eb83d3065a0ffaaf2c645086d578e23d887aabc31e2c2e04b238b9a179c59155df831e46baaeec687085a44b2aedc7d70cfd57663c687951021575e38893088e5f1cbc4b7454b8fd6152c9e355d580a6015434255d38dde0b12ae8c231119f233c4544b0f8bd62c3a58ec5cd0bce2c72490c9210a0d573e1008390ab9b080412255cba27e07c2175c08f01c2066417555c98e2244b202dc10702b2016aad3c6392b4d082619a8208ab8f0a1c1418034a5671efc95952c788264b1aae2c413237d570e3808646ab8318e4393896eab7f14fc3d155bd872e46faaddc033087e50828a6c7ab229955fe3d5957ea3cb1eac8f255b9812a06529cac447099524a69ca842d125156de3f18243072154c69b39531220524a63d5865d06de1a1c08f8928ab6b1894264514d8f9a4532ad9c0e9248556c63288194ab5f020c362492992521552ad6c6f50d2e1d2aad5c7210d2e1bd421984fd278e254e4a9874aab530df40f355a78fa64862ad2c22f072e0e328f2c6390f964792291c32f0a45568e24484428a4709f429155a1808600fc160559f8a1e567624d84ceab371e044b745798e1615e2accc0a70e0a0a72acbc0f701755656135831aa50309fc19683ef07a947ce1f79280a22712642dc4da58e4247ca6cec7c5222536666d28d990d1636726cfc6971b3d131e26084c70de14f7637a93dcab2754dc05c559187e62532ac6c6f50d2e4f1c4a9874c910322044a8558781ee02faac0c6d50dc613227d3cfa707a93d06ac081af1e815616391874ca23f1f5c34051138e2244b488f865ca0bb101c8894f599eb24172ac1c40d2a4d40d681481a51e753d667ac819920693d06ac081a320513c567a081af03663c52ac0cfc9033a3f62abfc7cd0b0a1fbaabec05508b600d2abdc261048955e607c89a2aaef4dc41b753b784864eda963c7e3258d33762f285cf19b9558e163837d255d55669b8918c925324a43f5555581fe0c92aa4c4290a91550e2d6816b02ee0e2aaa0ca6d006954f63e5871d0d2219b493187ecaa6b132c267804523b1479640d853b12fd443e8f2865d221e198a49bc7ab126d447e10f911ea843198ca108224a9771f243e88d1ea25f025405e4975865a25d4086912f263e0db24bac32d12ea089c0418267297554c613784850d8954b6386876ea4fb09f493e552984861f8c9b3838d0d0e0e5c3f653e18e7a0bbc9f08680aa4f0a148c84209850608f410455218dfa1ebc324551f84820822291c21b04111476291851caa3b1c244bc87851061545e13786c4a7a71c7c37a8a870d2e4f4aa86c2732229542e13f9118aa0309ec38686f0a83f440c9b39401890a117a990c719283e4c8416353f3a7e61d3204bc0bd012e50028ded1bd238929d62938a74a7c70ca41ed93e29a7b1a5c69e53c98d6e4f229ebc7bd27ad0d9e02483668afb11d42be54f982b253e2a7dc15329f516560ae8594a9eb11acaa04a6582aa2992a78c24f2a2d0d560b783549ccb01c473254b58dae52d29d6c15b27594cde31d9336a46b209491a524180aa490298cc16326314a6e23e929aa487042492154d782a6542a9cbd1e3272d27b623789ec913f1f2444f4219821208620a1c0df028553460709554a7d3057c9e053278e564fa2365c6cb264d290636b8a40a65f055c9974a7180a229c2a61c15b2a3d08d606f8234a95b037ca9654a988ee54a2339c2630ce54d7e0ab935ea8ff037ca9354578bc21fe2a24c24929a13ed601f8fb4883b1c3420e538f88de4e3a9d9c15727654e8e12793a2a85f173c54b52f387b64bca977c3e925dd) (ReplayFast.packedGroup 6 0x1292b23d6892bb957e637e87c90d16482c4d489a712722554afc55a5a416269c4aa91bb2dbe5b343c687852c8e569492c49578dfa255c5c256ed87ca2ae2b75c719099146e611791b8add31f24aee92f928055b8e2f08aacadc31f4458856ddadba2c042f48cc8adbf5b84b7196deabd357a42b056e784ee1cba4b5c96b2b855b9613f83ef0b555b8e2f387bf158d20fe38f883eadc31efc3e18cb0adbf1efc63456dd8bc6179c56e56db98d2170c64956cd8f8a5b3463145798e6e15e2b6cc5d9094949e69269279134d1d6e3ad86f0adaf59c4386831304721dac3b7848f0d815b36b6685e70f8a2b02b6ad1092c915b363e187c5193d5a264d489a712722554b66558d8dea1a5cac653178f924c5caee4b9b8e421c8c5cd558d8e9a56344bb854d12aa500a6a6cc870d2e32026a2c857163a5a2269fcd3f1a9a1a2c6a24c059a7a3012b69cc6718c61a5c63456d1ad165b3e6358ab90baa317ab45d68b0bce173455e4d9b8d221a246cd494992921a8a19fc33f2bb95b363e49624ad97120c23156c981f60c92ab5c48f2ad55b1e4279616ad8b1f6c40856c390a6585ab60c7c910755afe42c882ead7b00ac0178194ad77034c27b56b98eda1dc43848864ad6f453497c91cca703229c4669380ad6b023406256b3856648cab58c7bb105d5abe2448045009e03c490f56ada1a63fe42a890c6ad57227409356a981ee0c92b53c70b0eda1dac29088649e7b3cf40dc8fdaad4b126cb51c51109915a8605e912f05160f52943c285250d295652a93b8ad231c2cb48569f820a532ab4ec3df17a555fe31d957eac6f207cb1b55418be25502af2c4772bc9458e4119162ab771c44add4579904615e298cc25b26314fa60cd93e8ac271c1cb09569b8fa259b2337c7cf0cdd583e385960ea557207c95555f38dd257ca8aec7b522b9547e19a951ea57b1c0495e551d909e5472b4cc62f282d4ed602593b4a71b0e5c9c6525f8f52497aa8dc03b2a355a5e03f86c4ad2b1c2c3b5569382b2532a3eec48d0a591ce63ee873896e3148426784cb16e2127432b9410ad2314843b746cf9282251c90c920f0d9e0f024bfc97f13155a3e2e785e518712c4e6ab85cf162536165a385cf1b095a362e185db15795a2e64485cf15915a060429680ad13214442b8cacad0f176462256858bce178c55a56018bb6175c55a470f8e1e5802805c54d20155a0e03e852ca7e31a5ca0193f12cfd5a0603e852eacff1c84280874a91670244459533399421a5c6574da5820a4cca37cc6f91b4956b639085012b5952be0e894ae9f7f1c3439b8fbeacfb14043a7567b8e3e1d2ab3cc8230c7a1cf48b156138e62584a952c73525490d1e0ab8346acef140c26c46ff8c6e1bfc40e872d04ee25bab3ac7c31065500e3d49402997714042828cba97ab14145ea5663903e598a95dc717257559ce3a092aeace309ec39b831305dd59be3488992acdb1cac8e2566b85420ac437856698e22476401a843f0991599e13f831aaccb077489251f1893647c2b31c741255558963d59624acc31c343b545558f8a15524bfc63712fd597e3989278acbb1b545b884d1090e14ca6ced5f10c1601544c786a71b39342e38f872b1a15596e028804f03cd152e3d085c083eb152c54341f383e601740fa423f850608fab2cc48f0a594fe634b93f9278d57763e491f6894b12942e78abe8a6314c48e652a98f860fc4954559b8e3e473243fc70110fd286604e81948a7f0f8413a86fb2b3512962528a192bba14fc63896578e3e1f2434b93cf229959062008a86a62b1eac29c93148a7f14fc64b563ba22e2a1aaeec60118fd55fe31e86bb1de94ba6073940694333234b2084a50e8a1f9c29f886924d114fe3038c7e894b129429f8a1918fd4b0e55f85e52a8230ea8f8c7350a2257c473cc9ef099128ee1ee83e116992866648860118e228643028c4e9433161429c872b249a08ec4d38c8f12571cc43f1927892531f0c900453f894a590463f853f1922325c9618c188a7f207431b96410f56324455f8c97109e261c51d85ff1716100463885390f9a4ba43e18bc707ba0ca473c44a5acae590440f8c91157e31fc64687090c761f044948c1907e214fc5e38c7102424b0c64b87cd0c7615544d3924d2cb2313c5c584a523e115562c285390f5624ac4aa8a190aa924a6648863b2c821f049748c970f920ed455f83d912520cf419483f7264a2e2c366957ea64b100c3968277264924a655f83d9178e24a4abfc5e5187524a655f863b2c821f049748c9724762d74b1d8c7104ea0cac384881f0c0a313c494924c943357748a64929893e161429c87c9143228543d589a7134a24ac4aa88f52afe45341cb8687125244b410f842d087e15540d183bf08062e2c39b91392b8d4ba64b496408a7f14fc97456598e5a20eab2bcc8d1bd6590219fc6970dea1f243d589a9134e152c49c89550c920cfc3f6454b8d2e18dc3e488190f5626a44d3893912aa152c90c56558dde0bca397c4990e5d28ee64b8c910fbe28eab29ca510279594637282c6ac9f1c1c896564d8e1a0b12b25c43f08555926395883aac8f1a2c4c6466f8e4a19ba96cc40325b1591682e942304895906b208c94ac871a5c6c356418bce2afa93cc7cd0b0a14e449789550aba49e48a64bdb97b62f628a8c33522a12ff63e0865c97b72ff427e8bdaac7f))) (q (ReplayFast.packedGroup 6 0x11a421894591da950e63c8879f039a50e2ba3d7350639368634b86891b415d163a48ea4ae871324ba0ccb516472c8c62357278f221e240be972702fa5cfc6575729995e18ec3209729045605f4b9f87910f125c9eb93880cae7f218cb9ec63b0c7a328465486892afd5cee40688110b36219ab9cc79f0f22587ab9bc7910f3e18f432082452c3d5cd63c8879f05c60b7c1c65733ae66478ab94c79f0f125ca41b6937126520974554572f8c761904156972d84ca089ab94c7910f125ca44068365195e18ec320972d044e05f4b9757338dbe1ba42098aa9038e0bcab98c7910f3e5c8ab97c79f0c761e246508cb3196a1a5c855572d84ba2f7ab94c7910f3e18ecb94886302fa5cae8c28e80ae531e443cf863b0c821e24408972902fa216c11391852e560e42a71ce5b29c63922b95c083010e54cab94c7910f125c9e433862110215c961088e76ae470e34473c1c907211ede3178fe086970ca43db827504224454473834aae431b9c31d86d70c7e121cb8fc4cf089129567298dbf1c6e03840ac8a54ae3b1a348d0571b901e12448db54e9822653a28bac6df0dd245d48f157198f2218ec31e87890d76098c407971789221afa1dec3bd1d195c56aa59713891a14cab88c48f10795c3e36e86e50ed55c360708159035607bab85d70b2066069c7a6570b833a06cc79c5707ae0e3fac0d98f20ae0f06bcb834497892e1264619559581f65652a94c48d14ea16c2911c48d244519be90591d30cdd34bea9481151642176c6975709894a324ab83c1b91e995c1630085f52e075a3455c97019f463182b46d68d157e173c63f56ff97120bf45ad55efabde0f42b7ec801231127464e883e713e55bee38986a926115be63008a0994222824b7bc5cf136943f630c861721f944a68a89128adeb1adc35c8088ade71f642d856f180e601bc2d456ef9f0241340cf900ca5571cacb6044258e7a090c21292aaaddb1aacaed555b8086556ab71ca09141a0222b6fc0b9017e1c34a9b42cb80aa0b2ab67c0f701fe4e72b66c717106d5a2e43491e6ad0b1cb43ba52e58e2e0fcc13f92e5106d587e1c681d50721444e29e9112967f2b742828b3e97fb1a9c5fe56098902118aadfc2f905d946d63e991b48dff125437f89a8a64714e43e886ca8df30bf437c51e18c6e1bf48f088748da71b4cb36483d8c7a18ec360477992724af23bac83d0eea1de49914775a38a1dd441e487fa4260912342c6f710511a0631b881d04ea21fa212c6850d021094a0055ab84d2089aad2c33905120f5a9fcd537016d46d639391b4a52b20b494a874ca4d71f3c3b950e3895210aa6d3c0950069368e41195be9b0b19ec021804106dd35be33d960896fb127c2a447c3a006154c871423b8e4e08ea33dc7c316fa19ecb6f85fb2db11f0eb6f8b7d0cf61f0c2fd84a48f872df42e187c31912181c33d4d258d2e1a2c6514d138b9a31ba622c68b132530ae2e385e115ed2ede3e684510e4e34925bec7c318d630ac33d85ef157217846304957981a4dfa33dc9570cf631b2496c48508c119ee4ab95a50f8636143e189572b4a2d1cb6f867b0bb6129233dd5ab2d9a1f0c62289572b4a369c37a867b2dbe1e942f585ed1ade344c2c287cd126e453439093f91b4626444c4842d12ca24b43a6874b24d613e4226968b22061c645db82fd16f956aeb6687c3188a255cad28da72dbe33d42eb95ab094a17b468955a58bce587a622d5a50bc63114ad296df2dda5a1421696cf2db15a16b6f96e3094a1764b6f96e3094a255c3e19684adc75bb44ab87c3196a17ac33d89572dbe5b343d296e2addb255c64585cd2b495b8e37e8647127226448a685e716295b3e38585212d17127c264561f92ae2b2a999c3e515952c8e2f18c6c8cf719ec4ab8c6c8cf719ec62285e32b49230637784c88cf719ecad28957164631b23e2d0c70c8a423233dd6cd2dbe1a2c4ab8ca90f0a1a1c33d867f0e621f1233dc67b0f8b5b7c4ab87c526651efe3e6926a8cf71f144f7849f0d0e1e1c3c2870b0e62230433d87bf0eda1334121941b054a587a3dfc49f0f0a1a1c46087870e1619ec39887c513de1efc3e1878b0a4a1c2c24f912709a2268c15296a6ad0b176c5a355a58f86255c65a552581e20b7cb0f4c458f8631143e189d512ae5494b6f95a5159e17bca2b55a58bb217bc2525525abf633329fbc5e7136949e61ec88749a4b1a2c9fb4957aa4a255c2f88c2b8f865b3a4abd6df24f25b34692872b0dfa227ca9289572dda5b8c6154957aa4a255c3e1878b2d9e063c8934d25aa4a49e46928cf90bc22b8a692d2792a4a1f0c30281151a4a54a62f08b209cf31c2c24d80d30a2239e49805519aa3222aaa92d6df24f2176425285f10f865a2a93cc7c32dbe31acad28c7b2d9a549464495290f0a49e42fc8c58a4f31614b748cad0a7249e2a92c7c32a4949e6395823b24f2329aad2c6010f86322463585f52a53170c64a49578f86255c6228c6b2a52172c64455298f86255ca92cc6b2d9a5b7c3c2860518b21cac3008c7b0b0a14e411d96e9194e32b493cc73124f1255ea9296df2d9a1bf44ab818f2a52227c1ec85a6aa531cac39696ee92af5a14a9296cd0f4a304ca9496ed12ad54a6b6f87c90f4a1e3420995a518ca54a41218989094e18148848c5d249a3122b77c78d2c6218145c14adf8bb6175c56f56898b16) (q (ReplayFast.packedGroup 6 0x27ac3a2863b0c82396c72594630eca1ae4ad5833d1c920a3c12b83050d1a0b348f19328829725643c887890d0e32d41a591370fce2044406974912921d9c523814b03d50e76021848d13d61e443cf80fd02ea022412e972283d712344ac87450f221e7c31d863d19521a3c1ce918503d50e7602189eb051e192c19e82210d1a2aa2182ce4b1c920e748cb83048d1b12340b58a710112392c72480d725260e72325c48d0f221e7c31d837303d70e341c893db0392514a0a5c7910d0e1e24408848d12b220343b387450f3e18ec31e8641029608a41158373048e0a3c1c893db195228dc519868d03d6057ca4193d48297082c3c886870f1220442468959101a1d9c3d786fd10be1f9c3cf92ed06da0f6443a899f1272235c325803d08ee052a9eace9d0cd239ea0f5ce7d0cd23ab20a5c79f0f120db41ec820b0f2218ec31e8ca9192e1a3c0f5918516d2052c1c680a3053e09d41398c25080e2e520f5ca3712b21d141478acb03da07ac91c94831d25052e02189eb0f221e7c31d8641044e4614041838d07225ce4a99814b0b514bb624689eb0f221e7c31d817106ca5cac914c0430dd21b5c163822101f20222731c2c507f92a0637486d705862f4c529c34f16d1291e52387910d0e0d2c3c4913710222564406894910be4482523c9590f221e24343834b226e20344a487672e9220443f3863d286a5294a18947b04b6057c52380e7195228dcb8e4a479cc6191474d49f7898611124a4d749226e25643c887890d0e0d2c406885f10221f9c4f586df0dae1db4a9e816b27aa4f6c4ec94351291276631d864100860994914822692931b7c36b868712b21db44f587450dce1e7c31e86411292097c1228313062a5cd404493011b0a27dc9768a8113b2294c1088a4709f639c24a4d4310d0e528ca9e87910f3e0e340e48948a7b718f431f856f08c54f563c8868706961e2489b881112b2203442f8cb509124f528b7c63d0c820b74a9e89eb0f221e7c31d8789297e5cbc97a836d0216077cb0f916e9293096ca52947b02be4f6c02594391ce239bc0748669129150e632281ff1da23b3c07494f0a7b739843228e84a7ab1b9c36b84c9279944763cf87892aed29ce4f587910f3e0c4c18b82b323c650e41c640b1a3a21b5c31f93d5016244721a5c63d2e920d2c253434f87d229ca1a5d7490d0e1b5c4ac86df06961dac3b68cb50dd253841d4885f100e2f4c1a7887522360f641618b68869f256451c8a3507522f4ca708397069e2da49ed8fcf0a3e4cd21a7c99d11ca267c49c87af0dfa0fa41088e730c960d3c2a88c6ca79b515cafd8b0486970d2c89bc63b194218f4253cca90d1632ca1a5ca350c7632841358959196a0ea41a5831323c61bf41d48bd3172a57cc612969d279a18f46548997226e26743cf8329096210042538c7d2bda31b21a5c2f9072e5d245e98b6907d20d2caf98c24ae331b7c36b87691a6603fc7e7553d8f221e7c31e8641071e0b74994547ba8f63912a1cc7910dd21e7c36b82c528720c4c18b83912e6e051ca99c1df22dd50e637486d7058a0c4c18b91e2a7e739d414a8dc69a231c743908d1096f7101c1fb495992b20e5c657863b0c7a1904ba38b7b07520e9435d973f196605f41138e7502fa2da431e8ca90f9618ec65087a90e3a1bd4ba386df0dd254f49f9822f05f20bf414a8b951b8e4b141784b7b995e2564a1c8b7b02fa32d4565944f8be21754645543997a64b04ba3863b194218f45b482111cea1aec4028e7696f72564657863b16f6219c434817d075253844028ca12e8e2da45e982111ce92dee4ac8caf2e8e3bd464b863b0c7a1aec92d88091b42123c9bf944e92b31e443cf863b0c7a1e244ac86bb1f5a2dec407971909220e44a1c9532ab6b39dc75282951b91563673b8eb5068a381aa1cc63d0c761aec36b96b10c7e18ec32b94390dce1b5cba154398c7618f435d87910f12187c4074da18c7618f4040807f0d7d2dee4ac863b0c822dec0be95ab0c7a1aec42d8fad0d0e32bc37386d7194232a464b86f50e3a3684a1c890b12ee1d2c27c85050992311aa1ccc6d02fa2da431d8ca10dae1e24373879f257a45745e98c4706de132426891d5825e03e43ff4da18c7647544ac4b7b8c762564343879f0c821e244338da12b5632d45bd8ca116d21ebca1c842d0c8e242c4ce911b10ea2f4c1ec836aa8731b9c36b9438aa3718ec8eac63f0cad368665a8caf12b23684433863b0dce1b5c37b8ca123aa50e663685e32b6a311a8eac7af0d0e1ba431d86d70c7a10b424586470d7e242c134899d24f20b0a496c63d0c7e24b26d0c63d0c76256437386d704da46dc040848f09160c940be974292b332bc3c8878912b22034b9e4959995e5ca4b93863d28725d2cba48da11d6639d4776958d1d4631b40b182531b421bd43da854d19522da465986470f960c04108858d12a2546c4ac91d4ab1b0be431e8caf28725d246548cb30e3a1f2cac68c6cae9750e43108868ae9318ec6505439995e1f9ca1c97478c7618f46508689195150e6b938caf2872379cba38e5b2e923a8cba5974d972a0bf45b4574b8dbe1ba420982f2ae931e443cf831d01f60c94209823907195d1e0238eb32e5239d4129803b01b6057c218c63b08623282a1cceb32e5239d4129803b2e4e18ecba38ea32872396c0af80e7194228dc218cc6d2342) (ReplayFast.packedGroup 6 0x472747c8b503dd3a267088e210cd2386a6f6cfb700da268a6c9d74d195d354e5f38eda965f2cbc72a4d3b9a7611f423d8ee49a774c147764be79dce19a47444b4782e6466a597ce470cd2396a529ca531de92c8e23b847d1da52c1631e863f08c617f42304ae18dbe1b9c36b852528361db24abc6e70dae255a540ca81160a2d1c2ec8b2e95032a0469d85e71b252a062f085db1aa529ce90489fe94e3191473985511be5294e74786691dc1291e71f8d691c0928e61359554946f517c6f8499186ba47224c5c6451ce5256677a8ed70c8a39da4a4d47b1cb5239e0c3818b23a123567038d691c811f2e6b48e2e8dfb07741ea412d8c7618f42478dec8163256436b80b10f125afc09644a78922129a217c42f035606646f7452784de5c42253c26d10790c5631d86412e5908369bf8be6829736fc25d8ed0825b18ec31e8ca11966129c096814b03d6083418a80b112b21b7c36b812d0ede217464b817d0c761904659863d1942129c0a595ab16d24a5c3608085091607ec37386d70992519405f812a873b098c74043158162256436f86d7025a1dbc42e863b196618f465084a728ce052a106c0b102fa18ec3208cb30c7a3284253812d029656ac5b489590f221e7c3b0971104de098c1c8911d2e4a2f4a0a5c63d19521f2c31d8ca10f5202c40be8b690e02256436f86d70eda3a8c3b5885d192e08340a585810fd6264449c8649052a371c4d1920915961724645414b8162256442e814b1dd9083631d864100fe03e411393f2825b18f431d8ca1094e02c44ac86df0dae04b418a80fb01fe396c3b4885d041a514464b4315825a18f431d8ca1094e02c436b8789062a20bc106ca3514722b2cb4c820c862b04b431e863b1942129c0588959062a21743b38c9728a2396c0fd937f02ce54f218ac12d0c7a18ec65084a71dda32cc058817d16d228d451c89590dbe1b5c3c488310ed245ecb97826b1cea08445e983a714ea052eb448c6c825b18ec058863d0dae1e24a67882e81631b9c36b80b1025a09bc65a839d0a4e0f6465a863b19421bf451a8a39025a02c40a589590dbe1b5c1d483ad2dea20145e988d505f20c6418a8b69172a084495e82731dc5149e51a8cb5147218ec650812d0162256429394e107520eb4b7a8bd311ce0c6452948e78162149c0968805146a28e44ac83ad2dea32d436f86d711ab1dbc29485252799149e65a80b1025a09bc37386d7073b5c441ce84c9164504b665a8a352be604b4058839702961e7c31d863d0f1232846548527075232cc92c8991131624e4438952110ea082c1ec83708a4f30940a5969d07f63b0a096c12d008257ca096c0b1244e052c374879f1d86149c46a812d07aa32d4b4e8c2491ab052c05892c11cea3b0c37486d711a9149e0a58ec301621ba436b835f196a39d429388d59b8e0b2414c8b688a4f28e4374879f1f6e0f549998c24873b18ec31e826f09161b021a5d4611c0d008636b80212e3104ae6d98e49052a3912058ca35025627ac0a58acb01624ca45548263041902c6058879f0f1255dc1a5438784c609121a5ca3501620d2c1c395f307f50e1e3cf863b0f120dac6508a8119690d2e058953d06961e243cf836b228237e45e9434baa7a04ac058814b12b20d2c159838707de45041ce8bd2885f23546f8439d8dce18ec36b863f253e511c3b2943d168e0e74570865709990e762f18b04871b124441e43878f3e25641a580b114e636141fd434baa7a02c43cf87892aee0ffa095c9590c7a1904095953d0696097c1228313070e0ff40df92e2870f2564095834b0c7a190412f8245062654f41c380b102961ba43cf878906d6446465a8e911d861d8c763434b825654f43c8879f03920e32095c12b2e6218a43c8879f06960e3c0b3944503f6020403f839c86970e1c1b18aa883d7020403f883c825727ac4ac87910f3e07ac47386d70dbe1dac3b7848f0f2218ec31e87890256098c0ba880f0d8107ae4f587910f3e0e3c1c6816702571b7c31d86d70c7a1dbc3b5848f01fa098c9e486c0816327ac0a58959016207aca5f9463008604aa0f5c04312b21e443cf863b0c8207ac13282270626478c8b7838c83d71e7c1a580b10416010c4f5814b12b21ba431d8641025656ac13494b507aa18ec6508cb5184a5484485899d266621d2095c6df0c761b5c31f8eb30ed61db475196a710ca149c12b84450c2604ac3158ca1146e28cc6238ed51cb63bb47de842f02c24ba2095c6df0dae1dac318876c8163010c4ac87910c7619043c481eb1022203ca3195ab0ec6217c058834b13d61ba43cf86d70f120db4163812b23a202cc99a40b192b21e443c481eb10221ae40588aa88d1b2b2c325cc6d0863173c64540b18f221e240f5881112b227ac40787630c761904ad586b728c602c41a5c36506950e764f59731070e45d21a5c14b0f3e18ec3c48ca1215632d2058c0430f3e1e241b6810b016107ae0f589590dbe1b9c31d86d70c820d2c3b692f5286a1334ba0434b808627ac3c886df0c761b5c32087890d6e1ae4ad5880328b61dbc0448fdf2a7907ae4ac8305073a07aa182c7910f1220443b0880e83d725640a581eb0fce27ac3c88789060a3acc406815f0ece3a8c51b8a3304ae039c2184305841618ec32094630eca56ac6508cb52a42242c4ce9279091a1e7c3c4836d02e248a20f5c7e70086)))) (q (q (ReplayFast.packedGroup 6 0x2b40968ed5015e276444c811f0f3e18ec3208789019236fc01f809525ea5acc7368eb906e20d240108e5302b2048c081810523a2014470c40218dae5acc3c48837025a05cc9018a1713620082064c0af0192038406c8e530382377a064c0af13b23b1406480a9011a0c260ed8dde83bf163c03140c9815a0a3c0ef40af815a27647628e37015e36fc0cf892d1d360c2409680c91da90c264ec8e37015e36fc0cf8107015a2264091815d02a23b4c9fa8e18819327647628e37015e36fc0cf892d1d360c2472980ad0dd2032402e815d02a253bca608ed31c3212bc14793df06fe0dec9ac9594925b038c49694c081930c24729833d258239b434380c9015a03f40b98e37015e36fc0cf93c913b23b1401c86e90dae09ac90187e714aa03646ef804f1bea05f4010832325c63ada010c767004137d6a9294a694ab0954a60828f042228e43a292fe819302b41848e5301fa38dc0578dbf033e2764762806129820a3c4968e9b04d60322184ce37015e36fc05689d91d8a4ee4147892d1d36077e13580ff01930c943b38ed6815f38dc08393c9015a276444c80c91ca637d40ac8123067a4b0473681df015e094412a8e9b025a3b520efc0ad03be50e476a93052889077e07c803f1da62c8c89b846f1daa05a4767826f22bd032605680f913b222649bf862d255a3b4a057c0ad01f238dc08389d91132394c6fa815902460cf49608e6d06923ae40578e9b04d60acc18d92e307ed02be72981591c6e00e4073887b112202bc6ef94f305a20b4c74283791d9502be01f811f0f3a1e7c320863f009e024c01a81e1023902b64ec914f023e00e43ce879f0c8218fc768830901923a1402588e3015e3a6c12580ad1ca605649148ecb244e0b446ef804f24ae295401f809303be00d252ad257015a032474280af1d36092c0258309007236fc4968a54a4af02bc74d80c91d0a00e402589d9229e238c12580ad1ca60564768830924523b2c91382d103b2377a913ced1244e0c2492252298496012c1679245244f4f5476b40ad815a02bc74d80c91d0a074476582cf0dbe1ba417786e70dae132454b916f834606e471b93411b7d02b60578e9b01923a144ec914f11c63b1407a80ef1b7e377c496808d029602b2496c63b0c820a3c14a931f1cd902be4ec8ec5015e377c4968dbf22de394c9139229029604fa914c19f038638da913d16f1ca602bc6ef892d1b7e02344ec914f01923a144718ec50dbe1ba417b9595051e06e4054516f815e377c4968dbf011a27648a780c91d0a238c02583091da23b1401c815922de06ac736813f049221ec45c8891018e13ec0f8492d815e377c13589d9229e032474288e300960c2401c86df0dd218ec320878925ea03dc7368249125a0acc4b096b3063638dc16682f70122489c729815910f62244062522782e607ec970840d27d60ff2496c6410c764bd473680af01923a144ec914f11321b7c3748eb9069251241479427012a38dc08381a1024605640a88e531c3256541bd82f6815f27648a780c91d0a238c44c804f245239b44968e5302b202bc01f809323a2040c9138eb9069206b409140af81923a144ec914f11c648a4184892d1ca605647628dbf24ae0a3c0a580aea4af39b412480f104d60c6c1669256a453013c13589d91d8a18ec32080432582089c97a835b067a0a3c6df8eb9036e4d34a6081511c6e53a470c492d8192529a471ced10c76190407580df01ca3a6c6ef8dbf244e4bd49148eb91cda0a3ca2440c986123b4413091e3019203ac06f8e9b05be377a184c46927e50326064837f1c3205449e4803923fa22a4a6c40c984c2478c166863b0c824f6c45588a911c6224c1848e9b05be377cb5a80c91b7e135426b92f51d9e39b449682551da90c2613091e3059a18ec31e864104a209647368ed529c2089c35d828f0e8a0c224ecc8a527b62762a22c63d0c7e11a49f9913728723b54238946d1d9d50e613788092e2144de23487910f3e1e5c31e87891da611bca399136a7e718ec31e8ed108f2528c76988092a7d4f5631d863d0e8a1d2476a88050d75276674289d927a94cd607481f093b327640ac81cb1ca527661bd8ecb119600e431d8641266a276476a9305279a50e40ff8e6d00864b04133822706b647cc75c94451bbe037406c93f2a88b014431e863f29d238dc1db8c1d0cd23b3ca18c4f50af6119a4ecc9d906f63b2c0b480510096232ca188e6d03fe50e69e181e11bbd50c6137863b0c82010ca7080892e2211a4768887701ca03ac9f9cdbf25ea3a6a99ac24b049e3a6c99a8ed493b305a4028863b0c7a02049f982490496093c7368e9b1daa276492d53f381ae02041bd8ecb0096232c31d863d10ee4c1476a953f29c220247368ed303fe11e49e18ed101e6377a9eac8a527a94f6e1bf93d5a9b238629e6c04b049e21da9e4c04b00923a141bf8e18a66b18ec31e8ed7100a533a92bc04b1cda52940ff9256a6671a2c76a530588d22c8c23892eda7b63b3a974c79f0f125cbc1b694bea52f056c1cd52938fce18ec31e94cf1dad49e615c92c4a453024ca135227812602da8bdc26d0ec61afa8b7d72f062a3ae414781b1015144de9208ece84630934118511d81b6039c6ec511994364af44e94fdf84c65c42605c68b18153b8e3c8863b0c7a1e24b8d880c9d230104320863f0136043401a41df83be) (q (ReplayFast.packedGroup 6 0x2a43f3896b10d1285e08591d092d7285c05480b1118a2b842e485d3022a1a1c373863b0dae18f43c4817d105e1d842648cdf19c22dac3d4896b24152b8636b878915c220bc3b08ed1157e186431a8e5295c31b9c36b89f509921d8476b4a178152231431d863d1daa285c57094890b8e2cdc3458b3c95c318ec31e85c90baa363c3458d8a93eb48844fa4a179daa02a446280091bfa1b9c31d86d70c7a285c6df84d115c20c0c72981b315ae17146c64ad78c7618f456b4ae19b7e00246fe86df0dae3b440a5876d153652c47294a9b8c3206cc56a4a1782fa02a43f386df142e561c9a796b8942f05f49628ddf008e00246fe8ded1c6e1b5c3c4882f106e3b5405486e70c7a18fc2648a9b15c2147c3b3861108c2454c74d8ecf0052096406e84712a763aac50b8ed302e215ac89081311c32394c1b28155033a52948ff40a981523b5a54dc6e70dae5a8a4fecc930b8e17245a140a9815227f442c8115118927f6b6d88c4815302a44348ed681533b5c05480b10c7618f455f8ac315822b14392920b0dea1a244d48ed512ca36847d688030e9607ec769861b1ca518d60048dfd008205b40e281fb039e0744040807f00da03d407d917529a902a60548ed5118a18ec31e85c9191a323c3448c9081533b5c7d68da10c6a1b7c373863b0c7a200c4028ed31d56058c54d8ed108f227f474d91b7090a2dd47678e530c3602a46ef84f71d5102a676880e9015200246fe8e91162e38dc8d0819b04a63ae4b978e6c93fb3b44462863d0c7e095c07589fd1bbe2c5c8d0804d00923b3ca188e18962f1b9c36b80371b7e2a96264837c93fb3b440758257001237f436f86e70c7619040608047234200dca528dbf2b56556ca318fb71d9e13dc9408e3709ae06044fe4a9b82c63eb46d08635001237f4020863b0c7a123c8b0809f025a14cc35f8ecf1d3613b4134804d08de377ca5280dd2341295619e9140942f18ec31e87e70fd23b544ecc7610d75238e3448ed4918b00246fe88e3162e27640be88c51ca606740d98e371bda36fa4ecc8e3132926c62ef85e119b5238e69780091bfa05f44628e530c2e18647698ed102e2238c8ea8dbe935f52648a948e3918a394c36b86e7014606cc2688ad30bae2bda462c6d7001237f4373816d038a07ec71b80f501fa30346df814b034e2b4a2c7ce53060705b4915421781064d2a109c04f1d21032676780af8c7a18fcb0440218b265a242cb40098042002405781af1ca502be10980c91b7e03d401080090dce1b5c05784c922dd084e0648dbf01ea0832064c02103720022054c04b008e26ba010c0211d56047c12b82531d364ba4736400981923b440108eab02b6002470c8105042636fc10b8123015203aca9e8e9a842f0084755863b0c820cf41a283431cda3ae415c822a8427002470c810501923b440108eab02b618ec07280a902460cf41a2946f1cd902a608280491da20084755815b007218f431f8897113a228c8fe846908da3b3cac784628013032476880211d56056c08f80390f3e18f43c480510b1e0c0c477889d118a00246ef804710ee453c0548e6d06de0d14a6181231c6e040c0098213042e0c246df82951d362a941cf929326650c26320863f007e369a054c0c91da2231401c858f00423aac0ad80091bbe011c43b8ec506062274028811f0dbe1ba431d86d70c8218fc02192e91d360c2419e81230206003408380351c6e02546df80a9051e56ac8c28ed50eda3a14178874905a22a6a184c021023e4ba474d80471d56056c01c863b0c820dcca31822b1d0a3b5414792fa8013032476888c5060622742c7805100423aac0ad80390c7619044718e9b001239b402194e91c6e041c091833d06860dcca31822b1d723a1476a828f05724f346df8ec506110026181889d11c63a6c0648ed1118a163c02880211d56056c01c83452986048c71b8009002653a443b803f229e36fc14a821291c70084755811f25d239b4a6181d31c6d231606f80e91bbe071c729430381923b44462830301d6037c4718e9b135f377c742892d84be0b7c8f148e18eda1d24655430380720324768858f00423aac0ad91fd00963a1400480211d5618ec18183731cda0d144d7458f88d211e423692ed1da50c0e19e93ac8193032471b810700423aac181833d0b1d0c0e01080c91c6e041c75583030b1f04b49d64309811e038c0544303819238dc0108eab025a056c08f80390f221e743cf87970c7618f4320863f0f120d141a18e6d1d72010c974822928c63dc4115837305723a6c0438ed5051e3a146df80e300965304443887b26d64c147679481247903260648e5301fa02bc10640c98192036c184412d8c7618f4123825b04ae3b5474d8765091e1afa064c0211d56056c0f780211d5622e445d88e1019239b4181833d02590c0e0108eab023e4ba474d825702b600e431d863d0c8218fca31822b06e608a476a828f1d0a021c9b583031d9e0b4423084e91bbd04b60108eab023e032473692e91d36095c45c88ed252d032645c88ed015b056c8c140219dae032472981af157218ec560863d158602b48aa80211daa2afc344868b0bb22b1456388591591008630980211d36032472980e7035e05649e480ad007218f48aa862b1daa09645919406819302b407e80c8804302b407f8021035e394c064c17303f602be3188ed68043) (ReplayFast.packedGroup 6 0x395a44ac765236d142e07d84e190be07ea0a5c44d08da032400484e10a161b9c22686df018213e427b80090c761b5c31e863f15d62bb40a584cf088a2b3424584890976371c6e286890d1618545778af115d2217c3b4414b801227f4373844d0dbe030427c84f70296247c44a8ae8923f03d456848958f3a1b9c2e08ae70c7a2bb431d8aeb0c7e112432b8ae31c7e17343458af327262bc20a5c0f50dce113436f80c109ee00243c8879d14ae044c9a0817d15e62254a8d857f15c62b942ec8ae9029618a4a088559229252147764895a86a0022285c6e70dbe030427c84f71c4e142c4de8fb7286a37c472c854f15c5142e06f84f90dce18ec36b863f099e36cc222808d097602ac244888b1cb2249c30a850689c31e74373817b0b82113436f80c109f213dc57384e10b861b9c22686df018213e427b8ae289c31e74373817b0b82024422686df018213e427b846d01be18ec31e863f09c212bc25d84450102122ca568895124e142c57385d115d62bb4579868902fa02fc6e344e188da037c48f40c980121b9c3ce80c909c2389c47089571cae037c2e094351cb2185423c89fb095e2cfc72a84d7123f141c48f8ebd04692cfe06f863d233a1354446c507111a247a4fdc9571cae030436f86e70c7618fc222808108fe02fc27b8e5502fa27ea470ce27034e36ca270c00911c2138258bcef52e8a3ba2583c06f03f52b8631d89ee93f7135c4fd4ad18c2607ea4e1c62724552386004863d11c24674305915691c3002406489571386238476d49c38192002407a89c30c463f824fbd12b1305270e4e180f5293a12bc4fb80df08da072c4fe81fb0c26141c491891f114e3af411a94ad1c7a382c006935e93fb0214a2c49fb93f632f42ea8cb893f7174c2f48d049387270c4fbc9571c76068c700816d295627ae3148ee8938718f426a919d09ae238671c81a903463aec6ff816d28b250d476e89570f221b7c36b878909163b7c09789910052204475680b70fd2238474e49578c7618fc24389f689c35c84a2c43678c5a44820efc63b001218fc5ba844682270144089830881930024a4781c50191052e314945900e65c8418481131c4503260049435019104b640186ba8193030400486df0dce18ec06489ef09ed032672b8e5908f203246f8815d025a037c00487910f3a18ec31e919d1caa135c0a58309022615fc706855919fe3404a8d8e5b0d1e0d9a0a5c0c9026737c40dc8db281930324004412d9cae396406086df0dce014402a89c91c1a13dc4fd8e5481930434054d459010a04ba004c0090152188476b4009815200246fe814b025a043471b80c9033a077a064ced3001237f49b88e1902960324096810d1c6e040c0149137015204cc0efc6271ca503262ab8559019104ce0ab80a90c2618f409d9243115a035c07380e1127a3a6c6df859701721f9c29090bf13f904b63ce80091bfa4dc40a591371c323b4c05486130dce4e9c09781331ca60214a3980af1d9e15640968e370b8204240ce8b07068e172c2e68ad116261894b0d412d9da600246fe93711c32052c097808528e602bc767855902de3aac09693a71ca644dc0ab80490152184c10989571bbe2bd44e180db03bd052e76980091bfa4dc470c81570152184c37386d71da213244f58e5301d21384086821312ae3ed46ef81f11b7e052c8cc88b689c33b443ce89eb1ca603a405486330dae1b9c26480091bfa4dc470c8ed30c2638dc2e0819d13aa490c42d885d09c227f6a428ed493d71b5c37384c9015200246fe878917da2754314882e93931e443ce805100aa15fa4bccd291b1e35242e18d7e8c6b013c950458f849a0e7a054c9790b1e02a40048dfd0dce1e7431e85c10426377c02386351ca6036c4e486171da63b5c18681d71006201c7678e191daa3aac0a9847104b627ac7db8053139a19a474249eb9b7e00dc8ff49c9801237f4054879d0dce17044bc80410c8218fc4e4913892f302a4373879d0b82255c1c48e5292af00246fe81b503663ae46df953913d63eda270c63d0c7e155c2ac84e11d9d238e16988da8b1f238c64986351ca6163c30c8ed08b1f18d472988e31926163c30b8ed28b1f00242c78dfc91c718d472980a90c020c8476996891da600246fe80410dce1e74320863f0b82185c52c9138918b12342d7458f891a52f2054c0091bfa2b842c78ed712ae02a446288e31926213408a48e39dae02a4462863b0c7a17242e386171da625e4426885310062cdc59e88e3168125e60548ed71092255c46287910c7618f44fe8b3b166a25e460586bb1da92b865708ed112ae02a446286e70dae2c5c76b884d192613242e48b3e95c302a43c48969162d255e054863b0c7a1f9c76b89570d761d844278b1692af3b5c05488c5001237f476a8cdb1da62c8c3f48eab2792515473694a504aa255c57088491d9600246fe87450ece0c0c74d8e5301ce0584a419245051e0a541698dbf258a377a4abc0091bfa3b5466d8ed30fd23aac0548ed710921f9c46287910dbe1ba43cf86d715c2213c3b6826b261e42f453689f51da21fa475580091bfa1b9c36b8957099a394c7db861b1c6e52240c08c1899b702a476b8849118a1e4466d848d162e25e45704b17918a1b9c36b8b1699b700246fe87e729792c5e26489f495c31f9ca4285c912d502a60548ed692d718ec31e8d888153))) (q (ReplayFast.packedGroup 6 0x54f2522c63b0c7a29f453b8ac313af11444eb8689166e2bac2e685ed1631275e5a08aef0bda2c724cdc6df0dd218ec36b863d0c821d143b692f52d660c4c2cc899b13ae01a449389630a1a2f9c35141c78c7618f457a8449161a2c2c58486890d1618cc587885f1621018e00480a928b20204039863b13de0c544ab809b008a3ef4031819d035e37ba031c9fd299a1e7469d94650f2218ec31e8113134615fca43817d148a071c2f38d671ada29ac347868b00c529164fe81af1ad5285e0d78e0093fb06bc70141c78f2218ec31e87891a363464a3c8d1f1a2e1a24405885f1a3902a64fe934b13fa4924054809b06ba071c285c19d1625071e36b80a928aa00244ab83151a76026ca3286df038e1db450b850b26e22b82285c6df0dae00244ab876d06ba1e2441b94550f3a1b9c2e0809b148a2a54531850b258a0c4c9b085f91641142e6ea850b1bad2a56496837f2a22373a50bce3f1c7a38ac0b0803b04aa142c716892d1ba2011ca03450b8076285a0e3c315038e142c71f4a178096501a0e3c0a928aa00244ab8315013651940e3850babce52121dec051142d071e00489571a76026c02286410c7e3bb4285816100a2042c52280350126379a054c00912ae0c5469d809b28ca01143c8863b0c7a190431f878910222a5459f81c701522bc4a428051021638fc01a80931bce270c52282cd25ea3a8cb1483bc815300244ab86df0f3e18ec36b86410f1202a20e3cb3f062a00244ab86df0f3e18ec36b86410f12071c054c76d25ea02a41b541c78136067404d8791062a1e24408800912ae38fc71d81c7036a32ac71987491c5e02a605b802901512cfe4fe9248962706d47194af1a8ba5214285c09b001218f4710850b2486155c8ab49fd93fa0022576c4790a0e48b42c94ae581ce03846dc4ae182c2054c70f4ad1809a012c7434a9582c229560af8eb0948b011c04d80090c7a270c0f882cd116a22ec75e930d09aa46744eb91fd007639c411a8e6e93af091c8f18a629387572ca7948c381d2539a2ccc039007637ca285ce3f1dce388421795b285d31e443cf863d0c820914174838e885f3bb4a768ede83bf1e7c3c8838e838f38f471f87e91c61026e00481df0136071c4fe842e8893344c589442f8c5207ea0e3c63b0c7e02040e34315aa360022064c109068d026e06480090c7618fc6e98657013504ae31d863d22f5026ea478e5b062a391412a803b009e011472b847b013650d472c842f1c92538c4e180eb0892230c9968e0d02164744049812b06fe391c52a92f6889303ac49194351cb2185428684af09760df46d9442f8136395c02780450c8218fc21780e51b66024c01a810b2a7a026c027863f0c82011472b842f01ca36cc049803502163834a1a8e59125a03c43c8879d0c7a09ac8c3847f1caa2cbc2bf855918e910be18a892d0136391c0258e5b1cae11ec7228255007610bc43c88d11c8e396c12a863b13de2cbc981442fa86a39640ab94de8137396c72b847b1be2142c6d980e5085e026c0ad815d1c965abc72c409b862a39144968e470096396c12a803b008a18ec31f88771d8a026c713844929dd026e4968e47009e190431f809b29d200d47068103276910be72b850b1b6603946f88e5b08f60c547228255009e011436f86e90dae538c3b6812b058a275c21794e91c1a06e40a8863b0c7e2914224c4af089110be6d9842f1529142e6f8850b02ba2b42285ce570a1603ac2cc8e48927724b43c8879f07291666496804f0c7e19040228093006a1e443ce879f03c204740ec83948a170df472d83151c8a095401d8e5708f6142c8fe893b10f6248c25794351be211ec31d863d1cb218542a7850d1a7a1662285c63b009a142a568d4351cb1270e7258e5b0f221e242c087e910222b4218ace5b1386392c12d948f1cae11ec3c8863b0c8218fc3c494351cb220440b187e915a24ba497a972f062a084c6d98e4d051e11244f78e2701ca12bc72a81a5009a2912568c6df0dae538c3b68caa9387523c31d864104ce4b04a2a822706b63934a1a8e591be2396c36f86e70c761b5c320949d0a9e06ec2678a7d25ea4a0a0efc0c903be39724b5c26f230d13861b2946283bf073c6f441c7888a1b9c36b80fd28310706320863f009e024c01a879d0f3e071c0e0811c829725ac64940c980121b7c31d863d0c7e03240a584d5233a1384a2c84490cae50d424389c303be18a4a0891492909270e77384d71dbd247e0a88da4902b05b44e144e18c7a13548ce8e5509ae247a0a5c0c90012052c270863b0a1727bc72a44e18012523c31d863f0012195c06086df0dce18ec36b863d09c205b457084f71dbe2bb457586890d162bbc57887690a161db2270c0c10dbe1b9c57084f71dbe205407a86df0c761b5c31e89fd15da2bac344868b15de2bc42708768902b03045708dff00723b7c37386df09ee2b4406f80470c7618fc572844509123b740ae847b0c7618f45768aeb0d121a3c5ba861310292b966e0803915a211ec37386df018213dc06f80470c7618f4257813f286a2bb457588871dba1a3c0ae887a95a318ec4f78eda829703240608009008a1e4436f86e70c761b5c31e8789089a052c48f951b291e13dc773943515da2bac4de86890d162bbc57887691022217c3b68b7512f9295e0a8969e912b18ec31e889493f711bc945491fa91e) (q (ReplayFast.packedGroup 6 0x144c22b93911fdd144e1718dc10aae15646e2861f091a4f2a0f6c18301c210546d780612936036c6d583b9125a36dc47e8dc705c6370433481ed0012106c02780d71b5a144c2ac8dc5091a2322289c677130507b6004863b0c7a010c0f68a82882b060c07080db03c236aa0f6c6451b69060e0c188c303c2060c1dc88c3125a1e443cf81e50729060e32083b90c764bd406d80090f2218f43c488fd0306379c6ea8645130a37840f685131bca105402982dd0d420dfc4088ddb121e1fa46878451029a3592350cde51bc207a40048dcf13da37347db81e6882b036c0c18513130a378400483b911fa379c320863b25ea3754322806100be035c3c8863d0f12375c334890f082a3654350880b12be1d9c8a78a39051e085220ac26b0dbe1ba43f38de90ece28e4191817d05ee1054431490f9bca379c3c8863b0c7a1e244088ddb0fd23652289c0db030626146f08009077223f46f386410c764bd46ea8645007e035c31e848d27ea29dc6eb8669150a23220f6c0db030626141dc86410c764bd46ea803f14d24fd401f81830c820ee431d92f501b637544c28a6900a213546f0800911fa379c322806101ae1e7c3c48de503da144c6eb825f06fe02246ed8165271a3732289c00908361914a54890f229e2414a828439067a15448a08dcc83db00fc0c18641077218ec97a80db1baa2614534811309aa378400488fd1bce1914374879f0c7a144c28a81ed06fe25846eb8ddd07aa52a4334890f183a453ca8283db042907b606d81831bca00241dc88fd1bce190431d92f51baa19143c887891022376c0a587e903da2cd2534c4d501b6378400483b911fa379c32287910f3a18ec6e78a69091a144c6f2857f0ab2356c0f68b0a94d3036c6e7800908360ee447e8de70c8a018406b863b0c7a29e46f294730ab2114c6b18a69121e19a44828dd70872097c2a8953d011205bc6e64a7981b600241dc805f01ae29dc6eb94a90cd22454468930294ef014c464498589ce298a464d21f2a790b8e2748a628307076c027803f012647441dc892d11fa190431d92f500ae035c3cf82e309da035416689851192298c0a3810300121b9c3ce863d1c16383c7088e1b1d1207fc20d93a3183a17040c188ca94c718f431f877c91930ee404980d709da035416682e3009e00fc8e88103125a23f4320863b25ea017402f8e211d1a38fc73a83bd1c0a065c77a876714c6048c44b88c90cb1298e70286410c764bd473a8349288e25847614183801200f431d863d03fe191443681831af123f6247889485c7024c06b82e309da0352202c41b08a50b8e32083b90c764bd4049804f007e4744496805f059a101445582e311a238b432c8e2a880b040c02e813885c70ee417182cd012602dc49686410c764bd402f88ab11fa234453184051cd619647414a639cfe19647334405876e1012522d5d102710ee6073911d01d23a7c27680e701d23a7c00483b90a9a3a8424685531bee05c4572911d009e035c522803f0126474408186df0dd2035430f81e50a6616c417796f50fce026c75195691d250ee60738ae5223a013c2db80e907723a7a2dbc1af033a37dc7db8e2e877336a4373879d0dd21e7c31e81db03ca13b471783d71d322bf49628ae3155a05f439383b9076e16dc2e08af68b6f2c0c31d8afb0b6e4782522c1e11c2504b631d863d0259276631d863d13b104b63b0812c93af041ca7c406388e247f2004c009286a018a4cdc63b0c823b3497a8a6292af3bb412a8e728b3321dc7628379833255b218acad106fe521a109c197020e532a031c009291e018a054c63b0c7a02a441e41c784b2094412b8e7528aa3aca054c3050d7d026e36f86e90c7a1904130824522d60de407f927480c7002431d863f0dae018c373971e80c7026c004879f0c7619043c4895700c603a407388c31dca3a7c04992f5016e39c475f81b52a3602a470083710a9e0d2454f40a992ae4b140be892d0dce1e7431d863d042617044f78d5314f1018e04d800912ae519431d863d062a34ec054949d095e51644f7807300c6071c7768ee71dbe38142a78afd0b3210bc22881130a0e38fc491889b273516662a793572a1e040c1848e3e838f018c31d80090f3a02a44f79459293a12bc04d8957062a51940f486e70c7a266c2e08599026e29dc3198a4514d629e43458689152a3514058920b0f9e269c49781c713ae14e42b04a9594fa217c58049d793ae217c58f85cd168529e659e8afd0b9a2c6a0e3d4650f3a1b9c2e081c714ef18ec36b863d0f122c84a448b2b2d7e29da0e3d46503d217d40e34a6b95f648c459b4a458f12216c9f59484838f18cc31d8b0b038e1a2c42d8b108b331e74373809b0012255c18a80a9293a12bc3c494590c7627bc031899b0b82021c03994cd28ca01143c886df0f3e1b5c31e86410c7e04742bf8035012602cc27b82270b3229145358ae114f211245848a95105d2b863ce86e70b82026ca3281e90c7a1e245938b1b0c66173459e8a9590b64fac5784a79813618ec2288aeb0d1e4dac6b84a6b95ea2bf42288ae2948b3b746ff8e1b0a9e53ea4cdc08100e61e74a3281e90f2218ec31e81130612268c2bf9487020605f40e3899b1dba3b6c6ff854f15fa2bec347952a933702044d1817d0226533469d86df0f3e18ec36b86410f1229143b6899b25ea5acc3f3837114f2) (ReplayFast.packedGroup 6 0x1149b38a8915061c1c32f492193a63bac511827b112a243c515871f0dee2484a6383d9113d248633b890f0e32178c501491b8e3e245637b8772921f28bc4678a031412240e38a803f008a240a486c3a113d1240e24f84d0919f01ec467807700f201d4b7148cf8bca26d2465d11b10520f8c4f348c9809247a2461c7070cc5209e41384d0917f18dc90d4895946a01dc03a807900f65b8cb7b8a11136a17bc2ed8a14910b141484d486d8f7a4a32413c49b0a651c3e7898fdd03323f32350c451235519de03b807500f201ecb71430987e60c2231ac63712ce234c88a459390b25ac220ac7e50cf60cac6d143b98f821c3a1d0c67b065658e2184c27b0e2e531a174c05300a21e843c9839485c7014c02786ef0dc60bda119c13f09ae248200bc645002e57920ecc0f303b108c60c3833b2599076624084e90a5d073601b804729210706041807f021d030e06f81f880c34b9c33d93aa80bb054c48d405794a207ba00cd70915f1004e02e81cd030600647068013007e035c3c8878926fe07ec7f08085010605b47d6883d01520704407876300ad017600c8013001210b437386d700c207340c180191c1a035c7f080191c4207340c18e0d0026017406b80090f221e2470f81ed0a9a02bc08e8e1b02fa030c9a789a3102212bc70594970606548c6b541cd830600647068013001210b437386d70c4e018670e80df154a373a00cc01900c2189c06b820d00310476373879d0712045e6978115822a2652061c6d70f12331c9bf40618032004c06b8009085a1b9c3ce86d709924b849a0817d0b82275202bd4b91bb2037c74f40198026060c3ce879f0c7619040ec8e2702120ee40c181d91c4e04240e6882700260174030805f01ae00243ce879f00320094014811d017212bc02b8e4901ba374c1718e550836045c061848f12d6392c11893a1059a23a44819361074210d428796d88463060c00981cd03b2389c08480190f3a1e7c08e80d70052454c41380571c9203746e981171c8a009406182331c8e07fc1718e55051e017472582312742234445f88ab25ee4cbc19e94948187060c004842d1292030a119c48f04c6461c17441178f221e7ca2a81e5071d030e3ce86e70b8218ec06185e70baa349a061c8270c7629aa02bc79d0dce00a42e08e27001210b431d864125ea23f405b89491c9a06a453540198306389c009803f01ae18ec32081171ba603740488e4925ea23f47228057003201540578481119207b202bc641022e18f416e81e6803300240c18e550836396c02b805f007a391c59781ff003221b448b88cb2952030c11941d98026060c004842d0c7618f432081d91cae1054184811700a601546e980dd1c924bd447e8949165e2a1220ac18303b2395c009863b0c8204340ed8dd301ba392497a80091be2154c216863b2d6623f4726894903762bea0ecc18303b107360c181cd082a395c0ecc0df01d6374c72481d91275105600980d7039a268c0be8183001210b43cf863b0f1210540868df10aa6164c6a18b030376393415c894928720dbc94f8be8882b060c31e8309022e01cc02980551516374c59780dd112a39220e6c0130306017402f80d7001210b431d86d70c821e247138109082a18d408b8dd301ba392497a88fd1c8a25240e6817d105e1d9c18e8325059a097c7238139119e19620e6c8fd130a073231ac01301ae1b9c3ce802922a605f42e096d08b27002472c81ed0a9a02bc69085591ca910560c18e270212004c3ce879f0c7619041dcce5701be03ac6e98e49022e4b1497a811d051e0ee40c18e45125a391c02e833d25ee4e8445f43b9a39254f20e6c63b0c7a19046cb81e705ba2cba08bc03f0c8218fc31a4013822e004c07180d91bb2060c0e78e48802754f41dc811701b2060c06b8013125a4dfc6e94013aa7a164c47e841503da02bc08b80d903060174030805f01ae00240e686771cb2391c5978e550836156422b9589122a004ca8a46778cee529c6f4467784d61b7c3748767295e0c8a0e6c11701b2060c3c8879f1c1a07346e741ed8f221e740f6857e8b27045c07180d901ca060c72b8de31d3e24b43c8879f039b07341ca4415822e039420a8ee901ca060c72b80e32d323a7a20ac3b901ae3f8420a446789da4dd220ac48d0772045c07180d90306035c6e98e4909da14cc3b38e5c8773045c1dc861f01ca060c72b862f1dd10ee608b80e503061e443ce83b90afe17cc53189eb1cad0ee608b8183077210542c9867708ce189c70646778c4e39622c9c009085a144e37386d709a1119e30980e301b2060c02e8061001218ec31e86271ba6392472a88fd125a106c2ac8b2f08ae33446b1890d086624d42c944158772045c0728009085a1b9c36b84cd1c3a3b6c77285591dca002425e854d197d0ee608b80d901ca18f431f80af08ce13d46f14117822e37040c18db3061a073c6d580df1b8602bc0f6c48128e5045e0c18db3022e073c6d5411783da36bc0c18db301ae037c06e8dc31b72189c1dc81fb11fa371c6d687910f3e1e24042817302ea51cc9748dbb06de20446e281171b690ee606f8dc301ba36e40c18db30c4e1564a0b8dc483db07b46e180df1b56060c0e78db283db060c6d9816d01ae22120c1c0610012038406d83b90306526c6d588fd125a371c6db82e31b82106c33484151b5e076c6d8810903da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46d48e9969a90ff261c43f4a23803612349084a1f82aa04e250dc1570ab2135c57649eb8cf627aa02ec10900b9005e12a801693f701344fd4a1594e20022508c4bb153510963f18424902f205c8f04a0f8f522eda504c71f2d6d281640d96e693bb1cd44ee48cb832e232a0a0d43502811e663cc80609407209494340c3808e030a054c48f015126c62e489b08cb3176456f400b82a2002a202c46b08090926124865893f31c7c5cd49f381b25ad23c5c67b251d1e1e33d90b486d719ec1b543718cf60dc21b6c67b06d90d563c387890f161e141aa49ed8cf6497a29fc81d0a7d27ae19594b292eb19ec4ba49e98e162dc24f3c6e32cb9277624d95f093af1c2c8f849d38cf642aa4e8c7212ced0d363dc834c8e5f206c39749c38f524f724dac03d29e926760298e64932f301c0044079803612441368a4c8017041409140078972002c44380ab000e004403c49958846195a4c2c2af246525ae25c83788a8315041f683eb1695257e649893b894a318249ac3f31bd524b61f8905c8ef31de44d4492180365874904490f8bb2297a486c7bb106d240e2a9810502a24ea247dc7850f1615fa47cc3f11bd50dbe33d836e91b3006c8cf91ee8d5f1344267848701e614ca25ac6af0969233e00d956a8b3300dc2cc48cb81b6275a3fbc0db138515069778a9c88a7224c48980c70022114a21cc41b08d610e20a0c171091216c42d488010fee20240a083552732150417348bda69e02e415b9536912b020403f86c28cd719ac45e84d890eb0e2c95b838e8f4f1e9c3d88d2c86f303841bc486d807200dc785406182e201823bac6f50f9a16249f846358df609cc17e829a896700b4018819488bb03cc9ae43b988ea10d2140c719050202cc16243a1835a536a16ec9b323fd0a660ab813a8527006c044921f04da2032090c01b01fe027c90f880c80f70e3c16e839080f300f425c847324d9006e00d889480ef3cec0dc8fd880eb0bf4a864045a1823d8414c908c80874d241fb40418cf64f9a01fc7010c690076201827711f5006e40c801d00ea010c03c886d0e5a006c4658323007e288c020840313f2372c8eb89d304e60bf4022404190da006c465803f14461cb440c804113a609cc17e8dcb008b0ee450d801d00ea01e4191804313d20844846804521120f9c4da404587b220b4022404190da006c4658a23003a01d403c8323008621d4ad091d713d20f644fc84b1241e26b441f403f94561f2401f89a912ca007403a807900360c8c46583b910da1cb40218a2314361bd434b874d05fa274c43a95a123ae27a44fc83d9110900fe436872d2df24734507401f833e40ea00dc45d145e12cc3ba8077008200fc021807900360f641498297074220c478689e907660d0c7a8401b80362174a1d8a1480371dd41dc8a1b0e021c2440f84b305f221b4139828f0e5a007401f801b003e010cada807b13d20e841f8828d13f2100c3bf88f91312124c6e5832b0de228ac6c28731072e496450f407b8772286c3ba807700ea0104021807900f608447f989b502425b8a259c77509660f6446783b9074220c446c828f003a01dc020804300f228f450d83b30422421c1a18fec91b312cc1ec890c919f12cc1ec845d119e0e844f948cf88ba12cc3ba833d13a112ce22e84b3145d2216194932489672214436877504e61cb440c8709008b0ee4147801d007e010c0228a3d13d2286c38082110c6a3d3c845849309662362442c86d0eea09cc396807700ea01e403d867b11960ee41d083f1143626d44fc84030efe234c4c48dcb065656645158d8514061f243d4839727d61fbcb4496e28eeb11744428a2f0e12233c3ba89d2919f21b444288cf074227a451583290f924c941ee89b4919f221422e8a2f10631c243dd8830910b11744428a2e919711745174885910a274c20383f307b227e44f4886d06524c943e48a2a910b0fd44e9483190b220c243ac01d00ea01e41fa83232b4121b600e89dc8cef100c33b482984fe46ba3bad4c704fe27e2379c7312dd919de13b96848cc70f8c3ba445da7ee19da00ec45d1b9600722c9c71f0e99101e384859286130a1420393b6803b19dc22e8895008601144f487b9003a274c1848a1b0772196c3de86610cc61aa45178a230de6287c1f4871f24d50c264e98211105228bc4368715061121b633b845d00ea010c022807b140610cc84e885b10b2285429a8885144520a64e98643112a0fa443a899f132e24e488491190d0e4d9c9058a1e861311749c9859300ea00fc022807b104e132a00ec9e90cee117444a8075008200fc00e801b003e010c03d827b1dd6288c4148a1b119e280c38c9321058a0f6417c886d145e207c184817d12064e4c4da89f9032a4ef45088a150242281429981810a023f42436c6f50e3e00fc0228875133e25943a784f9099520a6021804510d91e0e9b382431012104c98e465f8092295a22ec67708ba22544878a2b0f4e00fc02288292bf2265c88495dd2556197c34393671512293cb0785e31485197e44a890f14561f24414899d12aa267c49c845d0f4e24843c195c288bb225441489972212482c4148997221224b422e95f5143d117651588951052265c88495dd0cbe1a1c955899d12aa296c5418a4b229a11745334829921e24843818a2b0f4e20a41ec905d0742232a496c89514565774511465f8086) (ReplayFast.packedGroup 6 0x97c044490783ae40ea003c4b92ade001c4438699120e10ea736ce6d19253a6e09e8f8e99a311cc668415b82b605640a890169d333a9c75287a292d740ec7b0896b218d3a4602980889d1f45e439c4e8d8c1e219a744c0d901ca3ea2729ce531f32036479d4e87a19e018c8644d298fb634a2742d06520d2405423d865e9d07057c0a98fc29cff4c449858fa89cdb1a44b214e6b8c2e4332732c26504d60dba729c0e101b63c0271fc61921a1232e7d5906b1ff2232c81d4827904e14d271dc6d90dd6133a65eccbd16a538e617e8b909c6f095c0944e318e7a5752707c1591c1d04a60ad8129074538b627e8c4e9c5703747ce4e119c222d7a70fc4c327dd387602a847f0111386e0ac81ee9c33011c7c64e1381ba038c77f4e1185fa2e32707c15d02a2406a705c0c71d7a3a3a700c15302c23f126fec6410dae1e7c951836e80c701340314df596ba0bf45c549f5821227d26f9cfe90cbe40726f7c70b2d491c4e38987bd225937b645185a90aae260a6f4c98325be01926f3c4830ade05ac2d74de5807a49b26f1c79b0f1e0e3a6f0c8a329b1377e41086e10db2207c432886710061db26eed6990ed9376e7138e4b1be20db4726834303422a726ecc84910c9375e36b86e70999375626b8235277610126e8c0e510de21ec75e88872ac213ec05542af855e565a6e7cdcf1ba2096412590a69ba3373c84f824f2161373e126825b04ae428a6e6c1ef227e031221cd3790871372e0b582ca91d7096caf148e984a6535c47488eb1146453ca698138952b0544a8c94d886670ccc54a45b58e1e06c42da4dc5a206507c93980332841204e0d081a51e151c3e409870e801f0b4400746678332065c7904551a27a3f8200ac6670aa2003400a8cd09b83055c3bd4dbf8aa612f40dc8ace9b7736ec25d84b71ef936ee87b84bd1f0136e67d584d7219528be1298257211901160228f53145d007e00f8f609b6f2afc6dacab90bb22b226d7c19521c600d26d6c1bd1e9936ae0d18fea9b5319ec31e87e326a5369e52191c6919f05cc07e88ce8cc709d4331481789321c8440b43578cf60d5a2cbc1570ab2165a585c04f161536960aa81050686049a6d1c265055a0c92154c2a91b3b080c1124647821211e406496890c8d365612d803902b64daa6c6c6e70dbe13da22ac4d7046a4eec22a4d8981f2121cab9476581fe1d94247852e85c308041708053091619548c2966b1486551a6c2c559020a16526bfc1750b5135e633d928896274c9c3a48b129aef22fc4d34d718e825aea6b6d07b097a3d1a6b5cf9d20ae0b448324d678dae20ba6b2c65527d9358e0298263011120ce3dd883295df141427d8aee95d32ca456a84fd15d1356e81d904d0e9241426a2cfbb13e63e026a1d54f2aa2065269ec67b065a0fc47d34d3b87ba221249fc9a50a7a126449f4d2fa6d2461468e4d298cf60ea440643bf84ee100c1df4d21ac6e0fda68fc85d2829347619583a906dd346e3d4890b12aa19243f6820b072e0daa68cc7b906524c8a689c0852521343e134826f06dd128e251823d26b1340619488be8d4f1a9cb274459848611625dac7250e3e2ed2670c35b0449336e3f287e322ad277e070819900b925be1358267058113c6a9b84f08eeb185c0b0857c8c8f055c2cb92470531140e07294ee86770f549d7879f06762b92148c6970dea1ea431b89df13b633843908cdb172a20643e4877517121264b2489a92dd24c5c49c896512de058c32386492cf6164c23a82510522140c92a4775970a336c5ca87750bd6595c5c34cdb8eea17bc66d8b8899c31dd45c18ce10bee2e52670cb830eea1a5c5c28a090be62e1a3bacb8b19c22e0cad6877512e62e5467fd1092bb933865c2968919b65ba45c4860317291dd65c58775170e336c2ff8b8899b750bc5c24cd1aade12e49c54cc78212061265ecc4105fa2e02603c5db2e112fa6b8287d10f9e31d25f3c943128e2ede907853e97371c4c9844a4586560daa007c24b27022244062800d001e29125b8c1712ae1116639d930708b2034c20982f7050e0a0c5688035028e4b1a59fc26506d52cd63de880c89d3120427490b896570974ae64b21903e1cc438486f0963f0bf4ac2442b893a10aa58ec0bd017e00a495f4a138fe20182500c6b10ed126ce5008a131366176c5034b1b8faa203a516c6b114fd28a6243852e9403280450385e7136528065168a29140e4e4c50085e513652c4e4c991d324992c3e0198203098e11124fac155143e540c8b449198fa6114439384990a7a246426c409b93ea26c46bb401b8036026a1dec01b07792c2e00d92229607006ca7448e78036239a578c01b2a512bb600d96f48597006c1654aeb803644a2572c01b25492b8600d966895bf006c6ce4ad180364542556c01b22712a9600d92a89537006cae34a95803648d2544c01b2be52a0e00d957c8a3b006c28e4a75803629d253cc01b215d0cc600d833094ef006c90f409f8036027a538c01b1f7929ae00d92ca94d3006ca064a6780364f5a52fc01b2811290600d8a4094b7006c91e4a5780363f3a526c01b149925f600d897c94a3006c8824a4f80363bda525c01b220d128e00d84a29487006c8ec4a3d803645aa51ac01b22bd00d600d80348113006c04445d18ba22af214bc297231d28be7b7829521290ce600d879b06760ce413f92a49457)) (q (ReplayFast.packedGroup 6 0xa48a985128b6b176455c45818bb2170c6444099813217dc3018117109a2144190444187fa3a0a154c7110cba572415484c6801f055400740bb812a02ea1abd435087d0d06265802d09423a5a04cc3412a121884190884d068202644038843109244f40eb83211fc2268c66f835686831884190884d0ff6200c3a2913d2e26212404c882110260d040b88b71142604bc3ff8dd686830d04962913d1fc21d14b89939d07a60ff42da8db6868344f47f0874527060c94b8985810c0e079c0b58dcb0b521ce46db848908822bbc17288c107a60d02409c6210642213430389fe8e270cb4b5045e985a643ca2eec1b51e2d13de0d481bd1e5101de03b81b3035e3c3a21fc6d70dce13221a0c9190d1230745b08c53194e205c64142e59e821d245774229951e0bf454b41df86560db204dc9b1013617a42ea8cd4813313dc1728099016a208442a938303be2dc42b68a130dce19320efc1df10aa21343a28e8c83bf077c424874505ca026440387f10ff621549c196f1108a177421f80b51fc2213440188211b6e0d0411487391026372c9bd8eb32c1517760eb81db0bba1ba4a3594b505ee46c22eec71910422ba432894231b4d08a605a8fe10e8a5c4cb7893830b0208a21a0c79f2942376a114c7451b6e1c64410822926a20a948d8820911b20cc6a508ed2845336dc6cb82291d0a0af60d1902c845336dc6cb80b3104252841a082bd04521274198836c8683181c1a042298452081415e8033005e2df43d1443f85ca026442a96f10ff61fc440388030166208431d8713173610fc260821d266e00d4423919e8133026427bc6210641026642a913d013205c442482e51fc24d2c9b895a8870b0e1461d968718690e161c28c950bc631821c2c5d70bba31aa04cc855227a4e0c40182e51fc24d041be80990e72372cb05409985ca215489e80b90132213440381df104221146db838506da0da43cf82bc870b0b9442a913d017202641be874526ca00b4b65884509ee213440195a30e2600ac9a08fe127061fec40381df104216041c28bc92a6e0adc3038d9706810b764db82dc85cb077c3a28621109221141909383100e213468486d70f3e1ba437394351dae4f144ce836d02e2288c2668171227a3f849a58ef724120b92684c6210642208450986210642077c426913d1fc20d5e7418db683bf0d5c0ef94350f221884424913d0642201c7548d092ab24b9a754c8490f221e7c9fa838e9a130ae40be86e70f3e342404a8ed483bf0d5c0be94350dce1b5c0ef93f503ae133474741df86ae188419088071092077a747d20913a90d5e310835697b701245ed4df39d0a37cc2a9907d20c21d2483d470f810201f42d646b3807a00dc754440b8912108c173435786420d5c40381d7109a21243f88cde86af21141908357057e0aac41086f108161acc30395490e1d102e4248321109a1fc44038cde86af2114205913d0e8a0d5c38c8eb7099501ae15a806a86af102c41083211006201c3f887fb109a21241ab80611a121e843874813a4e23a3a387c7fb1dd50d5e190871327060aec1ab85bb13a90d5e1ab8e1888174e0c190884d0ff61fc44038803227a20843a28b7109121c3c2d4816b08160b9c24e937b0646213468e8f368817208415d8421088e29fc205470f8912580c2218b9b08420aea2dac5b50e1e204cb028fc69e6f0fec52091c69e2f06cc0ce8f2e9e1b06e47a34ef7a9923b4e72681a91c4d2f561868d8c85cb2af41728ac88b8f06cc78d434186d20d045ea8bc70b8e2f12326c0b3016a19326cbcd971da53bae4268041280a0fea684c36f2bde0fea164c6d70dd20b2266fd3d10817102c1fd4cbb854a0adc37844fd9976342465d84fd19bd3b5e36b86e9058d3b5632680b89da73b4c0da81af20093b4e83b81bb1fd130c636d8c309da31b54b284e839da23a0c0dd81bd1e153b460da81af03663c4a741cf3f03723f72673c6970d22339a512c74514492bbe57781af033a3f52577ce85034640c20adce8302b52ba641086510c0e2862566c74515d22bbc2808acc944b2894a204ecb8906119215dc2a7057539c638c84ce9c7306bc0d98f1e9b3f0cac1b74d9b8e923cda6cbc7491e8134460dc8f4a98e71bd43d493d928052e361488b8c981338e45b248418e3e344240bc27507c6205a205c40b25a90af615e884097f71b6cae94919993231cc6288919190126ce23b847121e90d0e4d9923886830d047659001068a42421a0cecb06860d047f84bf18dee502c7684bdd9b36367c6cb4bd597ba30245fd891917e1084e0ac8212979318f46fc8bd51ce23afc7578bc91dcd3b463d986849d9f057c8fd4ecba11e3ff41a490d69d4b00e401e80371e2d38661c282051d492f6e0268e1882b7056c7e081551fb52f563a28bdb0a022f52599cb3323f23272754cea91eb93ae601c803b006e3c3275bc48d104d30ce280850518653ace307936091831b744604e9f8fbe21d2705c0911c152cce34b8b329be73a1483f90711be63a7a73fc0e71cfd3a167428fe49c5738ac73f4e8382b23a0a756c1532ca607ba755c25104ae4152715c0eb1c553aa67bd87491ef1004601e887b110e12f4aa6801124d93a9632087a29d0b3f643a48fe89be713e46f987491d0904a6129834502512f261a08bc90d122f2a751c03b0c8a11dc7c84e9fa0fe197c80c4e9d80a6) (q (ReplayFast.packedGroup 6 0x2e8440f86010ad20184a718d9b15dd211e3fd873902e2132c24494590b62211c3ec8ad48ff71d143fd8ad38c1614aa3fdc73915a612340b885b10fb21fec56ac17125ce04bc0888e6295a71234423c81f02e216c43ec80610ff750d428947398c1634843fd87390e8a49a478784cb18561fec39c8ad50062168442380ef03f5211eb5887171e1e132c3008ad3019a211a56acad51a43180408b4ad58ff61ce43a292691e1e132c61580310c021ce43fd8d212d621c5c78784cb03a22b52690cf0f099649a43a2810115a630ae9278ae795ce36aa569ce2b15a51fee39c860b0c021d143fd97148e731ce40ba8ba1006218046ed8aee975703f42994ba190064d52473cab90bae2afa39cc0311c560f0e3008aee85df0f0c69041498ad6079a018c1db0061040e6b182ee80631834018408baa965c5476a40318c02542404587450206552c473811724d23c5c927803102923f84a198ba1136e1ce42a98daa9743182cb8a48e78c16040c08b87452e2a022c78784cb24d236ec61e8c43188e591c61a41038c16239c2cf95090116040c0e1936d022e5ac4615871715ab27c4423c84721a23c64566410391ce022c0ee81032a12040456a49b383ba4f42473c08b0e8a1fee29590a1022d022e0ed808a8683207c1f983408d674f441fb408b838a022a2f4c32b07ed134e2e485df0bb63302045d5090c020774045434390561fec435434189a60652045c5690c16022c3c691be8117022c3a2944281170534401859f0ace0d0c653815b17b6158c1a0808b11ce1a4c029947722fa528ca71948b287a3b348ff408b8686167c40183410b42159c2ab84b32b46022c081d35b237d022e5ed815b194e040474286b3159a37cc0f788b511463a6c5d0808b032a040ca5b8650811707bc45d808b2a9e373412391ff1d0e26cc2f44ba1903e27fa1a0c56306ae1a4c1a0935b1bbe46221a0c3411c7656c2349c825254d0d0e305848d0e8a5c4c9c2971501ae4fd479981dd0ace1fc440187e706861a4c5778ba11e2a0b4c436ceff03723e1a349c86d20e22f6c0ad927715de344479e91a12d1a1a4c632434397b62bbc0d78e391e1606cc12c847106863c42473c8250792239c8c4400380063fba5d0cba10b92176c5cf4ba19756173c5d04f3380ee2bba6d5d0fb1b56431a797cabf1e53580455c4cc78122331a78fc61926692b5608b8ad321424d04b834ad3822e49a4b5887150e2e580c05f8dbb159e2b542e18ad29e2f02544d183f303292bbeb468ab88e731ce44db8aef035e186478b4e6386ca01843c386d90dda398a78dc73f22a53c667b081b91ff13c5e806811920493c3e93484891856580a67bc7412caa4c0254dd65515352b9e4db8dbf17912b8e5718ae70bce175467b495392a61922755ceab20a6094c82d4f0b835e3c2a76bc41313e133ae15c915b00fe089a673cce719d535b676b8d6c9b3706740d98d9b1e650c4656895f6861f0c4418780889c6b207c0be8a1310d1376e317969906ce4db46ed8e351e6606e47e84e359b3606e47e487491fa9366e6cd8f2a9bb7376c0d381a31e35376e0d181a71e1e1d2478f45f79c6a376c2fb81a91f8d38d66ed85f71fb9314e0da819d1c6930ce6198c529e1b29c472d4f0b83663c62715ce2b1e163ca40dc8fc69e17069c0d18f0a8b8f171c7868fe49e132a7455d8acb15562a5c3e888849d0b01dc68887491d0a171e0d785c69d0b01dc68887491e1a3a12172c2e50579372e37a86fb16bd33be0d18dca99d733bc6754ef7821a065259ccb39274d3b4e24891589d6f1ffc8354d0587fa0fec15c836e95e72bcc7698fea95e706bc75b4ae795c633ec2e78d0495c72b8c57985cd15cd3a2606f80eb1f55344671c8d111fd1394e0ac94069a13038c07290d08ccf038c74443f987f2199c6848fd68087010c1fd4b35a8664d1c59a4e139c26394a775d13d2e253b5e25d84b71e8536761f083e516cd33566ce86f095df329c39c89b729f6335204ccaef0bf60262769c1b5200d3ade0dd90789d67518c754cdf915393a7e0bb85a89d2f039407580df1e0138b60d58f6089a705f432840998faa026426981dd10961b543038e2c9cff108c2a44ddb837617dc0d1902a89a717ec2694dab8e9243da263d435098d337e6ed8dab033a3f5a615c4cb0e2a49a4267849d088d17be2f796d091b330ac63544d389a61d1489e860f2e2506b60cb81ad20891cfe38c82ab0de119a633490d489a70c843ea80990e7e236426985511d66105c19087d51096079c0b585a909125602269c8d9082e0c843ea80992706484c42584d30912337c2d44e2dad62045a2dbc5b71c9138ae0d7819d03663c22709c0e71c25376e0d78dab9b5640ca6e5c1b903763cba6d3c19f03423dba6cbc719058d34260d58f3899bf05ac0bb8b7c99ab409c8108749204919a685286692195329e73f8e2a801f03740074c539c5a30ea149c0f705252f267b08f850e923e025bec9871d3d26de4db8ff891b32364577c5fb064126de8088749201926c612b91fe90273fe42a990c6857b204c15e8fe4933b0accac347c58f8a435248cc7450c7a18ecb8b8b1691b317ec303841701321f5442586d52d6227fa423c7451bea5bfc2e28cbc902f03c41494813835e06747e847ff9ff2065c81d4739a10a41aa301c2231a3917de0d781b5033a3f32098c1312a8a) (ReplayFast.packedGroup 6 0x301e60985db15551fbe97e87d112fe1fbc4428f09180e2e123f7c7d110324ae43f7497f9782176c54e47ef86520f7455c8ac7158214e44bf87ee9c4b20d448688689c173cbc700c5db1be7177c61a4ddf8b12160c6a84dc3982a160c6094db5992a2afc1f58bc69b3b1ec43b94579850615e25e8cbe3192a2afc5b3c5e718c105261d881488a8315045648b6707ce2f421f1c3e31b3a2d3c1f68c2287c72aac54783e315911496292851f0111360604296829adb07740eb93d0971f2e3c30b861921d533c62c48c20985709648fe4c27a1fa420c30a908097c736d42f085db18d50ce619c861097b332545ae83ed157d0cee06d8e0a8673209413f870d06720cec0ee9284971f41d430a907296f71aacaf34b6ba1de294e30b90788bd31d542f44a398db61b8c3b74a1180123a8c4da8e6e93ef307c0c08c84814b029463f48d9a6c61dba447c5e10b923602423cbd916d64f8c61347fb8b92177c66c475d8e161bbc14588c109a214948a944bd801212f425b8dc28d7b0534349c413071518262e18c128bd31d7437845818b022362081c27b1f7e1cdc08145a1892212343b6459f82e258822b1c491091a1dc227ec00908ee11ac76f423984720e2a24ecc61192a178c61d431787fe0c5c18c808888af172c60744218f662f8a1e3c8190f9e498490540cd8e6e033495742ef8e1658420a4c3af011101ae60f8403171d00c63a2803100d618f431d8009085a0bbca0b81491da610fc4ce83c71cb635b467343c7801210b421f863b0c7a1fea0a4c03100d60bbc2cf85a1029212744ce874502fa0c7431d863d236e505cb978557078e201c210973517a91086004842d0c7618f431f8461084213f45668949033a50f49a58a111b611086004842d294600f47738eaf1b86395c76d825b02be12f40c18456829301ac177842102921276004842d087d1086177806b001210b4018972f0e8a219c2108ee312c2375a210c63b0c7a1d144338ee9078e1274abf43c79dd2002421687910c7618f43c487450b3e168440b91b717aa256427e42ef806212343a28f890c120bba1a1c36f07fd0bbe3a28031091a3e2403580ff001210b4b9786df0dce1ba43cf86d705de05f47128a39063a3a744138847258a0dbc5bd82f685df23f4004842d0e8a219c77a895919e223f431d863d0f12377c700805514a62a12035c60b0c1a348440f806b00621d1417782b505660ab41a194170ad201844478f2e868730ac26784cb068621a4401842109120b9a177cd210e8a00c41e3855700d615ac2b4881f00c21af42cf831d059a27dc3dd9189100e158c1778df30d2617a26f9d41703ce54941c549f78f76505c40b90a1133a5c1c56689f6911f30cc2e342ef8f420bba1bac375099d04fe09f888f13e5205e02788168a0b2124433449d9cda141467343c78d7a552c90685b086eb12749ca41498bfe27fa035c745006212347c4938909360dd438a86091c4a37cc40f84eb231201ac3789555078e01c41fb8e2d029221a2716c48d1be638042d84e258d7a598c9674e018fb2168409043758e8a00c424683751f1137ce3dd85b09bbf12343c887890b42006c4064d45868a4232167cfb3059e0b4c7d249f7a01a35144fb9024952b42cc8108a951ff1115623684549bb740247bb819f2095007e00f8ff89987324c2528cc29b9f38b47fc4983914622d4b8644539306114c4544457809a21dc0348905122e115a6d5c25504b6373c1b9908688af106c9b984569b37042402b813a9acf04247f74ce1801210b49c285130a5530ae78784ca97fb225c45189828ff72ccc3fd4a178e92285a19cc79f067108ce23682328a87206c2a1459788de165a09ec15302792c7e37d8b1e967305449d84b2181ea2ce2277c80909dd2c5e0ac8e0096071c245fe4ae78c7a2c8256fc49d2c952b561338ce08f331e4c3cc4ad3809e2c0a48cc70715bd20063e092948243123409047398e6e5b5a335c7270cd516660708598846703941194385ad620e121bac5fd022d0b96a9b8f1a82931f642b19636806300c44c8803102920b94077937e85cb0dd401881770e7216c492e8087091a0cf433d835112320b9239cc37502922b4c1be90a11a410dd60188745100e510a172c5570ad646247048e5f1c4a06bc48f414980620524172954b26fd0b9601881492c660d9c400414985ca2b5439c8745006205dc2d8808728861224aa58149012a4d0476a849f022e586c8d44149806205dc9aa874528862c5c3008149022e207c92e867b06e91ce656a82e500621ce43008809100e2c5c08b935b103e5bf239cc0311012201c58b86010292045c40f873895ab0b9401881770e8a2b4c9aa85b10912132ca218ae695a70b9401888018c02201c40481171e1e428457342e5806205dc24685b10e8a180417281168e7320041bac56306e90b9640390a115a500c6300811705ca1ce440f8ba10062211c03087d92a9500c639c936d00620b943008cdf15dd0b9617287450c1a219a1e1c3f525890b9639c8c2b0e8a18342b482e515aa38d41ab8b1c85cb30ac39c936d0e8a1834434880300620b941e14c2b8e8a1ce4246860b2709211e0b892e707ea26ba3fdcee71422371a39cc8470c0227fc3fd8ba10e7215a456a4ba18f12359a56ac81f00c11fee40f87390ff63f849b8807f2a961f6455480608ff700c43fd873902e2)))) (q (q (ReplayFast.packedGroup 6 0x17dc737854b0ac52ec697383fb0bed284e9048823100e284c71585f71cde152c6824b9b82e22bb469445639a0a0acc2b1814894971cdc189952c8fe3401c83c81972089131e3e887cf1ab9102e20584c70882154452587f1270644f430892e5064a47045d48f40949744f4525886719be3b8cb854a4badca219c9738cde898f35dc40f840b0c224e0c89e84410aa22e6c1928a4b09361c545d890a1121a38ac7a0880710060fdc93f8c911bea1d0417284c71bf92ec69c1913d16e205c42b689af2c19292e89e881f017e38acb858a4b14252e6e40f861102fa2ec49de8da30bee0f645cd4da382fa207c9738a13257535de2058611270644f422085511aee219c24d8cdf2e162dc40b8856d135e02cc76a440b82fe127c3028eeb104644f422085511e121eec89291e70e2a48248938ba70992200c5098489081616a46d182b902d63d0496281e71922104c6fa4f0990ce4824893879919bd1fc60b892e7025e4b5c1f881110fe24baa77bd09920d535de433970b19be02e40b89498976331fc2e98c3a973731fc6388c19235a2e2a359c71f1761110655f86b3080e110408a46b388821844a849383227a15443598b9b13460c948e08077175337d46484b9b822e29ae3dd899987e65b32359c4410c22542489e81d703ba15444cc89a30d663a0a4ccd383022e207c3dd817d0e2e5ac440387f12c0e1d045d44441aa1244f4b7881d703ba05ec2a888230c0a063c0c685bf0b7a29ac5cd8407088235dc64b4441aa0226642204d77983235dc1f28c949aef31c45c587d11ded2e6e64b8eeb1046542489e8f091e1e2e9c8a987bb227a1c5cb66923b2d62200c3f887a3064e456c5cd881918c2313c6388bc7191a14e492687d11aed3c3e9a085c7186730cc6484f09aa12219c57993d107f53b4e769969a9dff0f641f096cd16b92abe5578f6e9def3b4c96c4ee382e226ba76dc3fb07fa0cbc10d836e9497002431d8a4a868302541a089a29da7445c1df4eaf893e53f26b0c6392432569c3e78d609d3b306464b840317151b6e36d86e30ed13a6e4f891f49d0f39bc2e04e859ec63fec0cf903c9cf32f543084ce39aea174c6714ba98e762ea2737c8230db61b8c24f95929baf2c5c7078fe69b5730cc62a84fb188116462c8858718f1334e12c8daa999300242168dd696672ccc64d8d251955312e4b785011895162e664858a997f021403e853284db09b4408496f98ce160c63b458b997e162c66943b392de0b041af83b29cdb1e243c88810852f095c14b4e6b84065cb2625cc490b06312a731c09111c5038e07180dd01b23caa071cf9301c63bf272bc6ab070d38ee38488349c5b144439a955f2895382e3ed8ba49ac7122c6b14dad8dba1b943b64cc98b12160c6644d0d8ece219a617c75f0a550fae040883c87d336b41f583e896a3025477b49ed8d2e27b23bcc6970ef10fb6685883a87d736b41f583ed16992a4e5498c2f07da0f945a84c2f96f20f846174ce59e7e069c81546f996f2343467286f91765377e10d8a44955f06cc83c4a93965a2abc54943e995420fa45494dad96f22cb41f38bfe8f871f0c2a6854f1ffd35ae2a9900e9623160c5884cbb99762c02559c0ff15650c7e132966b2e5a461418f820326b132ee2c48af4954f03e4553934e956722f465d8aa7a4fe4d8a168caa71566186430a8f9f05a24162680cfa122a52eee0da8dac974f1c54afe4aa79cd62a9c8324b418bc2176c5d34ab39ad639ac30b90ad05a23ee2553c61520cd0f7e5dd8aa716820f7c5594c0781f24d025e8c0812d2d2ea63ed8874974b19ec9a94b9d9efe18647a44b8f971e162c2c18ba8971f2e942c48b9c92ff378445a47ed8f924f3c3f6422d92fe08b43c486d716d720dc08b4a4b991a31842198c3a92ff08b43daca6b24110ce677886171cb908b65e8822d067231fc6309709121a1c542e58c3a867325fc1168bd11bd60ce44af890d10621c543da488187525cac95947b598e2306464b8c91191a318461d8b5d0a721f4438f87b5086622045e3883b135224e4af5915c910318dc40e83291102444219cd6cd0f76257a116c22d17a2292c38a8e2512fe37ac19c89d70c21292e116897f0af1283e0ee8ff692ff063c52546098bb631b2116cbd1045a1822366c81d1a0118263668609182d1b366f585790e2a20dc71287a50cf61b34346496d98da24ce2e78aca8d9b1b344998e790c2124ce3e8896d0a7a25fc31b85c3103a2f045c28329126525fe2e18c6292db1f4440e8c81178a317c5c48637065214e4499d26125b11fbe6458c470b9631b2366cc6f0b8631722bcc5790cff17142eb8c5e8af330e42e18c34845b15e463e8c250cfe2da4116867b24024cf44188e2d07c22b2a116c67f16d237ac650881f17a60f6c108860518da160c2eb9093188e08b41158b6b171e127c10185e926e919fe40e8deb194218dcb66923b0e2e1e143d287bb18da2f4c71286051966377c29c832918b61f34507896d262a32a449986870e6219fc22687be8af337ac3668e0b267a449438a96650f0a1e343d2867b0f76524c71281d7180e1fbc2bc822b1c6a25fc71cd2fd18ba162c63c497fa006424c83a81af12fe2a3c1088ac09c6b4bc49798b4a9c5b18142958b8e8d9b37acb66923b0e2e1e143c687a50f76389470591252cca1b340eb8c070fdf1fbc62e85db1575) (q (ReplayFast.packedGroup 6 0x1b021f0c5f10aaa0f8493484c70d52173c2f28cd9199e1c243e8882f1a7619ec5eb46a98d521b6e2e98c348d53100c6608d151a4e1bfcb4d44c79892173c2f28cb8877f100c1df920f135a59b21f0c85d10b632ac3e48d3b07c2131a331c85d195d0f861f0867b179915564fc85f10daa15545ca89f90a6115562aa866307b20f7499e867b17a5198e9c986a91965155637c85cf27261c542aa83d907ba4cf433d8bc48aab100c13b877f12a2262433187c9150e1b6c69d89a72c4a068c6378bc50aaa320237cd3932976317c89883d907ba4cf433d8bc08dab17c4367c6b50bca174c62f46b5ad1e30d2359d68f17090f861ec83e12d9a2d8a263c4c7172e174c5d644c798aa31dc4fb84c68d53316c63e8c8b0d2a060424c81032476250c4a38bb716d114c65c48b830a622e1a34acc7d19162f4c33bc7cd0815198e8998181190d18d65d6888517ed150e33d85428c073ddc0dc90088ac32f746cc455d8d6a476a2a1c149101d11663f184588a7b343cb8b427984f213fe2fc834c88b338c422c4279869a09e427f88572c2d13fe1a685f109fe32d46448635191231ec62c941302050336195841327a234a44c093710d621adc0668d2e89ff17542f885e718bd137e1a684d98be25b4200ecc6f170e317424c853b0039131e2018ed2895345cc2324279869a17ec2548c7d095231ec25484c7182a31d463b83e50f9e1bdc3928d9d18b9031622887270fa618e429e84990206250c4a0872912ba24bc26f84d913a2264c2ae85610e8e13fc34a932d140a150c4488279018912a62548cb50952179c63644a98952180c65645318a62040a301c34d098e12a43018c228c6b173c6164603908217c43e8883b134a4774331456d8fb64ad403091ea8953131c25486030ada32ac2ea8d031afa493422889a7125e1efc695456d908215b437b87d107ca17543d387728c0717c41a644a98c6a131c1a685f1095217542f38d2a89531f6c1f287d110821bdc2ea86770d52104c25483a927a227ac9b883fd0c061dcc3d887af1a4d1aa63e88d9d173d131e1a684c70be231ec2ea8c6e898f0d34263944f1969131e1a684c718461f44656871f107626948ee85f10cc731640818c88898f131c31ac5e7182515b62ea8c16898f0d3426385f10ada179c633456d87ca1bdc38f85d5113e321a263c34d0ada0f943e884c70baa17c464286f70e3e46f433187b10f5e2dbc31a8d26898f0f9420084030d5249344d28871098e1ec43d78b85203e318a354cb8304864da231ac2232df515b62f884a987ca1f442ea8c850952246a263c5e70d0a319a254c7b10f662f02205c53d03021b3c081434d957e02964af80a508160d3442684110faa212c36a96b0869b102c05296c7014a183c63880a5081612a4303834d130e31fc6488c19189e323c426853d0302126464985b9246e59ba1a6c60718fe324460c8c4f191e2e2c29e834d0302126422882770b72250c394895d0a8613643a389928953029420b840b014a484c426895e888357a48da440b814a0eee3038116869b1c8c38e8bae82ff1cec88f40a5957e325c1a6817f077612a43858d79014a12a41dd867b02fe102c1f8933c881705fc1dd818f25020cb4b18840b069a131c2208c9517162d7463087030e5a3672254c17f069a0eec25483f11062257a263c7c9098e2dec64944a98ff232521ddc34d077605fc41480a507fe4fea210c0df11190fb6abd8394869b0d3463f85cf18c10fa634b92bc85c712ac25482e2869b05fc1a692c318c10ba61748a6885c70b8c01a434d869a102c1f483ed1a2d0fa6648817f0fa20fa408b43ed8ada5c221f4c18f0882325438f86f71b3a31821a6c34d1abe179c68b434d8fa220a41f4834d1b2234dc5bb84210e0617343b98d750c0a342a1a6c82907d205fc20581170fa21acc5ff8d390a725c243dc87d1103218141f689a9134e235c4b288e50c6a58c4193834d117e569c1cb8d8b1b1e1aa4aec463596f22ecc37c8635163e01d410586872bae362a414c17f0d5a045a359c71f08422452356c27f2bbd05fe60c817f2d1a31820bfcc9702fe1ab41ddc40712bd05fe638895f07761ab420587bb02fe127c99e86b307ee104c3ed832b2bce4f444c08a6d26e23474697865514cd1ace40f817d2cf24ef491d8c4f2c5620746308bc7191e14e419487b91ac10eee4af8c710d5a20a45c587d10d663a748e289a511ea26a48d287bb1dfe1c5413b8d3b077e0eec0bd91270f263a745e3923b07522ea48dc8e8090531ab45c587d10d663a748e287db04ee20a418e8ba9149208bc423832b07524da4b0f839103924dc47a0484784ee269447a89a911ae28ec42384b12b322d32414d23b0fa234ec5e346cf86521eb440e86ce8207060488940cd88260c4c06681028087010c41944a3882609ec25196628d5b2d9c64a459d8e621f8c35692830902167236dc4032c760efa2b6c867256910863d884208817102c190456386560e522a8c2852ccd152e39b9360888336d49408bd88817102cb61840b01323242205cabf192e102c20384410aa244f49c1854b1c562dc42b684cb0939152e2a58563227a473c8a945638a961104414454b8816101c08b840b080e4e0c89e96f1081611042a892091426152c1fe85f702e215b43cc8aed0db617022a5c5510882102c89e8a1324125bc45d88b9b1c56) (ReplayFast.packedGroup 6 0x176c62e428b89fe172427f860505150e769788e3517710c46b7f8c848613104c90b42f99916171462342a98bbe311a145c5db18bd09c62f085c9191108ee3838a00831718142bc41799a8a42ca0adc6f512a5040e24885a88147137c00e834d007e17c427f959124d22e840818709080e028c138852113d2131c4d1870f1de5028e4128c4d18de321c62f8c810146161429c828b13d208ec641873127f22362081c4df007e13fc00e834d0be2564432592690be20aa40ad817903161cac2e78c67178231a4631877902050aa69c986ce84e3174c35a40a3814630e20c5cb4b16ca2d8c5ab833f16bd05e662a8bbf18ae312419f8c5082b72f146428c8718be0cfc6404103a97620ea051c5e518bd00fe1a6801d09be13fc05185a72b2217c442d885d007e05ec2dc82a92b2241744d4896502f616e46f58dcb0e3e040c0ad874d1a9a173cb69415b85fa1b6cb7f403f98b62f4c6458b69195e16ac82e872109320f9c40d82711b2600fc6f58ca081470d3431480a2818b0bf45c240a38d520d3400e84df09fe17c4416882b07b2216c42e95910aaa05ec1e283c9079616e40bc818b01460314962923313460e745f48702818b20b44158077240a075c11c86932b6e0c94a148895221e2ccc68840a389be0d3442e817b0b72216c18e807701464b14897957913461be42578ca71a8219dc06282a91352235c4b2862103ae1bfc5ed815b03ee22e438d86da8553566c34a40c5989a0f845ad8b891352235c062418b8e3e0f148a09539284a0e2c5f494291076443c4d48dcb166625942c9417989fe137c1a6801d0be21aa442e855502f616e41e583c510b6564417c817906122fa4a49818b258a1c0c4d1418b85f220b4415885b10ba18940ed86350b8d05e635484ff09be0d3442e801d0be215540bd85b915120f140c58187105a20ac42d9591104a5bfc29f949302f255e44d1807f1a820c440eb94250e860aa436d82fd020505e642e817b0b7214fc17c8493072e188431281d703b605e426585c7071604043a48d631a2116e663b8c8518aa24fc926449390b65bfc38f8c090a7e1f2441d8625134a133c2e391dd09261d242dc8777262d1c6e38f86fb018a1d3c2c989db11d51c0e1ce82f305da225438d822f2852470c41d8b33135224e44ae898d17962d846518ca507d2326236dc5cf16ad1ace7ab81b320b514fe29f86b28c6b0bb43a494291a22443c35d45558d520d3400e84df0be220ac42d885d2b2220942048a89239e4b8c8d795a52cb60c7437286ef0aaa4b14b1a8aa703ce23048a08147085a3d0457080350846448c3e387e3176a20ec4d489390c6a2f3464d911116c518d660493c71c21155642e831d0db618d42aa86b28dff329c832901520ce3e6483185cf14351be693984c90942460404091528db71b6c0d9819d1e551b6e81481a71e751aa61a685f10c950c46036807f01022f4436195bb06222b8233bd05b035e3fd2333c6671d2e3d9a331cf65036641b231ccf3d035e06cc7884635905a189426741b1a06a066c0d88f2a8aab155429fd6ff05fa14fa2aacc850ba6310229fc5d316a514c601984628623090418844978bf60d32145c5210dca0a2c24b44c78a42473c8d786e5092f4e74a13969087c349349558d54877f1cf4aed423d841208f4156913505d90e7639e82f2803b0d342fc801c853b2e1469d8bc082072e345c840cdae0e5074b85401d803a03342e78c12819b00741a685f1182d031637d82fd04e60a7200ec34d0bf609e440f834d003a0e742f880cd018a198c95d961b18b6337440e8d311a462dcc666810309320efc13a8705128657046a540c5903e316c6458c7d146603141df8ca8819b17c4354801d073a17c41f080cd092e131c2e785312c364aec40f881d190e30e45ad8495077e09d43828c8308a2570449887be8a631f4440f885d249a32ac4d389a50b0a24bc8ee91ab020611441df8d7c898f18e4b0d86db18bd125e33d843118a9033624b85cf10b60334642449790b6033463343e18be20e7400e849724761554263881f249a26a44d2895d23ba040c1f0449790b64e4c95d968f0e3e312462e8c5f092e2d5c0c0853088631c24601440b8d2e31ca1cec5f10a7e10c42f886a90be20e745e085cf17890e7600e86350be214fc20585390b9e313433b8c85190e16149348e3b19020fdc11d839c8cef2174642440b87ba1f446248c5f081631a231cc85d18cd18d631a85f10a7e10c62188d230b9e3562218c43117d635446988cfd07ba19da31ac01d0be218d431c86a998ba173c6374695abba31e231cc53f0c72173c64389372bba269c4aa914d073a0fdc6f58d4c8c73317c08189451356577463446358be2155662685cf18910f1e31c83c68a7f216c021c7bb008514c65f38102898f31bc0c084990e3e31e45ac95dd1352269447a853e87c3321cb378c83077f440ca0f84271b510e762128c82803b17c400e8b9517061cac298401d8be2155400e8c6d0cc61fbc9c9961b23960f641ce869519650e762e78d06803b17c42aa83e127260e7426391e72c36472c934878507b20efc2e78403003a1f44b4d8635110a26a44d38bf917e62574622965f17e90efea5d83bf030234ec5f044c790ba319c2e78c84873b4e4c62a885d0a424fac71d961b24d21e143c683f713d20accb4887710e625604245953f073a))) (q (ReplayFast.packedGroup 6 0x1dc12b8f151c261be418588e311be02344538a1f0f663c8a0cac03f07ea06544328607035909c6b19918c835b0fd408b411584e204520cac03f07ea09e401f83f5032a0fbc0d680f52c6607ec0b6832b1a0906b601f83f51a4200fc1fa819505660afc15582a306ba0ad41678359014a06b430889ff09361cfc2758c270b3e19320d6c0a5059e00fc33d860505ea309c1f381ad26e20cbc20081e687cf32fc29591270f264eaa17ac79905ea3a1a197c0a5059e0cbc37885c10e621e4c1c8822f0bc2176c54083e719f628ac6a4432f8dc613c451c42cf9c86067472f42b5807e0a8c1fa819507de2d443008be301490a8e01f819507de19ec66f8095056a56e4259802502360cbc575832f032a337c15a80a50c220b3c151432f9c1206bc72f42cf89361cfc27586fc856b0ad401f83f519be06541f7867b104616f430080a505460b3c19785231db60e043d142cf816a181430081890b7a0b3c37ec321184d0b3e04a84c3270a45840398dae856b00fc1fa8117032a00fc66f81db03ba208c2de8601014a0cac1fa82b3055648543a483ef0cf634143d18381059e2d02151d341180e0a0617a8c26832b00fc1fa819504f3181c3068271014906560ca82ad007e09e48cd8b4702da367a13cc19505460ad413c803f07ea0fbcb8587eb2a7204340ee81d70dfa1b8437182811ce209f404d88bf8c0a171a140c0ff09d6279c617419584f200fc0ca82808c07171c82690dd21a227d4812428187de0fd4b85828106ca0c0c5fd8e7117da026a140d70b03a2073c5ba8603255e59cc371881d2dde39c42e34195807e07140bd827907ea0fbc1ec87eb03b60d945fd81951ce2077413e85c70c1659cc45f80a484fb42040d98f80832b09e401f81c507ea1fac086836507de09f40ca8281013509f60868605197e04ba13cc03f07de0fd413e831304f25c2c8cd81d102da180a13cc03f038a05ec13e82a306261c341fa83ef07b25c1ca9c810d03ba075c37e86e30eae133c45f82790c02026a45fd707184e167c6dd85e1185233d48998b988dfb15546f18a188aab208c8b3427d807e0fd41f7827d039e074490b86030e1a0d944ad85548c07180c74e85e10bb62a34616427d84fa5c2a1c3d37103cd09f601f870d038a076c0ee921703ae0fbcb83953906ca043416286fd0dda1b9413e8a190b7a0e2c6d48386913f0024216912f2af210fa44ac3ed03b6485a447d209022d06c60d88f58911b05540b1901a90e350ac6d98e4d036e37c21f6c3ed071d21b6432886197762aba42bd493026750f4099484781fa45822f4c38b284a0912271c4e30bd11be637c886c8fe3210c4228ae88ee743bc30a90ec83431fc40d087731fd52106af0882e9063451c573953e905311ac23a8edc903b13ac5d547fb91c6398c0468f34844b00ac11247f999de3c4c0d38fcc8fdf1dbc3b887310d811fae43097068f7f3c2c7f181b91e891ee6b0c8eae8f6706bc78347af80fe020c5d147a78fca0e423bfc77f1e6a06cc817477f833a069c7a44777a2e6118238dc71b1d091bf6b87964c80c7093c03143cf8e2a567a0dec6fd079d06ee3bb81bd03763c822a5c54b035206ec7eb477984fe49fa3bbcf6f0372401a2a5d0450346401a0d6c37d1342152c46c41a1835a0684819477383363f5a2eac88f1b2217546ba474f82aa23223a3c74721a11d267fc81af20d51d1e8658fab218e375481d472d8dba3b6214acf7521860a5484b4179952a05e47fc4729a09e06647c14727a0de06cc7b447238c0216e238dc71b034a06dc7e5471b9e22068479647118cf20e1a381c709106d1bfe12a8ea28df306cc0d78ef88db73d6c0d9905e89e303e427846d58eaa2a9a363c7e92ad11ad68e184468d530bb4b3892c48d2b011c34a46a1904a5852349cb170d251a5616992448bbb1b9c737419f8b8e067a2aec55d132909b6159896104da5aa227bc5dd09ee3392001c049116a22e4451800310f51a4e7078dd702ae3f0233bc7490a19192e82381a51ee500feb82803e81e703cc8b0419fa08640040cf8f6c8c6b186c32345c79b5630ca2dcd68d2e0116163fd8ce28aab0c0c0b6919b0edd14fe0418b7c841b1b5c3738009041a10b46064537a7da09a43888cd489ff360491544dd8e6e558a263c06d160d125e190822c814f162c0538b6c8883344c91543dd8fa61a821e5c7a10a6e11443e9892f23761102051c5df0bb632da01fc03f01460f121e4c4f90c3a06740d981af1e3a55e47e9429d8b92176c696428b9e9206e47f340a3814651d401f40a38c0e00fc05185db1781028e051803f07920a2c24b83cb0bb63e8c71c8613064231b46348c130fa24aac2ef87ad07ba0a744d489a7186a25744aa8715093e1fac343936709523194228966f21ce3b74b168c66879700fca3a803f0bb60f2c1e487bb092e00fc0518c6d18261f4419483dd053a131c99e840707ee319c92696790a022fbc4d28c6511ea4c9c368819d0781131e6f9803e87970f243dd8497007e028c14585831b8631b43e8872b053a37cc99e840707ee25bc625924d2cf226a4632872912ba25942289327236a1374363822f0182104c1e54497807e184c1e4828b0c22550470044938bb630d21f0c5db18cd028e14583e1007f125c01f83c901460d348e586d487cf178463d43e18bb631221e5d5bf0e9d0f265f184de878b) (q (ReplayFast.packedGroup 6 0x2254447401f8dbe1b5c00f876a823701ac0068791007e046c4278dd92319060603980711079046e00687910f3e18f4320807b001a1b7c36b876b0ede3f7c994406b801a002421686e70dae00fc035811b06ba06043b384c9133a04ca0c0ce5d1c0e065c0d58e412d66372208dc00d2a7a01aa03bc19d036636c2035c00d001210b436f86e70c761b5c31e803f00d621940be807706ba04cc08d96b9099254fc04080be8237227c90487910dce1e7436b863d0c7e4d3c07c85110eee454c30880230afe4a640bb8af080ef003436f80772d7204563c8879f1552098c1c84077807e00343c8918d001a00fc035886502fa0fc40ee81e5001a00242168791007e2aa4209807f010609f494c81ed135e01da051c0a31c96055470640a382a6057c70a406b8dbe1b5c3b5876f1fbe149c994401f8a4e1dba006c19501461c8c006860728ea0292006c00d06c6065408a96c903a2073c0e58b75098e071401f833d10d2007c1ae830302da46341c585090f261f8c11786c300d64b8c1fe811b2c36180a08dc9f1014a21a43028cf7089a455cb0682f90cde328c60e8d5b0302320a035c00d06c600fc33d811a803f003408a886906c60654b6481d1039e071401f867b003e4b8c4f8882f07f9007e006811510d207440e58363038a00fc0c5963326fe03f4b77806b003e586c2e3401f822a00340e281d110d2029401f83630396062cb1981952d92007c2f08b9280d700340e280a510d200fc1b181cb03a2062cb1981952d92007c6c98ddb0c0a045c1f8806b0b925bfa0c5c32b231a0cbc1c54115822a181cb0b884f022d0456006811526fe03f4b1980a503160294302959d0af1062e30895ff1c010456006937703a2073c0e5836316ea131c0e28195007e19ec1fa918d07161e4c3f1811506ca0c0c0b6919b0a12062c43283f1105a06b439b921515365ae437786110d8235c48ab88c2835b02941228207035a1844aff85df186e303c5c08c4316a6311c2c48403052906b630290b70af1062e006816d23360c0c0e881cf06c600fc33d8e9b02374e5c9d34115801a07440e5803f231a1f8c3c9838b07ea0cac1b184c7038a0654530836f2b9a461410f87370e0e045415186f115ca0b8c30841158e6e00fc00680a503a2073c0ca92150dde0a1c1c486111232134a006c195001a028e40f9224801b04540ca80a3258a003401f8e2b06ba00fc9628e2b03ca4dc49fe4115832a028c962800d014a0c8471c877e81471c8c0068115032a00fc05183f11bb20fc41e9811b0ef201b4528811682370e1c71540a3801a04540ca80a5064201dc08d88452c162a9c9b880a28237065408a800d00ee0c8405283fd105a00fc33d88690daa028c1b28b1d023618444ee89d71606263a08dcb1d0daa02743c985450b764eac042807d09920b9c3a882e481470af430c86152c5e40ba04ed1272c7d01de05283fd105a00fc715836526e2079cb05946900ee1844ace84d280ef079ca348321014a00fc33d809d2bfa01da04ec7610cba01dc3dc8eaf0846449a03bc77f0bbe162a006d70503b604540ca803f03160fc4416800d06ba0d940869371269601bc03e80a5134601dc7008ba72d7a54d203bc07d134602940ee814f010a0c8401f867b0fe221a43a2833d0eaa1d9c3b08279013a2864377860529fe0afc14682cd03590036190803f03160fc408a882d0cf61fc4434811b032a0034b59912f2af20774052807701460d443d183810d520b442ed8b84814744bc26081dd1346075c03f96b301464854573838b2b9a21d43ca836e8147268c04095792d6602543728dad2c6e1e541b78655161e33aa03bcdef099216fc308400d864202940068e39173a06cc145400d8642065408a818b007e0fc441681d70d26077478a80a50df2011c33d87f110d2046c3a287550ece1d8404e8e1300ee34441698259001a18e41ad83510f4609e475c865d014627bc3df8471248909e63aa84e30aaa1842051c7c71e2a1be4434876700ee0b4c19086ef09a2028c1c082ec81471a4c1468b8f00660f2413c894b05525b5405142798df2011c3a287670ec2139c28a8e1300ee34443df844304b211c47529244835b384c0d682f51d5609e483786b31f3641542c8803b0d2909e615a839b20ce4054829827920d10bd670982f50c2e1c9a17ac2b50c2e06cc7af41ad8db606b4331411b823616f41f38a18831704540ca803f07fa219442187870b7a045a08ac195007e04540c581e5258a0bd41fc835d06b246fa17ac19503164b1417a43f58fbe46320c5c18b022a4dc466f418b831600fcb0d83f485eb00fc2788359014a045433d910b1c720bd2278c11519bd0fd608a81e7032a10241fe4281a7664de49c7427d865619ec1b783910402461412e86a70489062e08a819507ea337a08ac03f05020d741ac811503ba46fa08ac281007e0d749a5937103ba0454909853e822b0654140934b00fa268c08a803f2c36062a08ac3fd031e04520c5c03f014a19ec41787090316184429588bf04f90a060ca9707134655e4b82828089671d4c3ad43f5963a5c2a1f3c7350c210a0614080a4865f1f8cae6836e86170b4c15a42f58e52420a15fc67b00660b9a13cd2d311dd06b613c82b4801b1be478a807705a606b412b800d11c50ad612b830b232e0e6a151c6ed04be0b641038da9048909e60af888c835b) (ReplayFast.packedGroup 6 0x10b431d8ef10696397473b8e0708ea057454f89bf15f6060c107922e81474ad43c88789101e472400b8009085a0d2c55c406ba4ce11a400b87e7001210b4778834b1dc2381c6c28e22802f005c0d5806b0606005c08a81ab2e0a04ac15e406b822a06acb828017014601ac095d13d0f6d028e00b8367022901ae00b81150356505c3c886df0f3e18ec36b863d0f121dbc01f82510a7a203200bc115002e05c4035848d0515005e05181ab0dae243408b8601014621c403583312af20a3c07c9341095e044c0098115091a06ac004803d0f221ba43cf86d70c7a190431f87892d965bc49c185a91d3e521c04e94b5029e11ac97488fd22ee2034786899b0ece21dc0349385002e245c26a94a91cc1028e08a81ab00d61234b828e9f27061e7c31d8641014605f4113836f007d028e0d58117022a06ac035848d2e0a3a7c3cf81332de22484682409d9caa06bc6ff406bae0a01aa03bc991101901ae04e803f00ee01ac4d9409d835600fc19e81150326201c0c4812b0fce1e7c31d86412a1202741b592f505de071c31e863f2d96002421694a3007a1b5c32093712706004ca4380a3254621e414782f2813b1b5c36f812b022a062417c876d035600fc0c9809d0132181c42685d4813b1e74433817d0786027473c42f982e203dc17ac2b3135d0bce8c788f129c60e8ca6242ef9d2a38bc0cd8e48832706240958d2903250626b828133035600fc08a87910dbe1e7c31d864105de02540ed81dd17aa0624308884b100e0db4675836e831300242168189087e3ed2177c115007e1e443cf863b06620af4403836f05725caa15ec03f1a5204aeb828115025605c424881ab0b510a2e0d597050b51064e97381148257045440188090dbe1e7c31d86d70c7a00fc687836f2e2e4ba43b7411b84d20daa08ac2511cda046c0e581148237046c3c8878905160af4177880f1cda064c086879f0c76190442b8025025e0dac04280832b5604aca5a419385de39b408d84e10f121e44407828b057a04340d586e90dae190431f8025025e00d40428fad0256101c16283fd0326045a177c11b05160ea48b242e39cda0c1423380a8851701dc1458e6d023606ac904811702fa101c6d08fad135d0a2e08d81ab0dae48244c88191921a045a08dc191038a06440d5828b0f221e743cf87970f12072c08d428b832206ac3cf863b0c8258cc736803f1a1e0dbc171836c832306443c88789102209461d4803e8323094409982ef022618f40c89155286e02a2128d2b5007d064609982ef113e05f404a8113001206ac21687910dce1e7476a8081032215fc5828116832304cc177889f001210b404a86e71daa0bcc326947701ee16dc0408fb506fa0a3c089869300260a5423a87e7007a1e443cf87970c7a19043c492411b1a521c0c888111e1a09441458069060e249c4b182cd0d4655ec5978d5328ca12dc33b419181ee01fc0be81ab0f3e20146d094b510a634140c8861085e71e4436f87891016516c6d042ef835648242dc42e38572089a168c16302c2392a15fca4107fd005e8a78905002d0af60128fb6852b27f472c427985722b52128c25904a2538473a42078f3e18ec32095ab068506ae0d58279052a081c03b429584f209c4004842d0dae0a5430f96b105790a560d58279052a06ac13e827984e206ac42d885f0c42189415f813304f201da15fc009085a0af621f9477056b24844ea42a9a56a4722151c17d017d0a5636b96b124121e4436f863b0c7a1e244058633101e123c47e925b2d222752145ca1729c509f63c886df0c7618f43c4880b0c66203c24788fd180e5a4492d407780ee238213cd34b293e3eb473642718c2617d400e420782661e443c49509293e203a0d5c6230c52189c004842d087e2e847798e8e835301cc0368534803f007c9b8801f03ae00342fb401f803e00fc33d800d032e0eea04bd48d1925007e01f800d012e17dc01284970c0219ec00f870b16d5007e00680970bee009424b8601003e00fc33d8b1d2d9a045a012c02500de04ba0c3cc531c5206a47274097803e003401f809503560cb40ee8187037a5b94a1180970ef255e40368ae112e906ae00f800d007e19ec0d5934b16a254240378601045906b601f867b035748044328af2803f003400f84f6832f1c249ff4195a31a29141c587e32c51007e01f867b001a007c7418195293e0fd20cac00d007e19ec00f884910c1007e900886c801b007c0e5800c83172564ada8b5e801b007c0e8800d0f2200fc138800d007e007c0e2818b0f2207441ae918c83171e443ce879f0f2e19ec08dc4c7039e296a00fc00d003e046c31d863d0d7601445998f0c8237007c00686df0dd21e7c01f811b02fa062cb97806b078603dc9b88e6506de0c6c1bd837f05ed062e08d800d003e062c0be8009085a1b7c373879f0dae00fc33d8ba112d24dc40ca876d0992343c1f580be832b044c90489d9269e0bbc0a6861083170034035801e8237007c006806b0226223a035d3710265007e01f811b06ba003400f806b02fa2e8409994690786227c0f3411b807e003400f806b0f222e84a34918c80d718ec31e886b166655fa00fc03f0cf601ac4b4803f02360d74006801f02665acc447401f801a046c00f8dd90f221b7c374879f0c7a19040c583d703b60bcc1f6418b801a046c00f8dd907fa1e443cf863d0c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c1b783fb1242045a090c1150c42004208ac0af00225c1400b87910dae1e24b5881152de2071c4068177024205a20e3c1150dae5ac4057801711fa05a60b4899d0cb212f45674115802202bc2d185a50dae5ac4b9780170f221b7c3cf87890356048408a83170ed220241b74115802e04520d5c0090c7606aa08ac0090c7618f48db8ef5022a381a0c9c5a30b4a1e443c482b30526008cacb418b8c76190415c818a815f02bc008812b2e0a5bc40c988590f6a045a0c9c0112e0a04ac058848d227a02bc00b8009085a1b5c67088271d1a05f4abc920915dd02be00880b1091a04acb8287910f1202bc74f880c815f0044058848d02565c149e5801110121b5cb58812b2e0a0024216913d0326144c08b9209249600247038553015d064e09586d707090646a848a7283170d941154189801200f40c18e5282570044094c61f016104562a98a7c8163005c004842d087e0942057c0170fce1e443ce879f0f123a647038eb52b1a38da04ac6e90dae0b14004842d0c76062a00ac4b91b8d004605780b1002239b400a8017001210b437386d7269600940418fb70152133404a40af815e00447368015002e1e7c08a836d28c637e455041158162004400a83d91cda1a1c00b8009085a1e7c36b863d022a13e40548305091e01fc68788272af22c9c5948aa102fa1c745f88b2c822b005c004842d087e05a2058c015002239b40e380a9060a0454004842d0dae01fc2478827010602c44d780af802239b40e380a904d2005c3f380af1cda02a413488fd002e1f9c00486171c063ac47398ea10aa60d1471b40b1801210b436b81c7002a00441828e6d015201fc2478827010604544d787e7002a004473681c701520c1408a826311fa1b7c374820701622ea417182f0822b48240be8116822709341258e92815f37c40958e4b02523912051c76310cd0256a268168802353ac00b80090326071c0c480a3100a025472c8df10256396c23a80af02260dfc5698db31c8e374ca1f824f01b20042057c0091cb211d400b87e703da38340578d851ca9025600b8009085a1b9c36b809509a2094204ac0150326071c0c480a3022603e436b8279121a201400b957929c207b405780950dd21e7c31d86d706e20b0c08a819104d634343b3832304da09542078a15156109e6402828b2af205f413c42a9801210b43c8879d0f2e18ec3c4826706b63862145c009085a1b9c36b84d104fb005c12842798306005c31d863d0c8203e40898279268207b425780af062a0644136827d14222bf43478afa84fb005c31d8a150bb22cda136c6171dd9095657a8a7d085d064631d8af9164a2c2450a842e8147005419c80a28313005436b92090322062419c8805001210b431d864104da05f456a8255025625246314255802e0024216863b0306185c4ab8e031c7a3bb47398553020e2c8c322825484db0054447425594ba5a4a128c0090c762ef2058c0b10011081e00b87e7040e00220e3d44d038d083e2a68e50838f0024216843f002a005c0b44189802a005c55f4169801218ecb1e8af88147005c004842d06962be200ac0a3002a1e243c8820e8147071c00a8625002a002421680a3002e1f9c3c8863b0dae18f43c4880b1a66062413e96b111fa09bc92d816907620afc47b8a4114c6150404a8ebb1d8237ec70b87c31b09083e312880e838f00540b78625031313e400b87910c761b5c31e8789101634cc34388fd04de496c47b852114ea27344e489c5137a26ec3e98451092a19aa051c7910f120624051880e8357272c4e084331375062600a87910c761b5c31e87890146202c699925b0a425ac474740a38c4a005204ac829001100563c88789002a203c736885f1f5a028c9a5809481471e243c88015101e39b442f8fad1b4202540e38009085a1b9c36b8250812b028c3cf80151cda005c1b68eb280d737e43cf836d153900560358805002a579c8e4406b85520056035809529c2452442d8613014600543cf83710592150204ac61300d620140c440158356005c3f380091d823afc6de80151bf501aea70806b0146025208ac013001210b47618dfb1cce385c3e182550cbd025604a8009085a1b9c08a80f71da9045637486d70586227a035c06b2292217c42d80a30c26538408a42079cb237c46a38e26822b1f9c10386e90f3e0f5400b8009085a18ec31e837107be2b0c55886891292291c776406b8dbe18ec36b863d100a083c0898115130a1dbc035925a822b201405186130f3e0dc408a420f8fce184c4028e5d001223547784207801239347608dfb1ad238ca058cea10f9637da051c0a310be02c41078e6d1f5a4d2c0518009085a1b9c36b820704a3133442d8e8e841f264405842078162028c42f89911cda3eb46d081c7801210b437394991da906be1688a551cb106ae004847308ea3b920c9d4cd29b902c6004842d0dce1b5c051885f0f221e24058826d099a005c25e8ab48163028c42a80b110b6005c37486d70356064c73682070d0e0b14a3181af0f9e1c9490589a912ba19b41178bde835f1e7c31d863d1662274c59e41938146216c0c981ab801210b421f80a310b61e7ca3b81ab056a34120d5c0a310b60024216843f28ee0ea415a83fa83270eac1d482be831300247788475002e1f9c0048ef11dd2381c00a8dc8825700242168a36822b005c3f38009007a) (q (ReplayFast.packedGroup 6 0x371a00cc013015e3f8200bc0190026002421680168033004c00c86291741006600986e70f3a0e244ea40178c4e10fa009c011001210b431d863d0c8201ac009807100a601540c08017165e396c53d8a8528f6089c0be890f1515005e0098025002601bc039806b002216c4058801b052a185c52c4013801210b4087843f003212340358011297a002404580971cb611dc00c842d021e10fc24684af00d6004437386d70c7a18fc6f885b10aa6053c0bb816b002e392c0098e0d1bde096c4da8777013a197a04bc08b001210b4087843f003204b472e408b801210b4087843f003212340358011297a025c3438009085a043c21f851301f20064246806b00221e443ce86e90f3e1e5c31d86d70f124a642d8817702d6022c41b836d022e3864904953d2aa5022e00c8011001210b4087843f091a01ac2d88177029e025c31d929908ee1a1c0c1851301f21e443c4808b022e05f45d083411bfa044ca42876719a60b72045c01106420024216843f0d0e144c07c86df0dce48247d08d010bfe17f4b59808b02fa2194b304097801210b4087843f00321234257806b002252f40088009253216c404b816b14e238147108903061a3b7a087c06b014200640358011001210b431d86410642552c94c80971cb6043c773848d0fba16c42fe817102ee27fc0be8dfd0456511c51f410f8022002425b86191985025e008838c803301ac0088009085a18ec36b863d0f12006404b810f0a2604542ed85d90b86153400d8fb72412048441b818b13162c62090c0110c7618f46c189790d1635ea08ac009085a043c289806b002218f431d8019012e513408a817d2af2482409081290c7618f4a3e412980d616e2090c011053a2c0208ac06b002218f431d801917c6025a089c011001a142a087c06b00320286008863d0c76025c05085df1e5d028609085db15ae004456e4019814201ac0088f0d1cb609b400c40a180d60044004842d0c7618f431f86bb021e12bc21f851f1bde276447e85271fbe118419c81af0142324c2528d3519f23b8420d89b508a2060c2be8e58821f01ac008810f13b22e8419c849c821f01ac008944d198612f424e80af054501ae0358ba10c4a01ac5d08621001210b421f806b002218f431d878908621aec0878eed1dce153425b8c34821f0024216843f002e04542a6811280d7043c30f806a822b004431e863b19ce33a46058cec821f04a436f86d700d618843b48009085a10fc008810f022a55fa087c06b0c4204a4004842d087e004490485eb0e1e043ca8493411dea12f40998ad68253004403586df0c761b5c31e84a70fc21aea090c0110c7618f46004113896e3b92035c06b0c4a044a08ac0110c7618f42b08017132e178c2e68cd682270024216843f022501ae319806b0a42044e2f889d480d718cc309806b26e207b426f410fadba33cc5a185e51a9d02c64e4801103020154028863b0c7a27144e789cb139a1a2c2174015802200240a58015198502be00881ea815303fc2468a768143044c73d82571cf90256303886480ef00fc54e4015802a3b9a035c011001210b41a5957f002f004431d863d180a004431d863d1a7d00460358011002e002421680770c4e10fc0d5407780d6131c008406b80ee01ac05740778162189c008406b802201dc1b3806a80ef01ac03b809500221e443c4880d0c5e4db4664863d0c7e5c14b6580170dbe1b5c3db941706c603bc3b6973317aa12f456c8adb159a354a04ac07700d6201c154801102524db4a0b809480ef01ac40186d72d620024216843f00221b9c3ce8129071227fa035c0110f221e2405880fd00d620448a48173021d01ae00880b10f221e24467880f038202a200dc20f0011004600d80a10f3e01dc08a836b002201ac0b8863b0c824bd436b890d02564d2c004842d0dce1b5c2688a72822b01ac8a0801b014254f2035c0a1003601dc00b92e900d5028600880a128aa201c4048017001210b431d8959158102861d4801b297e01dc0088807002e2a747638e07069239da00dc07700220024216879f04fa10fc289848d01f2006c050836d06d605c493240a1802209f4004842d087e02843158077015f1b5c48680171b6d028603b801b04fa0024216843f0a2603e400886d7002e1e4437487970f122034a3182c31d5205c4098401b84fa0024216843f0a2603e4008848d0dbe1ba431d86d70c7a201c0bb880900361dac05083af0292289c50e8a211616450c3448a9913c10286008817704fa0024216843f0a2603e403b86d70f221ba43cb92c1058604c403b801110124b0437486d70586201c36f876b04fa0024216843f0a26123448680af270a3a7c2fe8581014102be008880902ee09f4004842d087e123400d8ecd100e005c31e863f0c26166cb65831509fa39740c48e06814318ec5e38c95191a0d3c5ae40778022002421686e70dae02bc08a817100ee144ca0d82f480ef045400880af00ee5c140c8913d2706071a03bc0110c4201dc36b96b1022a06440084077822a1e443c48077002204540b887910f1202bc2d188170326542437486e701420ef4404953c822b02bc0089705001210b43c886e70dae1e2408a83570a26506c47e82b3024220343b3862b27060c92090c48d1d3e14844b0411580225c140578115100e048489e93832de2071cb978168838f05f4203832482d3) (ReplayFast.packedGroup 6 0x1aec59990d483e70cf485994931ff20d1484681d703664084a6c88a3071622d41b981f324d22f8a0d9c1e90e9206cc0e9d371204106ce0f48749033a40ec0da90c12a7242cc01f8365145e423419e81b31ec2074c7d580db2166057c1cd803111da0a3c45c95791c7e07da0e9d279258a00fc0e9908d051e0cf4018902085e311e4236847321a6432c86384f50ace49ca177c0db044b07847d5416788ea11bc86390cb083e4d1207ccea701f2130c103414f829e189c868414f8106059c0ba816d02e6053c07a90d31ff2153c23c8e8921664084172908d044a378444b42259672369419e90c122b60ae411242e5820a0e4c1a296aa85c70544082865f024a091c44e88a1146a3874484893d21aa431c21d869b247d0b86106803e808f100c5654015811a011c0708037002a501a164c2d300250b0e246862b0b610b06030836c856b34a48f592b50d6e4f2a14bc5f5127509f615a84de83db0f7461f419f801a0012081c84d2591038e19592b51a52260408140a7a7d61484b4887c113d256043b887310cae122c01686c100fe454a04dd2f923450256384881f27d6472cb4887c103da27a2007c005007e07440e281cb253a09c4220800f1c020d34305809b25c202542e39043034e3db204ad29d012a2a4a04dc03f03a2071494e82711c020d34305800f000a11040e581cf0136171c0538b4727f9029e94e80a701ea4dfc9fe40a79da2192c9578e9c8137001401f81d1038a4a741388441098e0d8c5ba81cb039e029c071809b02e61424160835f033d026e04d92af1da20bc428440e388822d1c8cd816d06d24d440cf40a7807e07440e2929d04e2131c0e581cf000a029c5a3919b26de03ec0b6874106d20db4111879b14f209f2053c4c706c62dd4b39809b02e61424160835f0ff1026e6ef8194812b19ec9e89200801f00fc0e881c5253a09c4303860d09a60292002c03f05860b240e881cb05c2001400780950c0e026a04ac36316ea1374386809524fa06540b9937f0a1203f4163872d2476219204acb47014d003e16482c3098d001600782c9058600145a382e103a200fc5ba937f01fa0254071809baa3a026a071c67b2402219204aca390e5a1dc4418809a801f0b0c07182c9000a2d1c97082970586181417082c9001e13fc04a8a3917d90a5e161860705c224a401f40e385920b0c170803f03a2071494e867b07c6065c900400f859207143fc400585860b2417182e1039e07140e8803f05de0294002800f014f52c40ef400f85860bbc052803f05c20b240e881c50396073c3a2800f0606077a007d2e1253a0cf417280a7034a003c77d89f51e01003e04880e3001e3d6c12b88db059a2914100819481c702441db82f3182a30842c48f5e814f038c0538f311dfa3cd479581630615029e0718037014e3e5c7c58f9302c616440248296814f00dc02380a70c9640dc809904908f2055414b40a7811a0bcc053903885e70b4c12b88da85cb4b8438d82e50cce05b40fd82f505e641040538f2c85e70694179914b05f322a4169889329e50bd67ca81a51e050bce1db81a51e4a3da40848cf10531001697080051ec6029c86c400585e2466c970874503be04bc00282f31ed6029c86f42f384ae38e43fd8fae85e305b40ef42ef807e0b240e881cb27f9003e7ad8f271e0a003c7aa42e59eca069481f42e385920b8416195ae85c30b2416dc1d1007e0b460e593d085930b24168912f163a17da168c2c906fa0c24161801f05a2061c2fb803f0cf61f6c13f832b07524acc1078e811022086c72b42d1807e0b0c6b6801e85930b0c00f803f1ada13da161c03f04e2347c26c42bf83c6484a058c0b1162a1f345a242bd8416200215dc4091fed0ad601f8d3d00390aa62e68ab8854711646e2429dae0a3172004c00909650a56004853685270024350428b801215b213fc0091c1509f6004831e84f30024559426d80122a9a131c0091749095600482e484a3002415d424f80120b82125c009117908ae0048a02841f00243cc420d80121052030c00900c1081e00496de83db00249fc41eb801235ba0e3c00922c5070600493bc835f0024a8041ab801242da0c9c0090f0d064600484e48317002416d4189801219420c1c00927550606004918a82fb00243af416980124efa0a5c00927490526004937a80830024020413380124d8a098c009232504b6004919e825700248c4412980121bc2090c0090f4504763ec8542822b20ec90587d11619044e36e86e50ed101ee1958390805f00bc03d410f80121fd499840b18f925b82057d2810e2502860049404813b100c5554097a20212a2045ce2d0ee101ae13f875c8063054c474401b8c4e207200cc1550b1d005e1508e6a802b011c6e8400788e6001a009c0db1b9900462a68774801300540048367002500260048019002a004c36f86d71bba1da2004c015002e004c0088009085a1b9c3ce86d70f12006c41b936d06ce4ddc26884bd071200c42c28ada8037005c08e80128033005c00c8015802e004c00886df0c761b5c31e8b7506c61b0400a801b060652c43b6401b802e004c1068017002604745ba863b002218f41b186c102fa028400d8e04802b005c009811d16ea18ec008863d06c61b045d0817d10d201ac050844125c23bb47738615002901ae004842d087e144c30793848037004c00492e11b7e))) (q (ReplayFast.packedGroup 6 0x6cc71f940702a605840ac902121a63fe4085814106aa1f14ac086610d06361a061d0d104de022c133908d00fe021c0418a3d214a091c03f93412076030c0a98159023e4082061c0e90076012c4378ebd046a0bca055d0b3011e41ac00890d10156099c846803b048e09bc018808b00fe021c0418a3d214a012c07491fd117602ee0d98f1e815701fc0388087000e054c0b0902121a6295c6f34011a16609bc018808b011e41ac133908d007601fc0438083147a42940258247000e023486387c5015650b49c284af098a1d14b4a84b50e6e4d847d580db01761df404b84190aae10dc008890521a621dc2b78153204102ee86a90cb0cd2106c34f933b086d02ae859826704de00c404687c5218e022c047906b21aa01fc0438083147a429400384d5015614d425780bb2196106c93794a8817742cc018808d00fe001c047906b22c202ae26a826704de1f14863808b211a00ec03f8087010628f4852804b21aa091c003874513421cd420e80bb01564b6c81d8fab261a2244488894f10f652a4352815302c2432c3f390211bce434a046c0071b12237439a80f881174354003847b08ee11c486890c72196362446e841f011500c6859808f20d6099c846803b00fe021c0418a3d214a012c13790d51ec200c404681e303ba0794810903b1f56030c23d847d08ee11c486890d3218e432c2b381f281870384123807f010e001c43782190b323af486884af2ac21354296408da0d6054c1bd90208063023c8358f6104ce423403f8087010628f485281ff048e43140468fab006207848104031848e01fc0438083147a09bc133908d214a07fc047906b1ec243140468fab01c243540a9803121a64b4c4549313008b076c81d403182a63d84070826f21aa01fc0438083147a42941338247000e01147fc8dcf006207ba022d08d0076012c0038ea70282431c23b91fd10ee22a48a79313042a40eca9c8044811b0384852808d2a5e224446693c2811f0d8c003c0c3000e434c0ae808f1ff1001e061862320d6057c8598007204205647fc8ea701930e0c030400b801641aa061c0c920d6059c08690d30c3e032483581b3021a434c00390210c2643440748f1f0ad622d445b88bb1d7a2414492814f09aa078c0f090c51f5636e4a79955d24e60b3416a80330832431c85284b7018611cc21b87110a1a1a6486a414f819241ac0d990d11e3e22d475e80e9000e40849868224821b001c810810d023f4dc47fc410d800e4084309811f0a9e0324835874905de53e408389068193001c0e590208157038406d8f6125b63eaa047c1d3000f001c086406992fe07c2003c62721a2001c0e78e88800f184c31381c50c46434c0a78ff9000e01a486390d108f205b481d81f7219603242fa82e3186e0c1c7b08037034e023c11980ab1f56221c445804f01de46cc99689270b2e091c286869d23b64352183c16d01ea04d44d784c125762fb422442e3895e12ec5908f60819311e4064903a83ef184c31381c50c46434c0a78ff9000e01a486390d108fe107c86984792076184c2fa95752a0e117c2578fab09aa1082034d0d108f240ec084854d068d001e868847902ae40ec2ab8559219601a47b08d09034e023c25d80ab1106222c75e8927060a141c28690c709aa153466880070832500486a40698ab2432c81d80f5039e3eac7448069095e12dc17a40698ab2432c2ad855708f2055c0b680490842135493990c70a9a068c51a90d50dfe4234034825b21660d7c66240698092055c37f803d08f24cb4034922f124623fc3f4850d138610ea0d1c087048e117c20c8de4829f07dc0e2903b03460544084862721a2184c0928897113a3af4444862321a611e49ab85570ab2432c18290c7096e140c7b080f5039e3a240a782e2860b53dc9398fab1d12194a17ad575218d07de2a7862321a506e60dc92d1118d043683582f50c3e043486990c70bea07da086d06b0366184c30f90d30a9a11d40868fab01b6002ca88903a821b187c869906b0c263a9c0ed84ed207604340648f610aae15649b090cb2672120439e917906fa052496242f5a0d6059c83581b321a203a4309951085e70df47d541f7890e185c0fb8f610986002c81d81f3219611bc2ac80c9186e178c2e5927b228a112c2e092691aad07de0868167801640ea086c1610c2e06cc07081f1116e043486388b5114600dc04782eb095e059c810810924864d7c2ab90cb03e7139c939416782ce05840f888b51d7a22e40f190c503c201647d594072a5e42941bf90b3253628bc6b990d4821b11d42a694d0806337b445a400b83ae40840fb810d1c7e002c0eb8613006205dc753867b03ba0cac09593d11189043600582f3006206cc08681d70c3e408486881531e3e22dc44c81f2821b3a9c550834d0cf6155ca4f8ff9123e40842b2857106560482005c1d72042434c30b816105e600c40d981e903b63eac06d81f1116e22ec44c800b1ff204340b7953912e24944b3a908d13722afc56492d30c6617c486a826f0ba2147455a42f3867a07dc0eb902083ef00c48b28ff929b23fe40ac81b3114622d40ed93c11f5500c60ee803083e7002ca848ff88063075c0d981f3153a42cc0af90210cea3fe48c6838b27a21f8c0fb8365211a535c01888ed051e22e40f7919501ae268c7b041f7a1822914b3a825d165659141f182230e72) (q (ReplayFast.packedGroup 6 0x543bd88a509aa22c430885b3198d022e01f8003010e4084835815301b6155c6cd4087a6e200da041c03702f603040018386806f05ec001906b01b63fe475b8037113222dc70d40379ff2000c835815902f63adc19d800320d63fe40bd8eb701b6386c26a8ff9000641ac9cd817b1d6e00dc81081070122030445a88af030a16cc0418db921a24fd495690d28107001c2bd861124e60afc76596ac806f000c835803700bf22d44518014806f3fe4001906b02f63adc06d8e1a8063000c835803f03360d74860402982f6000c835803f0ffe066c1b290c0802b054c9894003839640840e281cf03a240ec7d590c50212005485282ed05aa000c44888a7119a287ca6c824921663fe4846835f007e2a5a001c1cb2042073c0e2903b03a243140018015214a00a486981751f560b5417685570122000400394f313e6032c06b8e891ec2135416590d12196123429988c508a2555c16b89e480533eac16a855702ae156498990cb115622a4468889329e6017c744823721a2199499c40158062005404190d2802b00c400a80030aae072c81081c5207604240e781570ab2432c121813908ca22a44498028806300541668003039640840e2903b0212073c7d5803121a6055c2ac90cb090243447448be4806302040038fe0802b073c7d581c52076000400a90d3006e09143328083091a122424180308107000c2ab80071afd00de00a90d30006155c0e59021038a40ec08481cf1f560124003803303fa0804846803b04825b2c8658d7f0122123424490d1218e08d420d92068063432c86890c70836115200ac1c52076072c810810902ae14640018557039640842ac90cb02ae071481d81cf1f5600040038ea7112600a45ba810903a20054122887f02722294458845f0c22109c2d98da9007e331a014cfab09aa139c9868e8921a10056019824108c5004624287110cf214c2001d705038a40ec0e59021021200448698299114a001c00190d10c8e073c7d588a91126024474480c709f613540e890c52a5e429411a90cb120a0c145ba90c721a63a9c22f84650832109c33e83b904c63314b564003838a40ec008800321a500460e281d1218a073c7d5800102ea005400880fd01123a4485282ed05aa5c144f1401182ea000400380110596159c89e4011839e434474481cb2042071481d81091f56001c75390cb0e8e00c4236801108a622a47fc8a1f028242ca00ac48d0912120c3a340119126244cab08235080a3d84868808d218d000e0e5902102120a644528899000e0c0c9568ff8800300547fc800121a6000c81d8011072e091c0eb902102f2041413486c721a900560018217207500060418087000e16c4001903b002254247fc80012042041412387e70029000600080070ade4e0a001c003006d005681081552acd000e00a8003000201fc043800700521314047861721a6139c8b08567096a1192014c0291f560004003808b21a2001c30d90d30ace4e0a047c0291f560004003808b869a06cc2ab80db248602ea014c01102be00540018001048e001c75392c500524344047808b09ea4d82047c0e9000e13040d990c70c3200f423989c7280d022e069800100220e5c0438ea70292052c39e86bd08c900a604984bf01e606bc22e4015800612bc0bd80111ec2023c8358ef702be0de476288b72329000e000801100fe021c003808b00b23eac047800309ce14b2001d06b01b6057c0bd8247010601fc04390d10156005405c800300521354986889110f600e40978ff8802b41ac7b08ef70029000e83580bf017200b422f8557000602ee2bd90208007036c0af81091fde000c45493e90726430415c908c815711cc17a408b810601fc003808b03f641aa045c001000e13a4868837d1ec2091c0f0902105e20862000c001006f023c83540018116432c0268011048e057c0008f61213200dc07080ab21a211b48ff40ab810e01c403f8083048e004486580c3011640ec0008f61213202ac7d58007217502ae070803702be001c05d90d10a5a02ac26a835321a902ee236801481570134003852d0a6a1354576930d112221ec4fd846b21a6588486340018116030c86580ab2042000481d804d048e01fc0438007017e0df405c89ff1f5600b495d80db0886450486388131ff211ac10940ab826e00440af81e9011640ec06190cb00fe021c0d98001017649a405f837d01724aec7d5802d0f5e02ac22288131196171457b40bb800e27fa000c1b30022057c045903b0186432c0268247010e001c2d98605285a434471f846d01d202eca0388b5115e0002045c1d70186432c03f934101160714835408b9ec2408400380e1011600448108155048e04f475688ab007e23c49a140c3a196030c48381cb20d606cc008815f095e091c06a80f90c2e38fc9fa90d281f3072c83582eb03e23d8445a8ebd01f2431c04690d1046a089207cc04d007a11aca0340d583960bbc83540c3a196023c0088397095e40840aa906b0366002c81d80ab1f5601fc0f2805d13be03a47b090d1012613b411c80d481574084123800701b602ac6b394e51166490c45284d51c7e170c76289b506f2431c6c48f6081574084003808b8aae15649c190d28063073c6dc4011848e020c03f8087216628f4133826f011e41ac018808b002202ac86580c30cd24344074908d0076429402580071d4e) (ReplayFast.packedGroup 6 0x2b42c98977121619240588bc104222d5a058c3f1065a346a056cc690f921bd45038a0b16ae0bfc17e8301052202b45e083f1065a549c4f69640815b1a5c3d487c90e3e084495e89c30816056c4a8816308f24424acd887c812b317c9c98c350ba62ae2028c6f50e3e5b0434b96e91352259430a874a808b01142fa80450be2011491d9393095e034c063803f01620144563871f007e20ec4d28095153a37ac1ec888506522a5c55c8425157a47945614095926a2aaa028cab900a22b1a041c2ab2739014602896471545014619f8ac0808b035425780c70e8a1c5c0228083093e014442085c1224a1b9443487a10a8e15144c080950102279c05982b9006a0824a8f8742812b127c2e085450a8e449438b8841105601443728095270a3e2435784d1058a1ff4223821d006902562a2849f174e5bac05a82b9015a0b9a022c045010703cc577404581a605ec07980d52a161d1438b8e2507b202543a284af018e034c07c81d70c021c5c71283d90b7a127c0bd80f3157e0354a85871f084a01140418115199626a44d28e9f12ca23d41c7832715560f0436486d1156e2b0c55d8b1300ad03e63c287db2d15025654b9133155501160eb86010e2e12bc06381db0e8a38942de80f301aa10940e3898f010600cc56f842b087a01143c691e710d20254b6282390d7d02561d68377012a0bb2022c81f02420e543dd882b0ce6011451290fe8107063404180870479035691d803f0e8a12bc063923b0e2e2bbc24f8e25082607940ee87fd224e01442a385450dca1d0c01a951f05720874268951313cd032e19e803e818f031c069404592be011465d40c7818e032c3a280d507e629ac43491ca81ab031c06a80f3a47600fa06ac81f03822a5c04e80cb01e61eec55580d524762a7206ac0d5157a17f499e8ab915760f6468c40d581aa2afa079c0cb0e8a21a495d803f157e181474540d58b862ae2065c49b103e070438b939324760f3c05a80cb07b20fcc12a873b01a600fc54b809d01aa2a1c8f68b3a81ab269447a8aab09622a72069d23b01a5032e91d894d0196034e01f8aca819737ac91d9393103e070401f8aab152e2a7455c840306522b1c0fa8ac0818f2ad42498c3b0bda30d455a85cf1871030e3f282628183053496340bf8e5a02e4b874029862200a2054d3e123d5008e01180a88177008c08e40b98046233a056c0230ab902ae01184a2813f008c116409b8046149204ac023061d023e0118a22811b008caab4079804601e2045c02315e102260118aec810f008c568408380462ab2039c023154901c6011833280df008c284406d8046027a035c02314bd017e0118a5680ab008c5264053804625f2028c023149d013e0118a42806b008c01a402780460222012c023281e2084424884303261c2c534860d23e6213c33d8733004a464401383d2804b008c0c9832d0cf60a24142806b084615240968169074e0e941f68525004a0204b679613088d009e14981892a9100963bc939c8047009c01289b9007e5c1402780a5004601bc0398c2700be16ba013c04f098d009601389b9007e013c0418024804f009c4dc404f9372013c01f84d9141e09c2027c6132e0a09f44dc402780a600fa011c083004e008c03680730c1614ca013c0230c4a022c041806d00aa0144039861f0be623ec8f3852e8047022c0118083137201bc0368073004e14cc04381fb00de01b4027805100e201cc0f386051a85021e4dc802301163fdc01f4027807e184c7fb801c804b017c434402383ba008c31384c70047008c4dc8025010e009c66f408780461362013c0830a09008e2048083137201b4011802700e6207c04682710a6606a424d84eb0e2a04a491d8086811b00fc4dc408b9372022c51840839372020c045c5e71419020e0418a30810f104c1464083937200fc33d8709080e20dc218800c80a7014c02887df082e158a03dd5dd0f92026a02fc05300a21f6c1d4807a80af1c84b3e404b958e32c41f28c20808b5a24588403190ba0252014c31d000100865c98000802b10e4092400b8096494a003d2131d95000e33884f326f900060148fab008a00a47d5800b21a2000c83580151ec203840418ec50002434c02f902102a6001c084819906f212bc27490cb00ae4d7a005c01501063b1400090d300be40840148fab000641ac003800b207625ac31a85570ab253dc86540158002434c001906b002a434430d8020802b00a47d580150aae0004869805f2042156486594f7218e020c482800709d245b425784190a9a0ee2010c0070062005600a88ad127a0004869800320d6017c8108153000e002c81d863521a2023486384750c2e0082041c8a5002b000c835805f204200a47d58015008900060148fab03ca017c0038ea700020184973856927a20c82000c0291f56000c0ed8eb7000641ac0148fab000243440ed903b01d2017c02e90208003000c835805f204200a47d58001161605c40bb8ff921660414a6c88ab114a228c4788899116a02b41d0970d211a430493c8f6080bf00a4112403792fe386a014c0292076002e001800a8063155c1a64029800641ac0038037010e40840848083067a017c0cd80290062430484690b3001a094c3f38a6480bf000c83580872042054c06d81ef010e4084001805f20d5020e003800320d6020c0439021007e022c0a980db082e)))) (q (q (ReplayFast.packedGroup 6 0x436cab294d8809b001c2a5403d800e00f41b38af2807b448401e8557000e401c005902320f237a402680591ede130c02dc55321c901660059023000e401c0828151130604ea026c03d0aae002c8118007200e04140a8813b114622d483c804d091a0164b868f6e80b350b42fe89fe809b20cc01e8557228e123400390070016408c2d8929902ee247c479833d06e608143d3403d800e00f48908af2806f002c8118007006e401a01ec48d000e401c0e290790026008c2a983211d3e43943f390db022a3b3a011c00b2046001c08c9006800f008c003881521d9001e01e80230016408c0269045000e035c07d80ef01ea00047d88f6f00b243bc0ab847900b6135426b90e924e6439403188a511523b1444981cd28fe0beca794063809a411402c90ef0016408c0ab931280b7002c6e0902280b3008c0038081007a03ca003c05b1f62037c02690450122016401e80230016408c3118b7121ca001c0318f6f034e55349958cc680c70164011862326d9001e02c80230c46016c7d8804d208a16cc003814326da3dba003c02300b2188c02d8fb1007a135426b861121d20744003405b839e008a02cc05921de11e47b780e5097613e43b9804d208a069cab6888b124e141c26a800b2046221c4538109007a4d7c874927321ca132c2a68c3480b313e43b9803d004605b41a68135164226bc33d96750e32013401193a70222449c01e8ec90bf2073c5718fb109ae43a40638096809b4e1c011403d80463b249d3811101863312011c00b204641e401e804d208a008c30980112a21008e01e802320f20164877404d807a008c8779079009a016630b8abe809b0164a49403d807a524c0268059acea1362026c03d269601f40429493004643bc83c86171276324c05d80a4807b41e40ce9044804741e40b8810d004641e400886130016408ca8495112089008e55f8ec902e241e430c90ed091a034c030401181d20044876401381c204747b7401181ce038406d801121823dbc7d8850f0125004676480e701c2036c8608f6f1f620df49b084bf098a062a005c1cb20f20044005861721dd002e0f081d7208a41e408f803d1f62024402690e900f2401c01c8159020e004c1bd90e10592430401190ed08da08d4448889b02460cf4277837f21e2002c8544013809a43a40eb90451f6205ac01e801303c64382026c16b0022184c076803b890616a2008d079007a0134874801103ae0dec82290e1007607847d8805902b2401c8a083a90aed01663fb82d5021500ee83c801103ae41141bd90e1023e00f4877816103e222d475e81e11f620244a97810a8023078402690e9007643bc83c90db02be03b408f803d1f62078c0eb90e1208a07c43fb88b9059a0b5447690a926320044878403ba0f2436c0af804d21d203b408f803d03ae00ec82281f1116a22e475e81e100b23ec404887f7261a0b3426a8ecb03c6169c15f90e11d3a54bc30f90a921da19e447590f0809b018c86d806d03ae411403c900720f2056401c816b009a047c01e805b03e223cc45a88b91d7a36549fa90f121da1244134846d046a009c4d88fb101e24302031c06d00f2401c83c8159007203b408f803d03e222ecac590f100c6042a03cc1d7208a05ac01e8ec903c607848708fb10192004e048907921b6057c19d80130592135c16a90c121da01e4854406da0f2047c01e90ef02c204e40b281e303ae0784870904503e23ec445a88b90fee3af447682d305aa08d486090a921da0dfc03690db263243c209cd0ef20f2058408f803d200e075c82281f1116e22649564115a1b6094c08a909481db00f483c811f0aae15ac2bd90e9009a43bc23780ed200e00e483c90ef02c2185c2a78e6910f9047e06d81e11f6103b62ba8ec90186450201ed37115e500ee241816b007a00ec8729095083e336c59a85ac81274b6c147809301da3b2415782a5056e42540c893610eca0b3418982df21e228a40ec90a921ca43a40ff8215267e4e8a08ecec901d2039c06d90ed21823ec41be92c50e3212fc152819103164d8208ad0db1d92093412b825b215243048788573049d04360ce934b2089042e1bf90a881f30ac432795aa81ef11bc23a90e9083e439202ac26500a903ce3118d7e81ab18041a640d3ade616a2032c06501962ce2046c25f00a901e612f808e8067122403c92dd1aca09a40198203011a365c9f740d184522b12063c7e3066e0482062c8e71572172c05bc5f11579021e39e82432206030417b845b01a2021a05ac7d92e7502b66d493672206030422c8427280100b64288aca8013267438a80b7094200b407b82b324fe05f400486b50991025634b821102b501ce22c8a9680a32adc2288ac2809f02cc027867b07e21c0a027cc67016648ec05988f918c6013c636805118c221444c388510e8a0c7400080c516ad014662f85c91571013e02789a92b360a72027c09518be01440398b570d1231943eb86870e3e1bd43218637103e259433f8c350e2a013c5c282730e5e31240bf9185015a02ce01f8ab8809f0a14118840d0e7a08fc027812880e71bd4059897712e6242c88491f7107e566c3e3840100e502b640f83f1065a07aa039c0ad00e63172059c71f27ca1d34b3f8c350e2a2d5c62482fd093608ac5c240b1893608aa056cb57257a2f02028c05118d1025637a8c61012a31a43e487a90d2e) (q (ReplayFast.packedGroup 6 0x126440c93e30f02483c4d286d2811709cc13b8b4e810f0fdc001404d87c6013203fc18f181d010e011804280e300fc562406b90a217ba033c3e919fe2542032c2750c6e1f2440c910c806b12ac01a405d8ea21d64094401780ba005c032806a802f005c196805d0e5a0f543b8867b104a54241b6812b2b15019602e8017065a1dc441292b50fe62024160401780ce01c4196805d104a01941ea86e5022608ec00b810f06d50196033832d00ca4d2c03e8551037901c6033832d00ca19ec03f950907aa1544038870e80ff0174035cc270c66257a033d40f065a019c20483d080cf0cb41b8806500ba19ec03391f32322549c18d86e5002e020411d939f165601c4aa18633013d019e19683cd03790176ac1808b282a01ac04380670b5610244a685a7051201fcb87848f00ba02fc02fc1bf0329017604f852900ba017a045c06b010e019c0458625013d022e196863101fa0c0c9bf836c80d71f7c412867b065a0484035867b032e00944ea4087810e10248c840878cf601c203fc32d01fe01942a8407990a62c6a034c67b256a1d84b62406780ce47ac196806706da05dc1b882670115019e0b8806701160cb40b8806900ce01e4161970f04de046a03cc32d07aa46440ea806d00fe05c4033848d00f2187c2d7407980ba1e9a036c26104ba0daa034c065011d019e3ed882500c101961358b3e80c705c404f405f80060f8c2a095830f164dc400183e3284606542a0405d874a0e9c013405b90ca0f8c0014059958e027454b839715820164a988d2500aa2b0a02cc09d152e09ec20083132ce24edc11792631585015639287ec809b0ff4001401b803603048818283050e0cdc5414049936e2f240db8002807b153c8054033920200ca018c04507ed008618e8020801300c48ef931b001100e6011803e806f020403f80fd01f61fba011c023006e586c3674023806e008c309967507e217ac00e4037ac3600ae0628ab48047008c01b832b0cf620bc384961b247649a440f87db075234a495a80611a1e5c5c68e8227230a00ac1c880bd0f060724b838032806f008c33d882f0e1248ecb3a800d082600ce18e80d10001008eb3a961b247649a440f80230066003455a4033818a207c934923b00460034b3a40238fb64ad40308d2e8017105c005401b8826021a00cc32b015900563ed888080271e4c1e5401182de0eca005c1cb07e9001ea11905d0bd1000e0018007002641e2003c00301ae3b240e78fb101be036406e90ed1ede4304313800700162dd400d400b84da092c1528132800f1d5c10384bf04f1000e00c90db006e004487780030b0600548d3803d1f62184c0059023000e401c0828b47000207140e88299208a0be48704019800e00440019623006e43bc2c1801521da11e40059023200e041401c8397022a1d3a001c00b2046001c803810502a2006400890ef0016408c019855921d2155c00a90ed08f2001c803815100720124764889d23fa008c86d82e5049a095c12d90952152430487882010cf21c4400180f922e20b6409440238016408c0248007200e00e40a8801121de00548768479113a47f412380330ab243a401b91a70c262d1c0008259004643c2019c00b2046001c8038bfd0016408c0038065200d006609280cb024d00560059023000e401c00c801515e6046200ac0370c26016400c801521d2120400890ef0016408c0039007020a05440248ec901fa211c296870b095e00cc2ab858724e6117c99c917921ca106439881a31bca10d4094802711fe05cc45090db024e095c12d833d11e6430487882a1052900ce00c800b2046001c8038de9038a013200ac059006e184c00890ef0016408c0039007020a0544024846f0ab20064019805b01fa0154872801500ba12bc065828080bb00142954015802243bc00590230ab211bc0039007020a05442ca93a9002a12bc34d965921e1016e00390070016408c5798de880b300f4005801121de408c27390e90ab213547d88007200e114c00890ef08de139c8744055890e091c08a8173004d00f601b801121de073c5294037807a00dc00880550aae00f400380a50c4e3bcc2a54055807a0044877800b2046001c803810500aa00641a34055802243bc0059023000e401c082815100ce11e423a847d01ee43b487290f115e602e486d813b11562294478889900aa23cc59c858d073d015670f81ba807b002c8118007200e006408c402382e6002c8118007200e04140a880b9090a43b40e7806f1f6206e47b74019802243bc003854f200d00460059023000e401c0a880190c26008c83c801100d2008c01bc00715e5008e3118019806e00640059023000e401c01e90450032001c803802326da369a01bc1c5006d00f60d08118806700e4a6591fd007e22741cc4019800e401c00c848900b5006601e90ed0016408c0039007020a054401c8049006e05d46bf85b10aae1f9c09d88ab115223c402a90db00660064854808d000203ac12b91fd08da0d8487440558016408c003900702a200e402480531012000487880eb08f630aa019c33d0016408c003900702a200e402490db11e6015400080eb04ae47f40fc847b21ca00cc8784037800e2bcc01e90ed20f203a401b403d807a411402c9079009a002c811801300b901660ba848d0b621f9c24680fd02ea009c02f82470016408c003900702a2) (ReplayFast.packedGroup 6 0x3c55d4013809e003c17083c4801f010c0078ac50086003c1f0804e801f006c3dd800f267a004c022804f0fa247dc4d489650c0a00b40188077182248ec5a786fb00ae0c0417f801d1825003e02780130056177c01680770086303c03f8031125a02bc940831d197a003c0d84013802600ac700804e8027015400c80130c0a48ec5aa40198026006c3dd933d076a011402787d123ee269c49789a9234a181414783f707521f6c1958c490abe04dc9e883910802104c117897b1705004e009804f00aa48ec0198a8e8027013c280801b0f764cf41da80450fa247dc4d48965134e207c14786fb07ee015cb3d825906020bf400e8b850032104c13f801318c9007628087d123ee26ac43989a7125e160c2af913b0c3a176c227815305b9006e0048043008a20e4434801b2576015200dc043008a20e40048869003600e4011803d0039006e0048043008a20e44348715093e586c420818f0035010e203804f0c0a010c62485db156d010e016804300a10156016807680a30114027802d1c7201445e18bc1179e49344d3892f12560f745e54051809e38e4022867b00a24cf402a8ab915762b1c92689a7125e24ac1ee8ac280ab002400640519c723ca42ef8c43186a30dc95589a7125e24ac0f6404f80120352022c009008a035200ac32b0029011602286071595011630386088087083403b40338bb62d5a011c00910d2008c03b4031805a0fc403b402d807a0cf4016800901963cbc065804310b22b140198acb008a013c2fe8abb2b3626a446b871f0f761c5499e803107b226640588a8f152e034403a827301162b02027c0cb008a013c3008aba809f0024021885901962b140158ab700662b2c55f87bb0fa2566c4d489a712ca24bc0188999151e1bec55c80572cfe44ec0688687089a0efc02840318f764cf4065803300862164562833d0061010e19e803f00121eec8f38f2e806700f419e8033005a21340214033807a0cf401f8411158e1f5428d884d020600ca01ec33d007e002455f833d007a02cc01f85c30c0e2af201ec009067a00fc55f8e8b0c020cf401f800915961f2440c87e7007a1eb455d8589009e2aac1948ab9064214e41e38ac300aa269c95592d900e62ada02ac5390fce0024495921910d23bba027c03d067a00fc55c833d007e175caa08ab4807b0cf401f803c808f0bf45bf404580125c0a01ecabf001317ec004401b87ee0e7400140098036024c052801b2396013c01e80a700d601c4023853b00aa1f2402c8a9d158201141f98a8f0012019c5624045953a207c1fb8aab008a020c3668ac50356269c5258ab7152e100cb3640598b9e01c202ac071014e025a027c96d00e100f6038896d014e015456380710b6600f402785cb00d6015454e804715822ad4290833f1589015603885b3007a173c027403d803600f401c8aaa807b006c049801b008e01c403580a7007a015438b883507b225b4032853b0b9e2a7456387c90d9a269c56387c906521e943c687850d962214b24840100b22a5c55b838f028e02aa032c0650b9e2b02032c03915f50156038896d00e201540328c13183e148422b406580aa00f43d284f9014e01ac023871f183630845dc8095169d015602a806b003601dc1ed808680ab0194053806b008e2d945ab8b5500aa145c5b14065814e01ac038804700ca2d945ab80550b962d8c2908b5280cb01ac03b82750e5601c424c84f9014e01ac40d804707b602342018091013a18dc108868100ca259c48e803f18d2234c2e584db027e0a7a04ec06b008e00fc5604091808e1c0437d8705187a148464d408d87b61cac9f1808d241e1c044d691c50f923272046c72b011900f600d806b007a10c48f392490bf25a0201ec06b016600f4316806b003620bc38b91e700e24d3c066809c807b011c00d91e70896006c048803d1ad643e2048c01b105e1c5c21880a700d6011c63680390121029e9c980a5814e029455a40a7814a2ae42e580708013006c40f91cb014e00244f440a5803600e2049c0391571024654f8a9115f62c040338afe80e317c4035803f157901ae00d8022808f006c934401d818a2b7200dc01d0be2011c00d8deb012101565af833f1695006e00e885b005a024c41580470be2006c4cc8b5b0b9e2a3a00dc055012620b441583d900e2011c2f8801d00d6006c022803f157a02762e58ab480371eac3e48b4b16b62d3c194853b110a2d2419f83c716be2d8400d82a28127216c00e803f158e0a3c416882b00aa011c2f880712e0a024455d809314120a8ca3840978b9e2b1a049c05500e257744d4828f00e2015438f80470be2007442e8091152e0344139808a80ab011c2f8805481171bec1ec88d712ca0af414d405580d624cc6454047803a02ca016c03f158d007600e802d15710076016801d00d648ec038885d10b6024c15d881f158e2aac02a8a97008e022a02ac7ab06560064561869114120154ade8aba8127104c200802d003a217415d923b00e2024c045ca8f150e26a44b288d70df62a5c0688b1f27a61a1c56091c31bd6082c1ec808b0535024e016885b158d00b615d8270803b01ac42d861319660a5c15d8613003a00b2038c85d158a09c442e82bb00e10246048806b0d19024642d885d0122173c6428bc519020cfc643409180d62b2c54e8ac515820cfc563408f90c601ac435408d84ea))) (q (ReplayFast.packedGroup 5 0x105c2098409009e013401883911656020c011404f80d63b4400d4043a31a06540188084806b013c1fc40339ab606945e4401d831e0194356801d0b4d00be0228002805700ac3fc402380ee01a2009c03b0089003e01f8047003600d401980230b125ba40218a7f0d0e01ec0174001882e018c009841308122dfc0008055182630943d88047075219ec01586f70802589c34287d1133e25942c9868700b23052000c073001e000202ac2fd169d004e20984170026184c02a85f50025018e20b83b50036015c02240318fbe018a012c0250061004e3a2801281175b0c018405b80b600c2016c02d006100a63a28028811302fc0184017802e00c202cc74500b100de01b8030800b0014018401f803e00c2043c72d0061021674d80308107395c01840818e8a2f4203fc09b006101f63a2951680f3196c01840458e8a011203bc731006101d6385803080e71d1418e40718e8a1b12035c76f006101a63b6803080cb209420482e904fd009601f802500c900ee2fd803a80cf0b6c006406580ae067a018cc67158a179c01840478e8a011a031c7db0099014620480a88077014463080630bce014401d403980c602dc154803880c72afc2da803880bb0834b81405b8f7a1ac4b6240098012016a02cc0090169012e004804a80af002426c40558012137a028c00917c5013e0048d04809b002443240478012023a022c00910cd010e0048c9e807b00241fe403b8012325201cc009159100d60048c7a8067002465a4031801232b2017c00918d500b601683a903be00bc0188033010a1f6c19581451302104c1c88b2b0e621bcc8bc8250806300bc1d4802d03be0ab415c82a7043628b43ed870d0cf600e4408808900120ea43ed867b10224ad403480310d6e0ea433d827f00ba00d41ba803a806b10a42a38034807710a43ed8549095a04b406781d1020100e601783a9005a077c156821b04421f6c386832b0b5216742d08737048a3a02016c02f06ca0ad442982210fb61c3433d8039030600b43768081063244f4163806f013d00b619587db07524dc41c8802f06ca086c110870d0cf6060c04480270dc21bb4b62802d0b421bcc8bb403982da018a017c009005e4ad41d487db0cf620443a886b90d5601e4051832b06de1c349b8839122fe5934019827f030204c4094807d0bba5522019c0090063208c08b402f87520cac1b787db02e200ec3798031025e4dc4017403187520cac1b781710fb60184370870d0b4216a2016c483279500ae00483e2804700246584021866a573a00ec00907fd006e004804c8033002460a83e518f5004e00488670041003e0238b4e80130024b8186010026) (q (ReplayFast.packedGroup 4 0x440d6400180ae00fc000800700061f6c1d4800b008a105c4f5400b8fb64ad410780610082397c0da802e8007001c0048001008e257c001804b0e4600640058589013206d4841400b8bc2003a004c03f0b4e25340289583031e5c1401d804d005217241a64007800200fc008800700a2013400b40078002002401f832b00161bac3c78823003e0ea495980051d0201b4100800702e201fc0c38b51099d001e95983a90cf65b1402d80072b550046045801e8017000400f803f0cf61f6c1d480612d8a016c00a800787520cac0168ddf2b8a020c53740018002001c004c0750009001e00086dd0b562dd40b68363004e03bc8cd8ed70db20c0c01f800700120114023841705a100268cd8b7506c601bc01f832b00160a2c01780091bbe487403880330386017a000c16d060600449b88000802305b48cd8b7506c601bc18180070022021c2d5804e802300fc1d4816d0cf600c402688210305001e0b68b7506c601bc8cd803f07520044023801b270e169a000c03f00420004022841707e9000601f8a450042008c8cd8b7506c601bc013832b001600bc003800103864874163803301021bb41454007800e0654958801a8047086c10080010715008601f8a4516ea0d8c01380ef233601bc0118021043e1f6c0188036804700fc522832b0086) (ReplayFast.packedGroup 3 0x3900ae0004b828409007e0014071800280030014000803f0656019c00687db07524ad46b68035059e0182002c013000a5c14204803f00020fbc412832b0cf600343ed83a9003a02844c0812d1cfe060c03c8d2e800b000401f803d000601740164003801a000601f800123d6015c0038003000e015c01f832b00020db48f58b7500a600142d58025009a0222002c03f065600041b6805726fe03f41d3837104ce2dd40378053000e0714002802b186239c2003c057007e0cac000837106da099c1d391eb0012011c00d822315e62dd4029937f00de01f407e80488007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40239 : (runProg 6 (evenMask 217) (s40239,get4 s40239 0) p40239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h111
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40239 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3094,Z7131,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4421 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6146,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3359,(R Z7478 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z4670,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,Z6412,Z2661,Z2661⟩⟩,⟨⟨Z384,Z3620,Z384,Z384⟩,⟨Z1198,(R (R Z4865 u78 78) u106 106),Z1198,Z1198⟩,⟨Z2038,Z5720,Z2038,Z2038⟩,⟨(R u53 Z2760 53),Z6719,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,⟨(R u91 Z1376 91),(R (R Z5235 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2242,Z5833,Z2242,Z2242⟩,⟨(R u57 Z2927 57),(R Z6873 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3142 117) 121),(R Z7237 u64 64),(R u65 Z23 65)⟩,⟨Z901,(R (R Z4452 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1692 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2486 111),Z6226,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨Z225,Z3420,Z7568,Z225⟩,⟨Z1103,(R Z4792 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2690,Z6474,Z2690,Z2690⟩⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨(R Z1232 u96 96),(R Z4881 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2070,(R Z5759 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2809 53),(R Z6747 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z658,Z3880,Z658,Z658⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5270 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2278,Z5867,Z2278,Z2278⟩,⟨(R u121 Z2944 121),(R Z6945 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3237 u47 47),Z7348,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),Z4490,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,(R (R Z5594 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3489,(R Z7651 u64 64),Z281⟩,⟨Z1123,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z1957,(R Z5664 u106 106),Z1957,Z1957⟩,⟨Z2716,Z6550,Z2716,Z2716⟩⟩,⟨⟨(R u91 Z522 91),Z3737,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1299,(R Z4899 u78 78),Z1299,Z1299⟩,⟨(R u121 Z2123 121),(R Z5776 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z6784,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4012 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1472,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z6002,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z2977 121),Z7038,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3311,Z7426,(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R Z4579 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1814,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1814,Z1814⟩,⟨Z2610,Z6350,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z345 4),Z3548,(R Z7740 u64 64),(R u4 Z345 4)⟩,⟨Z1162,(R Z4848 u78 78),Z1162,Z1162⟩,⟨Z2004,Z5688,Z2004,Z2004⟩,⟨(R u117 Z2743 117),(R Z6650 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3795,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1329,(R (R Z5122 u32 32) u96 96),Z1329,Z1329⟩,⟨(R Z2215 u47 47),Z5801,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2902,(R Z6828 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4204 u32 32) u96 96),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1508,(R Z5374 u106 106),Z1508,Z1508⟩,⟨(R u46 Z2364 46),Z6074,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u121 Z3039 121),Z7074,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3098,(R Z7144 u64 64),(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z4430 u32 32) u96 96) u106 106),Z859,Z859⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5410,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u111 Z2444 111),(R Z6168 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3376,Z7502,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),Z4694,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,Z6426,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),Z3637,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R Z4869 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2053,Z5732,Z2053,Z2053⟩,⟨(R u117 Z2781 117),Z6732,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3858,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u91 Z1387 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u121 Z2932 121),(R Z6900 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3180 u64 64),Z7295,(R u65 Z28 65)⟩,⟨Z914,(R (R Z4457 u32 32) u96 96),Z914,Z914⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2490 111),Z6236,(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨Z249,Z3427,(R Z7596 u64 64),Z249⟩,⟨Z1108,(R Z4796 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1914 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2694,Z6494,Z2694,Z2694⟩⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨(R u57 Z1242 57),(R Z4885 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2076,(R Z5763 u106 106),Z2076,Z2076⟩,⟨(R u53 Z2819 53),Z6764,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u46 Z662 46),Z3884,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u91 Z1424 91),Z5282,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2290 u106 106),Z5907,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u111 Z3247 111),Z7365,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4520,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6302,Z2582,Z2582⟩⟩,⟨⟨(R Z306 u15 15),Z3498,Z7667,(R Z306 u15 15)⟩,⟨Z1127,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u110 110),(R Z5669 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2725 53),(R Z6568 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3756,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1305,(R (R Z5060 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2131 u106 106),(R Z5781 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2878,Z6788,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z737 79),(R Z4024 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1479,(R (R Z5346 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u46 Z2352 46),(R Z6026 u64 64),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 Z3000 57),Z7056,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3315 u96 96),Z7432,(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),Z4600,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨Z2623,Z6364,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z352 4),Z3581,(R Z7753 u64 64),(R u4 Z352 4)⟩,⟨Z1172,(R Z4852 u78 78),Z1172,Z1172⟩,⟨Z2010,Z5694,Z2010,Z2010⟩,⟨(R u117 Z2748 117),(R Z6670 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3803,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1335,(R (R Z5126 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u111 Z2221 111),Z5807,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z2906,Z6834,Z2906,Z2906⟩⟩,⟨⟨Z758,(R (R Z4262 u32 32) u96 96),Z758,Z758⟩,⟨Z1518,(R Z5380 u106 106),Z1518,Z1518⟩,⟨(R u46 Z2368 46),(R Z6098 u64 64),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3072,Z7080,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3102,(R Z7172 u64 64),(R u1 Z14 1)⟩,⟨Z882,(R (R Z4438 u32 32) u96 96),Z882,Z882⟩,⟨(R u79 Z1595 79),(R (R Z5510 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2448 111),Z6182,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3385,Z7525,(R u1 Z186 1)⟩,⟨Z1077,(R (R Z4758 u78 78) u106 106),Z1077,Z1077⟩,⟨(R u68 Z1864 68),(R (R Z5634 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R Z6448 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),Z3645,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1211,(R Z4873 u78 78),Z1211,Z1211⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,⟨(R u117 Z2785 117),Z6737,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z644,Z3862,Z644,Z644⟩,⟨(R u91 Z1391 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2259,Z5848,Z2259,Z2259⟩,⟨(R u121 Z2936 121),(R Z6916 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3206,Z7305,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R (R Z4464 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1726,Z5582,Z1726,Z1726⟩,⟨Z2500,Z6250,Z2500,Z2500⟩⟩,⟨⟨Z257,Z3443,Z7641,Z257⟩,⟨Z1115,(R Z4820 u78 78),Z1115,Z1115⟩,⟨(R u46 Z1929 46),(R (R Z5650 u32 32) u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2703,Z6514,Z2703,Z2703⟩⟩,⟨⟨(R Z490 u106 106),Z3721,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R Z4889 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,(R Z5767 u106 106),Z2080,Z2080⟩,⟨(R u117 Z2833 117),Z6770,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z666,(R Z3988 u78 78),Z666,Z666⟩,⟨Z1436,Z5294,Z1436,Z1436⟩,⟨(R Z2294 u106 106),Z5966,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2952 57),(R Z7000 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3293,(R Z7397 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4548,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R (R Z5602 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2600,Z6314,Z2600,Z2600⟩⟩,⟨⟨(R u79 Z321 79),Z3505,(R Z7677 u64 64),(R u79 Z321 79)⟩,⟨Z1135,(R Z4840 u78 78),Z1135,Z1135⟩,⟨(R Z1975 u110 110),Z5675,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2735 53),Z6606,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3775,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1315,Z5108,Z1315,Z1315⟩,⟨Z2151,(R Z5787 u106 106),Z2151,Z2151⟩,⟨Z2890,Z6795,Z2890,Z2890⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4042 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1496,(R (R Z5350 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u46 Z2356 46),Z6038,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3011 57),Z7062,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3331,Z7442,(R u68 Z162 68)⟩,⟨Z1023,Z4628,Z1023,Z1023⟩,⟨(R u4 Z1828 4),(R (R Z5618 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6378,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3586,(R Z7768 u64 64),(R u68 Z366 68)⟩,⟨Z1178,(R Z4856 u78 78),Z1178,Z1178⟩,⟨(R u111 Z2014 111),Z5702,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2752 117),(R Z6686 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3823,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1339,(R Z5154 u106 106),Z1339,Z1339⟩,⟨Z2225,Z5817,Z2225,Z2225⟩,⟨Z2910,Z6848,Z2910,Z2910⟩⟩,⟨⟨(R Z780 u15 15),Z4303,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1533,Z5388,Z1533,Z1533⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6110,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3084,Z7089,Z3084,Z3084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3116 53) 57),Z7196,(R u1 Z18 1)⟩,⟨Z890,(R (R Z4444 u32 32) u96 96),Z890,Z890⟩,⟨Z1659,(R (R Z5514 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u46 Z2469 46),Z6202,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3413,(R Z7538 u64 64),(R u65 Z208 65)⟩,⟨Z1093,(R (R Z4774 u78 78) u106 106),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R (R Z5638 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2679,Z6458,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z430 65),Z3683,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z4877 u78 78),Z1224,Z1224⟩,⟨Z2065,(R Z5755 u106 106),Z2065,Z2065⟩,⟨(R u117 Z2789 117),Z6741,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z654,Z3874,Z654,Z654⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨Z2268,Z5858,Z2268,Z2268⟩,⟨(R u121 Z2940 121),Z6934,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3211,Z7338,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z948 91),(R (R Z4468 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1736,(R (R Z5590 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3471,Z7645,(R Z276 u78 78)⟩,⟨Z1119,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1119,Z1119⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨Z2710,Z6538,Z2710,Z2710⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3727,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u121 Z1279 121),(R Z4894 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5772 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),(R Z6778 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u46 Z670 46),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1461,(R (R Z5327 u32 32) u96 96),Z1461,Z1461⟩,⟨(R Z2321 u47 47),Z5982,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 Z2956 57),Z7022,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3301,Z7418,(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z4564 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1803,(R (R Z5606 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2606,Z6330,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z335 4),Z3540,Z7692,(R u4 Z335 4)⟩,⟨Z1156,(R Z4844 u78 78),Z1156,Z1156⟩,⟨(R Z1998 u47 47),Z5683,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2739 117),(R Z6628 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3784,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1320,(R (R Z5118 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2198,Z5795,Z2198,Z2198⟩,⟨Z2896,Z6819,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z745 79),Z4186,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1500,Z5356,Z1500,Z1500⟩,⟨(R u46 Z2360 46),Z6054,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z3028 121),Z7070,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3352,(R Z7452 u64 64),(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z4654,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,(R Z6400 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z373 68),Z3594,(R Z7811 u64 64),(R u68 Z373 68)⟩,⟨Z1182,(R (R Z4861 u78 78) u106 106),Z1182,Z1182⟩,⟨Z2030,(R Z5710 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z6713,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z595,Z3829,Z595,Z595⟩,⟨(R u91 Z1372 91),Z5176,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2232 111),Z5823,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2918 57),Z6857,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4370 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1548 u96 96),Z5394,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6126,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3089,(R Z7117 u64 64),Z3089,Z3089⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3095,Z7132,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4422 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,Z5405,Z1568,Z1568⟩,⟨(R u111 Z2441 111),Z6150,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3372,(R Z7482 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z4674,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,Z6414,Z2662,Z2662⟩⟩,⟨⟨Z387,Z3632,Z387,Z387⟩,⟨(R Z1203 u32 32),(R (R Z4866 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,Z5728,Z2040,Z2040⟩,⟨(R u53 Z2762 53),Z6720,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,⟨(R u91 Z1377 91),(R (R Z5236 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2243,Z5835,Z2243,Z2243⟩,⟨(R u57 Z2929 57),(R Z6877 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3148 117) 121),(R Z7256 u64 64),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4454 u32 32) u96 96),Z908,Z908⟩,⟨(R u65 Z1694 65),(R (R Z5519 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2487 111),(R Z6230 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z228,Z3422,Z7576,Z228⟩,⟨Z1104,(R Z4793 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2691,Z6486,Z2691,Z2691⟩⟩,⟨⟨Z461,Z3691,Z461,Z461⟩,⟨(R Z1233 u96 96),(R Z4882 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2071,(R Z5760 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2810 53),Z6749,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u46 Z659 46),Z3881,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1420 u32 32),(R Z5271 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2285,Z5868,Z2285,Z2285⟩,⟨(R u121 Z2945 121),(R Z6958 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u111 Z3243 111),Z7356,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z961 91),Z4494,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1760 u106 106),(R (R Z5595 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,(R Z6292 u64 64),Z2560,Z2560⟩⟩,⟨⟨Z291,Z3491,Z7655,Z291⟩,⟨Z1124,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1963,(R Z5665 u106 106),Z1963,Z1963⟩,⟨Z2717,Z6562,Z2717,Z2717⟩⟩,⟨⟨Z523,Z3738,Z523,Z523⟩,⟨Z1300,(R Z4901 u78 78),Z1300,Z1300⟩,⟨(R u121 Z2125 121),(R Z5777 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2857,Z6785,Z2857,Z2857⟩⟩,⟨⟨(R u79 Z734 79),(R Z4013 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1474,(R (R Z5343 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u46 Z2349 46),Z6006,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2979 121),Z7042,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3312 u96 96),Z7427,(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R Z4582 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1815,Z1815⟩,⟨Z2611,Z6354,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z346 4),Z3550,Z7743,(R u4 Z346 4)⟩,⟨Z1163,(R (R Z4849 u78 78) u106 106),Z1163,Z1163⟩,⟨(R u111 Z2005 111),Z5689,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2744 117),(R Z6652 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3799,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,(R (R Z5123 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u111 Z2216 111),Z5802,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z2903,Z6829,Z2903,Z2903⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4220,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1509,(R Z5375 u106 106),Z1509,Z1509⟩,⟨(R u46 Z2365 46),Z6078,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7075,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3099,(R Z7151 u64 64),(R u1 Z11 1)⟩,⟨Z864,(R (R (R Z4431 u32 32) u96 96) u106 106),Z864,Z864⟩,⟨(R u91 Z1592 91),Z5412,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6170,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨Z175,Z3380,Z7504,Z175⟩,⟨(R u117 Z1069 117),Z4704,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z6430,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),Z3641,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R Z4870 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,Z5734,Z2055,Z2055⟩,⟨(R u117 Z2782 117),Z6733,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3859,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 Z1388 91),(R (R Z5240 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2254,Z5841,Z2254,Z2254⟩,⟨(R u121 Z2933 121),Z6901,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3197,Z7297,(R u65 Z29 65)⟩,⟨Z915,(R (R Z4458 u32 32) u96 96),Z915,Z915⟩,⟨Z1706,(R Z5544 u106 106),Z1706,Z1706⟩,⟨Z2497,Z6238,Z2497,Z2497⟩⟩,⟨⟨Z250,Z3428,(R Z7604 u64 64),Z250⟩,⟨Z1110,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u117 Z1917 117),(R (R Z5647 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2697,Z6502,Z2697,Z2697⟩⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4886 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,(R Z5764 u106 106),Z2077,Z2077⟩,⟨(R u53 Z2820 53),Z6767,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z663,Z3885,Z663,Z663⟩,⟨(R u91 Z1429 91),Z5285,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2291 u106 106),Z5954,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2949 57),(R Z6981 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3259,(R Z7369 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),(R (R Z5599 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6306,Z2585,Z2585⟩⟩,⟨⟨(R Z307 u15 15),Z3500,(R Z7672 u64 64),(R Z307 u15 15)⟩,⟨Z1128,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z5670 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2726 53),Z6570,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3758,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1310,(R (R Z5075 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2138,(R Z5782 u106 106),Z2138,Z2138⟩,⟨(R Z2880 u64 64),Z6791,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4028 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1481,(R (R Z5347 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u46 Z2353 46),(R Z6028 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3001 57),Z7057,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3316 u96 96),(R Z7433 u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1013 68),Z4613,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z6366,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z353 4),Z3582,Z7754,(R u4 Z353 4)⟩,⟨Z1174,(R Z4853 u78 78),Z1174,Z1174⟩,⟨(R u111 Z2011 111),Z5695,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2749 117),(R Z6672 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3806,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1336,Z5131,Z1336,Z1336⟩,⟨(R u111 Z2222 111),Z5808,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z2907,Z6839,Z2907,Z2907⟩⟩,⟨⟨Z771,(R (R Z4264 u32 32) u96 96),Z771,Z771⟩,⟨Z1519,(R Z5381 u106 106),Z1519,Z1519⟩,⟨(R u111 Z2428 111),(R Z6100 u64 64),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3073 u64 64),(R Z7081 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3103,Z7179,(R u1 Z15 1)⟩,⟨Z885,(R (R Z4441 u32 32) u96 96),Z885,Z885⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2454,Z6186,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z202 65),Z3386,Z7526,(R u65 Z202 65)⟩,⟨Z1087,(R Z4761 u78 78),Z1087,Z1087⟩,⟨Z1871,(R (R Z5635 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2672,Z6450,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z424 65),Z3647,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z4874 u78 78),Z1212,Z1212⟩,⟨Z2061,Z5752,Z2061,Z2061⟩,⟨(R u117 Z2786 117),Z6738,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z645,Z3866,Z645,Z645⟩,⟨(R u91 Z1392 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2264,Z5852,Z2264,Z2264⟩,⟨(R u121 Z2937 121),Z6920,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3207 u110 110),(R Z7306 u64 64),(R u65 Z33 65)⟩,⟨Z940,(R (R Z4465 u32 32) u96 96),Z940,Z940⟩,⟨Z1729,(R (R Z5587 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2506 u110 110),Z6254,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z264,Z3445,(R Z7642 u64 64),Z264⟩,⟨Z1116,(R Z4822 u78 78),Z1116,Z1116⟩,⟨Z1931,(R (R Z5651 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2706,Z6526,Z2706,Z2706⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3722,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4890 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,(R Z5768 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2834 117),Z6773,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1446 u96 96),Z5296,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2295,Z5970,Z2295,Z2295⟩,⟨(R u57 Z2953 57),(R Z7008 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3295,Z7399,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R (R Z5603 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2601,Z6318,Z2601,Z2601⟩⟩,⟨⟨(R u79 Z327 79),Z3527,(R Z7681 u64 64),(R u79 Z327 79)⟩,⟨Z1137,(R Z4841 u78 78),Z1137,Z1137⟩,⟨(R Z1976 u110 110),Z5677,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2736 53),Z6610,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3776,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1316,(R (R Z5115 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u46 Z2154 46),(R Z5788 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2892,(R Z6805 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4138 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1497,(R (R Z5351 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u46 Z2357 46),Z6042,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u57 Z3013 57),Z7063,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3337,Z7447,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),Z4642,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,Z6382,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z367 68),Z3589,Z7785,(R u68 Z367 68)⟩,⟨Z1179,(R Z4857 u78 78),Z1179,Z1179⟩,⟨(R u111 Z2020 111),Z5705,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2753,(R Z6688 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),Z3826,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1340,(R Z5156 u106 106),Z1340,Z1340⟩,⟨(R u111 Z2226 111),Z5818,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z2911,Z6850,Z2911,Z2911⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4306,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1535,Z5391,Z1535,Z1535⟩,⟨(R u111 Z2432 111),Z6114,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3086,(R Z7094 u64 64),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3122 53) 57),Z7197,(R u65 Z20 65)⟩,⟨Z895,(R (R Z4446 u32 32) u96 96),Z895,Z895⟩,⟨(R u1 Z1663 1),(R (R Z5515 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6206,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z212 65),Z3415,Z7540,(R u65 Z212 65)⟩,⟨Z1098,(R Z4780 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R Z5639 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2681,Z6462,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z431 65),Z3684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),(R Z4878 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2066,(R Z5756 u106 106),Z2066,Z2066⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨Z655,Z3875,Z655,Z655⟩,⟨(R (R Z1415 u27 27) u32 32),Z5267,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2274,Z5860,Z2274,Z2274⟩,⟨(R u121 Z2941 121),Z6935,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3232 u47 47) u64 64),(R Z7342 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z952 91),(R Z4474 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1738,(R (R Z5591 u32 32) u96 96),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6270,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z277,Z3472,Z7646,Z277⟩,⟨Z1120,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R u46 Z1939 46),Z5657,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2713,Z6542,Z2713,Z2713⟩⟩,⟨⟨(R Z515 u15 15),Z3729,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1280 121),(R Z4895 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5773 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z6781,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4004 u78 78),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1469,Z5336,Z1469,Z1469⟩,⟨(R u111 Z2332 111),Z5986,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u121 Z2973 121),(R Z7026 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3302,Z7423,(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R Z4566 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1805,(R (R Z5607 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2607,Z6342,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z339 4),Z3545,(R Z7696 u64 64),(R u4 Z339 4)⟩,⟨Z1158,(R Z4845 u78 78),Z1158,Z1158⟩,⟨(R Z2001 u47 47),Z5685,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2740 117),Z6630,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3787,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,(R (R Z5119 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2199,Z5796,Z2199,Z2199⟩,⟨Z2898,Z6820,Z2898,Z2898⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z4201 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1505,Z5366,Z1505,Z1505⟩,⟨(R u46 Z2361 46),Z6058,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7071,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3353,Z7462,(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z4656,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z6402,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z377 68),Z3596,(R Z7817 u64 64),(R u68 Z377 68)⟩,⟨Z1183,(R (R Z4862 u78 78) u106 106),Z1183,Z1183⟩,⟨Z2032,(R Z5715 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2757 53),Z6714,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,⟨(R u91 Z1373 91),Z5179,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2233 111),Z5826,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z2919 57),Z6861,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4372 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5395,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6130,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3090,Z7118,Z3090,Z3090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3096,Z7135,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4426 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5408,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6162,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3373,(R Z7488 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z4676,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R (R Z5628 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3633,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1204 u32 32),(R (R Z4867 u78 78) u106 106),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2044,Z5730,Z2044,Z2044⟩,⟨(R u53 Z2763 53),Z6722,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3841,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 Z1381 91),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2245,Z5837,Z2245,Z2245⟩,⟨(R u121 Z2930 121),(R Z6883 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u117 Z3149 117) 121),(R Z7282 u64 64),(R u65 Z25 65)⟩,⟨Z911,(R (R Z4455 u32 32) u96 96),Z911,Z911⟩,⟨(R u65 Z1698 65),(R (R Z5520 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2488 111),(R Z6232 u64 64),(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨Z243,Z3424,(R Z7577 u64 64),Z243⟩,⟨Z1105,(R Z4794 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1911 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2692,(R Z6490 u64 64),Z2692,Z2692⟩⟩,⟨⟨Z462,Z3692,Z462,Z462⟩,⟨(R Z1234 u96 96),(R Z4883 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,(R Z5761 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2817 53),Z6753,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,⟨(R u91 Z1422 91),(R Z5274 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2287,Z5869,Z2287,Z2287⟩,⟨Z2946,(R Z6970 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u111 Z3245 111),(R Z7361 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,Z4506,Z966,Z966⟩,⟨Z1761,(R (R Z5596 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2576,Z6294,Z2576,Z2576⟩⟩,⟨⟨(R Z302 u15 15),Z3493,(R Z7659 u64 64),(R Z302 u15 15)⟩,⟨Z1125,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1966,(R Z5666 u106 106),Z1966,Z1966⟩,⟨Z2718,Z6564,Z2718,Z2718⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3739,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1302,(R Z4902 u78 78),Z1302,Z1302⟩,⟨(R u121 Z2126 121),(R Z5779 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2859,Z6786,Z2859,Z2859⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4016 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1476,(R (R Z5344 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u46 Z2350 46),Z6010,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2981 121),Z7048,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3313 u96 96),Z7428,(R u4 Z156 4)⟩,⟨(R u68 Z1008 68),Z4595,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1816,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨Z2613,Z6358,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z347 4),Z3566,(R Z7747 u64 64),(R u4 Z347 4)⟩,⟨Z1165,(R Z4850 u78 78),Z1165,Z1165⟩,⟨Z2007,Z5691,Z2007,Z2007⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3800,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R (R Z5124 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2219,Z5804,Z2219,Z2219⟩,⟨Z2904,Z6830,Z2904,Z2904⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4236,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1510,(R Z5376 u106 106),Z1510,Z1510⟩,⟨(R u46 Z2366 46),Z6082,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7076,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3100,(R Z7162 u64 64),(R u1 Z12 1)⟩,⟨Z873,(R (R (R Z4432 u32 32) u96 96) u106 106),Z873,Z873⟩,⟨(R u79 Z1593 79),Z5413,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6174,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3382,(R Z7511 u64 64),(R u1 Z176 1)⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨(R u68 Z1862 68),(R (R Z5632 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,Z6442,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),Z3642,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u32 32),(R Z4871 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z5736,Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z6734,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3860,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u91 Z1389 91),(R (R Z5241 u32 32) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2256,Z5843,Z2256,Z2256⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3199,Z7301,(R u65 Z30 65)⟩,⟨Z916,(R (R Z4461 u32 32) u96 96),Z916,Z916⟩,⟨Z1712,(R Z5549 u106 106),Z1712,Z1712⟩,⟨Z2498,Z6242,Z2498,Z2498⟩⟩,⟨⟨Z251,Z3430,Z7618,Z251⟩,⟨Z1113,(R (R Z4816 u78 78) u106 106),Z1113,Z1113⟩,⟨Z1919,(R (R Z5648 u32 32) u96 96),Z1919,Z1919⟩,⟨Z2698,Z6506,Z2698,Z2698⟩⟩,⟨⟨(R Z487 u78 78),Z3716,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1268 121),(R Z4887 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,(R Z5765 u106 106),Z2078,Z2078⟩,⟨(R u53 Z2821 53),Z6768,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z664,Z3886,Z664,Z664⟩,⟨(R u91 Z1430 91),Z5288,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2292 u106 106),Z5958,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2950 57),(R Z6991 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3291,(R Z7387 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4532,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R (R Z5600 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2597,Z6310,Z2597,Z2597⟩⟩,⟨⟨(R u79 Z315 79),Z3501,Z7673,(R u79 Z315 79)⟩,⟨Z1129,(R Z4838 u78 78),Z1129,Z1129⟩,⟨Z1973,(R Z5671 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2729 53),Z6594,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3762,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1311,Z5081,Z1311,Z1311⟩,⟨(R u46 Z2147 46),(R Z5783 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R Z2881 u64 64),(R Z6792 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4032 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1487,(R (R Z5348 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u46 Z2354 46),Z6030,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3002 57),Z7058,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3319,Z7435,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z4616,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z6370,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z361 68),Z3583,(R Z7758 u64 64),(R u68 Z361 68)⟩,⟨Z1176,(R Z4854 u78 78),Z1176,Z1176⟩,⟨(R u111 Z2012 111),Z5698,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2750 117),Z6682,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3808,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1337,(R Z5148 u106 106),Z1337,Z1337⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨Z2908,Z6842,Z2908,Z2908⟩⟩,⟨⟨Z773,(R Z4275 u106 106),Z773,Z773⟩,⟨Z1520,Z5384,Z1520,Z1520⟩,⟨(R u111 Z2429 111),Z6102,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3074 u64 64),Z7083,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3105,Z7190,(R u1 Z16 1)⟩,⟨Z887,(R (R Z4442 u32 32) u96 96),Z887,Z887⟩,⟨(R u91 Z1597 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2465 46),Z6190,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3390,(R Z7530 u64 64),(R u65 Z206 65)⟩,⟨Z1088,(R Z4764 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R (R Z5636 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2673,Z6454,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z427 65),Z3649,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1218,(R Z4875 u78 78),Z1218,Z1218⟩,⟨Z2062,(R Z5753 u106 106),Z2062,Z2062⟩,⟨(R u117 Z2787 117),Z6739,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3868,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1393 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2266,Z5854,Z2266,Z2266⟩,⟨(R u121 Z2938 121),Z6921,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3208 u110 110),Z7333,(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R (R Z4466 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1734,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨Z2507,Z6256,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3469,Z7643,Z270⟩,⟨Z1117,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨(R u46 Z1933 46),(R (R Z5652 u32 32) u96 96),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2707,(R Z6530 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3725,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4891 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z5769 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2835 117),Z6774,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 Z668 46),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1447,Z5303,Z1447,Z1447⟩,⟨(R u46 Z2300 46),Z5974,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u57 Z2954 57),(R Z7015 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3296,Z7400,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4558 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,(R (R Z5604 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2602,Z6322,Z2602,Z2602⟩⟩,⟨⟨Z330,Z3530,(R Z7687 u64 64),Z330⟩,⟨Z1146,(R Z4842 u78 78),Z1146,Z1146⟩,⟨Z1977,Z5680,Z1977,Z1977⟩,⟨(R u117 Z2737 117),Z6622,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3778,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1317,(R (R Z5116 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2160,Z5793,Z2160,Z2160⟩,⟨Z2893,Z6809,Z2893,Z2893⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4140 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1498,Z5352,Z1498,Z1498⟩,⟨(R u46 Z2358 46),Z6046,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 Z3026 121),Z7066,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3341,Z7448,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4644,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,Z6394,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z371 68),Z3591,Z7797,(R u68 Z371 68)⟩,⟨Z1180,(R (R Z4859 u78 78) u106 106),Z1180,Z1180⟩,⟨(R u111 Z2021 111),Z5707,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2754 53),(R Z6710 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3827,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1368 91),Z5162,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2228 111),Z5819,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2914 57),Z6851,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4308,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1544,Z5392,Z1544,Z1544⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6118,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3087,Z7107,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3123 53) 57),Z7200,(R u65 Z21 65)⟩,⟨Z897,(R (R Z4448 u32 32) u96 96),Z897,Z897⟩,⟨(R u1 Z1668 1),(R (R Z5516 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6210,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3417,(R Z7545 u64 64),(R u65 Z218 65)⟩,⟨Z1100,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2684,Z6466,Z2684,Z2684⟩⟩,⟨⟨Z436,Z3686,Z436,Z436⟩,⟨(R Z1230 u96 96),(R Z4879 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2067,(R Z5757 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2807 53),Z6743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u46 Z656 46),Z3876,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5268 u106 106),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2275,Z5864,Z2275,Z2275⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3233 u64 64),Z7343,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z954 91),Z4482,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1739,(R (R Z5592 u32 32) u96 96),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6274,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3475,Z7647,(R Z279 u78 78)⟩,⟨Z1121,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1121,Z1121⟩,⟨(R u46 Z1942 46),Z5661,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2714,Z6544,Z2714,Z2714⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3732,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1288,(R Z4896 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z5774 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6782,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4008 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1470,(R (R Z5340 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 Z2334 111),Z5990,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u121 Z2974 121),(R Z7030 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3304,Z7424,(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R Z4567 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1808,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1808,Z1808⟩,⟨Z2608,(R Z6346 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u4 Z340 4),Z3546,(R Z7722 u64 64),(R u4 Z340 4)⟩,⟨Z1160,(R Z4846 u78 78),Z1160,Z1160⟩,⟨(R Z2002 u47 47),Z5686,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2741 117),Z6634,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3789,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R (R Z5120 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2210 u47 47),Z5797,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2899,Z6821,Z2899,Z2899⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4202 u32 32) u96 96),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1506,Z5371,Z1506,Z1506⟩,⟨(R u46 Z2362 46),Z6062,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 Z3036 121),Z7072,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3355,Z7466,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z4658,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,Z6406,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z378 68),Z3611,(R Z7836 u64 64),(R u68 Z378 68)⟩,⟨Z1186,(R (R Z4863 u78 78) u106 106),Z1186,Z1186⟩,⟨Z2033,(R Z5716 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2758 53),Z6715,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z605,Z3833,Z605,Z605⟩,⟨(R u91 Z1374 91),Z5192,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2235,Z5828,Z2235,Z2235⟩,⟨(R u57 Z2920 57),(R Z6862 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z811,Z4377,Z811,Z811⟩,⟨(R (R Z1550 u78 78) u96 96),Z5399,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2438 111),Z6138,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3092,Z7122,Z3092,Z3092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3097,(R Z7136 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6166 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3375,Z7501,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3635,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R Z4868 u78 78),Z1205,Z1205⟩,⟨Z2052,Z5731,Z2052,Z2052⟩,⟨(R u117 Z2780 117),Z6731,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3854,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1384 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u121 Z2931 121),Z6886,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3158,(R Z7292 u64 64),(R u65 Z26 65)⟩,⟨Z913,(R (R Z4456 u32 32) u96 96),Z913,Z913⟩,⟨(R u65 Z1700 65),Z5525,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),Z6234,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z248,Z3425,Z7586,Z248⟩,⟨Z1107,(R Z4795 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1913 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2693,(R Z6492 u64 64),Z2693,Z2693⟩⟩,⟨⟨Z464,Z3696,Z464,Z464⟩,⟨Z1235,(R Z4884 u78 78),Z1235,Z1235⟩,⟨Z2073,(R Z5762 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2818 53),Z6755,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u46 Z661 46),Z3883,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u91 Z1423 91),(R Z5275 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2289 u106 106),Z5871,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2947 57),Z6972,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3246,Z7364,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4510,Z970,Z970⟩,⟨(R Z1762 u106 106),(R (R Z5597 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6298,Z2581,Z2581⟩⟩,⟨⟨(R Z303 u15 15),Z3495,(R Z7666 u64 64),(R Z303 u15 15)⟩,⟨Z1126,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1969,(R Z5667 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2724 53),(R Z6566 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3741,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1304,(R Z4903 u78 78),Z1304,Z1304⟩,⟨(R u121 Z2128 121),(R Z5780 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2871,Z6787,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z736 79),(R Z4023 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1478,(R (R Z5345 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u46 Z2351 46),Z6022,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z2999,Z7053,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3314 u96 96),Z7429,(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),Z4598,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1817,Z1817⟩,⟨Z2622,Z6362,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z351 4),Z3568,Z7749,(R u4 Z351 4)⟩,⟨Z1167,(R Z4851 u78 78),Z1167,Z1167⟩,⟨(R u111 Z2008 111),Z5693,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2747 117),Z6666,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3801,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1334,(R (R Z5125 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u111 Z2220 111),Z5805,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2905,Z6833,Z2905,Z2905⟩⟩,⟨⟨(R u79 Z752 79),Z4258,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1517,(R Z5379 u106 106),Z1517,Z1517⟩,⟨(R u46 Z2367 46),Z6094,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3101,(R Z7166 u64 64),(R u1 Z13 1)⟩,⟨Z879,(R (R Z4434 u32 32) u96 96),Z879,Z879⟩,⟨Z1594,(R (R Z5509 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6178,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3384,Z7516,(R u1 Z180 1)⟩,⟨Z1076,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R (R Z5633 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2670,(R Z6446 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z421 65),Z3644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1209,(R Z4872 u78 78),Z1209,Z1209⟩,⟨Z2058,Z5740,Z2058,Z2058⟩,⟨(R u117 Z2784 117),Z6736,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3861,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 Z1390 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2258,Z5845,Z2258,Z2258⟩,⟨(R u121 Z2935 121),Z6911,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3205 u110 110),Z7302,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4462 u32 32) u96 96),Z917,Z917⟩,⟨Z1724,Z5570,Z1724,Z1724⟩,⟨Z2499,Z6246,Z2499,Z2499⟩⟩,⟨⟨Z254,Z3441,Z7633,Z254⟩,⟨Z1114,(R Z4819 u78 78),Z1114,Z1114⟩,⟨Z1924,(R (R Z5649 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2699,Z6510,Z2699,Z2699⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3719,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R Z4888 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,(R Z5766 u106 106),Z2079,Z2079⟩,⟨(R u53 Z2822 53),Z6769,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u46 Z665 46),(R Z3987 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1435,Z5293,Z1435,Z1435⟩,⟨Z2293,Z5962,Z2293,Z2293⟩,⟨(R u57 Z2951 57),Z6996,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3292,(R Z7391 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4534,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1770,(R (R Z5601 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2599,Z6312,Z2599,Z2599⟩⟩,⟨⟨(R u79 Z316 79),Z3503,Z7676,(R u79 Z316 79)⟩,⟨Z1134,(R (R Z4839 u78 78) u106 106),Z1134,Z1134⟩,⟨(R Z1974 u110 110),Z5672,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2732 53),Z6602,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z546,Z3763,Z546,Z546⟩,⟨Z1314,(R (R Z5102 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u46 Z2149 46),(R Z5786 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z2883 u64 64),Z6794,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4040 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1495,(R (R Z5349 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2355 46),Z6034,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u57 Z3010 57),Z7060,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3327,Z7439,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z4626,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),(R (R Z5617 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,Z6374,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3585,(R Z7762 u64 64),(R u68 Z365 68)⟩,⟨Z1177,(R Z4855 u78 78),Z1177,Z1177⟩,⟨Z2013,Z5699,Z2013,Z2013⟩,⟨(R u117 Z2751 117),(R Z6685 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3809,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1338,(R Z5149 u106 106),Z1338,Z1338⟩,⟨Z2224,Z5816,Z2224,Z2224⟩,⟨Z2909,(R Z6847 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4291,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1531,Z5387,Z1531,Z1531⟩,⟨(R u111 Z2430 111),Z6106,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3075 u64 64),Z7087,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 (R u53 Z3110 53) 57),Z7191,(R u1 Z17 1)⟩,⟨Z888,(R (R Z4443 u32 32) u96 96),Z888,Z888⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5513 u32 32) u96 96),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u46 Z2467 46),Z6194,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3412,Z7534,(R u65 Z207 65)⟩,⟨Z1090,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R (R Z5637 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,Z6456,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z428 65),Z3651,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1221,(R Z4876 u78 78),Z1221,Z1221⟩,⟨Z2064,(R Z5754 u106 106),Z2064,Z2064⟩,⟨(R u117 Z2788 117),Z6740,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z653,Z3873,Z653,Z653⟩,⟨Z1394,Z5254,Z1394,Z1394⟩,⟨Z2267,Z5855,Z2267,Z2267⟩,⟨(R u121 Z2939 121),Z6927,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3209 u110 110),Z7334,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z4467 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1735,(R (R Z5589 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3470,Z7644,(R Z275 u78 78)⟩,⟨Z1118,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨(R u46 Z1935 46),(R Z5653 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2709,(R Z6532 u64 64),Z2709,Z2709⟩⟩,⟨⟨Z493,Z3726,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4892 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R Z5770 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z6777,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z669,(R (R (R Z3999 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1450,Z5312,Z1450,Z1450⟩,⟨(R u46 Z2304 46),Z5978,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 Z2955 57),(R Z7021 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3298,Z7417,(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R Z4563 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,(R (R Z5605 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2604,Z6326,Z2604,Z2604⟩⟩,⟨⟨Z334,Z3531,Z7691,Z334⟩,⟨Z1151,(R Z4843 u78 78),Z1151,Z1151⟩,⟨Z1984,Z5681,Z1984,Z1984⟩,⟨(R u117 Z2738 117),(R Z6626 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3780,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1319,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1319,Z1319⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨Z2895,Z6818,Z2895,Z2895⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4175,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1499,Z5355,Z1499,Z1499⟩,⟨(R u46 Z2359 46),Z6050,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3027 121),(R Z7067 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3351,Z7451,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),Z4650,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R (R Z5621 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R Z6398 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z372 68),Z3593,(R Z7807 u64 64),(R u68 Z372 68)⟩,⟨Z1181,(R (R Z4860 u78 78) u106 106),Z1181,Z1181⟩,⟨Z2026,(R Z5709 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2755 53),(R Z6712 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3828,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1369 91),Z5174,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2230,Z5821,Z2230,Z2230⟩,⟨(R u57 Z2917 57),(R Z6855 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4310,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5393,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2435 111),Z6122,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3088,Z7108,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3136 117) 121),Z7228,(R u65 Z22 65)⟩,⟨Z899,(R (R Z4450 u32 32) u96 96),Z899,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5517 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2485 111),Z6214,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3418,Z7567,(R u65 Z219 65)⟩,⟨Z1101,(R (R Z4789 u78 78) u106 106),Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2689,Z6470,Z2689,Z2689⟩⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨Z1231,(R Z4880 u78 78),Z1231,Z1231⟩,⟨Z2068,(R Z5758 u106 106),Z2068,Z2068⟩,⟨(R u53 Z2808 53),Z6746,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z657,Z3877,Z657,Z657⟩,⟨(R Z1418 u27 27),(R Z5269 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2276,Z5866,Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z6941,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3235 u47 47) u64 64),Z7344,(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,Z4486,Z956,Z956⟩,⟨Z1744,(R (R Z5593 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6286,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3488,Z7650,(R Z280 u78 78)⟩,⟨Z1122,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨Z1954,(R Z5663 u106 106),Z1954,Z1954⟩,⟨Z2715,Z6546,Z2715,Z2715⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3735,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1290,(R Z4898 u78 78),Z1290,Z1290⟩,⟨(R u121 Z2121 121),(R Z5775 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6783,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4011 u78 78) u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1471,(R (R Z5341 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 Z2336 111),Z5998,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u121 Z2976 121),(R Z7036 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3307,Z7425,(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z4572 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1813,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨Z2609,(R Z6348 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z341 4),Z3547,Z7736,(R u4 Z341 4)⟩,⟨Z1161,(R Z4847 u78 78),Z1161,Z1161⟩,⟨(R Z2003 u47 47),Z5687,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2742 117),Z6646,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3794,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R Z5121 u32 32) u96 96),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z5800,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2901,Z6824,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4203 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1507,(R Z5373 u106 106),Z1507,Z1507⟩,⟨(R u46 Z2363 46),Z6070,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7073,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3357,Z7477,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z4663,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R (R Z5625 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z6410,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z379 68),Z3613,(R Z7848 u64 64),(R u68 Z379 68)⟩,⟨Z1195,(R (R Z4864 u78 78) u106 106),Z1195,Z1195⟩,⟨Z2036,Z5719,Z2036,Z2036⟩,⟨(R u53 Z2759 53),Z6716,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z607,Z3835,Z607,Z607⟩,⟨(R u91 Z1375 91),(R (R Z5222 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,Z5830,Z2239,Z2239⟩,⟨(R u57 Z2922 57),Z6869,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5401,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2439 111),Z6142,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3093,Z7129,Z3093,Z3093⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40239 ok40239)
