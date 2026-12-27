import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s36235 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 990896381961420826) (lf 90117)) (node (lf 7046766631) (lf 15033171996) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 9371900848231422787630) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212121) (lf 6125039685380314759180) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 9597722763) (lf 3178809) (lf 7674674287159932289060) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 11543347244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845455) (lf 1144052855897833524) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803303) (lf 990873291411587086) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3490145) (lf 8191327247407931654200) (lf 14161240211)) (node (lf 101716973740181) (lf 126458065109076) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1080987063388209228) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194289) (lf 7010483405318030360596) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888236557) (lf 14362402902) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227823600260169882) (lf 138550008447020) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622493385) (lf 855780692867924016) (lf 123709622493385) (lf 123709622493385)) (node (lf 13872496543863466164280) (lf 990882088041611286) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597575) (lf 3326223) (lf 990883188224344096) (lf 1597575)) (node (lf 8560118009301034123428) (lf 98961147199516) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436416069) (lf 1135033561612337198) (lf 5436416069) (lf 5436416069)) (node (lf 15101272225) (lf 7969732107153134878732) (lf 15101272225) (lf 15101272225))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 7969822193439333613606) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 123156980039726) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 1035945568885194806) (lf 16174948553) (lf 16174948553)) (node (lf 811051) (lf 6125039686479826386958) (lf 811051) (lf 811051))) (node (node (lf 954862087250813060) (lf 3408241) (lf 990910677894496316) (lf 954862087250813060)) (node (lf 31339772796967) (lf 16913219674) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1135039061720694868) (lf 65426780905495) (lf 65426780905495)) (node (lf 811059) (lf 7010555462912068419604) (lf 811059) (lf 811059))) (node (node (lf 1297089471455658008) (lf 2064391) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 139100905971885) (lf 8855419034664868462636) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696388194831515674) (lf 120960775381080) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712016089) (lf 7674692293861860409366) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 122887) (lf 3178785) (lf 8191183119025716002848) (lf 122887)) (node (lf 12550758563) (lf 126450682920988) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1008905279020564532) (lf 1663051) (lf 1663051)) (node (lf 134155989450916) (lf 7010591487311040937996) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 2214731791) (lf 3457357) (lf 7231970450385677025328) (lf 2214731791)) (node (lf 132503030849709) (lf 622646) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 1144046255204073526) (lf 14698586323) (lf 14698586323)) (node (lf 1974509) (lf 7674692289463813898254) (lf 1974509) (lf 1974509))) (node (node (lf 5972893719) (lf 3473785) (lf 990910678565584966) (lf 5972893719)) (node (lf 66524279119913) (lf 17047715966) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976533143) (lf 8486511200076538052698) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 990896381558767636) (lf 7852433461) (lf 7852433461))) (node (node (lf 88253503491431971867082756) (lf 123151745204229) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819308705) (lf 810743595539005486) (lf 12819308705) (lf 12819308705)) (node (lf 139103322218715) (lf 6493920523659648335884) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980353213) (lf 6789122479731647971354) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1187975) (lf 3457325) (lf 990900780410650656) (lf 1187975)) (node (lf 95119232770189) (lf 138553095569436) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 1135024765921837108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1071984270166769830) (lf 8560172032700990390284) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 11879587985) (lf 3227993) (lf 990910677089189936) (lf 11879587985)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 9371954898024021098554) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958119) (lf 990874391325884436) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 16912523292) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 954857684640120876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769417) (lf 1144052859924365424) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800679) (lf 990876590483390486) (lf 8523800679) (lf 8523800679))) (node (node (lf 30239724199971) (lf 1035951068658057312) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624713411) (lf 9150422825756193669166) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 6936651388628737638412) (lf 15101321431) (lf 15101321431)) (node (lf 2089213) (lf 7010555466210603302938) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 990906277566218266) (lf 155655)) (node (lf 3825606697) (lf 2064412) (lf 3825606697) (lf 3825606697)) (node (lf 14430052551) (lf 1135024765519183918) (lf 14430052551) (lf 14430052551)) (node (lf 15101321433) (lf 7010483400919983849484) (lf 15101321433) (lf 15101321433))) (node (node (lf 10403045515) (lf 3309881) (lf 990895283120865316) (lf 10403045515)) (node (lf 26941189316623) (lf 126455380754476) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978771065159822) (lf 117653516156982) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175145129) (lf 6493929531958414721038) (lf 16175145129) (lf 16175145129))) (node (node (lf 46732801187861) (lf 3457383) (lf 7969849227131725791292) (lf 46732801187861)) (node (lf 103916265447573) (lf 139652204838996) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 1144050653250650188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 990879888884105236) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537051025421) (lf 15033491552) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 8265096202707324796972) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904298930377) (lf 936849884207251512) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130793) (lf 7305658333195195957270) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335443) (lf 3277077) (lf 7010555469509138186272) (lf 1335443)) (node (lf 3959791659) (lf 1035926877187244060) (lf 3959791659) (lf 3959791659)) (node (lf 7047094345) (lf 1144052855495180334) (lf 7047094345) (lf 7047094345)) (node (lf 811075) (lf 7010510422517748121612) (lf 811075) (lf 811075))) (node (node (lf 774698310208405636) (lf 3195205) (lf 990895283255083046) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 16912859182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353737) (lf 1008926169741606966) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941707) (lf 7010501416418004992014) (lf 1941707) (lf 1941707))) (node (node (lf 84023517546404981246148614) (lf 3506545) (lf 990899682912272446) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 136354475212896) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 8855419057754612645974) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 6936804515414115024916) (lf 2056437) (lf 2056437))) (node (node (lf 123156108083344) (lf 1008900880973791237) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 8486511174787770613804) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350171) (lf 6051171644292049518604) (lf 122610379350171) (lf 122610379350171)) (node (lf 9187586568371679461560) (lf 7674701301061115166742) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3326241) (lf 7969840204539308245024) (lf 1171591)) (node (lf 33538393350181) (lf 981901273039798300) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1144013269854945332) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 990893082486964236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3260753) (lf 990895283926171696) (lf 3288473613)) (node (lf 11879686313) (lf 15033172022) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 981886979388571706) (lf 14430134467) (lf 14430134467)) (node (lf 16980484269) (lf 7305793436785970806798) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 3416479) (lf 1044956073788506192) (lf 3825475609)) (node (lf 11511308765289750265880) (lf 8264925065921484406828) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8191327264458147414166) (lf 1135033564565127258) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 7969930269934786052116) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517145063587) (lf 139647037456438) (lf 99517145063587) (lf 99517145063587)) (node (lf 12685090977) (lf 8855247898978539700270) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232520916) (lf 7231790286609372577804) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14093884496544902529118) (lf 7674566195271317061658) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1253509) (lf 3178801) (lf 990910676015448096) (lf 1253509)) (node (lf 130304007577765) (lf 138553498271772) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989003) (lf 8855419039062914973748) (lf 14966989003) (lf 14966989003)) (node (lf 66528037642343) (lf 990910674673270796) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3359067) (lf 8560289146082511536176) (lf 1204243)) (node (lf 1482805) (lf 14227767372) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1144052856300486714) (lf 119311307530437) (lf 119311307530437)) (node (lf 1958063) (lf 6789095454835348815892) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707987) (lf 11543830572) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1080958476085542956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 138003474399246) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986667575) (lf 6493974572352735019030) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811120685952419553286) (lf 1144037459715145824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 981880382318805038) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 8191029985643268849676) (lf 17114587355) (lf 17114587355)) (node (lf 2072825) (lf 8191147086930162090010) (lf 2072825) (lf 2072825))))) (node (node (node (node (lf 548875) (lf 3195149) (lf 1044956070164627482) (lf 548875)) (node (lf 11879653543) (lf 837764092583575580) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9150566940944269787182) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709890961617) (lf 990879888347234316) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624369291) (lf 3473723) (lf 990910676283883556) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 131948912148534) (lf 62127843418185) (lf 62127843418185)) (node (lf 909421) (lf 7969669057857863204878) (lf 909421) (lf 909421))) (node (node (lf 99516071190675) (lf 3309929) (lf 7969876248729490063420) (lf 99516071190675)) (node (lf 103915996881045) (lf 131955757547606) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 9371909876321398472788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16174948529) (lf 6936714443421567451156) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537050976269) (lf 16107217008) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 9371900847131911159852) (lf 12685107373) (lf 12685107373)) (node (lf 9150593986187843240088) (lf 936852084841119804) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905775456441) (lf 990888685111476246) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 106501) (lf 3211543) (lf 990888685782564896) (lf 106501)) (node (lf 3154468875) (lf 5100716060) (lf 3154468875) (lf 3154468875)) (node (lf 14564270279) (lf 1035926877187260468) (lf 14564270279) (lf 14564270279)) (node (lf 15906709669) (lf 6789194529629104635916) (lf 15906709669) (lf 15906709669))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 7674728331454972461094) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 12080218164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 1144034160575987766) (lf 5839167571) (lf 5839167571)) (node (lf 1958059) (lf 6789194530728616263694) (lf 1958059) (lf 1958059))) (node (node (lf 83573018345606) (lf 3424627) (lf 999920076306759742) (lf 83573018345606)) (node (lf 93696104730989123407855638) (lf 136354877866086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 8855446079352376918102) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 990893083023835156) (lf 2023635) (lf 2023635))) (node (node (lf 11476967587) (lf 1080958476085460999) (lf 11476967587) (lf 11476967587)) (node (lf 1432213954964701230) (lf 1135033561478119468) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 122610245066907) (lf 7010402336126691033100) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 990899680227917846) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335877) (lf 3309861) (lf 7674701306558673305632) (lf 335877)) (node (lf 59926403915789) (lf 981902372551442460) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 8855392017465150701620) (lf 1663115) (lf 1663115)) (node (lf 131407277777095) (lf 7969840193544191967244) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436219409) (lf 3424597) (lf 8191210149419573297200) (lf 5436219409)) (node (lf 16174686353) (lf 2064438) (lf 16174686353) (lf 16174686353)) (node (lf 8043744303020015894674) (lf 8265096210403906191418) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210991) (lf 990906276760911886) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 3441023) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 1144052858447970394) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007253) (lf 999920073488187412) (lf 2007253) (lf 2007253))) (node (node (lf 12148056227) (lf 139647037456460) (lf 12148056227) (lf 12148056227)) (node (lf 12416589985) (lf 95662612332590) (lf 12416589985) (lf 12416589985)) (node (lf 1826911) (lf 8191020978444014092300) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 6936714446720102334490) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1384601) (lf 3309873) (lf 7010510435711887654948) (lf 1384601)) (node (lf 130304812884133) (lf 1144046255204073500) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 8855446060660679245876) (lf 14027382927) (lf 14027382927)) (node (lf 66528037642281) (lf 5903624714399380570126) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3490139) (lf 7674701319752812838968) (lf 10134659219)) (node (lf 64325255864341) (lf 15435874380) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 138552827101260) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129454063665) (lf 7674539170375017906196) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120409073868939) (lf 442373) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 1135009372221947948) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441764553) (lf 1130506870898262042) (lf 119311441764553) (lf 119311441764553)) (node (lf 17114783975) (lf 7231844335302459260950) (lf 17114783975) (lf 17114783975))) (node (node (lf 8486285992611741450374) (lf 11677319196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953868501719538221060) (lf 1116988373153185838) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 53332690018385) (lf 6789095450437302304780) (lf 53332690018385) (lf 53332690018385)) (node (lf 2040033) (lf 7010609509406131847194) (lf 2040033) (lf 2040033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 6789149504627947126816) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144008871808172060) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 8855446057362144362542) (lf 4899528773) (lf 4899528773)) (node (lf 123709890896033) (lf 7010501415318493364236) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 24740957921293) (lf 3309885) (lf 990888686185218086) (lf 24740957921293)) (node (lf 97318524477583) (lf 11677564974) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 1117009263874179126) (lf 62128917192721) (lf 62128917192721)) (node (lf 909411) (lf 6789095451536813932558) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3457387) (lf 8191246184813662093372) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 123159932829786) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 1135030265627541588) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 6936723450620822208532) (lf 974947) (lf 974947))) (node (node (lf 53328528777241) (lf 16643981319) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021037) (lf 1135024765384966188) (lf 139100906021037) (lf 139100906021037)) (node (lf 1794139) (lf 972881979761164350) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 7969822184643240591382) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1155205) (lf 3326231) (lf 7010591498306157215776) (lf 1155205)) (node (lf 11611234443) (lf 138550947823644) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1135009372758818868) (lf 15638012101) (lf 15638012101)) (node (lf 15906414757) (lf 7674638245168773726220) (lf 15906414757) (lf 15906414757))) (node (node (lf 11745222795) (lf 3342663) (lf 990893084902883376) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 1144037459110920246) (lf 5839151171) (lf 5839151171)) (node (lf 1126030764565676202) (lf 7674638246268285353998) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1253401) (lf 3375481) (lf 990900782826569796) (lf 1253401)) (node (lf 31339772813353) (lf 16913399920) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631495) (lf 9372026971011221946454) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 7969840197942238478356) (lf 1728691) (lf 1728691))) (node (node (lf 12013887651) (lf 98965106819124) (lf 12013887651) (lf 12013887651)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 5682263784414951669772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980549853) (lf 999920073622405142) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 335897) (lf 3326247) (lf 7305793446681575456800) (lf 335897)) (node (lf 90673421238057828838834188) (lf 1008926169741606940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 8043744285419708792884) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 7969849200743446724620) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940559) (lf 3408215) (lf 8560181059691454447664) (lf 14026940559)) (node (lf 3959857203) (lf 117660227125306) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8265123232001670463546) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 5903633724897170210836) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 229381) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 8855247897879028072492) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 9372063005305799114848) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 6125012669280108625942) (lf 8523817079) (lf 8523817079))) (node (node (lf 6641602578041397330052) (lf 1008926172224684122) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295642878112) (lf 1116988373153005614) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69825364451415) (lf 6051207673089068548108) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114587327) (lf 7969741122048971030554) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1138699) (lf 3424565) (lf 7674638258362913259556) (lf 1138699)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966939847) (lf 9371981916323250487348) (lf 14966939847) (lf 14966939847)) (node (lf 16175145191) (lf 6789068429939049660430) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403111059) (lf 3375457) (lf 7969930289725995352120) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 17046683724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1080983764853276748) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312604388730732592) (lf 6125039689778361270292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119859250946186) (lf 622597) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227824150620029098) (lf 981879282807177260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930391) (lf 138003474546720) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 990879889018322966) (lf 2039929) (lf 2039929))) (node (node (lf 1384489) (lf 622620) (lf 1384489) (lf 1384489)) (node (lf 14295834821) (lf 8265096203806836424750) (lf 14295834821) (lf 14295834821)) (node (lf 1585320401457315920) (lf 7674539165976971395084) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 990895282449776666) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 990899680496353306) (lf 155653)) (node (lf 3288670245) (lf 15435874332) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 8043744282121173909550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321437) (lf 6493974566855176880140) (lf 15101321437) (lf 15101321437))) (node (node (lf 10403029131) (lf 3211577) (lf 990893084097576996) (lf 10403029131)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 1071978771065159878) (lf 1008908577555300406) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132506789404841) (lf 5903633721598635327502) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 999920075904106552) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 131955623329876) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206549) (lf 138553498271820) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177961) (lf 7305631310497920057364) (lf 16175177961) (lf 16175177961))) (node (node (lf 33537319477275) (lf 14630838362) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 1144008871808434220) (lf 1548349) (lf 1548349)) (node (lf 136904298930389) (lf 972874283179769904) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872496543863466033208) (lf 6494001593950499291158) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3178773) (lf 8560036935707285307424) (lf 1204363)) (node (lf 1400875) (lf 963869282075574300) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 1135039059170557998) (lf 5973286981) (lf 5973286981)) (node (lf 15101206689) (lf 990882087370522636) (lf 15101206689) (lf 15101206689))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 8560118003799113007142) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 126455514972206) (lf 105015105904783) (lf 105015105904783)) (node (lf 16175079633) (lf 1117010363385823286) (lf 16175079633) (lf 16175079633)) (node (lf 614443) (lf 6493974567954688507918) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 3441009) (lf 8191327249606954909756) (lf 1237015)) (node (lf 31339772796951) (lf 139652607492186) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151174) (lf 9372026969911710318676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987))) (node (node (lf 1297089471455625232) (lf 2064519) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1135011022429913260) (lf 9150566939844758159404) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825607806998102042) (lf 138004280344680) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712016057) (lf 7969840199041750106134) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 188423) (lf 3211553) (lf 8560118000500578123808) (lf 188423)) (node (lf 12550758539) (lf 136347495530524) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 1035926877187440692) (lf 5167996995) (lf 5167996995)) (node (lf 134156257886372) (lf 7231952416195958210572) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 3288473615) (lf 3490125) (lf 7305757426680649449520) (lf 3288473615)) (node (lf 11879702697) (lf 14227767350) (lf 11879702697) (lf 11879702697)) (node (lf 14295916739) (lf 138555109081142) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 990895281644470286) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797333) (lf 3506553) (lf 990910679236673616) (lf 2214797333)) (node (lf 66524279119897) (lf 6641611587432091074604) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653068439) (lf 8855446081551400173658) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980582645) (lf 8560145015501272629268) (lf 16980582645) (lf 16980582645))) (node (node (lf 10773096719422698307588) (lf 123151745204231) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564857) (lf 7896017207143898185774) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 6789068428839538032652) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 6936696432321592819738) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1253511) (lf 3506477) (lf 7969930276531855818784) (lf 1253511)) (node (lf 103915460059277) (lf 1144034160575987740) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124496039062568972) (lf 9371909858729212428340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1108013067185733798) (lf 990900779068473356) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14027071633) (lf 3277145) (lf 8191327243009885143088) (lf 14027071633)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 1135039059975864378) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16040911023) (lf 5903651739295679725588) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822190145161576596) (lf 16911663111) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 963864884029079596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769369) (lf 855760901658624012) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523800663) (lf 8559982887014198624278) (lf 8523800663) (lf 8523800663))) (node (node (lf 56628540203047) (lf 138553498271749) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 1135009372356165678) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 7010438364923710062604) (lf 17114603743) (lf 17114603743)) (node (lf 2089209) (lf 7674638252865355120666) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 8191291202118238208026) (lf 286727)) (node (lf 7046832169) (lf 17046683676) (lf 7046832169) (lf 7046832169)) (node (lf 127008023060679) (lf 8265123225404600696878) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 7305631306099873546252) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11476787339) (lf 3359035) (lf 990896382632509476) (lf 11476787339)) (node (lf 34637904994319) (lf 131952938975276) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065127054) (lf 119852807847990) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16712016073) (lf 6789077437138304417806) (lf 16712016073) (lf 16712016073))) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 990896384243122236) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 139654889193548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 8191075026037589147668) (lf 16175145169) (lf 16175145169))) (node (node (lf 18143888187405) (lf 15435874309) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 8486457131592242069548) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904298930329) (lf 120958627897400) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130777) (lf 7674593214670058078230) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597587) (lf 3293461) (lf 7305703374689027883040) (lf 1597587)) (node (lf 3020251147) (lf 1080962874132037660) (lf 3020251147) (lf 3020251147)) (node (lf 7047159881) (lf 837768490630168628) (lf 7047159881) (lf 7047159881)) (node (lf 811043) (lf 7969741114352389636108) (lf 811043) (lf 811043))) (node (node (lf 94567463469188) (lf 3260741) (lf 7674701309857208188966) (lf 94567463469188)) (node (lf 8781505959783715651750) (lf 139649654702126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353681) (lf 1035947767908483126) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941675) (lf 7305649321597894688782) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238889312262) (lf 3539313) (lf 8560181067388035842110) (lf 10256777044238889312262)) (node (lf 30239992635415) (lf 16913268832) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1135026967226826838) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 7010591491709087449108) (lf 2007251) (lf 2007251))) (node (node (lf 1335331) (lf 1008900880973791239) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 8855446056262632734764) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733439131) (lf 6124958620587021942796) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 7969849206241004863510) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3195173) (lf 990895282852429856) (lf 1237127)) (node (lf 26941055082509) (lf 1080980466318344220) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 7896161325630509187124) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563847118798886) (lf 8191183108030599725068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3342673) (lf 8191201142220318539824) (lf 5435957261)) (node (lf 11879686289) (lf 15435874358) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1008908577555447866) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 8560172033800502018062) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 3359103) (lf 999920078051590232) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1135002775152082988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 9371981937213971415130) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072821) (lf 990906277163565076) (lf 2072821) (lf 2072821))) (node (node (lf 11342749859) (lf 119855827861580) (lf 11342749859) (lf 11342749859)) (node (lf 1548473) (lf 1135006073821233198) (lf 1548473) (lf 1548473)) (node (lf 138553499295962) (lf 7674512144379207122956) (lf 138553499295962) (lf 138553499295962)) (node (lf 14093884496544902529086) (lf 7969714100451206758426) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3211569) (lf 999920074293493792) (lf 1253521)) (node (lf 103915728511117) (lf 1144037459110920220) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415695) (lf 9150566944242804670516) (lf 14027415695) (lf 14027415695)) (node (lf 66527500755017) (lf 999920072951316492) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1543675923) (lf 3391835) (lf 7010609525898806263864) (lf 1543675923)) (node (lf 33538930286629) (lf 14362001484) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311307530389) (lf 1035944469373550668) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 6936669407425293664276) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 11677319173) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 1144008871808253996) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048137830297584074776) (lf 828743701940862996) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114800375) (lf 6789122477532624715798) (lf 17114800375) (lf 17114800375))) (node (node (lf 127005338443943) (lf 1144046255808168048) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 1008901980485681198) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 5903651734897633214476) (lf 17114587351) (lf 17114587351)) (node (lf 2072817) (lf 6936804518712649908250) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 8560289133987883630618) (lf 286739)) (node (lf 12416524455) (lf 1008900880973791260) (lf 12416524455) (lf 12416524455)) (node (lf 15503909063) (lf 1135026964542472238) (lf 15503909063) (lf 15503909063)) (node (lf 15101305049) (lf 8191075021639542636556) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 1044956070835716132) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 98967723868206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 136347495530550) (lf 62128917192781) (lf 62128917192781)) (node (lf 893027) (lf 990874390923231246) (lf 893027) (lf 893027))) (node (node (lf 117108257235091) (lf 3359083) (lf 990899682778054716) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 136353804124246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 8855419056655101018196) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 7010501419716539875348) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10478020867438799962124) (lf 16107044871) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 8043744281021662281772) (lf 16980091067) (lf 16980091067)) (node (lf 9150562459341049888920) (lf 972880880249536572) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775325369) (lf 8191147084731138834454) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 172037) (lf 3227927) (lf 8191147090228696973344) (lf 172037)) (node (lf 11745468587) (lf 126450682740764) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 1144013269854765108) (lf 15638012103) (lf 15638012103)) (node (lf 16443580613) (lf 6936768482219049484300) (lf 16443580613) (lf 16443580613))) (node (node (lf 1215997189231337478) (lf 3227975) (lf 990906278371524646) (lf 1215997189231337478)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 1035951066443415606) (lf 6107603027) (lf 6107603027)) (node (lf 2056395) (lf 6936768483318561112078) (lf 2056395) (lf 2056395))) (node (node (lf 963853893275631750) (lf 3506547) (lf 1044956072580546622) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 16913317990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1135030265761759318) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 8191183112428646236180) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 1144008872412823596) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964668462) (lf 9371981911925203976236) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 122610245001371) (lf 7305550241306580729868) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 990900779739562006) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204817) (lf 3162407) (lf 7969849211738563002400) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1008923970718318620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504387) (lf 9150539922645040398388) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777063) (lf 990895281510252556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731956877) (lf 3473749) (lf 8560145030894435418160) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 17046683702) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1744981) (lf 9371900854828492554298) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 990910674807488526) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 3473791) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 7896017206044386557996) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 1044956069761974292) (lf 2007221) (lf 2007221))) (node (node (lf 11611218085) (lf 1008923970718318597) (lf 11611218085) (lf 11611218085)) (node (lf 1515697) (lf 963865983540707374) (lf 1515697) (lf 1515697)) (node (lf 53332690034775) (lf 8559955859918876213260) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114783967) (lf 990882088310046746) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1646745) (lf 3326257) (lf 8560036937906308562980) (lf 1646745)) (node (lf 130303739076749) (lf 138555109081116) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845521) (lf 1135030263480057908) (lf 16040845521) (lf 16040845521)) (node (lf 13282160193960348811304) (lf 6051198666989325418510) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403094675) (lf 3539291) (lf 7969849224932702535736) (lf 10403094675)) (node (lf 33538661720085) (lf 16107044940) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510599237829) (lf 1144031961552699468) (lf 121510599237829) (lf 121510599237829)) (node (lf 13577312605488510992464) (lf 7969687075554907602964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102264984453258) (lf 442375) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043093) (lf 855768598240018458) (lf 136903762043093) (lf 136903762043093)) (node (lf 17114783959) (lf 7305631311597431685142) (lf 17114783959) (lf 17114783959))) (node (node (lf 1035920284480454790) (lf 12080021532) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953868503918762827780) (lf 138550142664750) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 53332690018337) (lf 6936669403027247153164) (lf 53332690018337) (lf 53332690018337)) (node (lf 1974497) (lf 7231970438291049119770) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 6936723457217891975200) (lf 1204357)) (node (lf 15637749925) (lf 1008901980485435420) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 1135030263077404718) (lf 5436416071) (lf 5436416071)) (node (lf 15101304993) (lf 7231862344203410636812) (lf 15101304993) (lf 15101304993))) (node (node (lf 42333143965709) (lf 3162431) (lf 8560081975002093977638) (lf 42333143965709)) (node (lf 105015240155279) (lf 116559910174766) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 1144030862041055286) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 909387) (lf 6936669404126758780942) (lf 909387) (lf 909387))) (node (node (lf 954846693886673028) (lf 3539307) (lf 7969930291925018607676) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 126458467762266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9371954912317672259668) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 7010510426915794632724) (lf 974931) (lf 974931))) (node (node (lf 53328528777233) (lf 16644104312) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844703002698) (lf 120959030550590) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905641238745) (lf 990893083158052886) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1220741) (lf 3162395) (lf 7674674284960909033504) (lf 1220741)) (node (lf 11745452195) (lf 117653516156956) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 9371783757939645825076) (lf 14564335817) (lf 14564335817)) (node (lf 134156258181316) (lf 7969786150348663422988) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 783705509597364358) (lf 3375437) (lf 8191183127821809025072) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 16912908340) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107586627) (lf 138553900974134) (lf 6107586627) (lf 6107586627)) (node (lf 7584194637) (lf 990888684574605326) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 3408249) (lf 7969930296323065118788) (lf 1677910037)) (node (lf 66524279136309) (lf 139654083887216) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976631447) (lf 1135043459901489238) (lf 122609976631447) (lf 122609976631447)) (node (lf 1126035163149123762) (lf 990895282047123476) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 801734203301724323) (lf 1008905279020367877) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 140200551866543) (lf 1144052855360962604) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224362949183415074970) (lf 5903624713299868942348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980549821) (lf 1044956069896192022) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 598041) (lf 3375405) (lf 7674728328156437577760) (lf 598041)) (node (lf 97318390292645) (lf 1035947767908483100) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 990896381021896716) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715085) (lf 3490135) (lf 7969930285327948841008) (lf 10805715085)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 9371927876426256826426) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1974511) (lf 6789077440436839301140) (lf 1974511) (lf 1974511))) (node (node (lf 14563877013) (lf 229383) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 1135006073687015468) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 1144052858850623584) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 6936669408524805292054) (lf 8121147495) (lf 8121147495))) (node (node (lf 1368103) (lf 1008926172358901850) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 138550142484526) (lf 4765294659) (lf 4765294659)) (node (lf 1576312652513886294) (lf 6124994649384040972300) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 9408965512754617893054) (lf 990883187821690906) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006739467) (lf 3506485) (lf 7969786163542802956324) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966939791) (lf 1135039059573211188) (lf 14966939791) (lf 14966939791)) (node (lf 16712016103) (lf 6936642382528994508814) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 3408225) (lf 990906279579484216) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 117661971955796) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307415701) (lf 1117012562409111628) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194345) (lf 6493974571253223391252) (lf 16175194345) (lf 16175194345))) (node (node (lf 981886983751221386) (lf 622599) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 1008900880974053420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 846773493613166640) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440164409) (lf 8191075027137100775446) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2751782949) (lf 14227767324) (lf 2751782949) (lf 2751782949)) (node (lf 954873085387358340) (lf 8855392014166615818286) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1585320401457315872) (lf 7969687071156861091852) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293443) (lf 8191201130125690634266) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3178761) (lf 990900780007997466) (lf 548869)) (node (lf 3825541157) (lf 16107044892) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504451858438) (lf 8265105211006091182126) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025212065) (lf 6789122472035066576908) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476770955) (lf 3227961) (lf 7674692301558441803812) (lf 11476770955)) (node (lf 26941189349415) (lf 117659287601196) (lf 26941189349415) (lf 26941189349415)) (node (lf 999913480043151502) (lf 1116994970222805046) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16712081641) (lf 6051207674188580175886) (lf 16712081641) (lf 16712081641))) (node (node (lf 1220629) (lf 3359079) (lf 1044956072177893432) (lf 1220629)) (node (lf 103915996995733) (lf 136353669906516) (lf 103915996995733) (lf 103915996995733)) (node (lf 134704470204565) (lf 1144037459110920268) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 7674566191972782178324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944730714125) (lf 15033171973) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504365) (lf 7896161321232462676012) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622493337) (lf 120958091026480) (lf 123709622493337) (lf 123709622493337)) (node (lf 13872496543862660726840) (lf 6936723451720333836310) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335435) (lf 3195157) (lf 6789194540624220913696) (lf 1335435)) (node (lf 3154485291) (lf 981883680853491740) (lf 3154485291) (lf 3154485291)) (node (lf 7047028805) (lf 9372026949020989390894) (lf 7047028805) (lf 7047028805)) (node (lf 8302034753247350751392) (lf 6789149493632830849036) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 774698310208405636) (lf 3424579) (lf 7010609516003201613862) (lf 774698310208405636)) (node (lf 105015105872015) (lf 131953073193006) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 138552827101238) (lf 15101206673) (lf 15101206673)) (node (lf 109412288176133264657432618) (lf 7674566188674247294990) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256632912558071889926) (lf 3457393) (lf 999920076172542012) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 126458870415456) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511405016791359471638) (lf 9372062998708729348180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111830139851395718072385586) (lf 990888684977258516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10625756950164750401552) (lf 17046741118) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564735) (lf 1135026964408254508) (lf 1564735) (lf 1564735)) (node (lf 122610379350227) (lf 5534662810227242549260) (lf 122610379350227) (lf 122610379350227)) (node (lf 16711884985) (lf 990895282181341206) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 319495) (lf 3244321) (lf 7010609512704666730528) (lf 319495)) (node (lf 6862972516324592599178) (lf 16912056348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 1080962874132234292) (lf 6107537483) (lf 6107537483)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3211601) (lf 7674692308155511570480) (lf 5435957263)) (node (lf 11879702673) (lf 14362001462) (lf 11879702673) (lf 11879702673)) (node (lf 14295916691) (lf 1144050653250650166) (lf 14295916691) (lf 14295916691)) (node (lf 2072813) (lf 990896381156114446) (lf 2072813) (lf 2072813))) (node (node (lf 3825410069) (lf 3187075) (lf 8560262142076933308496) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 783720896786710572) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1135030266030194778) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040053) (lf 990899680093700116) (lf 2040053) (lf 2040053))) (node (node (lf 10773132748219717271556) (lf 123154362794038) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564849) (lf 8043591159733843034158) (lf 1564849) (lf 1564849)) (node (lf 1135030266232520916) (lf 6936642381429482881036) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9335178535360133824700) (lf 7010483408616565243930) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384583) (lf 3522861) (lf 990906277968871456) (lf 1384583)) (node (lf 103915728511141) (lf 1035951066443415580) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531337228) (lf 8265123228703135580212) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1108016365720617126) (lf 7969930265536739541004) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027202705) (lf 3293529) (lf 999920075367235632) (lf 14027202705)) (node (lf 12550824083) (lf 16912957498) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 9372026955618059157562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089199) (lf 6125012668180596998164) (lf 2089199) (lf 2089199))) (node (node (lf 1269787) (lf 16912539676) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 981879282806997036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 120955675107340) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 6051252714582900473878) (lf 8523800631) (lf 8523800631))) (node (node (lf 88858040197222780681601030) (lf 138553498271751) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 9371783754641110941742) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 7969669056758351577100) (lf 14967070935) (lf 14967070935)) (node (lf 2089201) (lf 7969786158045244817434) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 990910675612794906) (lf 155659)) (node (lf 7046897705) (lf 810742494416699420) (lf 7046897705) (lf 7046897705)) (node (lf 14430036163) (lf 8486484154289517969454) (lf 14430036163) (lf 14430036163)) (node (lf 15101321425) (lf 7674566187574735667212) (lf 15101321425) (lf 15101321425))) (node (node (lf 13624270987) (lf 3391803) (lf 990899681167441956) (lf 13624270987)) (node (lf 34637770743847) (lf 136350985551916) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071978770662473870) (lf 123151745384502) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16712016041) (lf 6936651389728249266190) (lf 16712016041) (lf 16712016041))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 8191210156016643063868) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 9002984002601856041108) (lf 8855401042256591503444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175145137) (lf 8560009907512451268628) (lf 16175145137) (lf 16175145137))) (node (node (lf 33537319477269) (lf 15436144742) (lf 33537319477269) (lf 33537319477269)) (node (lf 1423171020843745308) (lf 9150539918246993887276) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 9150593986187843240136) (lf 138003474743352) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130745) (lf 990883187553255446) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597603) (lf 3326229) (lf 7674638256163890004000) (lf 1597603)) (node (lf 3154468899) (lf 138550545121308) (lf 3154468899) (lf 3154468899)) (node (lf 13490512069) (lf 981883680853508148) (lf 13490512069) (lf 13490512069)) (node (lf 16443613417) (lf 990883186882166796) (lf 16443613417) (lf 16443613417))) (node (node (lf 94567664820356) (lf 3342661) (lf 7969849215037097885734) (lf 94567664820356)) (node (lf 8781442908838841073806) (lf 12080037940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1080987069898621072) (lf 1080983764853276726) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056431) (lf 6936723447322287325198) (lf 2056431) (lf 2056431))) (node (node (lf 10256777044238822162438) (lf 3359091) (lf 990906279982137406) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 9371927891819419615318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 7674674278363839266836) (lf 2007219) (lf 2007219))) (node (node (lf 2617548835) (lf 1008900883591462956) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 1135030262943186988) (lf 69823216672815) (lf 69823216672815)) (node (lf 121510733373595) (lf 6493893502061884063756) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 990896381692985366) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3227941) (lf 8191201133424225517600) (lf 1368199)) (node (lf 33538393350157) (lf 138552692867100) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 8043735278220454035508) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 7010609501709550452748) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3375445) (lf 8560136023695180660784) (lf 3288604689)) (node (lf 16174686381) (lf 16107044918) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1080966172667117626) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 990900779202691086) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 3383707) (lf 1044956074325377112) (lf 5973155865)) (node (lf 12416622761) (lf 9371729710346070769708) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1135039062123348058) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549845) (lf 8191291198819703324692) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413499043) (lf 123154362794060) (lf 99517413499043) (lf 99517413499043)) (node (lf 1548465) (lf 9371756733043346669614) (lf 1548465) (lf 1548465)) (node (lf 138553297944788) (lf 7969660049559096819724) (lf 138553297944788) (lf 138553297944788)) (node (lf 14093884496544902398014) (lf 990879889286758426) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1384593) (lf 3244337) (lf 1044956070567280672) (lf 1384593)) (node (lf 130304007577741) (lf 138553900974108) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 1135026964945125428) (lf 14966988999) (lf 14966988999)) (node (lf 66527500754985) (lf 1044956069225103372) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812111379) (lf 3440987) (lf 7674692312553558081592) (lf 1812111379)) (node (lf 33538930286613) (lf 14630469708) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785989) (lf 1008923970718318668) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129856913457) (lf 7010456383720266088468) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10404368996933625331722) (lf 11678048302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 103916399648939) (lf 837764093791649836) (lf 103916399648939) (lf 103916399648939)) (node (lf 103972048137830297449857048) (lf 138003474448404) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130791) (lf 6936696430122569564182) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005338427555) (lf 1144050653854679160) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926090784102505085681668) (lf 1035923578652557358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144037465621479638) (lf 6125012663782550487052) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072801) (lf 7010591495007622332442) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 990882088712699936) (lf 548883)) (node (lf 15637749927) (lf 1080958476085461020) (lf 15637749927) (lf 15637749927)) (node (lf 8486466154191170060422) (lf 9371927869829187059758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 8560009903114404757516) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155085) (lf 3522875) (lf 6789194543922755797030) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 11677384750) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 139646433067062) (lf 62127843418129) (lf 62127843418129)) (node (lf 893003) (lf 5903651735997144842254) (lf 893003) (lf 893003))) (node (node (lf 117110136283283) (lf 3391851) (lf 8191237177614407335996) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 16913186902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 1135026967092609108) (lf 48934106587159) (lf 48934106587159)) (node (lf 958563) (lf 7674584206371291693076) (lf 958563) (lf 958563))) (node (node (lf 10478020865789331144716) (lf 16107233392) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399665325) (lf 8265105209906579554348) (lf 103916399665325) (lf 103916399665325)) (node (lf 9150593986187843141784) (lf 138003474776124) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114409) (lf 6936804516513626652694) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 303109) (lf 3277079) (lf 8560081971703559094304) (lf 303109)) (node (lf 11611234467) (lf 136347495350300) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 8264979113515059462196) (lf 14027399365) (lf 14027399365)) (node (lf 16443580581) (lf 7010555458514021908492) (lf 16443580581) (lf 16443580581))) (node (node (lf 96216999387275) (lf 3260743) (lf 990910676418101286) (lf 96216999387275)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933443) (lf 1080987063388209206) (lf 5704933443) (lf 5704933443)) (node (lf 2056363) (lf 7010555459613533536270) (lf 2056363) (lf 2056363))) (node (node (lf 117657945956486) (lf 3539315) (lf 7674737355146901635140) (lf 117657945956486)) (node (lf 93696104730988573316399126) (lf 139653412798566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 1135033564296691798) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 7010609506107596963860) (lf 2056403) (lf 2056403))) (node (node (lf 11476983971) (lf 95666571935790) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1135039059036340268) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 7674485122781442850828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 990906277297782806) (lf 2056411) (lf 2056411)))) (node (node (node (lf 335889) (lf 3227943) (lf 990896382364074016) (lf 335889)) (node (lf 90673421184014633310388236) (lf 138552827101212) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 1135023666410192948) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288199) (lf 8191201122429109239820) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715087) (lf 3490133) (lf 7305793455477668479024) (lf 10805715087)) (node (lf 1466419) (lf 12482871354) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 8855401027962940342330) (lf 48933972369429) (lf 48933972369429)) (node (lf 7449927727) (lf 999920073085534222) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 3506559) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 8043591158634331406380) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 9371981940512506298464) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 8560289130689348747284) (lf 16443416757) (lf 16443416757))) (node (node (lf 12148088997) (lf 138552827486294) (lf 12148088997) (lf 12148088997)) (node (lf 1515681) (lf 981880382318624814) (lf 1515681) (lf 1515681)) (node (lf 69825498701915) (lf 5682272791614206427148) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783935) (lf 6936723453919357091866) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1646761) (lf 3375413) (lf 6789194542823244169252) (lf 1646761)) (node (lf 130304812884109) (lf 1144050653250650140) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988943) (lf 9371954894725486215220) (lf 14966988943) (lf 14966988943)) (node (lf 13282196222757367775272) (lf 6124985643284297842702) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013707411) (lf 3318163) (lf 990896383974686776) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 16643981388) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007239381) (lf 1008926169741606988) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488510992432) (lf 990876590349172756) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119857170497674) (lf 1105974) (lf 119857170497674) (lf 119857170497674)) (node (lf 105015911211163) (lf 954857684640301100) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764505) (lf 120956614631450) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577781975) (lf 7674566193072293806102) (lf 16577781975) (lf 16577781975))) (node (node (lf 1035923583082487942) (lf 442396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 117111478853827) (lf 1144009971320061998) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332689952801) (lf 7010456379322219577356) (lf 53332689952801) (lf 53332689952801)) (node (lf 1144052860462170336) (lf 7674692296060883664922) (lf 1144052860462170336) (lf 1144052860462170336))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 7010510433512864399392) (lf 1138823)) (node (lf 15637815465) (lf 138550142418972) (lf 15637815465) (lf 15637815465)) (node (lf 5973286983) (lf 9371954891426951331886) (lf 5973286983) (lf 5973286983)) (node (lf 15101272273) (lf 7305649320498383061004) (lf 15101272273) (lf 15101272273))) (node (node (lf 42334217805837) (lf 3244351) (lf 6936804525309719674918) (lf 42334217805837)) (node (lf 131403519221903) (lf 117659421818926) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 981902372551442486) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 909355) (lf 7010456380421731205134) (lf 909355) (lf 909355))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 990906279847919676) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 131956025983066) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 9150621005030519259220) (lf 47834326425623) (lf 47834326425623)) (node (lf 974899) (lf 6789194534027151147028) (lf 974899) (lf 974899))) (node (node (lf 1297054836503805968) (lf 2064389) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 16980091061) (lf 8265123224305089069100) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844703002650) (lf 138003474792510) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905641238713) (lf 7010609507207108591638) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1351813) (lf 3391773) (lf 7969822190140798730272) (lf 1351813)) (node (lf 12550791339) (lf 119852807847964) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 963869282075770932) (lf 15638077641) (lf 15638077641)) (node (lf 134156258181284) (lf 990888684440387596) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 1187857) (lf 3391821) (lf 8560118009296671146032) (lf 1187857)) (node (lf 11216124826914660876304) (lf 139650057355316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586579) (lf 1144040757645852726) (lf 6107586579) (lf 6107586579)) (node (lf 7584194605) (lf 7305739393590442262542) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 3424633) (lf 8560226106682844512324) (lf 2214797335)) (node (lf 66524279136297) (lf 16913465464) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 9372062999808240975958) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 8191201126827155750932) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 1008905279020367879) (lf 1351717) (lf 1351717)) (node (lf 139650796044462) (lf 810743594062610478) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 6125039693076896153626) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 598057) (lf 3391789) (lf 7969876233336327274528) (lf 598057)) (node (lf 97318390292621) (lf 1080983764853276700) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 8855401024664405458996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1108016365787996358) (lf 7674728317161321299980) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11879456909) (lf 3178841) (lf 990906279042613296) (lf 11879456909)) (node (lf 12550840499) (lf 123157785346106) (lf 12550840499) (lf 12550840499)) (node (lf 12544182333624451366932) (lf 8855446063959214129210) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194287) (lf 6936651393026784149524) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 1105948) (lf 12416458905) (lf 12416458905)) (node (lf 33539064487963) (lf 9371756731943835041836) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526963769429) (lf 1135039062928654438) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 7010456384819777716246) (lf 8121147479) (lf 8121147479))) (node (node (lf 30239724216359) (lf 1080983766396960858) (lf 30239724216359) (lf 30239724216359)) (node (lf 97322144410151951708749891) (lf 1144009971319881774) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025195735) (lf 6493929530858903093260) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833145) (lf 6789194537325686030362) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1812045835) (lf 3424567) (lf 990888686051000356) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 11543167020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845511) (lf 9372026952319524274228) (lf 16040845511) (lf 16040845511)) (node (lf 15638257865) (lf 7010429358823966933006) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3440993) (lf 8191291218610912624696) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 119860995244116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704738771093) (lf 138553095569484) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 6789122476433113088020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981886983751221386) (lf 1105996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 1035922479140929580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 846773495223779376) (lf 136903762043081) (lf 136903762043081)) (node (lf 66527500640313) (lf 6125057705276382412822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288670247) (lf 14362001436) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 9150539919346505515054) (lf 1630279) (lf 1630279)) (node (lf 1585320401457250336) (lf 990876589812301836) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326211) (lf 8560136011600552755226) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 7969930273233320935450) (lf 90119)) (node (lf 7046766629) (lf 16643981340) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504384708614) (lf 9150548926545760272430) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025179345) (lf 6936696424625011425292) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 3277113) (lf 7969840206738331500580) (lf 13624254603)) (node (lf 34637904994343) (lf 123156845821996) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074081079438) (lf 138550947823670) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175145161) (lf 6124994650483552600078) (lf 16175145161) (lf 16175145161))) (node (node (lf 46731190542357) (lf 3424615) (lf 7674701321951836094524) (lf 46731190542357)) (node (lf 99517816152213) (lf 16913170516) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1117019159478976588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177937) (lf 7969714097152671875092) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537051025429) (lf 15033171975) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504349) (lf 8043735273822407524396) (lf 33539064504349) (lf 33539064504349)) (node (lf 136903762026697) (lf 138003474677808) (lf 136903762026697) (lf 136903762026697)) (node (lf 13872496542763149099064) (lf 7231871356900223533078) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3227925) (lf 6936768493214165762080) (lf 1597579)) (node (lf 3020251171) (lf 1008905279020367900) (lf 3020251171) (lf 3020251171)) (node (lf 5973352521) (lf 9372062977818008420398) (lf 5973352521) (lf 5973352521)) (node (lf 843875) (lf 6936723446222775697420) (lf 843875) (lf 843875))) (node (node (lf 79174300680324) (lf 3178821) (lf 7674692302657953431590) (lf 79174300680324)) (node (lf 131403384938639) (lf 136351119769646) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948497) (lf 1144031961552699446) (lf 16174948497) (lf 16174948497)) (node (lf 1958125) (lf 990879888481452046) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 1044956072446328892) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 131956428636256) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 8265123247394833252438) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 8191147083631627206676) (lf 2023669) (lf 2023669))) (node (node (lf 15100813457) (lf 17046757502) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148527) (lf 9371927868729675431980) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350219) (lf 5903597691702104670220) (lf 122610379350219) (lf 122610379350219)) (node (lf 136904835801273) (lf 8191201127926667378710) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 581639) (lf 3277089) (lf 7674692299359418548256) (lf 581639)) (node (lf 1417261) (lf 139646433067036) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1116991671688069172) (lf 5167996939) (lf 5167996939)) (node (lf 57731273252903) (lf 7969822179145682452492) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3244369) (lf 7969840213335401267248) (lf 2214731789)) (node (lf 16174686383) (lf 14630469686) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 139654889193526) (lf 14698602707) (lf 14698602707)) (node (lf 1941677) (lf 8560145012202737745934) (lf 1941677) (lf 1941677))) (node (node (lf 5972893717) (lf 3219847) (lf 999920077514719312) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 8043564137036567134252) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076798002144061571270) (lf 9150621008329054142554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114389) (lf 990900779605344276) (lf 16712114389) (lf 16712114389))) (node (node (lf 10773132750418941878276) (lf 16911876101) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564833) (lf 8264952088618760306734) (lf 1564833) (lf 1564833)) (node (lf 123160135155924) (lf 7010429357724455305228) (lf 123160135155924) (lf 123160135155924)) (node (lf 2089087) (lf 7305631313796454940698) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646727) (lf 3457327) (lf 8191291205416773091360) (lf 1646727)) (node (lf 97318390243469) (lf 1080987063388209180) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027415751) (lf 8486484157588052852788) (lf 14027415751) (lf 14027415751)) (node (lf 1908841) (lf 990906276626694156) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 3342681) (lf 1044956071641022512) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 139650460008506) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510599237843) (lf 9372062984415078187066) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114718383) (lf 6493947549655459119124) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738724379) (lf 139647037456412) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178115550791936065562) (lf 1008900880973873196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584173080) (lf 138003474382860) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 7986798647) (lf 6125039690877872898070) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811084653856798556166) (lf 138553498591328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 945866985711370435) (lf 954858784151928878) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202699612375) (lf 990874390789013516) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089185) (lf 990888685379911706) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 286731) (lf 3326217) (lf 999920073890840602) (lf 286731)) (node (lf 11342766245) (lf 94561624227868) (lf 11342766245) (lf 11342766245)) (node (lf 15503777987) (lf 8855419035764380090414) (lf 15503777987) (lf 15503777987)) (node (lf 15101321377) (lf 7969714092754625363980) (lf 15101321377) (lf 15101321377))) (node (node (lf 11476885643) (lf 3440955) (lf 990906278237306916) (lf 11476885643)) (node (lf 34637770711055) (lf 16912842796) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 126450682921014) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 7305586271203111387150) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83418980840614172431630340) (lf 3228009) (lf 7674728343549600366652) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 126458199326806) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 9150548947436481200212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506789224625) (lf 6493992585651732906004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 33537319477261) (lf 16107044869) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107381) (lf 1135023665873322028) (lf 12685107381) (lf 12685107381)) (node (lf 8265118743802991411352) (lf 936852083230507068) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 136905775456473) (lf 6936768487716607623190) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1144013269854748700) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 1008905279020384308) (lf 14027399367) (lf 14027399367)) (node (lf 15906709701) (lf 8560036924712169029644) (lf 15906709701) (lf 15906709701))) (node (node (lf 1215980696489771014) (lf 3162439) (lf 990896382766727206) (lf 1215980696489771014)) (node (lf 8781505959783715651726) (lf 102266661453876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 1117012562409111606) (lf 1728595) (lf 1728595)) (node (lf 1958091) (lf 990883187016384526) (lf 1958091) (lf 1958091))) (node (node (lf 118207768879251) (lf 3391859) (lf 990910678028714046) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 131956831289446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653084887) (lf 8486511197877514797142) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 7969822183543728963604) (lf 2056439) (lf 2056439))) (node (node (lf 11208532131) (lf 1080958476085460997) (lf 11208532131) (lf 11208532131)) (node (lf 1432179320012849198) (lf 9371954890327439704108) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610245066955) (lf 6936615359831718608908) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007675) (lf 8560145016600784257046) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3260709) (lf 8560136014899087638560) (lf 1630343)) (node (lf 33538124849165) (lf 1144030862041055260) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794251) (lf 8265096207105371308084) (lf 1794251) (lf 1794251)) (node (lf 135805726957799) (lf 7674692288364302270476) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5436088337) (lf 3391829) (lf 990896383437815856) (lf 5436088337)) (node (lf 16174686377) (lf 16643981366) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1144016568389828666) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 8560181040999756775438) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 3408255) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 810742496027377708) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 9372063002007264231514) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 990910675210141716) (lf 16980549813) (lf 16980549813))) (node (node (lf 11611185315) (lf 126450682920967) (lf 11611185315) (lf 11611185315)) (node (lf 1548449) (lf 837765192095285294) (lf 1548449) (lf 1548449)) (node (lf 138553499295956) (lf 990873291277369356) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544365527102) (lf 8560009910810986151962) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1646737) (lf 3260721) (lf 8560289137286418513952) (lf 1646737)) (node (lf 103915460010125) (lf 138554572144668) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730823) (lf 8486511179185817124916) (lf 16040730823) (lf 16040730823)) (node (lf 66528037642313) (lf 5534689832924518449166) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3473755) (lf 990895284463042616) (lf 1812127763)) (node (lf 31339638464533) (lf 15033172044) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 1080981565829988428) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856716849) (lf 7305604288900155785236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073868947) (lf 12080021511) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 8855274919476792344620) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509781) (lf 138003474464790) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130775) (lf 7010483406417541988374) (lf 16712130775) (lf 16712130775))) (node (node (lf 783718705347707014) (lf 11543085084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 11953832472922519257092) (lf 1080959575597350958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1843297) (lf 6493947545257412608012) (lf 1843297) (lf 1843297)) (node (lf 2040049) (lf 990893083426488346) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 6494001599448057430048) (lf 548899)) (node (lf 11879653541) (lf 138550008184860) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 8486511175887282241582) (lf 1646665) (lf 1646665)) (node (lf 15101305041) (lf 6936714439023520940044) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957888523) (lf 3277117) (lf 6936768496512700645414) (lf 24740957888523)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 1008922871206674486) (lf 62128917192777) (lf 62128917192777)) (node (lf 892971) (lf 6125012664882062114830) (lf 892971) (lf 892971))) (node (node (lf 117110136316053) (lf 3441003) (lf 7969885255928744820796) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 8855446078252865290324) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 6494001592850987663380) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 9150548925446248644652) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150593986187708924056) (lf 891817186468347966) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114393) (lf 7674674279463350894614) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 565253) (lf 3293463) (lf 6936804522011184791584) (lf 565253)) (node (lf 12550774955) (lf 139646432886812) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 8855274923874838855732) (lf 14564270277) (lf 14564270277)) (node (lf 15637979301) (lf 7231916387398939181068) (lf 15637979301) (lf 15637979301))) (node (node (lf 11745239183) (lf 3293511) (lf 6936804530807277813808) (lf 11745239183)) (node (lf 62125695688745) (lf 131953475846196) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 138553498271798) (lf 6107619411) (lf 6107619411)) (node (lf 1663147) (lf 7305703364793423233038) (lf 1663147) (lf 1663147))) (node (node (lf 117657878806662) (lf 3252619) (lf 7969885260326791331908) (lf 117657878806662)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1135039061854912598) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 7674692292762348781588) (lf 2056371) (lf 2056371))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675162) (lf 990869992742436876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056379) (lf 990910675344359446) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598033) (lf 3309863) (lf 8191210140623480274976) (lf 598033)) (node (lf 90673421238059478307651596) (lf 1144031961552699420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 9371900851529957670964) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805324288167) (lf 8560136003903971360780) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456911) (lf 3359063) (lf 8560172052492199690288) (lf 11879456911)) (node (lf 3691421747) (lf 116560715481146) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 9371909862027747311674) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735087) (lf 5682272796012252938260) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 3539327) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 8264952087519248678956) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882133) (lf 9372026976508780085344) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 12148121765) (lf 138552827502678) (lf 12148121765) (lf 12148121765)) (node (lf 1450145) (lf 1008901980485500974) (lf 1450145) (lf 1450145)) (node (lf 69825498701911) (lf 5903633720499123699724) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114718431) (lf 7010510430214329516058) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 7379454317793767374980) (lf 3391797) (lf 6936768495413189017636) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 139654889193500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 1135033562014990388) (lf 16040730767) (lf 16040730767)) (node (lf 13282196226605859799080) (lf 6493920524759159963662) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14161191059) (lf 3342687) (lf 990899682509619256) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 2064460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237781) (lf 1035947767908483148) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510795824) (lf 8559982885914686996500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119859250946194) (lf 12483354682) (lf 119859250946194) (lf 119859250946194)) (node (lf 102816351084699) (lf 963864884029259820) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509769) (lf 138003474497562) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050661371723990) (lf 7969714098252183502870) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1035923583015338118) (lf 12482723868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295802051) (lf 7896161322331974303790) (lf 14295802051) (lf 14295802051)) (node (lf 53332287299617) (lf 7305604284502109274124) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 7969840201240773361690) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 7674593220167616217120) (lf 1204359)) (node (lf 15637881001) (lf 98959670804508) (lf 15637881001) (lf 15637881001)) (node (lf 7047028807) (lf 8855473078959908634670) (lf 7047028807) (lf 7047028807)) (node (lf 123709622460577) (lf 7674584201973245181964) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 80999653353768227677749252) (lf 3309887) (lf 7674674288259443916838) (lf 80999653353768227677749252)) (node (lf 105015105904807) (lf 119858445107246) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206729) (lf 1008923970718318646) (lf 15101206729) (lf 15101206729)) (node (lf 811083) (lf 990876589946519566) (lf 811083) (lf 811083))) (node (node (lf 954862087049461892) (lf 3375473) (lf 8191291220809935880252) (lf 954862087049461892)) (node (lf 34638441930803) (lf 136354072559706) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232641372183) (lf 9371981933915436531796) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6936768486617095995412) (lf 811091) (lf 811091))) (node (node (lf 10625756950164750401552) (lf 2064517) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16980091053) (lf 8486484153190006341676) (lf 16980091053) (lf 16980091053)) (node (lf 12765696389844702937114) (lf 972891875365814352) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 136905641107641) (lf 7305757412386998288406) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1613957) (lf 3490077) (lf 990893083829141536) (lf 1613957)) (node (lf 11745452171) (lf 123151745384476) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 981883680853688372) (lf 15638143177) (lf 15638143177)) (node (lf 129757942939812) (lf 6936804511016068513804) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1140973581) (lf 3440973) (lf 7010609521500759752752) (lf 1140973581)) (node (lf 11879702701) (lf 12482723894) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 138554572144694) (lf 14430150867) (lf 14430150867)) (node (lf 7315497005) (lf 7010609502809062080526) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 3449251) (lf 8560262135479863541828) (lf 3825410071)) (node (lf 66524279136281) (lf 139654620758136) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068487) (lf 1144052858179534934) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131061) (lf 8560136008302017871892) (lf 8121131061) (lf 8121131061))) (node (node (lf 29140078338083) (lf 1008905281637974068) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564861) (lf 6862999539014284247086) (lf 1564861) (lf 1564861)) (node (lf 123709890978005) (lf 6124985642184786214924) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484285) (lf 6493974574551758274586) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 7674737335355692335136) (lf 79791760605869320014184452)) (node (lf 103915460059301) (lf 1117012562409111580) (lf 103915460059301) (lf 103915460059301)) (node (lf 12248998395249496195084) (lf 9150548929844295155764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1108016365787996326) (lf 7969876222341210996748) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 14026940557) (lf 3211609) (lf 8191291214212866113584) (lf 14026940557)) (node (lf 12148170915) (lf 126456320278586) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 1135030263882711098) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114718439) (lf 7010438369321756573716) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 16911663109) (lf 14563942553) (lf 14563942553)) (node (lf 33539064422427) (lf 94563100704812) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 1144052859253276774) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 7969687076654419230742) (lf 8121147447) (lf 8121147447))) (node (node (lf 56628540153895) (lf 1035951066443415559) (lf 56628540153895) (lf 56628540153895)) (node (lf 13356277955) (lf 8264979110216524578862) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 6789077436038792790028) (lf 15101321435) (lf 15101321435)) (node (lf 17114833137) (lf 6936768489915630878746) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1812062219) (lf 3522871) (lf 7010591500505180471332) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 102266124582956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 9372062981116543303732) (lf 14966907023) (lf 14966907023)) (node (lf 15638257833) (lf 7305577264003856629774) (lf 15638257833) (lf 15638257833))) (node (node (lf 12013756563) (lf 3473761) (lf 990910677626060856) (lf 12013756563)) (node (lf 101716973740197) (lf 123159530176596) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1035951066443415628) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194321) (lf 6936696429023057936404) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143888236565) (lf 14228185172) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224218816401005428890) (lf 1116987273641558060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 1130506872374657072) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 7010501420816051503126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825541159) (lf 14630469660) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 1135023666007539758) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1585320401054597152) (lf 8559982881516640485388) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 7969849208440028119066) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p36235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc00c52a58176022c04686b8a54716a40bb52a19bae3b640c28f56a53f090c120873b253b1324265802ea537425c85b83291f1d4a66024804d05594a5e59585d5164135463d687ab1aa11a063b786db0d0248e294ac04f0a914a4e36b86d31841498e013845124c54a4625f850c8b17396c7a0818b20a916262c4858aa51f05fc0c58dfc9d2b1d1c260873a9ce33a546d381851ce11b5631386d50ece078c325488b859a0a02401c8031115218649388609f7b3efc77d81851c0538067de8e01030a3be2946c4b70bb21672945c5d90f914a269438e07030a3f0a943c17f031637ca942c5290e754a0e173873aa5031ebc11783a706c1463e8c78724a4df49bc02f48178db2197a057c041128a205c057527f808202ba93ec6d30c91232624e81a3119224744234809926e202402f527b9196067c4508848a49f1274927805ea4f3054c03b527791ba20be4a2882e8b17162c03b5275865624be4a4892f0e4949ce0cf925ba4b620ca938c8df104b251c412526f9022201a936c845034949ae43888f5103d49a60758126a4cf0aec1a49265910a21b2931c415091912ae255807697b7321c5ed8cc6a4c3254443ec93f10f924c649f89310e4921de4a48876a4bf210492ec945102d2386470925b926e211292cc7610da6122424385d107fa1f448f68648a4af0e9c6634811928e204292ac3a917b70eac5ed525381c601da928c3e909b50c7602f831d11c5493e4048937118d213649b884c82f3036403b417782f2008c0bb524d85a20b3c03b524b8582492636e82ae8a23080c0e045098a121cac28852478b761ae426784cd047208d4017524587ca0f7c2835243912a228c47952418f5e0ea4480514f8982453a8aec6cf0bb21d8c8ae51958f5e059c8ca523f9146225291ec2bf055548ee15f82ae9213249c48451db8d4a476c44851d98f5e0ea48ec52398826197291bc4b70ba6166a8f7c7b707761b9c35c85b308aa114c1c082e323dd48d622786b8a4671ba435c5231892617f2917c43900ed45563db915306fe455417182e523f120ee4a2883aa45b211c915c31d00bd454e3db86b70482090c8a95229908a221649b8884911323d444448039006216a913c6cf0f91246648c86a4a44b1b0c911c44f240947d63db873905c60b948fa85bca4431334017521f8f6e16dc39c8380a43b1edc11e83b506f9486e11e86b8a4331edc11e83bb0dce1f6c3998380a42f1cb439c850aa42b1edc11e83bb0dce0de439987daa427154c28548e9929a23a28c0c7b702e211548c092108f9f1eac3e752118f6e090c0b8837ea41f01bc03981a8a41b1b6c8d949018eca1f32400c8011201202e02f880b0695482e07c8136a4131b3c3b287c88b231d34285458d8b1a01cc2c8520789861314017454f8f6e0edc3ed45498a9e1cc42a447cb8dae1eac3b283ad0f95481636d86b8a4071144226802ea4031eac3b086d30f951936313864ca3ff1b8420987750cc947f610a820f0c7945768ae87c89227200c48986a4a3f71cb48ad83d1042a18f2478c80111e123ae4a488eaa3f311548fa51f7812205bc8fac453005d47ce3e487ff8ffe23aa8f8c02b02e90e661cc86c904f147be172802ea3db241c4a848c1924e23028f5c94b123d47a636791e78f561f2a8f2c74b0d8a18f28f1c23d055d478636391b2920f24fc48351df844a0ad414851dd8d621ab41c98378922b245435251db924e24628ecc2db06c1475e11782db06d147560aa8130a3a71a9c8e847c98f561f228e8c74b0c79219e4938866a39f07bc37181f2a39b01340f786e307a1472e1a4805f1017221c18ec91d10150c4e189872d063906860a180ed021606848e4c825128e210a8e3c4c70b6d4716063819ca38703dc07a873aa3830b741bc51bf80761d1c3a48120a37b1ccc39c8546a377149c297873aa06b46ec812820d206946ee104820b208546e601d815900ed46de32c8433234d417e3a98316a0b3416420d841920b5416682f842120b146d60da8244a3671edc11b86b8815300e413980a8a34f01348d351b181e604628d7c209068946b60b9817506ea46ae2d986b8a35303cc0ac8118a34f07cc01684148a7314fc29c873aa34b1c2c25651a3809e10cc03b51a18072466a8cfc4c102e946763d987710e75466e079830b0231029601c80a49097251c42543d1841e466a1e4c3c107a20f2485f519b809a06bc0f95199809a08440fa51978022001c000805f07fe2014457c945115d46561b387230b41464e1a9835500ed464621e8076a31f24c449f888ea31b13042df916f8f6a177c8b7518b80d6163a8c4c6e90919461e4a6888aa30b1eac16d876506d245ac3e55183a2e617e23ffc7ff129d460639c85bca2a345442de517f881a00ba8bec7b7046e0e441be488d8f56223444987ff1002253c47887c90d36167a8b3c6bf22cd45ee364839f04f945e616e831aa2ef20cc49b881aa2c31ed48b0517586a20c5a8b9c94b11f145c63da84c70bca45be22785b4a2db1ed426385e5089e16f28b5c94f22d325244465167813a09628b2c4390d1d458e3d587cd129e1ffc47584450d7e457c38f859aa2c3113c26385bca2bf1eac36b82250f964576352894f122b252448a515b85c607ca8acc7ad0966166a4a5c94d1295455e3a687c4a2ab16ec39c837ea2a716ec8a8c4cd099e00ba8a7c5c30b69) (ReplayFast.packedGroup 6 0xab29c0c1e31aa54dfe2aa81090962137a9bec0db01594dee4128830a6f31b8435c5377810605d29bac08902e94dce06980aca6e3042417c536f902a20a29b6c4790a994dae11e8380a6d3111423153678eb21f32268c10109a2009c0ba536591fa17ea94fd29f06f14d8e07c8132a6c306f41f48642a6bf1d5439d535d8eca2b329adc06b023548e6370877524714d6616b893091330e4497b47fb91321fea9abc23304f94d5611982aea6a71d4c39d535184661ae29a7c6e707761f6a9a6c1d706354d2e29c8486a6930dbc39d53478ffe167a9a2d2030d714ace3a992b2a6871dd439d53418ea618ea99fc74525c54cf634f859aa6771b943ed52ff8dce4bfa60fc6d7183d4cae1da932aa673155c26d5337829e04c299ac1d70c794cce8f686d48ecf189c3b38930a6630b741bd532f84860df2996c6670cbd4cae11e92eaa65304dc90580fb06f548b6916819ca64f202440d51758e9245d2992c62b0fed4c8e35b827ca6430b6c1b1531f82aa04d298ecc7b070e338a98dc21303e94c66036807103514c5e333863ca62b31ec1c58bb4a62705740d4806d06ad4c461ba86b8a61f1d44285530d897e142a982c4c126094c2e03584aca6130b7418b53078dd20f341555305889e16d2981c2710d714c060a88130a5ff0ee43ed52fd83ae4bee3638642a5f301ac2cb52f7846e0de297ac2dd0e754bce47889550f994bc611b92eaa5df09041219206a5db073413c52e38eda4b8a975c38f23810f8e1f183faa5d30ed495d52e79146231a972c94b0b361a6c3e452e38cf64b62970c8f10b394b6632e86630d4e1b8c8fe92d903dd4b7e2608506a5bb1b8c32e52db8366076296cc1af0c79236e46d88a4a5af1b7c3b88431087e197205ac23f016a0aba96ac21503dd15de0399161081215dc969d2590a914b46475859aa59f0fb4456805ea59b251c24352cb920624e2964c92f129d4aa636292a8a58f022405d52c582a604c2961c21f0d1d4b0615782b1047607ca95fc871100d4af60ac8118a57708f41bc52b985b20d8a95bd1c302314ad640388710575498e9319158a567075c18a52b1929e23ac8ac52af82524ab641787fca5571d4431d52a98e9618ea953c0f902e50b1616282c300ed2476222891ca54b13042da528d81c606a2943c52d0b2949f6222859aa4d30b2c1648076a4c7136c46888eca4b303e409852478e7a15743bf5237888a167a8fdc80710e20af28f7c55b0efd477e1178368a3af087434744858d5e12128cdc3df082946562798592a30b1fdc3fe515d8aae1dfa8acc44522b145463d592589d2b1ed4923494d847a47ba4a4c7ab22b9251e02492a4928b0074931493f888a46520d0c17f034124f63da9150926f0ea48c249358f6a3a52499c18d250d24b60219268924f189c93e488b8d86222a492c7ab251924763d692368a2300d4288491b809a47ea48cc6d123bd243e1d391d692031eac480490582b2466a1b2c7af06c9042e019810a8c93189c32441c3806a070a0e2c0350389070601a81c087df00dc1f743ed806e0fb21f8c03707e1028e01880a2813f00c404f40a180620282094c0430251049e0218126825b010c096412b808604aa092c0430249043e019810e8163010405840b3808202ca0f3c04503cd079602281e487e700dc1f941c7806a071a0f4c04503d10436019810c8803011c2004403808e100a1ffc04707fd101e0238406880b011c20247cd8f561f32325c6270c9521764a4885c907b252441e48bd929222f2467c949119d203e4a6880e9207253448248d7929a235a3fcc91d0ff122ae48e88aa909f24744274815923a2052437c91d10dd207648e881c916b247445a48b3926e243a42ac93710a920ce49b8832904f24dc41348a3926e22ca43fc8a310fd2196451886491b7240c46d48d592062352461c903118520fe481883e922f249c48c4911924e24921eec93f07b923de49f893c90f324fc43c48d1927e2342450c8a111ed22b645088ac91cf228447348cb9142232a45cc8a1117123d647a8910913f23d444f489991ea2262438c8f510e1215e47a885690a323d442848a9928e22a23fbc9450fed226e4a2889a90a725144294725926a1c92452c9330e49203e49687248d4b246c352480d922e1a921eec8a507b9017e407805e900f203402f4805900e017a3fec80500bd00663fe80188ff31fe400c47fb8ff6006244ac8951146255c3e843618f5e0d821b4c7af06d10d8e3d7836286cf1ebc1b347d18f561f422cfc7ad0b3d168e3d685a28b371eb42cd459d8f5a16722d0c7ad0b41475602591d4a49708cc92551cd841e47328e7c04d239d455e3d89156873308dc1cc520b8096482a8e3c7b5238d47063db91c0a35300ec8d451b7842a46da8d8c03b236102a606f80a8a34305648d041ef809a07ba0f8c04d03e107ce02681f283ef01340fb4415809e10523edc7b30fb507d602681f4a2b701348ad45b98f6a16e22dbc7b50b6d0e063db83808b7b1ed42de45b58f6a16d22ddc7b50b75453e3da914e815700e405540a78072029a08fc03b023d046e01d811a823300ec08c4133809604ca09bc04b026d04d602581348177012405d40ad807202b208ec03b023904c60258130824300ec09041d9807a07621fdc03f07f50de63db837886f71edc1bd437d8f6e0df21bfc7b706fd1f163d887c48fef)) (q (ReplayFast.packedGroup 6 0x126e20d849aaa2f01ac0378595097e165aa8ac0432459544ea0a94f4aa2304648df91c2aa1f13cc1fd550d8ede1db420a52cf808e0f6c967550b887a185c8d24589894a1622a84d19b2a0f1b8432f53f982864fe2a80c085010e1ae20d2c5312a01002601981a510862114412880900120432a3ec20f28f954160388134a9a700cca6955038066051c21394d2814701ec22d80a2aa0305549b140398072036c03b447788d611dc35c53d988764f629f0c8a911614d3e2f5934e87430e849f04297852e0a7435c54ff80de029aa7ec51b024d53ee07682ef021553e612580a2a9ef01c403986590d1d53560ff94d491c323842b254f582aa14c409954f3900e53c64448344a9df04f40779273024953b608692710ac953ae102832706894ed60ad93b4a31701bc8c554e983f64ea2a73c21f043218f2a72c8b5245600141ff54e3833e4724086519181ca4642a70c037084648aaa6fc4350a020fea6dcc30f0a06527a499c9331b72060c6e254dd941627dc1d589f0a75703049d554db85da051408554d98276535e0758124a9ab0c941a2401380260702a69d22b10520432040c0d3010202ea463c809118d4fae9f587fca9a3010c8fd54cfa4561df4443834aa99b056c27b8596a997036ca64c1570351531e0a780f10235531630b9496a987202440d927ea983007403080a6a97f05842188596a97b055c09054bb824e49de93b8564a97303cc08f5487829e521aa5bd25d016152d642094b3905e0492a58c023014d52be09e8126a95b22ac41a54ab819a47eaa54c0230231529e35185a0a94b020c24554a38ba612dc2ce54a19022027aa4fc1590241527602f88ad07e5526e21a9496a933253c8b48362a92f037c25652bfa57e0ae2a4ac4f7270d524e479923f06c552463a587c4a91f1b3c3ac91e6a66b1d4c99a431d863a1592973d2e70935523635386ab055d522e20e83db09b2100c2b488b511c55226363863aa90f03c408c548582aa14d42188592a907113c244453d8a7a151439d548190862094085547f81e2053c099547d835e0762a3dc28f212d51e6171824106f151de33292d50cb93f46321821b0c753c467e88e17030a3c42997c171265d51d60ad91b0a8e70f64a38c78d0f321ceaa37c71107b145ce2ae875922e617eaa36c0d5258d488635b8241244216d28fac73923e951ae35b8241048624f2a34c76523cd519e3339238a8cb1dd49afc4bf26bd518e49c8782a8c322b400c545f8e7216942d8915307015176209923928a6154433291d5042a516e01481eea8b350f4379545782a604d22a7c6e50a9d47d62de845523e951562638546a8a7104c3ba8546a5171d8c94554518b624552936c80924d9513e363827ca89b020c1be544b8b86455aa24c95111ee1dfa9dcc23504724ee2a23d23f12ae479aa22c44f0905510e06482b9013e2044435544190ee24eaa1fd1e70d3a0d8226ac87911ee24c417c84d50f0550f647b8922a8771dd432e485b9226216aa1cd38f23cd0f8e1f183fb07be151aa1bc2d7101d50d633d87a8a867152c43e8123066150c61f4845ca85f1b3c35d84930de550b61148360a857075ca14c27904fe0b2c05354278e660c52a12c2dd22f20c540ac811aa84718dc286542183ae1b1c13c53a5a74a2542495c50106252196432892aa83f141ca0ec7310f5145ce8b987c8a83747ac3e453358d8e4cd2a0cc4ad01b212328f6c0fb01fa1e3e3cd878f0e7504be0148023025e47b2a0bc2ef0381505607e80fb0e75504e040941181a6029a410c8b91041503e06280a11026228c1ff540d82e64cac05d540b89b203ac087527b819e49ec24d540985c609041bf540782ae046a0f3c64703cd5016363863c918f231c24d540382a6084c1ab48598c8e079c20288b910b1500601880cb0ff94ffe235862f0d714ff632a853308291c160638031008603ac402882527f51bf621e84ad0e0a1bf435c53fb831604329fcc0ed02fe0432245c06b014d1216242848aa7ef1b7c3ed53f58d1e4fce0388594a7e3039425653ef80d616525cbc125002607925c2cb970aba156c5c24b97971a15545cb53ed82be16529f5c82f12594fa607c91d4a7cf107c404429588521bc41488295045a08c40629184a7cb1aa435b8278a7c70d341ec53e18d921d3c3e253df840a00d4021813f24554f760a380eb0a3604a29edc5950b1e1d1c3b6873a89d313a427c873a904f04ec075810d104e49fa9ecc61d09594f5e1708356a7ab18742ca4827904e206a9e9c0ff0e754f46075810ca6f704349bd892ca79f0c1c08c53cd8c6a470a9e5c20f03dd4f2630e8596a78f144c2c753c581e6046a9e1c7a706ad4f06076818502194efe04180a6a77b023c0ba53bb80f649fc050881110314ee6170802ea76f01ec05853b589ee046a9d9c7190e424ec68f3916b06c14ebe06f80a6a75b480c9bc53ab827a4e6c077881b1066049a9d4c1ad038948be01f922e802b48ac02f8835117204a400a83fea74f131c2a553a591ee1e029d1d123223617d482453a18f5a1eac6a7539f901e24e29cec0c3018240b29cdc07f24fd4e6606780c51d454e5e0fe81e8a72b23d433b5393a0624e4687085f721b947b694e854a924f1d8490091ed124d466e216919aa71f23dc4a8538d835a07029c5c7cf22e617f29c4c1e123094e1e0ad8120a70b01bc0d4538383e6) (q (ReplayFast.packedGroup 6 0x3f7c0bf94ef067206823aad4731f1e017402c80e90a26100c45c8839024d194e0af803889370b8482f43ed803e006c0148023240e3c7c0ee90b7041a4334102907703fe425c0fc86350c6e14340f9858103ba42dc1029077041a433431b90c1003e006c0148023240e134c0ff909700ba35fc32286590cae19ec861873b07b603fc1f88fdf114e22b4457882d08064fe428993ed204d077e32981f10dba1a3a0eec1df219a081c83b802903f20fb40ec86c70402425c0f7823304fa077401191cf0ea255641fc848b2a36034c1e1935487db07e401481df219a080484b81f3040e41dc00f801b0046077490384d300ba01640748d7f05d20b8408a82ff28ca3c7c32d810f2186208c41488ab0936431c0b0858127b601bc21b843b218243141ed83ed2a52550a24dd4731f1e017402c953e83bf007c00d80290046077490381f9005635fc24d8f1f03be430c219956d212e07ec83b87910eaa0bfc9fe94228f2345d431a94228937056408a956f237e0d5a0efc01f003600a401181dd240e51cc7c781f9020a077c1749175218e146c24d87510a19126e0fc9175218e007c00d80290046077490384d300ba016402a80e91afe126c3bc87470f2215a439d88df01fe20947ef810d27f2555c813449b887245d4863835700d6057481388e10bee17bc8d290c483bf04140ee84d328e63e3c02e805903f203a4087882303be430424d953f218d126e0b087a70c6645d49eb86370635077e074805903ba134c0878829115601741ed83f083bb51cc7c7805900aa07e407481dd2186077c17482e10936520478f951d063618dc8608d0d218e05843d39549087e144c2cb951b0bde069cab2551d8ea6077aa40c49b03be0b840fc80291afe03dc187951d0e76425c9f0c65703e5343628d80592816208c457956291bb504c9aa48c58c2a432224dc02903ba23740fc90cd0402425c0f987750eda19140ef82e128e61cc410390770616040c78f872721863e3c02e80550046075c9f090c10c760f6c3608d0d218e05842c9858d087601bc2f790c5014a556c71988a908b6231424d4d0d80b2146ca4584d90ce234329f0d0cd040e41dc0ef81d706163c7c17480e900464b8c0378435086e431486380a51c66552c02c80550bee062ca4052e380560fea3cec02b27c1077e0ee81f9005200ac3ce81df219a081c1009077212e55640f992e306ae4f8603983fa83bf1e740ee90c328e63e3c02e81f9005235fc8ba90c70a364f840f9909703f641dc31b90c107b655bc78f84d907e2229c457882f0806077c9ee556f82b2470ca5fc79106ad4f86a398f8f218607e48ba90c70a36017402c80e90c8a101445c883929f94f0e1e190bea2eb05849e1479d83ba430ca398f8f00ba07e4014872711ba1e741ab816102b2431c78f851b0c6a41dc0fd909703e6191431990c107b6136420193e107e123760fc90cd0402425c0f991cf0cb907760ee874503ba07e401488dd219a080484b81f30eda081c83b8d7f238645d4a9b9558a2eb0774170917491bb07743bc81f9005235fc3c884330f3a1e9cab691c3218e425c78f81fb20ee18dc86084d90cf6431ca39805d00b20154011801f003600a40158d7f082a144c94e854b0ad21cec23f88dd01fe3acc92e94beaadb19640f95481a902067aa5fd39b1fbd0776aa594bf03ba431a470c8e10345077602c80552ad6068c420882f03b955ae2fb85f3218a11b486541dda8e63e3c07481dd21961464a5741dda8e63e3c02c805503f203a4014847f08da3acc86285f7024a068c420925d01660a0c0ee956983de425aab3c5a90b9152fea398f8f00b201540fc80e9003e006c0b08431297e01dc2c985ef034e144cab2d027295e496e92d81a2aac70174ab0c3db07fd557e2198414aa93058421f95492abb16042ca555b87de116c9df8e32aab352240ec5557830a553eaa98e32aa9305843d3843f0b2552d6a5a819ca8e703ec07e81f92a9e42dc0a9954906ae0f54a395555803e006c21a9252a8e735fc1e19472aaa7036c05355518f3e5052aa7c1f9005235fc0ff8205041a425c83b90cd03e6195caa05195a32a3acaaa6c0db014955266bf95490ea65052aa4c2e901e23c7c07c8fdf01f603a439383172a92552e1ea9026aa93016402a817f2a8f042c41288430339551622d9543814e38caaa0c635282954fe0fc882f115e03a4014851b0252101432281df2a7b07cc84b553b89a61364a9cc3fb218154de1ef842d07f554d6065845b014154ce3be952eaa631dcc2f5933aaa5f0f5485b552d88360ffa939c13d24e6049aa95c4c10b7554a622d90c909e64302a93c13f041a04941a49525911220daa90d0c526c711c4759522980f602fc93f5195854a42fa2c2c19d24520d222c1d4131d651606a908621204e16042c1856f0b0a17bc26990c909ee18448ca8f1f218a430406784212a4a38cca938f8f26c63f7c0bf80ed29c5549e81380eb29c605fc7ef93bf29af03ac0218033204e01b4a93810f05d2068c4208845105e2024a6b833906ae42daa93c8251086068aa92c42108b6062c93d552388e2430c1ed851f07fd548631090270ade16140a1813d1e3e3e3c0788132aa3f13042db49a5934e269403b551d83fe07ec85b830b20ed4ed607993b4a7cf011c9f3551b8036007c03b551983660b9a186d1c302350bfe18682ff0e75) (ReplayFast.packedGroup 6 0x706813813b008600cc02880e9004600ac6bf878f2a1e430420190c30832029c03580bd038248ac2c088350b2a311e28994ae880735fc3c7813b01d200ac9fe873b09ea07044708161106242dc41282ef021d0706015950f218204eca8d8597017a037c2f790c50842535a04ccf1f102622ac7c7813b00aa41dc01980511afe34347ef810101fe45d471990c90132546c05e80e3218a0704863878f0c2a165c2ca84f52a5213cc39d90c10a66108496790c28383038c86280bd0276010c019805101d2109c9158829021e0bbca9740999e3e015440988ab1f1e45d471990c90276010c83b803300a203a4014806b02be057486390b706260bbc0878829109e02640e0938d002e425c140956d21850a0620e84028133014404c809d2456109c8628619188212b42b08685188d09de13b86ab050145d601195529a1b008caab48ab803e03e47ef817f030a409c71981510071204e03781a103ba3e3a0d0c43f218e10e4860843321860f6c21e90c5082e146c0d088af2a59077601180f91fbe028e0c2954280ab3c7c01180551f1e03e47ef81dd204e204caab80a2902705446bf84d30c6e430426c90c7219247b421f86150b2d028e78f80551f1e204c19c81dd204e0544051805101d2008c00f801b29a602f403b843d114f43140659542902735fc0a38145218e42dc8f6954107d714dcaa443398052204a0eec1dd1e3e01547c780f91fbe05fc0a180a300a203a400f801b00520ce41f590c5087a01dc0aa90c709b2204ca6980c7018220662c18e329027011c02290c32ada425a1f5c0551f1e03e47ef8f1f019e126c8638155087e0faa24dc0cf02fe050c074849a86733c7c02a8f8f01f23f7c0bf8143014603a4037806b017a0ce486283eb218e126e26c85f729c511be23f90ca87d73c7c02a8f8f01f23f7c0bf8143014601440748d7f23da0fac269858129a61654023853521850fae02a8f8f1afe47b42c985372a810ce605e806b00de03e47ef817f028601440748d7f01b23acc02094d309a6136486390c923da18442cb40a380aa3e3c07d80fd005635fc20b8339218618dc86084230842431c86281550a6a546c20a84a527b5015678f8055218618dc86080a3084243149b1813b0846431c00d80e900561084862843305fe409c24d91a311c220d440e883127fa015c01180291afe0fac71980a908ce11bc9cd86b91fbe098408080ff26a607621f5c07b07d5126e21090c500ae04ec06c80df1d6638cc03d83eb103249fa1f5c18b00ae204441280a107d64fea17fc15f01c6546a051c055218618dc86084331e3e04ec021803300a2007c014802b11564ff4453806b017a1ff4404882f10260bfc45690270072038c06a8e33218a3acc05182470936076217fc023003e006c0148d7f0f4e552494e82ff06ad229e09d80430066014400d91a311c220d4453922a91c3057c8138161115b03a409194af024a144c8db929a914f057c45348ab80aa430c31b90c108663c7c86384d911c222ac85b88ad09b204ec021803300a2008c68683f3115220140538e33019602fca904d0d8046029c719845b2192542c86248ad89b204ec021803300a203a400f80bd0ffa017c91594d3105e239c456882907e6502c8ca9027031638cc06f90c5024a17dc19d856c915718d4219813b008600cc02880e9003e22ac02f94d3115a0fcc686806b232a409c0bf917501fe3f7a8cac06b0072038c719845b218945d66bf817f1fbe0404a5f873a9a1b04ec02880230036468c053815d1c661c1481348e18c6a3c7c02a90c30c6e430409d804300660144011801b05d20b840eb940b062e20a491580bd234602940ae8e33018e409a455c01b017a468c0ae88a7a04e033c3aac0c12a41015678f833900aa431c3aa81dc8f23032c86247558a360f6c26c83f1034e229a201c51b1046069e45783fe80ab0ce402a8f1f087e18dc86081a707db048c00f801b005202f403b816102be42dc94d9027064e07bc0609194834f0f6c21f813b0086048c019805100521ff4404805f115e211445683f109a60fb4a8d840303e64a6c3d385970bde069c0d19026880710fc322867b0806144c2c943ed8246058494d81f30c8a100219cc41903b9015678f813b008600cc0288055218e10fc31b90c107b60ce485b875507da147c865879100be22b41f884d3219218042c6877923951e4600f801b017a01dc0af9027019e030486284751d650fb61ed80e907d91d561ed80e90a260fb60948835116a0ffa19cc43f0086014407481610f4e546caa480bd0a264aba02ac05503bb18dc86041a18276010c0288023087a4314a00805da9fe38ca028c05d28e63e3c0ee90b7041a43340288433087e10e486190c72182068478f8d0d067201520d0c1dd216e0834866820520ee07fc84b81f9005235fc0d0405183ba42dc10690cd040a41dc0ff909703f200a46bf805103434f849e6405183ba42dc0ff909703f200a402881f280b345dc092405589b20f6c9ee94ad07e101460ee90b7040a41dc10690cd0c6e430478f81ff212e51cc7c780590c8a19648618051218e343428d8341291501460ee90b7040a41dc10690cd07da18dc86081ff212e196486183db0cf6195c32286351e3e51cc7c7805500a235fc3aa85930b1a057c2f790270f221cec08081a08f23077485b94731f1e015402880ff0343)))) (q (q (ReplayFast.packedGroup 6 0x22a401181c12a3610dc86082ff87b655141f741c180a2015486680991e3e00cc0579027019e4f9c422806f0382011c0288055219a107c04c8f1f015e409c06780e91afe0bfc7c788ab29a6134c2c785970a6e1e5ca0a42ff808e014402a90cd083e026478f8033015e409c067922b10521ff441780e906723f7c17f90cb0a3e52ba19cd3f9125a134c9e342ff9e3e0264057902700aa433420f80cf008e00cc02887fd105e03fc04c80e90052432495192e903de04940918281a12e4a6c128c32d278502be04c8055219a014400f801b02be0944862842905023e3c02180af2196182c17f815f270902be19c90c305023e3c0218055219a0944862842902be026478f803300a2147c057843721820f6c1ff88af0acf1ff4a008403818a2062057c51f0086014400f801b007201dc71980bd01aa50048cb80af1d650ce61408f8f008601548668251218a10a40af809900a2007c00d843105ff00e403b8e33017a0354a008eb324ba01ec93f428182be00ac6bf80fd01f60a0486184310a6a105446293da850301548668251218a10a40af80991e3e0144074801f003600ac0238281218210dc4558077017a534c26983fa8503011c07c8fdf085200cc02882811c66061403e80cb24de54d2140c15f01b6432430a81a884a310ec17f41a19afe10c429a80a12aa20faa050c7930a6e0faa04ccf1f028a42dc0a1954a80ab3c7c00f80a100aa050c0a390270806431a02ac0a10672026402a90771e3e00cc02880e9003e006c0d08251218e10fc2019027050201dc1f580bd01a6037c2898eb3218a12e44968f8f01f214d47ef90c300fe106ca6144b9906220bc4128841021a067c26985ef0b2d0a0621f805101d200a40aa81611f1e42dc177810b104620a4415925d109e2224a7590bf050212e41f681ef05060a940598eb2897303a4221c10b2966208a140d3a9212d094678f80990672028401582512962014407480bd01be540c862425189a645d20d0c09900aa41dc78f802b0342134c8d2877900a203a462341a18ef2026402a90771e3e0144074810d105622240d090c70f4e42dc177834a834302640748f1f021a20b44738779005606842b68567083a144c861867b2abd068612890c101420ce404c8f1f00a203a42f781a12a064314342949a8343068405042519e3e0264074810d1052028419c805129c2068605e94b081433c7c04c83391c6606840508281218e051c3c880e9021a20a402884b90886546c863814700ae031c06580bf204e43141288eb28f2301440748417087a1e44a6944b981d2051c08688290672014405e8443a9c218cc860428186720144074801f003610fc3cd863321820a047c7813b021a208c417844300ee0fac05e851329a6108486282ff295e409a221c13b00a2057c47090272186106438243ebaaba164a140c43f06720144074801f0036055403b80bd0502534c20c90c307bb14d4aae9484850303e47ef807d003610fc00f815500ee016c0a18145204e42dc17f919501aa55248628eb30a2614d486183db281d028678f8d7f014204ec0a381451f1e431c85b91ed07d65052050ce330342026478f80e9003e006c08680a1017a015c06380cb017e409c8628eb3087a0bfc03b90c704a305440ae91b71f1e10f441688e7104620bc01180291afe146c9ee82810ad24a6c1ed87790176077c15093ff2181028671981a1013203a478f810d10522054411882f0672015483b803300a2008c00f801b005200ac6bd8d7f29a6105c05088ad2a06108c20e90c52182430c1fd9207104e505439d8f8f01fe3f7cab6807d212e027c0d682510ff2110c22e88bf07ba12e409348279afe1ccc32a84150a7a11c47c78eb300f6209a456cf1f013238cc0d0833901d20144a698417021a208c417802b218e22b4967d0c123970fec27990c8915b105c074802b1afe106421090c3218a4ff417f9415204e3e3c45694af0f4e144caa440a1867203a402894d3082e0434414884f102a007c00d802b1afe0284007801100fa01ec7ef8eb301f2040407f8f8f0e76472c86393fd2186106c86280d900ee058485b927b85de07128e5c0e900a20434a818281218a46de23890c283433c7c01584d303424696863917589b24304686c43907f50686269809900aa41dc78f90c9087e35fc0d08f8f02aa47b42c98597020e521429b85ef0c22409c8619415218a050c319841b2182116c93d41a180a203a409d81a10ef2311e3d390b705de042c409c82b11120d2a0d0c13b087e00cc0748107204e031c409810b05de42dc0b08597034217bc92d4813808610fc02880e90056208c414882f2456068447090c3083254e20d0c107204e311c2c941078c2a057c2cb40999e3e35fc04c84d3020e45d471981851fbe432407c810101fe3e3c0d08813218e18540af878f0b2d204e0d08653805654ea201c43f0ca5041e08384d3006601440748023005635fc813817f03163f7c71990c901f2040407f85811f1e010c0d0953b218e1e3ca8790c1275e4314210922b108e20d4a5785130b1a07062f781a28133015483b8f1f006601440748023102622ac7c7813b0132409c0bf818b1fbe38cc864810101fe07048638403218616046868427275e4312686c13b008600cc028922b108e55ac0d14581817a4efa201c043083a146ca7e8835107248ac473819b0ac9) (ReplayFast.packedGroup 6 0x2a486381c109b24304aab809900aa4334215805100ba00cc915882902160ba440288110ffa214c92e8151003e006c0148077014e10b471990c300fa027c12381d920ee0bbc0df90b724fe3acc05d828303ce425ca01933f03e5070600480af01f23f7c78f80232aae02bc004815100ba015486680a9218e10ac04c8f1f00a203a4011801f0036534c08680470082001c41490c31d66205406a8077085a4304a9a954e8013017405780f91fbe015486680a9218e10ac04c8f1f00a2409c0bf81c1218a17dc1f690c109b200221f6c5f701f23f7c0bf80e929c617dc07c8fdf02fe10ac01980510ca610b4861804724d9070678f80af01f23f7c813817f00ba015486680a9218e10ac04c805101d200ac24d843503820fb224dc05d00aa433405490c70856026478f805101d2430426c94d30383011c02093632185017605780a9218e3c7c015805d09b243040e09027019e1da20e0c0bd00460544aaa88a680bb070486180bd015e015486680a9218e10ac04c8f1f01d2007c00d805d00ee22ac0a98151216e409c3be80cf01821a148628eb30a2e11d4865405d8936070486180af01f23f7c02a90cd0152431c21580991e3e008c21a90c107b6017405f93c11d66208c457847507fe145c865449b880643120e0c0a9218e3c7c0e084d309b254dc86041c1815e03e47ef80991e3e03a424d810d278222ac7199413085e07022b5c0c52189126e05e80af00aa433405490c70856026400f801b105a239c24d90c1085a01dc0a98151216e409c3be956b0ad9126e05780f91fbe02a48638f1f0ad6409c24d87548ad702bc05e802302a2546c21790c50196553a057c055219a02a4863842b01323c7c02880e91f1e010c057856b21821364a69937b0a32146c8658281218515ae0578f8f00aa433405490c70856026478f80e90b0215ac813937b0856194c021803300a210d486280cf0bee49b22c0c04300a203a401585190a36432c861842d05020fb22b5c581218610b40578f8f0086015486680a9218e10ac04c8f1f00a203a401587a7216e05742b5951a8f4f430c216842b01d200ac3c8c77d2a761a1608692710ad116060578f8f0086015486680a9218e10ac04c8f1f00a203a4011802b0b021a149ee8831105e209408680a71c6650043b4d0c5086a54ea342cf1f00aa433404c80a9218e3e3c02180af0b021a14a588e3280bf22e402f46858052015486685831f1e02a486380991e3e1a140f78769019602fc8628eb32aaa0a940ae90bf064e42da3b4c043085600cc02887fd115e1012342cf8f212e4a6c19683c88b071914323953c8b0310ac02880e9005601bc2b5c0bd07db54eca6940af9f1e010c02a90cd0152431c21580991e3e00cc0288029015e430c28d83ed204e1604860856b017a036c06a93e70ffa38cc759881b115e4edc20282830c8e55a22c0c0a9218e146c02a90cd0856026478f84d907b60fc445488df2a6615a22b5c055219a02a4863842b01323c7c028802b0ad64314aaa843502ba42dc3be90c90c3254ec25685690dd64e54472456b80aa433405490c701323c7c011856b2a86015486680a9218e057485b877d00e6010c21580991e3e00cc028802b019648ac471953b0ad115ae021842b0066014401180a71c66032c91588e3035217bca99856a87db4334863842b0046062c02e83ec815f3e3c01180af00de10bc21690c52182551420180a9218e3c7c26c804300aa4334215809900660144a4e44038196100a1f6c03300a2008c015817f03160fbc7ef8e33218a1604a9d85f7063902be7c780af0086015486680a9218e10ac04c8f1f00660144011801f003620d441c922b11ce02f403b8281219614641f690c508e23acc23bc0bf2a850fb621580cf0be2409c2b5815d0efa42da140c46d08fe070686280c51d6502be7c7804300aa433405490c70856026478f803300a203a40148127024a1464865846d08fe431475980c50ffa4974059828303de0a02054c09900aa433478f803300a203a4014802b015e409c05490c30862070486280cf08520fb4455818b1f1e38cc02187fd24ba20bc09381250a261054370847703de0a0c059858288ef4a6c32f81610f260faa1f6c055219a07048628429015e409c06780a92186154c04c8f1f006601441f68f8f01f23f7c23b8eb30082182e993939a87db033c019805101d235f46bd80430ffa48aca69882f1052042c3a083ed024e049425887690a460b5c46d43ed819e17d41f64477a04e033c78f803300a211fc86585f512b649b21f6c04324d9070605490c308e202bc05490c30132015486690271d660304020802b00463c7c1f7843100a243240e0842505ff543c86041c1806648b2054c09900aa433478f803300a20704862843b01523e3c07c81551fbe546c05e80d927ce3acc40d939a8153008c78f80af204e070486283ef08760264074801f003600a46bf82ff017a031c1f680c100ee38cc0928eb302c220c485b882502160ba4177907701520764130847685ff02bc81381c1218a008c78f82ff07df062c9d78e3286731e5c3c5941485ff011c0288055219a107c04c8f1f006602bc9169026838302bc81381c100e601ac17f90c10056472a17fcf1f0066011c02a90cd083e014404c80cf100a22a401182fe83833c7c019804700aa433420f8051013202bc81380cf100a)) (q (ReplayFast.packedGroup 6 0x481c08182d505c232cc5198c3102fe0bc42fd8801114907060048513000a01d40388055218e1e941f541bfaa0e1052080c10127a501560048043000a0144074851b0a32430c865828108da431421380551fbe03cc78f8033245620d409281bf0426094484b41bfa16e002428c90cb0a36430c015800500ea144c23690c5084e0144021828100aa3f7c0798f1f006648ac41a80ff0202105409180e91afe049494d820f042a196c83b8313219a1cec177877d0e8a2ae202ac0090a32432c28d90c3000a11b4862842708fe3acc140804302460144074939b103620cc4048125006a41dc10c820f2535002602a8009204e02663118098825b0014054c0750ca5026698c800480ab0024813800501d2431402a805b027604fc0a08f1f216e431c109909701320f24196812c8133001410c90770426425c0368075004600ac41b883110a222a404c90c12a8a0fcca7484d305d252f204cc4fb07f5015601580a91e3e03d407b805500860014036805101d2008c093882f0131069e13086b8815300cc021800500a202a44278403245610a486682150436087c84b9077216e06b493d40af800a01b4a58403985de4e3412380a48013010c028802b027a00247ef810101fe03cc78f803300724314067805527d502a641a892c807300247ef80f31e3e03fc08080e9295e04f401183ef01d220c4412810d09a620d445a803300860014038807500a200ac6bf80391d6603041fd922b2182108c21290c7219a1e3c25c403988e2430c01c90c1083202ba01cc00500ea4b8a004c0e9295e20c441a8825116a4eac7598009218a02a402b80af007243020cfc1ad03c902be23a9523219502a600490c5008604f407494af106a4eac7598831104a014401c90c1006e48ac20c91b68073432400280750056537c1fd8f1f09a64fe2004c043027a03a4a5788350012001403a80510056033c93985f7218e432417f8037084248aa004c00500da008c0c09542800b0144074802b001203c47c780430072409c09e8005218a02bc75980c1037e431c0d380df1c6600c40cf90c3038252bc41a922b083202a486041c18a26147c8658607231613dc864419f8072409c00480f31fbe001486281bf218e056c0cf80af1d6603c47c780f701ea007c00d802b1afe4eac28983eb082a16249ed41bf8072409c0578eb301820014862800901e23e3c09e80f31fbe010c028802b2192537c86080370846182a0cfc039204e02bc75980c1000a431400480f11f1e04f4021805101d210bc21d84352186431c86094fd29c220d2057c005218a036405780bda82638ca057c009000a43140d390c7015e43040788f8f0072409c09e80f31fbe010c02880e9018e060405e819f29c220d4a7e956b2185069e00f801b02b610ec03b40bd815e430401b800901e23e3c01c9027027a010c0288845108e2024a708417218e056ca8d40af800a4314004802b0153537c86440058072409c00480f11f1e03cc7ef80f701ea0144011802b00aa02a47199411017a001405790cd0056002407a80f700aa00e481380cf01e63f7c0148eb3034e430c9cd881b1146160c20041a7817a00dc8608009005610b41fd8501219102f6015800901ea03dc02a8039204e033c0788f8f027a03cc7ef804300a21ff492e80bd27363aca05ec00901e23e3c01c9027027a010c01580f501ee015406780510ffa02f486180f31fbe02a4719801f0036034c0d390c702b610c403b41a781d2014400480f11f1e00e4813802b01ea03dc02a813d0086033c3fe80bd218620bc093851908dd02f600480f11f1e03a401c9027027a03cc7ef882f24ba22bc05790cd00a200ac07a80f700aa02a471980cf003e006c01494fd0b06431c0ad939b1d66034c03b843721820f6c20040af8056002407a80f700aa00e481380cf01e23e3c09e804300a203a46bf80bd0ffa20bc05781272186144ca7e90c702b610fc3c783ea817b00dc01a90c10c6e41da057c43301d2014400480f31fbe03c47c78039204e00ac07a80f700aa02a471980cf027a007c014925d105e0494ab6929b23724e6c0698eb280ab105c214841b219a015486140a9830200c4067805d827a545202acd7f0842109c86080af218d00e600480f701ea007c0158d7f02ae0154862805d2a3600e471980a908521084213841b219a430486390c3015f18cc9fe873a815303cc7ef80f11f1e0354759807d006202f402180f701ea01446bf927f10364324404813f028242dc8638db909ee1854a66873b0ede462a051c7930f3e470a02ec05d218e01bc00481570c4206a202ec41700de0154862800902ae03c47c7805d218610b486080a30a32432c0d486052191028e01b80f11f1e0504021805101d2049c41a84032455017600480f11f1e105c02a90c50052146c02e90c10872433405188af0b061012051c0f11f1e050420b806f008601440118099a802550a02ec0f11f1e146c20b83db034e00dc0788f8f0282010c028856680ab00240ab80e3219218640d4400980a203a4011801f00363c7c02a90cd013202a4863842b015e03e47ef805d001205440df90c501c6555403b90c1085e136486180470146534a0dfc0af0012054405490c71e3e070426c90c1037e011c02090c31d6610b406a951a837f3c7c05490c7038200ac0df806f2a7506fe78f80e9004602bc07c8fdf0012) (q (ReplayFast.packedGroup 6 0x1542158c21d23210aa6048808f0d710a0607184ac84c347f40f9425185be00ba107c1af279507ae49e81e982de00ba0f3c15124a507763db92f4838f0a5c06b894680b34e6c0778058838b4974417927f001a04920e0c06f27dd068615886b1055105b631386cd122504b63629490821f47043a786ab0f89043611982bf291a09f207ec94f22d24c8207dc6e7077208f41eb82ae817b1d141ef873b05c600ba057c2c7249102a6013802b099a05cc2dd40a3870e0d8a050c0db00b7020c05240558472024a029c22f126d01460b6883b104500e609d93d08037046ca328118802f54dc242400987f654dc1f08482800b001400b8513001254147c74017803600247c780f11e3e00cc002807500a203a400b90c300b6014c86682150436087c01c909720ee42dc863804505de01540878829105a48ac47382810aca432c2f890c521921c2ca628e3308e202fc7594055800a014c8668017218600e486380091f1e03c40548f1e80a7005c861805b003600247c780f11e3e001403a80e900560284863805500a608643c890b680a7028486380091f1e03c478f800500ea00aca9d80532182015405090c70cce005c861805b003600247c780f11e3e00cc002806d00ea0144074802b021a1a14414882d0efa239c85b8565042617bc84b804524560a0486585f1218a43241fd84ad09fe0266360863c80a7005c86180091f1e03ec6bf80a30a7a014c3a2809880a700247c780a1218e03c478f84d9002e430c02d801b006603e47ef800500a203a410c820f216e425c3be804500a502660048f8f1afe005c86180fb014614f405090c701e23c7c26c800520ee026410990b706261df4177875118a502660048f8f0142431c0788f1f09b2005c861805b003600cc07c8fdf00a203a484b8045015e014e342856902fe014c47190271d6648ac04c856a815f005c86180091f1e028c2a28d7f01f614f405090c701e23c7c26c83e90ea2199c31f86a70d82197c58186691601028e05090c700123e3c0788f1f09b20fa43338017218603f400280750056028c05781bf0e4e1434687877d216e086432040af8142431c0048f8f01e23c7c0028213041e42dc83b83130efa0bbc62f40a3802e430c05090c700b6006c0048f8f01e23c7c074877900aa1a12050c017218600247c7800500e201d40158d7f0a6a0faca8687452829016e0048f8f01f600140388075005635fc02d90cd0856109486390c10a6a0fec1f5950d09d1016e0048f8f003603c478f800501d2085410d821f212e41dc85b82ef0072431c09680a1021d00e60048f8f01f603f4002807100ea35fc3c783dc802f00247c780fb01fa001403880751afe005c20e8419083e431c86090cd0f1e18cc1f585372829005e0048f8f01e23c7c002806d03ba00247c780f11e3e006c0028039212e083c83b8213216e03e47ef94fb00123e3c0788f1f00a220a44278823115e001401c9097042642dc107907705de0ffc00b81c480a700247c780f11e3e03e40578fde8073014c85b80391d66006c0048f8f01e23c7c07c8fdf000a016c10d9077014653ec057c1850179028e002805b043641dc0048f8f01e23c7c02990b705de0286414884f29d1016e02990b700723acc002806d004602ec141801b00123e3c0788f1f00a203a48668647080a22c445b882510ae23d40f4805502160cec33a405580123e3c0788f1f01f23f7c0c280af1c65014e01c8eb30046001403680bb0506014410c821f20ee43340d688588073011c00d80091f1e03c478f803301f23f7c002806d00a2008c02984050c8e433410d821f20ee42dc02a922b100e20a442894fb007206147194055800a01b4011847680a700247c78047003603c478f8033000a01b40288023115e11dc3fe401b80123e3c0788f1f01f23f7c002807100da01d402880231afe016c0298147028a431c85b82130342028410c821f212e430ca0a9077219a191c0d6879f07d6144c00d8eb300fe49fc4108404803702ec14188588013001403880751afe0024289801b027604fc0a08f1f216e431c05183ea8037002400280750a2601c402a90c707d61e2c0e090b70012144c002807500e2015486383eb0ef2048c02880e91afe006c10a821b0f364a6c83b91c31e3e0bbc1a38057a966220200dc0090a26015486381c1219a006c002802b00ea06fc10781eb00ae09847ef9077082a191485b807107d61de40368051004635fc33a890d104a212c0f391c31e3e0bbca7d81c7030a091c0528e3283d7001403a80090a2601c402a90c707d635fc0f582511fbd07ae015800500ea433402a90c703d6109496741eb800a00ac03a80090a26006c0df820f20ee00d420a81eb008601b402880231012206c9cd80bb1d65006e0e090b70012144c002807500e2015486383eb0ef201440748d7f2186147c865801b041e41dc13081e723863c7c30482ef0b1e134c409810e83cf0024289800500ea01c402a90c707d6048c0f34261800a01d403883eb1afe1e5c080401b8012430c289800500ea01c402a90c707d635fc331801b04a31d14080401ba19a425c32381c1000a048c94d80090a2601d40388055218e0fac00d81e78e561cb43a487470242040a00dcfdf0012147c86585210a3a070485b8513000a01d40388055218e048c011801f003600a46be8d7b1afe470c78f86090b1e) (ReplayFast.packedGroup 6 0x1b7445354f9886e165a9f5c2a927d553c63a58642a9df31cc9a98cb6a9db2ad49a98ac8a9d70dc435c54e98cf21c4a9f7c4cd099e4fbc35c5317837a1d2c98b444381d604ec22154e5a55a049a6f5c1911bd5538e8e59476a9c30eec95d54378ebe50daa6fc6df0cb94e7e3ae939f22b94d463649350a7bb4f7409354d7922223faa69c74b29871b1432154bfa376163201fc03f007a190aa5bcb9508de2ea2a59d3d908764be2928c0d5128d488633392208f0f1cf446888f70f0e1e0c333871b24a218ea9c6c4b1271952be333915ca95b234426d549d91821172a48c55729174574a42d42d09b55206a8080aaa8e754dc31d54698e76239616f88e4a8ab094439d5451804e00b405484530c0624f22dcc44f0b7151363b793a6a83b1caca0e544788522022a18c1851c2150b633383e90c7550a639687330f51509e26391710c26514aa11c04d009e1992a0bc6b704f54bb636692ec89ab1d7c26a5411888a118226ac2d709a9503e3a981dca8172e8c6a3940383c62462325c6cd0cd21d6c32553ff8ee651529fec69b08c12df6351823108c600c48c248a18cd21d6c3c04849914221225bbcb7724722df29fdc06b29614fde8e1811ea7eb06042305283805600b494153ef847e08ec01753eb820205ca9eec7f910694f6e17f8712a7af131c39d53d38af6058a8aec73d22b9476639e91d8a67312c499c539d8e7a4e729e8c6e924694f2e78f800502fe062c7ef8e33010605ea9e3d14308b639a28aec75d22b9219643286f6a78724ec1f488cf09b54f0644f88368ad315a494d425784ae4eee0c9883f10c54ede0bf8feea767223c2d0869f12614eae0eb8d0d004e50a29d4c16716454656119919511ba181c13c532d82461542148c86712220a4437a81db26594e76313875b1afd4e663339334a72b1b7c3b8865ea71b155c26f53858f5e23b44798931247e1a841b444d58e7a13529bdc6a90d6e09fa9b1c4570ded4d66013802b02e534363058d0d266905f6015817ca69b1d4c9a653538ebe4d6231fd5370c7d4d3e3ba881690f721ec41f81949e43027435f82569c6b3c847f081851c694cde79d8e530316412a993c19120954c460ac93c4a5fb08dc16e839506fd4bd65378a730cd229b27c7c1e31f1d4bb633486f4a5c708f41be51f5a8d647d41bf52d196662b440f18aa8a59f3c947f381851c794b361dd936aa53f06f417d529b896649c293dcfef207e06047245273831a063c6e95271888a1682937d501014d141692e8504a4db50a4041827ea4c7037405652538da21bd2921c76d0cbd47e68fc9026a44350c431d521f927e425c1fd51f1804e47c2906cfbf0312380a8fcce3303023f7a8f6d5370c8147663ae85570f05474e33381bd0c7947368188f2502fe3f9a8e5c04f082200ba8dbc0df00b5240e481891ea34b1ba415551978d621adc966519584fa504c0d048dd91ba09f28c8d5370c76462e2198fd0a2eb487c35b85b88caf51f432b863ca2a346f48ea8550a19b1d2c362909723ae14748e950cb8d1e18f2861c3fb1fa33f44347863a83bf51f40ef91d2a12f24fc03a8439212d43068fe81f0a12f076431e4f8f8eb61b34334864b25961e026bfc7ad096624ba6bed1fd1af718f48b286429a1f1b1c132863d0c8610e48eb4c47a8d647d41c04c31a8fa190249fc6431fa20762352c4450d4a245c91f88ef127d28ce94584b70bb24b444a7495b91e2167a496c0830155243e489891e921b1c9ca134905846a4bb247ac23d2381239e3ac87651931239639c82e123f216f2471c44f1061238622a802e91bf133422985b491b700bc0278588918b1b0c11b8278915b216ca0448aba74a523a453c2330d861ae2451c6c3089e483242dc025005205d242cc6d10dae348a42bc7ab0dae08bc1d58917112223bc1b487230b41214e15a822510b6095a427c025046a50a2423c0ab010a5132255c3ad10764e3ca4744a9895212aa422c2d9070a50b241dc33b0ebe1e02001c043000520e63db929e90631edc988482d8c4e4542415c72d1131005620e8014905312fc9874827840a53c2410c243244117ee3b285fa88ef053423b43ef88560fba097c13d29d501a6034812e8e0b04f438240f181e24cda40cc43f27e920562d2945090271a649d947a78966498a2c7c2db0b1d162636f85888f3f1b3ca344129828204a20f3c04b03cd1e6e06494f883bf08540ef40a988a602a23c9c0bf27751e4610294168aef177c2bb410f872e043a3c7c773269d1da621f93fc8eab02fc9db4749818a4e72348c0d127311a1609d892c8ceb1ebc487466380762412329c0c3057652dc434463382ae4f1230ac77127ed182e3a992fc8c0f06bc8e645fb8752511c8ec458f84520ea41b045898ee251da128c2e104a1160e0a394ec8b030b049ab456d82ce167a2b5d5370cb915a692183668acf167c2b2c7ff0fa115163f58d168a7b1a4434b93b08a4310fc2cb451d842e0762187c15902420c3c1864505884e03443fe44ff81be02b2278c7510c8112e627885050e7504a628d80ef0251126e37492c688ef1df41a4446f8eea198a00ac0470a36000e00a94e5000620d4094442da6820762202c7450c79100e36d871308031aa424443f38dd2121a1f7c20d07db053440443eb8d861c4a1eec0dd00b50f2606b92c6868f037c9df42ff8d4e1ac413c42f18ede))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc5a482b5150d2d2634995511b02041422cc3d320bd115e3d58c191692523c6b192c886571eac3af873d09a61c8c39085c506562d2436b934312a6254448888d11a661aec48b845908ae136c37986f70aae199c33482b50c7654dca5b4d33975602745334b499692306e04e89f0865738a419583211bc64b1472045c5947e2dec5f58d010dae4d0caa782b512a655444308253032209520eec1dd1ab515ae06c894683bb077425987ad0b321cf42698d330ad617143af8c1b075a4d0c6cd94ef12a115ae69981dd0ef21fd42cc84d30b92006411e84b30f5a1edc39e86c1058e1b7490d82af05561104a09856b257622641c0838302ca1684476887918e60cec16b935305ee2eb46c2824b1ac915ae360856a9a6707743af801926560e3c16e837b02ca12cc2cc863f252e555c3e64d2f881a0f9a46ed343291e306240bc2e502de0dea31fc3ad154105760ae81a883bb35143bc87f50d8200643db84d32afa077440b83830722529c46e86d90c7e090491a48ddaa72356a32bc7270cad205e3bc87f52afa077446e8d5a8c7f1b0436c863f0e4e195ca39463f8cf21b6436094770c7e205a46ec4d3003223743af8aa12686254447b8ab50676476469948dda8f21b043db823d24364ba446e84530e5a487a0eecb2d00324cac1c784d30ea60b741bd816f284a083c90591c10d621d7c39e87790f56173ca398777154207741d69343095e34bc7d690af24ea253aa39c6c10cf251ca31fc20f0c7d54e63af873d15420eb49a1895118e60cec16b9592a94f1b04a45c7b7047a4f42586c8f7156a0cec8ec8b0ca73b1edc90d491b980a305c258862725b115ae39687330ad6246a9a1c3ad29f94b662ab873d2915365e15f8d9880332cac3f080191659354e31d953725b1017e364919480332b2456e83a91026523c4a786cf00be006245cc38709a9006658c916911d60ea416d84b30032529a203d4671a8100663ac873d1632261c4c284b3273a35fc99e816902d62c94314862b0bb2006458688b90c52191420984071b2d204eac58b268ecf131c9a1405f95922b741d487592b162cac39e84d300be0cec26a8383070e0e143a586c514ce284ca4788ab232a2544333866911ee18ec31e8a6523b254dc107846f14a5135619d83a905b61d643d7943f1026135202fcadd07520b6c3ac958b16561d2c362805f18e2523c4a8894f144e45a4aca8b57073e46545e393b10cea061c0b284e122da316a02fcb2b2b161de4269839d2b32017c25ac60b1a1a4cd40eb9165004e01b410e953880bf562c56e83a91aa6254447b89531222242416d87590f5e1cf4acb8ba9175626ac4d486270da622843b386692a9e4e7c19f833d096a192437a877f0de6157c068805f2a595666595839d0d8a134cacc860b1a1a075c8ca93ab2a6e00ac01686b128ee1ccc486934d069e046aacccb2b073a2a1cacbcadd07520b6c3ac958b0f5e1de426982292b2e1634acc86cf291e17ec4a883892ade294aaccc77909a6163456e83a905b61d64ac587af14ce34c4aca956f111d565e11483a92b2e1b3ca918936ab2f3404533809d07123934496916cab2b0e242c74d53a91e48046a95195857e4652ab6c3a905b616d42dd85d102ca55b43e6559390f221f417c832f021229940f18a1aa8e751cc3305591805205caac7c6690ebe241c47b864b064a1e02ac6c1550a41562e3f58b2aab13131c2f2956b22d95606ac0862714c9561e0de8258ab0b505409b51c78b9e471aac1c89506d156065298a6714ca19a49cf557f87a209e2abec4d3007955be39e956eaaf7083c330557982ca088c49b557787a20aaa6ccc233284134be3bc84d30b1a189c6cc85571a5d55d60b394a7a94e0da2ab9d241267a254434c8930aae352e408f82e506f555be25885571b3224c2ab6d16b06d155ae3ba841328a64fa69f4855091bb1b7446e5569842a07d2ab2c1e30c954a2e3ac92268fff1ffc9455563855205ea99ec7ad0f92254499e894ea73f1cf4258939ea92312c4a4855538106554aa16c8f711a21cf4272942d0efd522e40788cd1272522a270c55709621cf446888f72ac613829d8c3ab0dae08bc9d85563a85a4572aaec2a902e5556e15a86f4aaaf1ffc2ce5555856a2a82aa8c95312a2244446886f5285a138aaa7c6bd0d762deaaa5c93111da166a8c7c6b7055d1dee25981090e7a0b640b383870ef61684351869f231e0d9aaa4c1bd04a95516358827caa871b0431d48e191be23842da55418d8609f2a9fd23914c91936369864caa7b176458648a58e7a31bc697810927191dee16c873d11da23cc47888d110f248fc26f82f906ce1dec35088a4a197076484b90caaa7708cc9e85539814e09daa56c73d14d6286c52987590dae12c42ab91e7295a2542a9ad5331c91218e46a8862aa6702ac49680870b7554be181873a807b173c8b8403b807a00ec18d55298bd24ceaa91c16522d9548620987750dc251daa8ec41328ed4ac695887cca3e70e0439987daa2b347cc8ac551b8b8e04b2a8ac679247115ae33c856b0c75543e4789158aa0b08cc36188dd85822372a81c4b30e4953fe36586b8a67b24c4475933c8e4b1eac39254fd8dae479aa57d4af26694fbe9f785baa87f223ca1f472590261c94498923f287f2544a1f539da4024e744a748138d42204aa7dd2971ab5486e36e921a914f) (ReplayFast.packedGroup 6 0xab2452c7750dc6197a415c77914de4bd4455463f80da01ac1ab454783060da2205c8031e4109a63ba840b0a8d096e12d82690d71183636c8660815313843f98ae5075202a43068d4d291e20ac4a888f71a5618fc636482b8752523c4a7916912a223dc695915d0cce4cd45d2959514c118363f9860d1a9a0ea4a47895111ee1cf4636833b1076228433392391a9118361d4875f0e7a134c306948f12a2253c47b916914c256545d2933503ae182c33388ab0efe0cdc2a992b3121a0c4c39c94c72a6e1532306c7f31a9902a657283a905b613843f987ab0ebe1cf4054860d10561b3ca47895111a223dc45c84b123b21c94498833b0d42229451648b998c222e452a482b87520b6c3d5875f0e7a31ec69b833b0962476449d8939125e252c34c91e68c1b138457280a907520b6c3d5875f0e7a134c41586cf291e25444a788d111ee18348b4896112ca2754258872512621a84452c8a5126d27564ea89d7173234340eb86c728a255e4936496594aa52bc50b496191ee2344aca822914aa25844b2893723b21d4c0b2833711ca0c5c08284568c1b23dc39e86090c1a2c54ab784b10aae45741e289311b3e1bc46c14123a7725082054c3a90fe6131c2ee80a91436523c4a88a0902462aea054c3a90fe61de4269882b291e253c8b48a092b2a2a3c2ee84b501523432533c779145a4bd441d4a65875256544228a2c943731ec26a838714dd014e36b80529427548455149aba4722a8a4d4d58918f1237611b944e90eb1d4c984412391ee21f443c875f0e7a134c19d82d7021220ec3c1833105f6199c2a98123037a152c2a4872723d920ae3f98b3888231774a1340a98eea131c05484110c26151a2afc73d2921138e1c58225056a3c82270c0191591101e9c293b32ae9006659587e100310c8e9f493fe86431ba49a84019965a2cac36283211656157c1c98019076a0e943a587eb078623744a8887911ee101c500832309c5101e00c83a511ba0b749599309020a2c9c54386cf12a213844a9891112121cf435e840709665554aa844078d7a302c69382b52aca101c37a432392a21eac39e87230e4253b2190cb2b0d8a2cac2af839300320ed43d883a52b161d2c1e183c5078e23744a8887911ee0c84191882b09c72ad439e833b021220ec8e982fa864700641d288dd12a6244443089510ebe1de426982dd062a4c2495981bd020a531c270942d0aa60c8c2718767232217942a444e39a6230146768b952a9e089415a809d04a90c8e3e38a671436284c367954f1356556a190c019074a23744a888f711a20b5416b9211156a0b54391875f0e7a134c18a93092566083c08294c70156138c1f4863b0cce1e0419083231f063d9c7c28ddb049a063c509455f9656562c56e86c50abe00641df83c50f8e00641d283bd10ea28046cc8b27291e253c8b49595150d157e56e958b1656157c4d4482b8e7a299c513882b14ca20ea4d4c7b10f8e00641d2873d077a26a44a8894f11ee45a43a58a012b2a2c9c586883b2a762d5a586c4d30cce19a431d9537164a2c34371943a91bb1d7c46e49ab80320e943338a650c760fa4a56455fab1600641d289a90abe25424d4d48f164d157e47b958b15ba00641df87c7077a280414183c50ebe1cf44a9894f122245a4aca8d330f021dfc19f833d0abe36645d589ab13522decaa786cf0de61bd424a92be9a672b74500894f22d256543339335150d2d263ba8d5294cb199c334953e90eb00641d2873d15ba0b6c5008ab506760e1c08482f910ea461c99089ad82ce2c6248dc3891e4122960c384569057294c513863f867647622e2c33b02120e1c17c456b82ca1b84a0487752a39006600c8ac888af1cf49c643e38dce48ea00cc01903bb1f84595401980322cb202fc06b05a500ee16e831b01e6509200cc03b003207741c9875f0f6e1cf426987eb07c61b2411b889922fa20ac16a87330f8a017c2e3926d0b5a06f431f94ff23ce254443c88f708ae2ad419d883b05f6228433381091aa6299222bc73d18e2299c19d810905f50f8e3bc801903ba00ec3f584d3072655c43d594790ebe1d2c362812d212e24fc22b856b0d9e0f8c1be837b0d621adc16a87330e720b942e395370b7a51dc2e890cb0f9201c44a989510262165c48488d10a9a560448d956511490f8e00c81dd072600ec26995710ef21fac22b856b0d8a1d2ca3c893f025a425c3d5875f0b8a0b5439987390b8e16a431f948f12a20f8c2c68ab5140255bc0848f3507162e521f1d53727d20f8a2e2c01903ba0e4c01d84d30fd604b4362874b28f224fc84b837923ba1adc2e395370b525064004456b98e22eac5338c19071604241d68f3488af1d2c1c994790d8a425c09687b7047a171c91a832b8dc643340ef91a48077077400c8393021e0b743a787eb23ba134c00c92f128f20b741bd91c104861adc355822300764cac3d5875f0f6e1de42e3892d102e16ac2d494250e7618fc0de820f06561c7c25884570b8a1b5c9a1895310c224445a486bb122e34044d68b95005e10342b54d018d760ad49b18254969334cc6988e290eea4e022e2c7b7180a1dd48c8856b891a15ac24144578ebe2fac6808ced26861dd44a98cff12125592195c01926564bc48e082230d56134c16e837b125a205c31f9425037a083c19587ab0ebe1cf42e284570dae4d0c4a889311ac6)) (q (ReplayFast.packedGroup 6 0x2fe45c48387057e3664627488f87521514a47894f22d21d3c3f68021149256545c38a290a7a31322a2c74f0fda1d7c44785450fd6292a2a2c3a905b615142b3c1670baa22342b3488f8e9e00843f58d128e9f1fb401083a90ebe1cf4270855d1446223ca47895111a223dc3bf87830cce19a419d8a2b144a296c3a786c50abe48e45284a2b89c2157439e875f0752523c4a888f70f060cec3bf86690cce253c8b488d114465654515874f0d8a4cd42af8b9324722e7a515cc6716aa1b243a5855f24723162447c75f0e7a1fb42708a230aba00843f58a5d09aa31a44478ba11453171c1d0488f8ebe1cf4511855d07520b6c11495950712223c39285fb11ee12c4369877f1a52519c5974a2385b61ebc511440782ce101a511c5d5096655ca010c03d0042151e2e1812c881741540c78e5a80431fac3f6840b16062bfc4fd803d0e961b1401f83a9291e255440086cf06b214f42a38ab32756343411186b7047208d401093590bf624dc49e81830ba248c457445478752523c4a791692b2a2554400895312222304367877905b62dd435d84930de6199c334863b17160fa46a9845d0eea1a8c5c285470bf514f636283a90ebe0b6c19d873f070e50fc43c88f705ee4c5c41d44d587521d7c16d833b0e7e0e1c3c188f7287d102e3f587ed007a0ea43af873d09c215743a586c50816523c4a8894f11a223dca16878722d21dfc2af8105066e0cec333866909aa0c5c99a87331aa6280caca8a8889ab15743af873d0752523c4a888f70efe19a44aa8801129e45a44a988c109aa288cac48a2889ab0ea416d84d50a8e2ac226ac6cf07520b6c29e85fb06c61a8c6a28ab088171d2c36284e10aba1cf43af840b09aa113c515895111ee1dfc3339335151528ae6c08321151513563a586c50aba1ec43af844f09aa1f0c1908d331b0228ac4a8833b0f0d13563af82db276213545e4953b16b1102e27082290816358c695440b881635922a3c6bb092635742ff86a30a8d36069a18aa49acb135455b4d63871228126aec4930bfe063c2304d4589264fd42ff4d338ebe0e1c5e486d7045e4d0c49b8951030e50b2695c55d0e7a00f41d4875f05b650fc2fd88f7285a1e1c369877f020a0cdc5978667062e1ccc6a943218f620c82681c8a70779101e3d7873d0966101a5d5c4370a1d159e1b4869d0d46159a50ac45109111f0e2058b59070e2852205c385071228aa01ec03d08161f0c695440b87060ea416d875f081650fc47b887d10f20cec39f883b05f20bdc198832f0f0608045abc55b035a279641b868483871ba49aa41ad835a070a4f1c55b0bf100f61c1840b0bde1f0c2c7923f12ae490494b803d0f86102c1c182290bf61b4c2c7923f12ae49042eb85d1089e2c1c26089658b7a2c54ab58b3288171f0c3af8bab16ae259463983830f8e0e6c5d68a690b1e48fc4ab924129f6163c91f89572482174411485fb112620fc448886111821b3c34d89e513c60b6c1d4853d2762130422785bd1a060594205809d22ce06540c9846108c6080c0a180cd08424ad24b2cb570f862594695ca8f07362aea4b2c3830b1e48fc4ab92410ba208a42fd86d30d9e2eac8c687c312ca176469584bf0ade514c3f98d5c9a571fcc69b49658706091c3e187f312c931ee11986dd05820aaa63ccc6d02ce28b25d5c7c3007a0e0c5d58d190fe6348436785fb04520e6c5c74bab8f8600f462a8b578e7e2d5a428c4bf10a129ee2e1951e941b130463d48518ade514a0e1c85103851f0e1c1803d073e0e743e1873f1a5628342608a7a8f870e741cf838307520b6c3af943f11ee21e439284af18f22eac3a68a0d067620ec17c82f70f06199c08281bd0aa6142c3e191d0941b0ea416d87ed0fd62834114858f0bf648fc367895718e231a42ea9240941b2d545068b5902ce5264a474bab87060e741cf803d175634ae5a882290bf61b3c3f58c5098f30e0c3af83a905b61c94257943f11ee21e463c85c30e9a29ec19d82f91a4f1e0c082921294f7170c1ce839f0ebe31ec1148a7a98f7113cab64c7987061d7c1d482db0e4a12bc1ce839f007a2eac5a8844f04521f04ab64bab87060ea416d875f287e23dc43c833b10760bdc33381bd23c92d5e1c1875f07520b6c392943f11ee21f443c803d067620ec17c8783066203ac09d842b0a2a52ea586c71f0b41286e2098550807b2c3450d80190ebe1cf42ae838307520b6ca1f88f70efe199c39284b1096612bc269803d0736173c5518ba51a5608a491c85fb0da63522551c44f22e22a8cab6403d961a286c3af873d07060ea416d8725096212cc26a84d318da00f46304b0d943600643af873d0aba0e0c1d482db287e23dc3bf86670e4a12c425984d5073e0e743f58b0d129e45a4990858f02ca2d4c8b68b54961b523c9008c5d24722cba50dc3830e7a0ea43af82db14361fb43f98b0d0736540c4b2cba51a9a08a44b24b0d8fda286c1c1873d07521d7c16d950309aa31b22e2c73d05b61712205c2290816565250dc73d07060ea43af82db0fe61fb439284d50962286c69b8c610d9e0e6c2fd8aa384522e6250dc3830fda1fcc2ee8a1b07362a8c5da82290bf61b4ca138d5c95470ea4a47894f22d2548c9904a1b8ebe0e0c16d84d527621ed41ac83a3179608cc36393d093ab38fc81b81811fd5259636785fa92c30e1c5e548aba826) (q (ReplayFast.packedGroup 6 0x2432051c23503dd00f63a894888043008405185ef007a0da41af438d8db6121a029c4930d761bda01ec021007a0ea41b4948f24021d7c05192410bae0e342f785d11412014c26a85cf22e22a8c678872b0d82223a26ac4c1089e25921c6cbb5176254545cc43698042253c8b4803d151e565450442f98d9e1bca0f0c6bb1701014ea478b38807b028c01083a90ebe0b6c17c858312a223dc01e838d00a60da40f08c79266a199c9238d150ace29320f0c0210ebe0b6c9d882e90e7e0e1c0f08a6086d30b6c3af83a90042028c17c803d071a014c36b8583129e45a44a9891112122304363875106d2151499a86670daa13540b38cfd1a92276c33c8d4c89ab29845228a6d0cf22894537438d943a159c60943698ea2254447b887d014617bc01083a90ebe0b6c19d873f10760cbc3c186670402156c31e84d50b9606f41b48a54807b0be42c1895111ee028c010875f0a2a00f41c693350cce491c583438d814600843af82db179628b462a86d72762014c0c18165071a45ca01ec6c705f2160c28a894f22d2254447b8953122223040518021007a1d7c3a8803f15764cd40eb860b0cce0fdc227862b045e014c50681650a0245b49a68313066e0d3c3c286290ab6275a315c6670d8e0ea450e8bf313b6308c36d867911163084a09870b105918a63059335087209449348a228b07028c01083a90ebe523c8f392412686308c94985d70cf248e460445158e7e0cec051802107521d7c16d895110fa23dc197883b0f0608042ad84d514aa2874a91805285f3028c010803d07521d7c16d8d970a2a0be42a2cc6d0ace28b217cc5150d8e00f411982bf04f206f405185ef00421d7c16d833b05f225441af42f98e7e17bc43c88f705ee1e0c1c3855d0ab6293452a8751097e172c17c451584661b1c3da93d0871b175c8b68c6086d312fc17c435fa52e490217cc87911ee349c17d41ad8db253a20b5c16107b105a636d9344814700843e387790e9e1bac05187f482470504a5d40a9808a010c19a40a385f2091c0d680a907521d3ca478953004200f43af82db0146258c4af836902d605a41af8a2d1b2e291450e86bb088a4ec4091838d0c5218ac3fd435f82d205ac4af896309a60ea4a47895111ee21f443c875f05b60cec39f883b06621e0c333866f0ea21b1c31e8a45037a1aec22282fb05ee160c01c835f1292208c314932486d3008401e8053143a0da46cb8a2c86d30b6c1d4948f129e45a41b486a100a628744a888f710fa1bac3af87af06761cfc41d9353065e20ac33384b703b6229452a40a3875200f4010816705b6523c4a791690146014c55d8d9715510be63a7802114120ea4a47894f22d20084aca8a8e835b0be4054874f035a008401e851502ca15145904725a82612222a2c4c10b7e16ec35486b708aa50aa28ac2f90e9e02a40d68021007a014c8c68d971825101e0c68ee085f302a43a7802105f2463453042f98752523c4a79169004256548c68ba4835b0ea4a47894f22d2008453284070a8a1cfc1d4948f12a221f416d875f06760cbc19888f710f220ec3c186670ce2154c0d68a61098216fc3a886c70a1618f4082929e835b254447b878310f20e1c17b872505f206b428a89e48a8b00842a244078752523c4a7916914ca2a3a054c74f145202a4010803d1172101c39e87f8880f008445c82e9048e00f420387f9949a059c0298d9717fd101e1d4948f129e1b3c010875f05b612cc2038d7f0e4a258c4af838d0d4218a43158897126e05ac0b487f891730ea43af82db14561cfc16d83a9291e253c8b4875f1456028c526833b12a223dc41d866703c222e2051c167014522e61d4948f12a221f416d875f065e076c47b86eb080e47645338a1d114a22e2515cc55080e28b20f0c59912a223dc43e894f07521d7c16d805302ce31e40b58169149a258c4af833b1afe476431481e08153008401e8359015200845834a2987521d3c010803d0ebe0b6c1ac8a290152101c5044a298752523c4a79169171e5654526474f8e9e008459c49cba9ce0d5a3a7c0210fe62caa2a2d18d18d9048e3d786d7045e245a010c0211396048c1d4874f291e254c48888c10d9e15143a686c513f2289635d844513b3124c91086f293971fb40918a008a7b1cfc41d41cd839a213a091c02107521d3ca47894f22d21b3c2a2803d0ebe0b6c0b385672b2a24dc111816706c60e1c3f68a87156a28941e9942080430ea43a7948f12aa20044a989110d9e1fb4010812314b228f435d84930de6199c3348a5b247229442eb89e2824727641d4874f291e253c8b4959512a6244446085450e9a00f401086c5025a00fc29e89db16f230fc4e5812293b71b3c1d482db0d76124c37986670c760fa4232845d0d4617ec0c4836889ab253c8b4959512a221f443c83a90ebe0b6c19d873f070e135417c832f06622d5c17b49d987521d3ca47894f22d256542a287ed00422e7401e86c922ae00843f689d913b614f463281238c1628941fb850107a6048c9a6474f8fd61d3c5024a25825a24ae0eb892b0c1507863af832f06621e0c0f0814127b91d3e3a787ed0fd60ea43af82db0ace2c9a511c2392841223e114959507121afc04e85fb11221a6c460886108c64d848b3474f80421fac58e45458fda1d3c2a2888f13f60ea4a47894f22d200f43af82db02ce159caca805306c6) (ReplayFast.packedGroup 6 0xb8c1208380982739040c0903898131b9c91e4bffa5e6167a5f9c7b527ad2256391871b075622548ef4be196ba35642aa8d3c861f1d4c18a830f06352f661df9530979b0edca984bcb95b600645634bc9997e00646714bb586ea51aa3aec75d23dd16063618580976701b405d4bb1836209125d2c38f07792e5e56f80191979104691c94530822563428a4b8f80422b1a5c4c02115852e1e6688021192d2e0636d848296eb23a49724b5d8aba13825acc445146523260a580cf11912d5e1d689f4954710342414a6d81e605ca533c021159929960108ad0935726ac54e4a6195ca4cac5544a5d87561f3a52dd0c91d860a248544a4b97b20ea45f04a4981ba4efa19ac33507fa4cb251ed32b154d28ae36787ce9453050caa34a25876e54a2511c44f0b79286e370945c941b0e3c1bd49258dba0b1c38945658bb2159449249e595520ad454749db8eb24e9494542fd90f20bf24ecd28b13af124c8c149a98dca120a4b2c4310829258e079808902e5257e907828092930b34aa049378bae1d8c9134931873e512a48bc7510c7923ce35c81b905cd23b60a5820b2459236625f85730a9522e64198855172d0996132947c915704d4098876f2829229622286bf013a11842109368912f055c8d8488b830e3f72431c77527ed217e04e953490a302ac496824306fd20ee011806b0231208e2078776901f08f49194767a7fa1bca3a7c08701551b3643882b88327059c22294110b3e17d40c942c18dba08cc16088ab04f91a8622289168d27062c9934477841a11da034c06300d1197e2f08850835b1b040d6464d8736365a320c7b50ecd18ae3b0864c8b271ec49a842958da20a5205ec04f017907561a681d48acf0254a0845238d92455a26dc77129bd0d7e47688f3126248fc3508366864710dc2c941d584360c4a00cc01909620c8c26d835e803307541af832309a61de42b380190b1a15746d087e10b9d07561af873d0ebe0b6c3d7892f1276159c00c855d0f060cec0ea87e11575136e3f08b1483ab0d7c3f2875f06be1ebc16d873d125e236419185670032157449d92470cce203c46681d50fc2136c1f487530c82148c3c041d58fc229540ea87e51a6d075639e87af101e23342ae84db07d224bc49d92470cce24c442f81d507060e6c3a98b990c8208a40de916719e1159e3f3835e8a471b7c3b894df0cbe0ff410785230ba24bfa0eac73d0ea624c4497880f0ace23f449d88cd0d4e1e0c3bf84df19e20cdc3338669020a124c1898d350bf207540e887710cbe174497f81ee8b8b1b7c3b8820f0cbd0d7e191802110761a4c1af873d00421d3c3668a771a1618ac2e286a10c4e32046af87530d8219e499a863d0c762eec0de83e90712459c43184da8e9f0c8c01087eb1a7d18ae1af80210e7a1d7c3d7855705b61b0449792d912761d4c31546cd8fd60d7a349c35f0aba1fcc270435f86be12c4366435f8e9e208c00c855d0ef20c8c269858d00421d7c349869f0d3236843fa87c10f7a1ee46c98545117e248c44589d9148e0e245c1835f0b8a31221afc73d09a60d7a445c7790646134c411858d003215743fa8da10f82364c3de873d00421d7c53885c5071231f45db835f86be4f0c305474f9116208c00c855d0e7a00843af82db0f5e24c4497880f273e217c49d88cd0cce1e0c26d833b07d21d3c41180190ebe1ebc16d874b0d8a159a445c823003215743bc832309a61634010875f05b634e452b85c518c61fd43d7855d0ea61b142a2839d117e23f467986bb0ace1a7c6ae8d928acf157439e892f0acd20ee2588b168e9f358453b8d0b19021aec3a7875317761904114809d0712561a366c32300422c5a2b4c8d111ee157a25ac3a715490c8e25a87e5096a15a42f3877325fe131c19186df28b90c8e41d84b50ad2179c3b984c709a61d7c4458019238e2ce459986cd0cd2491c4a089090c920ff4191488b8fce12d241dc7e1096900fe362803e896b12d43f9883b2afa15a241dc7eb096b12d40108b40896b222c41d856909a600843af87790fda00642ae85c5112e1aec249866f1352124c1ce84b4911f01bc97c44b5a2da562425a8bb3125a0e2404e888e912f008457c488f9c9e52cc728488b80422cea41dc02114151d3e363873d09a60e6c1af466f8d9a19a433745698e9e15a4590482b877254c22b4c7e10ad11d3e2b487e50ad2134c3af82db06b220ac00c883b02ce1f842e48177167235d43a7483b8ad220b63f08a0890571f9c2b445c58e7a1d7c19d85c528821e0a2b4c0210ad22c8a2c1c6cd0de515a62b4882b00321fac2c1482b8fe615a236ac3a7179915a62698779104600642e387f500421d7c16d87af025a1d2c362838307960e7c1ce86d51b160cec5178c4916ba059c2b4482380421fb45a04569845215a23fdc75f0cd2559496592468a8b1b143a5855d0e7a234447b85448ff30fa43c2c66725511e06599866916711d3e39e8d7f1276491c333866924722cca36ac55d09661cf46bf85668cdf516492345838042160c31395151abd160e2ae86c10b0518ae3c1833b190118a616d92808b0712cc39e80210ebe0b6c3d78d7f101e24ec466877f0f06136c333833b07d24d046404567901e24ec4668545a90a491a28ac775143513568a783698d52455a1afc77903ae4cd430593ab096a213c33395370d6208cc3c09477066e)))) (q (q (ReplayFast.packedGroup 6 0x321613e8239046e05ca525ca4b075a0eac64249398a7a4d1449c53a5807e1cdc17282e3046e05a29cfc1c127b14e3639887350e5656129bfc13f02492dd62f78b7499e3035c67848c9884e232222cc3cd08b1214e368885289d7057c27550cd81de43328a8c15b22a10fb602383ec9a271ce468944118bca10425c3c4e1170d15963b1856485831b0c16051978d6a465a0f4c08f03d1203e3db880ea68705440d448958dae225299cc73d267149fe076927e9a5f1064ab0410b82fe042a1cbc21527c1024e228809283f71d4c1cb419f83f6067a3b9c5e70ee513262648d2e8fa317a43e84c09877230221f1c3b907c50c563a9831486371d4c18d51ad897e4d0a695c5e71a552df6166839111891a5e34b8b7c9a031a8c68048538d7a214a3adc2a9235919be3ad866ea32f1aac8cb53718d8e4eaa255c73f0955286e3ba8a1a80771d4c01d53538e824dc23bdc7ad0ef54d1639f9436934f1cfc9a94015828200524c4c75328490f8e11983e284cb0c44132497f8e824dfa3d3c049009e12144d387a70bda013c024844f090e1b8436d86cb131226044ca898d126e254c488897d09261aec379866912fd1e9e4d38049009e4d8c24285d122e21e9c4bfd34513451e9e4c1897d00c6019c3bc89a3271a25fc2cb8b5d0e7a53049e387a6a71b455c9a8839312ed4e163ba9422a70312fc2b992f4a6c71a9c3548486a6a300844ba53458fd2266a9a1c04f009615cc3b7854c85e3013c02584c705e107a601f824103d14d0612f8271265b120423d86b8a4ff061ca6d43198ea60c628c9c531263d22d645a8b5d1652155458948b595fe2bec2ad8b0482a7054c09881350a86505203ec24d031201f240ec03f232513ae907859487ff056c27591508023207445a927f00220ffa1edc3db08320fc23cdc45b0f3520162108037019e05244025327806202fc3fe5325824a4f041d74d33807e08f4a3c83791a6600bc1ef8d12a643020c2d48174a62f1edc16e9464a61301bc036868e9a8f1d643b08d46a5f31e343cc8100a5eb1d1c2854d7f887635fa979c033006236ea4a2c0891289467ea92812a9d770a2c14490ae9d5f3aec75782871d891316262919ea5cb124c48e85d311d223e44f14607857e4d540d0860705fd094e35e8225056a094a0bec02702f94b6606180c91b6d4b260a0813f21fd34ce01f947925760b94901803f0e661ce46998d2f005d45e65968ac907522b72272c75305c20c6a05cc141024d024e11f80b901250e5e1cb917889bb139438b84dca58b0f0c44c5279807e012c93c4f21818a02ca401c32729b118a611283891e42200c31452af831605fc6f746a58f5a1a924cfc6db0946177ca22403f807e267a94fc2f305de38fa949c2ef1c814a063a99178a4eb0b649d852698b5a05ea933c10908ad49064a9891105f11bd636786f4a47f13042df85baa47b143426085caa4770cec16b82f6a46b010c95752338f8237ca918c71b244d48b62ea928aa4431b04321521b9e0e383c0c28fcaa4271ce428752118e4e1cc428751efa92616728f6cf0928623f32775cdc51dfe06047754f2f82923cba3b9c773274d477e3ad8669248d47462f49374a30f1884806403f8e9600fa8bfc6f108524ad28b9c06d00e252a40525151a70e1d4c18650cd827a52d2275c4eb09fa1cea14dc0d705353e0e28d831c9b3f03bc0914d9b843e46e26ccc39125d1365e0fe824d0512510a6c9c07b0ca50fb620e83ec9b171fcc0d44d85864e549a6c1c15f0351360630187c10b9535fe38893f09aeb0a2c3294d65887653326b1c15b1ac310ec2ca4d5f89ee17225cacb95013a33b204fc7e90b9101f603e80c9013d0a6e14d92c6821703b40854d5d806253ca45cc0b31172206a085c143021535669d48a0a987729dc1c38ce89433353450c46d58daa30ea6a6cce9071229da6a4c21503e12ebe2498bae9a8b0bb417790889a37346c5944d3f8cd22cd268dc4e11a3505e621d81789a7b138459444018d4e100269cc6c70cf61012004c43900112dd63ac85d50e7a2d745ba94629a6f2d743c14d35897e1642470c17702e6130401288e09a571dcc2638d328fa3113c3e84d298dbe1dc4a114d27886210ec2414d0b9a16175c2ec8d429a1734c42ea8d28862f342c570831716762ce43f68d26862f0c5c59d499187264ba218bc5d11a6a34dc5818b3913221c9c39987570ede2cdc5668b5d0d8a0c5c4a887cb29162a9218bc6c50f0e50b419b833b020a2adc1c98316932345b40b7899102e2131c3da874b1a561cea69bc5d1089e453c59c484f8d8e073c4274d358fda2ce2699c04b009e1542695cd13009e0b8c8bf8d129a4f2c442eb8b269a2b0b741ca934c9a271ccc8a8462b857e09ea19ac76103c61f2c1d6895312a2242443e83350c55342e3f08b38852f0a5c4a34cfd814e02b4361950099e70c04a324cf181aa338e31f83d899a32b3c1d68aa6997f2c7c2ea8b3e941b0b745064cbd8d921f1264bd10b1cb606447a04c7d841252aa63cc20924cd31b607f817498c7062c72647d18dca123234ec69d0fa124c6364893098b31aec36882b510ca3c8262ac7530f6a1154a2a4c4f8ea61ed426385e70ee651a2232c7610fa1117e232869508bd1e7e1d4879e981308cc6044c4d843e0d5a624d40906f60df4396873305ca1aac3588243127e51dc1ef802e9843) (ReplayFast.packedGroup 6 0xbf44d98a63146e29c452389f10f5a111419d86bb0da2427c8788d890dee0a3448749b393660cec6588cc1192a2f743d684450d761b4437b892111d622f493894110e3e063c48a9051051a407a4d9ce45031e40ea406d3f100ce4f7217ecd91220e363c72790a71ad6411c6588cc1192a28dc5ee84450d76062c368828d05fa20324b3c39305d2077c1e986c528f21d2c3f587ed0fc2425c9f889b7009a259c4d989c913d22c324dbc39328f21b143a582e9212e4d940ef87e90fd6147431e91d7127e0fdc09684ed0f6226dc39d82e5005e090c9d649b7872651e4362874b05d2425c0ef87e90fd6147431e91d7043a1fb49f887330c9e1954974837905a61adc678848683bf1b141c9936528f21fa43a587eb0fda0ba42e087e103be08dc11e8243127e425c1fb891313da0dec172802f12ce27444d989eb13d226dc1c5887693db1d2ca3c86c5119e211c0b289ed108e2e0a0efc6c507264d94a3c87e90e961fac3f682e90b821f843d8837906fa0b9463f917b127e425c1fb891314ea27a401780890552077c0d08b8397062ebc1c58bb8975f29ac5388493148d2e0e5db8baf17052ee657c809d1c6639347138287184a124c60e49e993a227ac24989e894eb51e4362874b05d229d4017804d00c6259c4d989c913962c361c58d6a94eb1d2c17494790d8a425c0b287b101120aa40ef81a113db27b4548838b14c629c452389f1088a2c324f6d0c5220e429c7278287169a306c5fa4913a61612b44e580e307b12196362839326ca51e43f4874b0fd61fb417485c10fc21ec46a789ed16522cdc6848a7509261114432837906fa0b940b2891318fe45ec49f8bb907ee2c340178c270dd20aa263fd3bf2aa6338a489c3930fc21fa49b28d090fda2ca43a587eb166e124c3628a7510ca0df41bc82e5198a17046a78445274227b4a3c812d05d21ec41e983d718fe4f746b593ef122614048d8863b00e64eb48eb53ef85da063481d53dda6160ac49f883f9255135ae8769107064a429a63fd3ad04c1244e1598cc51a121aec53a838b1772465416588cf184e4efc3688c7f1df21bdc192828d123e35ac4895365872604b43f685c10b8d3be6780818f1b8d31fe77c818f1b7d316679a8f29064a3c6237cc6bb09261be21fac3f50b0e143262bc6d10de50e661cc86c9046e0e4c93683c522f92e463f08a90961b1af43d682250da20ad437b892111d62c3448a45c1872604b42e187e10b822c2243bc22518b11d063a082d706761d7c43b45c18b82293e3f087e9167d24ee1da9194919f47f40f74865844608dc11e8bb918ae309a2e0ca4f0e9617045ae886502121d045c882d706761d7c36288778f0624ec467887709ba4d8417d4c57871631625c8c7e115a5137e468942d0e36137a527c7e11415234e468936490cb4fbc9f087e10fda1fa468d8c7f09261aec4698c57265630049ee8a4f0da24fd40de8865172131fe3f087eb1675234e3f693ef0fc21fa468d93e109261aec4698c7f2656309c53a93dd0da24fd40de8bb910cb027411282b510ca0952469c7e114164fd43f08abd27c21fb49f787e10fd2346c35d84930cde1d4c16e93e90f7a2a4404e93fd11a6250459a855f0c822c5a9fec6bb1182244422f87f90ecd4fd63f0839515794fbe2e193e9872604b29f0c7e115f14f761c982dd062a26241e18816a7b31b249ec84ff0f7a44729ecc7bd1ca50fc6a3083f0a61701cc9854c1f8436087c18c45838d76124c2c14bab9756142a5dfc6d30d9e307a08ed52b0b7603dc08e46d58daa0ea41d68bbe814708cc051535d862a0b7c0f752e1a61e0fea956c031019248aa094c0430252107495651ef8eb217543e4517f86fe50241728168998717f40c094108d331a6c34c954a99770d942ea92e0994b0d942ea950e880b1b1c20248b98066050c06687fc8e4b082c8bf471d83fa22e234ec32702551a0622785e5068e1c92232c23d076a0aba1b2c5d512aa1f342ea895514564d7423283650fd625542ea87cd12021d8c34044658fd617544aa8465120232ea1b2c7eb0baa25549b3869c86c7059c4aa889306c61c8c1b2469d9202330a340c68119491196369846486cb47bc1b2871d0d393f860b38fe0a2ef45dc91453d7887a12b29e8c5f929ae1bca929c2b524a51a863d686a0a78f0fdc08a802ea6b7046401481d89cbf02ac056802326b5390e01880371cc2390c3be8e5e8c8f398c71686471cd9387604181729bb300c401a8e1d1c42146c6ec53c385ca480a9e0c72306cd0e563638237072a4bf40eb926ca19b04fc193937f2a4a46ba221c329088505e606690cc807f00fc0bc4c49807e3122627c03f189d315601f8c54988f00fc62348e1807e23825dac03f176905a601f8168a77300fca7151f5807e47d29d9c03f27dd472e01f91ca91cb00fc47248db807e236a254c03f0951079e01f81e684a300fc12841eb807e07aa05ec03f0179208601f8820856300fc15853b1807e517a977c03f25dd205601f8814a75b00fc9d64839807e20e294ec03f25390b1601f82c4a2a700fc8a94e95807e3a52926c03f2499253601f894ca2ab00fc8aa5203807e480a8fbc03f23ed481e01f9206927b00fc49e51a3807e468a017c03f005d01de01f8076a7571edc3da81769f0705047c145658dae15929d4c1fd0412427a9a2c24d23f5387e12682491c3d)) (q (ReplayFast.packedGroup 6 0xfa427985a111de23049b4809d172a514c5d444998c4e19a449c444b8eb20eb4a7e8951129e21f447b88eb06621e0c6cf927088930a544b387ed08922bbc0b683930d9e1cfc52385d90676111480f88ef1282254c938853d11421f2c0b28667243a26aa224c29502da1b3c1c987ed1882111480f88ef12a649c43e58165243a2f1a14ac16d0d9e259c1c987ab0d8a175477591ef12a625444a78955121223ac4008a21052a278c224859d0b360594220869f2812269c518444993b605b42ea89670d9e47bc4aa8801052a17f4510895111ee21e47758ab10e461c5c29e833b0cce47940de867c852b28840b6896707261b3c8f7895111ee21e44a9890910ce04b4775875913b6170c3a586c5092e126451384410d3e112c2248a3528f226e438b8723096e12f4518853d0676199c33486710f0647942b181bd05ee0bec1c5803316ee24ec44c88cf0e66541c5f689cf075a4e2414a4a31901e28c24dcc39302da04b42e189671dd62884513869f146a1b3c8f7894f11d6254c48489510baa1eac2ce89a702ca26e490e917d17823124ab28c42946b1b3c8f7895111ee254c48487590f560ed41e383c3078a22b451a89a7156128d638b84b7146214f419d86f10f0617dc8124a31987a2f04ab295211885289e510816d12ce0e4c36791ef129e23ac4a989091dd61754519859f02ca502490e8a9915d65594a908af0944305b44b38eeb1581259e3f587ed02da1fa45948b370baa1b3c4b38c93088a124c80f88ef12a648c493e496782da1fa43f68b290baa276c3f58b372412255440089531182253c475896715e9276e1c9812d0b861fac3f6816d0fd227fc4ed8a3516522cdc52185d509261b3c22290372411276e3f58a050fda0e4c09685c313fe05b44ed8a211dd6289a4edc16d0d9e1fb41c9812d0b8627fc39f9039146228fc19d85d5148e276c25b86670cd228ec91c8a40a07305b41c9812d0b8627fc77587ed14013bae22286cf207247ba6ddc187031236ea75bd2891dd51c76144871c9b673aac75b824b1b6529462ea8a508d3312cc2ea8699267949d606f8cfca2f710d42565115a22a20b450583a913e9445616e89f6a0a30c048d45039892640de4a9901f8d762444460845d0ff21bca7a0c2331e7b1b1c35c4ef98ea654ba720d3330f9534ce25f85710a192cc607993768823266c2e885d7230247d4589816f098e10445989201074a34cc668403f809200fa712c43527e1387e0d881d89c371cb439c85069c330834019814527cd37d60a3814b029a3bf26c8c6ad0d66121a6c7c4ef0b913626044808f055d028605080f302ae46c49788e1c9ad72b3419d8b3680bf01c402f4d4f8052008c1224c598e76316435c4d378aaa24dc2eb918293af155449b85d713ad296636785d714b134267768fc5031637d2678d0551e8205fc8004c55804a31524f5c9eb14fd33860db81f2998705140a48ed89983059c5704ba79ab22b9a52cc49327a1294e52985d914b12e6e5cd85d50bae2e4a5cdcba70ba62e6a658c029023132863b287610ec6328264ac3a70756325263fc18503023c0202cc32700b126b650089ad15b92f7e5c18bdf1659318e370848698b306e41228c5580460b9a523c2d70eca4cf24adc04d042a01da41fca47243e0fec41f436382ce0e1c4ad8362983b2304475880112cd2ede70f8bb6983706440c78f0a894b036496383b502ed127e252849f00ed2f7ea9e8b188c530ad431449c99392382482281911e0127264e4818d1df128be72a8f3d0316413226cd1151e7a13648914a1f870a0e2451783a9143d03ae0758d8485a701bc03a82d291b31dbc46c4bb9959a0eb45524bb7a10a092c7274baf84963942352c3890d492e0e5c18b230ba62c5a5c1c5d70baa2c2a4f6caad075a2a4a4f5c9eb13d92dae01b80350062386a5a6cb4d19c232e41d38c1c969b2d345ef83ad19052d361d583a917ad2d161d48aaa966b0eac1d38ad2961b0a1c54a432f8eca0cba41fc1b30c85064e478883f032529d69498e1894e3059c65d4a47805600b41734193813a1afc0c946a584521afc3524a378d7e1a824f6cb6b074e2d324f5c3ab07522d124f4d16911d6059c2b6859d0d464f024e8c38724e927266318f34936f114c22a802e92cf111435d84931986167a3cfc1b90d711706012806d03dd0e662298c5481fb03f43cf430f861e1d4c0388219061a417a0b6c7ed02d9077e20783e682db1f8457c87eb0fc22cec9f485c10b8e0e4c3f085c10fd20e640ef932b05ba22b459f8b2d02da08dc97892fd258a0f1443a917b022a4dda0b6c6bb088a1eb424992e515561b4454882b5044a1bdc58b891f2a4205b459a41df83be1f8455e490f81e605d2432c73d1a6d0e663f085c11645077e3f08a4f15a61f8457c83930fc217043f687eb03be0ed41cc8b2c8cfb0bdc0c682fa87330cec39f88ad16462aac59d8f8f25ca2cd4a908b16835f54848ff9239005a06bc33e83fb0c850bf611b917a83bf0e4c3a587eb0fda1b1417485c10fc251e49b2886503be0acc1e983d712ce45f444c919505960e640b282d5119e4efc0de880d05fa2ebc4d9833b121e38fc84e90eb206e062c1968c59290e3e524d9ccc1192a124c65c490f85d20cec48789b31c823814196818d1bbe521c6e149b38322063c77e9039290e0cb47b5490f9c4a063c80c42fd8e7e) (q (ReplayFast.packedGroup 6 0xcae2598cba85ef0bdc67c42fb9a7a2efc6528d4723ce254447b82fb10ca0cac6b58c688657477c58d42fb995e2cdca058c1085ef2fa467d8c8b0ff633da161c393015204b43f6916d0b8d087675b818f1265005e1c986c50e9651e43f587e9002e08c4865821d0fda4c6200bc0a9072604b43f680170b8d0a163ba854c843b539c1ec851d043a18f200bc393025a1b143a59479127e02a490f83e1212e54dc3f587ed0b52005c35894190905005e1c980a9025a16a4362874b28f224fc84b822d0fd61fb414293f10792005a142c6c50e9602a41c99479243e00ac09685a9127e54dc3f487ed045a425c3f58913056e432c03692c7090908b605483930fd61b143db83b5047a51e48ca822c84c30e4c054812d0fda171a116c74b0d8a1fa449f9097243e0f8419586b881530e4c096874b0fd61b143f485c3115a02a41da823d127608b48658261058502a614280a913b60e4c09685c30fda05b43f487b7065e2ca46328cf51952302c39f86bb06760b5c3e584ab1f1e254c4a886671a822304430887923ca4aa427181bd07d22e7417b82fb046e064423186e108823cf2197c16d050a1b3c0548393025a170c3f4832f18d630b461f8bc50f961aec24989531212244480f95650dee110463382b50dc247845aa432f82da0a1436780a913b60e4c09685c30fd20cbc6578cfb18221f2c35d849312a62304430891109c650bc37b8ba30cce0acc95482fd07d2025422f432f850a02a44ed8393025a170c0b6832f066219a419e8be917aa160ca1e853c867b19a439f87590d9e390464585831246248448f890711ee21744a586490eba1dfc271948f25160ff464e855316ca0e942e891bd11310cc639f8cf7181a32ac249833b05ae12ac3e5866712a625448f292a9118221e40de83e905ee0bec0c8845e865f0a140548393025a170c456816d065e4aa4333833109562b1a198cbe9066247aca17432f82da0a1436780a9072604b42e188ad13b60fa41978be90d76124c19889531182244422f86f7012a027415982fd168d0cc649b952118050cbe1c9812d09da13cc14280a90b8605b4197893725161f2c2e8945319390cbe0b68393025a170c05482850e7e1d644a888f7065e2c2c2ad85d70f06276419d8c8a865f0e4c09685c3115a548214ac2b3012a0bf2142c0a9072604b42e187eb0fda1b140b687e918d2350c59b8cad0e7e0b5c3ac833b050a303c1d687cb12a2255c43f887911ee0a5419783310a7a1e0c10086670ab6158433991e5121606f4417868505f50a164ee844a81530e4c09685c3115a1d2c3f587ed0d8a05b43f4896701520a145978261067a0ed411e893b21960b0e16191a4867b2a9419f81650da60cf42ea91ef12a625444a7887d11d60f6c6228c9106860be21edc6d30c4e11142cd872307b60e941d6917d06fa2da41118a3687b72adc14a8acc867b32d41d687cb24c20cf219fc6d3067e0d0c22283db196a0eb460c43db8baa4d1c8f7434399220eb45f7433fa40225444a7887d11d60cf42ea8cbb0b3e1c8c2228c4519220a545f7433d98e232d460c82f985ae0a5619d81e3065d0a160548393025a170c45687eb0fda05b4142822d052a32d460c9521075a15946984295872604b42e188ad045a05b43f580a9050a0a5215bc6e10f6e0de49d68733284508b611e822c852b2ee42ea8cbb06ca12dc478859f088a5484677428581520e4c09685c3115a1fac0b68165243a0a1411883a506ca2bcc4789521123a2c42118c37b06fa08c439986b1284508c690e8230850b1fac3f68b26846345f462440a992ce0e4c09685c3115a1fb4362829508921c5c25b8285015231044e68ced067608c467f844b2a4108c64e68f8f08962faa054c28508921c5c14a816d0d9e259c22286bb0152407c4a9948f0f9608c4334958f12460be2118c7ed056d02a60b689670eb20a1422484b70e2e0a5426987ed09221254054894112a61f2c11882b7954208f41168b24846319a4450853d0efe0cf419f89bb137a0c72054c495092205b41c9812d12ce1d6435d8285089212f425d84b70e461c7c38b82950d9e170c45689db09a61fb436288c112221a841118343093202a41169521180908b61c9812d0b8622b436287b725d21b8c39982e50d72508c90140a9892a124435d8759075a1f2c4a8887d11ee02a41ed822d0ce20adc37a422d845a08c434b803723090f6e19f83da89331d64637898b13be278419d844b182e0eb43e584ab046208b44a886710fee21f447b87fd07b70cc40a087828687244448488c1092a1aecab286690c96192497681fd2a5a22c445b88a910e20f6c15c828d813a4da2142c449096e1c7c38b829502da1b3c4b38759072604b42e188ad09a61fb43628c2f138627046468c9f088a1aec24c8bd72a4232cc1468491092a0d0c4a0890912221a84325828525d90d0e33488a10efe0d041a1831c851b19a435d86cf0f56407c17c895312462484a478907122a0a343254499938a112a224c2950fda2b2414a816d0d9e259c3ac83930fda1b142248c41137e11145198c5b08962f1c1d694fd12a6253c48488eb2aca49c42b58c6e88970ed4974880f28f24f0a224c449052a05b4367896713b60e4c09684d30f561fb43a586c50e7e0b5c19d8a470ba2176457784450d761244225849915420ed449d92e925c651e449f873902ca) (ReplayFast.packedGroup 6 0x4faa4edc9db14633c3470a81851f9d24ce31b8932944f1b1c051827a93c31bc448989e1159d097e12f9302944306147064a1382b64ada4f0c6691595277e30a86e72aed27760bf8f4a93b74a3c7a949cf831636da4e6c751280927169018486938741dc85b82ef1e3d2706172802e84e73e54875832d2139069e13981a6937f1aa4a0b49bd98aa1cea4ddc02f240e0f9a4dcc7a10d2d269e3a89558833b06748e493f892cf269c4b38f3705de42124d3c96705da0bac78a41e18d7a07822c2c1490b09259e8408f2d05e643b24abd2a9087e239a49dc033006e00c46e449338ea23f440e7850f1a52481a3a4c749126515960238564827704ec76c813f1df922de45b8e36926f01140218f668e9303343a449338e9203440648e0c923b00cc01a80311b792456242843111b5200e2189286840f200c1034913922643c47d483292155244e4898f97064a3e2a489c327065a427a485c72d2425241e10481fd2031124624b849115dd24060ce8843104a00e49fc8f6290ff010c43f48e78d1e086ca6148db8dca1224242844d0829220e02188828d23033434848a991523c122c1c5830d211b4e0a186d28b0703442c1429580f6471414a8843056a528245bce610de23972458c8b121ae106486c48b1884a107c86a48a99df61bc478648a1a64e49743aa4883808e01147c4487f808a01047434207a106081c8824803840a0834849477f80861dfa3fdd229273637ba3fbc5f50bee438a3bfc0411d05137e10684de85f337d4797413b828a050c09d8f6a85ef0be417b475d968a2f723a4c749018e033c71c47499c06032c8164717a406462234fc69f1d4602fc70140c181821c5c062c0cb018a369a38bce0d017e3a92060c0c7019e03046da46d3829204f476d46918e921a4475c469f818e03046d64697887e165233ecf17051e39da339c32929e519c609f8cc28c9334a40e892068b3b1ecc36f82a911b5160e0618ea487a333841e8831a833b050c0ce456ba29217dc8a6456580823a3a2b1c0c30192369a2afc0431f0514761a887f489c703648bd44df8856533a24cc287051639d2224c0ef2199110e36387450c7510462eb85d314c50f860aa859487b70ef41ec43438f661ed42f6433f860a0ffa198ce0f03123f2a17ec6e907790bee17d90b90406420a17dc205041241f2100c2fb0402082c0fe90a284030bec84a820121790bee0ff820d0412426a17cc201041a406217bd02303fe410a161d02103fe40fa15bc2ed05e641fa14ac19d24be02c2130c20d288d04be14c821103dd004e1028327025e2204441882f1096004c092425382760c9c401822daa4a0d120d7c74b0d8a462c95440a989662dd200bc22d01521d2c3f587ed0d8a05b43f48359002e2cdc5668bb905f21d6413083171202254447b82c30cce06bc5a482f6835f2b3418b890112a223dc43e8b370eb20cc41978864802f06bc14a87e9072605b43f680a9045a005c12982b70e961b145608ab115ea0ceca478b5d0f0e254214ac7e902da1b143a580a9045a0bec12941af8fd20e4c0b687ed015208b400b8253056e1b3c3a586c50fc20bec69e81af12a61f3ca478411197d06be0b686cf122206bc14a805285f72b0c54d8ab3160a0cec255873f1f1e199c5a48b00856f0e9413f947911320b9415b8ac3075a2a6a15bc6bb19a234f45ae849313b219bc50985d1075a344c2098aca84a7005c11b822d01520e4c3f686c502da1fa412983a519a22264172827f056e2bfc45a8afb0bae276215bc6bb28f234f42498d370cde0adc587427f95820eb454c4253802e02a43f6816d0fd2094c04a82fd05660bec1e9827e85f71b3c47391e912a6244457f805315d109fe00b83930fd205b43f680a904a6025417e83c5265208b41eb86c5046e09fc107858d0e9634f417d8759291e2d744a8910920a643cca1690ad1f560bb40c7844284a71d2c36282531a7a0beca478b5d12a625443c381af11a223dc2af8c89067630f2129c8e723d2254c57f8ae9035f24444608493285e1fe422f4017845a02a43a587eb0fda1b140b687e9002e0e940d782f704a60cae69e8afe84a7094c47391e912a62ba448886cf0d76124c37b8a9b056a2a0a129c25305f72c4c69b849315e9094e367874b0d8a1d64a478b5d0e7a254c4a8878709be218448888d111ee15142af92470e3e199c8f281bd04a630f45e18b530d7634048af425386760bb45b1825317a50bde1ac8b37159a1d6417b890112a2234447b8b030abe21946b58c5c85f334f468b42f7862e342a161c53d248e31420d7c22d01521d2c36281af002e0e9411680a90fd61fb40b687e9177e0b0c1b982f711ce479c4a9895110ce21f417d833115fe2efc47391e712a6219c17d895110fa24445df8a9b06562d845a882f917150cc65668b2f18a20be45fd432b95361af492982b50cd21bdc2498cea85f72cdc5c68c9917fa500c68e42f782ca2efc3a58d3d06560bdc433895323ce1d5c5f98d4685ef059469e832b177e1d2c17b8bf30eae479c4a9895112aa230448888f710020bec1988b37285e124c33392a907d2117c19eca07013a2a32198c8f71a7a1d2c3628b5d0e7a151443284df09ae0cbc24991df0bfe117c0c58a02865f35ac55b42fb85f6219419791df1ad63112197cc430676323a17dcb3716fe341c649940317e10bde69e82fb05ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ae03380630b29073e23d8296837f09ac931416b886e47b202dc2711d5e2e3486740598dd61f8c3f381c100b210ec256405996d21f9c3f186e500b2056c27d85951372016c69386a92555016e3f3805902b62da44dc84fd0f661f4c5f940598dd6016402d81bf0fce1f8c58d81c10dca520c22792c70906349c97f83b90ee225948d3816b26b106fe3f387e3163607040bb885b076e18540e781f302d7485411e9306811b1304511405b8fc205ac27580590e9e1bac3ea87e70fc62c6c0e087e116d21b941e583cd077e18543ed891510321ccc398808d14460e8c18c86e50fb61cc439386150b96073c28789df23361adc241405989d61f9c3f187e102d601640df81c100b62e2c26d41bf8bd22da402c885b02ee1f9c3f181c102d6016c3e987d909d62c6c3f087b30dd60f341b7838f03b22e2c0df881909d21d443218c0b26c6523432c8a09185a2fa41388aa109262a620dfc16b0bd22da402c885b0fce1f8c58d8177071e07643e9836f0f6613a4278405980b205ac3f387e309d61f840e08c3c80b330fc0b0815500c61f4c3ec85e916d213ac3f387e3163607043f0816b0dd60f3436988190b961d4405681bf08fe28248e680590b1506fe05686e50f661994620890b0a1e06fc1d18319041e024c3244c4189d218bc0db8c41265a0a844a34c41890e1adc90182af28b51b4e27587e70fc607040b586d2987f1f8c3f381c1137213ac3f0816b0da630f605687d5843a2822369c5e90fce1f841e685cb015a30b43698a08837f4b348cb8380811b48643728c3d01761f540138025011a07bc69381bf0905073e37287b3122a251c05d86a9004e349c4b281ce987b1ecc90c91f30d56251a616ca09183341943bfcf4b0316399a0e2c77f20da40fc7bc8ea71c22083419381c5264d302e080937480b304ec21b927b25b24a8473880591f992ea68648ba92061300e6058c031b82063c78f4c0ba04e380c0c88efa8e9f4dcc372874f0911302646f91f0980b3ed487d90b31da21c7609f871c9807062c0c68e32944f0b7442849a99352289c72981811ff1289e0c18a2697f73d4c0c58e6c97e713ec55984f097d32fa48184b5182ee087251bcb51146d2fc60218fb28b0f161c5f88ef696ab2d5495781811b812fc60c58dfe97df3ff479f81851cad2fb653e82b515292fae0bf818b1bf1273e4e78e8097d338f40c58f249483290482746d3a39a1bc43694bc7848600ba5e1d065223a063c7334ba9831e38f25cac44921912e361479098971716a42e54b77830e3f325bac25120bd2da63f187e70b192d869f2848885e7270c17982ed20e92b0e1448ed08e3b0ca438e416b8fce05aa4f0c15b278915960218564916f0b7c18c44e7808e010c7b94037806e00c445b416b82d61f8c2c64437a51e3bd40c08dce82d705ac30987e3038210dc9df843702d6184c3f181c1014e021c27389e10b7a2da24f0c43702d6184c3f181c1014e021c11c87b30fae1ae43648a14886f05ac30986eb086e1f8c5b08ac30ee22782561c16b086e2d8456184e709ea467436f84f30f660afc5ba825b25f52dd69bd8479036616225b4c7e10b952d8e78281911c192b0e3ec8b6102d6184c21b92d70fc62b0a10ec21d1d6e36ec6f58ee296c305ac30984370dbe13cc27a87b30f820efc30a86c70c86097c2d385ca96ab4abc7734b539be2062c7744b51a4e6395c0c58f3e969306340c78dca964f0e1c6434b1b80ea4fca50ac5e90b95161e0bf81811ba510de0b58613142a01cc2c38436942b05ac27984f50dd61f8c33f443188620ffa33fc6c71fa110c61828a1282d71f9c37587e30dca10c40b5941303824e7c50a80a6886305ac37287b30cfe056c3f181c11ac616542188d27090a1aa458d8a3f057e251a58dc6e502d619fc0ad87e30b2a349c3548d630862121496b807503821ecc1cd8119005207cc6048946944f063c6fe49a9a09638440c48fcc91b7379c0c58ee08cff1f8c0e0816b0dd64e7c33f89e10e4e1cc43ea877124222eac8cd88db13521aa42289195017527869cf81c10dca1ecc99d92ff078a28fc24489db8d8e251a33fc6eb0fc64e7c0e0816b0dca1ecc33f87270e621f543b892111756466c2ca88db135201c435486b71af6343c4ef8946926741b481886f120c919fe0b583bf2675073e3729419135105ae37587e3039e1f6427586e50f66504c0e0939f014e1144a80848704ea09b40b58802839f1f8c0e7815b086d073e3f181cf02c210da0e7d1930fc213ac0e784db8d2628220e7c6eb0fc61f4c37287b3079a073c23f9341139a206433f8a270cc9073e3a885e9072205dc27583cd0fc21f6450491cd07c61bac3f1939f0dca073c4df8487280a206432c8aa904e33aec75741cf8fb21b943d986eb04e2097c2288479039e10fc49941cf89b6276c0e790c113c12c464fc8493140113ae31087e309d52c3e79181871fc52c2e0c58e62901705244054aff9c1a06247e4433f867e544221bc9b90b2a10dc01e4ac3a7da05ac2ca4ab382b6470c9e783fe950700740b94a63a0da39b40c79126948f280c3348a0694873cdc0bf8ff49483409c3789046947f1aa49914a3b8d4e5512349ca3b0d263c2251dd337031e06346e746938d26384251bd04f1e1a064470a4a35a39a1b4c37889dda0ca277480446d3a0da40440bf8f5282771b4c09d4a338f66) (ReplayFast.packedGroup 6 0x30fe61f828705163a5a61fce9d05123f5a24cc4991e360a2473e4bf597ea32546674c0585de092c5a74bc7820630845e3838097e321148b59366971b310c21284191d9d2dce38386b8968b10fc21d871294d7106c210913894af1b6c2464a47948e40c40648e10948f03340638e3c946b081ca3e820093f71a0c91c49c1804232da4dcc049009e12124dbcae107562a9245cc7ef117124061458d9291930094ac848b981d61fa459c474385ae4d4a2cbc7430e9a165a075c3cd01d5212639283ad152d176e0d188490bb512ce8e385c881d712cc07586eb0f821dfe5ec87f48d6713cca7c45738f022cf2008c685002220d2259c0eb0f8215cc2e7419d856a2dca093c8f70a7903ae8b88bd9024e199c1e780eb0dd6154c3fa89b70f621efc1cf839d072605dc0ce84b30d6605ac3bf86e129011dfe98480ac8d67281c4ff8a01141627cc367875923de1cfca2444b389f610c43ba89b8833b05dc44793870afe02b40b5412797b212cc1e7812701d61bac3fa87bf072605dc91c819d09f64aaa0cec4d3146a0674523853112663d4c35989008aff281c50589f7004227d20ceca3517e20672259c12701d62f641e786eb0fea0e741c9938702ee28d450389ff13e627ec5f88a0b13ee1cf416c84b30d9e1d6499e4127824e03ac45c83bf2a621bac4648775097e0f3c24785530fea26dc3d88431140615fc3bf48c988764c2425648b9887603ac375930b0b2d1dfe45c8a06824f03ac3758127077e1dfca9887f48eff123c3bf8553140e20b445cca0114162fc43ac9183244d1e5e3b383fe8eff12fc1e786eb0f760e4c0bb92390afe13ec4ab457f8a1e526c0b54127879e10ec07586eb0b2e056c0aa9239077e54c43fa89b7072605dc093816b2936255a093c177140e27ec4fb8a47003241b48738fbb02f24042075d1710f4215cc2bf876f01d61f8c3d387e9077e0f3c3cb87a50ef2144c50481270efe28d4041885b253a280a3bfc30d0236531c4e041279412049c3bf485f8bee23223b3c72d187d1d8698d8b8c85f3050c17c4725874e2d12261c09124d10fd626183f48d031a048b6462b8d7a494a045c08b14d5031606780c48b0b18746bf44c99a56313a226c44d09910a4636882908afb091c42f4551846618aa29ac6bb0ecd14ae06887248a531dd49dc41c58f6a4eca05ec7b7017903ae0e28573079e1e5c8b887e90ede03ac29594c71412280c62043399ada295c6bc40eb8ae645c42bf81c5007e07e423884750fc60f3c1df8c690f4a1dbc3bc85510e6a132c8a8941301d64dd40b540eb97e203aa0e2c1c50afa1bac19c94970a5103ae60280eb1f72440c89880cd0b090ce62bf8535067e0ce409845298ae645c42bf8c6924721e943b78513024e15cc1e787e30f2e0efc2bf8c690f4a144c62e85630ae61dbc3b088b902d614a45014bf193fe282c2ea8a00838b15f437594970a6214b41e783bf0afe15cc63487a50ede144c5f8812703892fc63f48a08838b04ec0e24a0398b605da3b0ca0b13fe28042ea89f9141627ec4ff8a030d9e1d848ac4a21808e010476646b3819a033c86e46ad808e2fc219fc6ad0d661232093c77902b6531c9c3811b237e30fc17480e914420cfc6b78d8d027e049c1049525069531a63d0852098cf0a2c0594c6596522e1c68d40b3818602cc93582b898bb3a9c7848f791c2245dc34249c181d2270262dc7b7269122e62c58be90fb6273c528820b00820a2c20f80b324ba22e46e78f3102922282628c327064a3e32075d0571ef6410478580eb20dd31161448e2898873b2c20f8ec8838b15943ed8be90ac6162c10581c514a2273c20f828b0166228440d8e491c32373a0e2d061083e071261fc7370861301660290ba984f17b4605c44f2a552c2e374918f07e529ae15091b49497292c5358ce7074e3312535ca4b184d29465858f46833b29ac61f8c0b033a3fa4528900a8deb47a48f586f49883504c0b54b5596aa4022353c6a70d560aaa61fd06f20661bc48334c3d9f7e3f3c3788fc894d729ac06780cd21bd29ae81980d120cd295e0bf8d7694a7074c4e64a518de2404a208ca5114d6104452b4a5194a610445284c2da24a403c0c1906a96ef30b45bb8f0903063bd25bbcc2d031a2dda616cf3b209605fc7fc4c0b9e4e3d543788f4c980b3e4c8688f2701d643a25fdc149027a3e6a5f9cbc317521bc45314585864e16125f5cd95030635da5c6c20f03ee0b7c18a4b69aa320b9c0dc827896ab3f9c378901096a70dcc1de4b1b87ba1a4a541c1431e6126de3dd87970fe911464db952a80ab114402a477f97d21f6c378877f126527066b78da31b3a36146c6425184a20e8c61089c095031b3c65086f7a8361bda510cd8707fd277e7408db7030a3a7a4e1c0d9258d05ee079817a91c32a0c47049b9887e3f424b2c5cb0b9e245626085bc9217337c1c38c728fb72fec836469f95020e2456a45638ac61a7a3eacb53030205fc6e1474f8e9e3bc45f58fc88e9f1d3c5f581811b951d3e5108f0485e70bcc4e146d39c3e1ae2171c2e3005d1a460c68f4a864713ec1914665836a07ba324cb551f790bce1798f1d05d63c3a2b1c0cd0ac5160e0c281871ca513c677b81911bfd09ee34885828147028c107827a89d70bbc12944e9a1ba13a40618ed089d3301486e4437830605fc79f42978302399a138c4fd0861)) (q (ReplayFast.packedGroup 6 0x4caca1494b90d16058c162467b8cee12bc26d82130fea1d1466e83d9193a16c42d985d119561ed49ac867b0dd21ea44d88b1b0d1a4f141f98073082a5434a1a49b18cf62ce43a28a19116624bc88a873b0eda2ff24d7c9f116ae282a497ca1f147122ce50883a9141d19ee6678d4d13d512be10984db0fea32742d886770f6a0f14905867b076a0dcc3ca9393116612bc4968bf2895f15ac9c9820b195605945fd892d095e321c3a4892f084e26c44d791fa916727c450282b513dd19ee109867709b61fd464e83c50b6216cc1de93590dd21ea45048b390d1a0fcc65a80f3278a38740398bf30cf610523d4c74526b21ed497a8caf07f203cc0b9955d01124d8c317950d0f511a36a09808914da1a4a26dc21309b61fd41ec80e5089e1a342da93d728391a3610984db0fea0f6433b846d267e0acc247868d11662b0c58d48b38ba22814505863915011c5e6038b3a8d1b389465746398d7a285a26dc3c50cee46dc109844f0fea18e446f85b5099e507433d868d2abe136c1da8173004a022438b44db889e16d439c92a511be0ef40fa817106ea07ac0dd81d12972136a31cc2130fea19dc8db85b108ea11cc236933f0c720ed44598a090d262b0e98593c491674bd465780f322f605cc0368025011e4e0a31cc7f508e616c48db844f077a2d4c418930b0c724f1426d4639a5ea32bc8d88639062919de109867707b20afc3fa8ac3193a337436385b10b6630cc0b8816f046e4784a3c92f708fa00bca1483e70c6e49b21d5ccc7164e22cc1d58bbc9587084c33b87f507b20b2c9eb8e25088524ce61d8c8091672c9c6154677842632843fa87b5193a1b1c2d98cb7078a1d141de8237265a16c45a987950ad605bc0b892b31956213c33b88cf198a2b0ca5c893313e119de42787b5193a16cc65b87450d8e1de42d883c5048e233c5a983bd0f2a08dc2b58201265a09ec9c982bd10da22cc33b84290856450a65bc6e91e812b0e9c986f1158642ca3cac7950f121cea499d3930d2324cc378869084fb09f411983bc994b4c745374ca1878a1b1c3da8347089e28ec7a088310779326626092f4945749045154c8984261fd2619cccf1851301e56683a915c12ff615f81e105662a042498af697ef124c4894a73892609fa50ec9b71675262e70f82ac925f4e4c497824d19423842497ce69049a4e44817456b8ad641b2486ce471bca0ca471548e391c638ec127907a91c709341248e20904344bc2f990548ebb1d7454b47cd93da1b5461946478062191c4c544df829a137a187c13f1eed0b0e161855d0aaa301a161cbfd0ab62fda109c7cd061e084c4518cab22aa0594496890d0d262f0c65b94c726224f14174932b00762fec03584af041e4b1c21385f710fe408416180c11c223de481f83291ab91f3618791550426228c496890d0d2651fc3e6915502de05c4a3c8cc28f9b45544968bc30db632ac0b286eb11c60f0c1e287030e922ea4531820b08522fec25785f71c223de4018824d29a112be644818f20d1084e187915502de1ed41098821089e2dca109c4af061e455440a847511461b6c3f7846d015e084c65b940f00761c2cabd877684270c3c8aa8475015e1b6c2d987b513e21f34a3786c10d72084c388805a8f9b1b6c2d7c6c111c512be18784c1114645540b7892d260a1b6c25084a70fde11b44868693194a12bca3740af847a0ed405744af8e0e238a1aec4af16ed0c3e1878c9d19ce0d7436e8cb30b5e1b040e2435d99ce28741ae8b77193212be72f89a886bb339c1878a1d19321fac6558a19193a17443f78cb3095e1eac5398a3914aa293466787cd0eb2156c39e894f1b4240341ae892e99cf0c3c64e8a1d0f6a16cc67382c70dba229c496890d0d264c4407983d919d71b043ad4ce9835a1dda673c30f143a339c4968ce90d264c440798cea99db2ec412281b9062933ae3da86db2aba1c241ed4ce9877a537466e4ce7861e3274166890d0d8616cc3da86db07d64d64aae80f30d26504c24381ad2abd24363f58a08861f339c50e87b5089e1b6c2dd84cf061e1c1c0e2430f8e621ce425384a119d20c3c03b834f121933a63f5811f16ee2822673c7ef094e4efc36d87b519ce1a4c2bf490d877a51ba1ccc315121a1ce41cc85ba99331b6c22786c31d29084e1098664943b326426087b50db61b0450e4ce781e61c1caae4cdda25e44b42fb9054999f495457247cd8f9a4d9c3b18d3a9993103c4dd4cc5909e330e3ff802e943b5574079930e92c328744b08be29977299459e47ff8ea20fdc96f45a38d9e1ffc2d14cb7a97232d6496869297c32f84688855b0aaa3492659c44f0b7532be3a392de97f72fec9648f78995b448482585f3224932ae890904b0bee447264eccab193a17cc2fa9142995741a483585f120c9329695e91b91b36503c109860d0eed32862fb8e66993f08d40174c9da28e17dc8a54c998982309c2db4c9581e65572647c7b524493226734892d2019321e5e1892d201127064e08cde96e71bfc5b94b09967e2b9c5698019161131c6361920498df008400c8d2295372a6c54a8019152d29965328ae4985330a492b8ce898d735e40c08d6691b7236c7bc49cf939e3a9a62eccc90042322a4e0c9c11ab5316e1389386989f355c66e8021196931160108ac898833104621cc43050e0a2c6d54c43988a36c2620c499030a) (q (ReplayFast.packedGroup 6 0x146c7d34bfda8f63aca5f9c1851e752fae8348ea705160b0a5eac157256d2f1678f8e33030a3f7a5dec1572a212eeea8093ae975f41943e0904692ff1b74a8248d3846e45fa2aac97f0aaa234a4f4c9e9129d2eb67a79069031639a2446d11f0bee413216cc759071608a416c8167111a0d9a2d0cb710b4230e25b8c38b070e2dc25ccc953129e30744aa4b8385162fa228bc5170a3e3e8a2d1d0c90e3a42a225bc4b70b452dbe04e81090aae373241dc0ab107602b25b4d0311fce060471e4b5ba07e4edc7984b579e6240fc0c58e4896a748340c1818f1bdd2cc67188fdd03024092593c16b06d6162a53bcc0d17aa303c5e28a771821240e334890290af00b420a47638ec6215a561cc8107162eea463cc6107162e62352c2cb19c5032e06588c686bf1114352838906bd215e3ac876519451dee3ac877a8e2b059c222885706bf1c541af417ba08a39344e4818102f63fc2390d55f09091c6692a8c288b430e1c1c48b5a86bf1c7c38c872106be168254dd119222e14647cf4a8183ae34e2481d565120618aa53bc6690a7929be97592ef281d29b648186f294d31b849214a599cd61f0472a47af8c1614049a6435f8f5e0d7a50cc39f0a4516de2e785b68fab1f5450c4a5194a2418252ac15b168a1652369c6c12a86488437d86d2949b550c91086fb04bd29165228183030e3c32522cef7031a3f3a21bcffd086e413a51cd363145f056c4014a2da0ca0a5e14b9008945305ac3e0821c943f342463f8e0902fe371a50ccefd1c0a06147e04a17945e306c709818d1ba1284624c818b1885283e9df80a7010e245238ec0c30e3902d68e780b489ab170c26a49fd9fe23cd40c28e4c86d3170c1b449f79c7e3ca40c28fea93e70e041d146af8f6a1aa4357926e937b146428b8f72936301ec6cb498b8ea656124acc43329ee256a4a4d3b10b7524be81f8f0905de4052485c03300623712471c21903b123866e2929f1c2d22ce459855d0aaa317a459cc4b0ab6314a0bec87502fa2dd2421ca9b154d164e3d88a3f1476164c4a348258dd2387c318932d10491a2610493448d0f1a24343807680fb436c88d8e65200e3d2403e90f880ff01fc6ba407da4fe4dbc03e4385870a2aea412d47d131520860d0948d009a071224dc483093612123ffc43912b51646215842722910ac62c882b08f871074215912a8e1f0b1c1e440e581ca1c3c9eb410b94760faa076c6ab0d621c4a028c0ed00a2042a3d4c32726fd0e16547838515c91d1611b89488d231edc15f868d947e28ec7a0468b91ca417a342c0f311c100e609680388cef29a45d6838919bd00e601c8b2a8c73242c5344559999634140108c8c894b017c1ec43998e120f621adcbad14d20e2c63942b199321fd201cc12d0071084e0a0814d1ed503360a4813d1f3101764719087175e431a01cc2130072017433b80cd078a0f4c3458cad170651fc616900f22063d441ad82ed13ee28344f940cd807219dc109805d28ae2e0c616947f195a0e64807906b1ea2440c06680ed05da28a20bcc6391da5017601c821300ba19dc1e283d30d162e0c6168fb922060c9c4fa405d8072084c33b8cad00ba1a2c5c18c2d0732403c8358fb914160d6c0bc89f7075a4b8c4f8405d8cee00e410983c307322e0c616906b22963ee488189fd12b203342ac820900b90a565f58d788073482c10980390cee32745988cad05620ddc64e80f307860f142528bfb148e0e649d58b8302ea4ef48358ed501222dcc0c7829514090ac6342946f07b24c2c3fa82b127891a168d4851d069a104625084a7237100e610986770d1a1a4c1bb84111f7241ac8a58f51027a47144208843105e2094342855500711a3633b8347193919de10985ec8cbb1bac3fa46399da217dc7534399a1ca43842f9903086ef39ac73485f31c210d760d6919a85631d1c71282b1283d084e1bb839904260da41ae837704264554257436986d254aa109c39906ee084c5bb89a91cbe16d626095328427084c2da87f519560e641bb915514de197433b851d143232cca0e86670c7229545268a450aaa296233bca39145a0e1450b45b586ee084c3da844f2a5616ec3958731141216d45bb439986ee0e6465e872b19650e661bb821314122ddc32e83990a3a527a1ccc3771412084c5bb865d0fea19dc1cc8307256519de3da811f024200ac07b80f500e61e541fd84428cbb084c1bb8a0916ee19746138c9c8cbb1ed4227952b0b761cac39885b5a6160c321bbc12d06ed12be3f4857e86ef12bc10985b519561fd41e983c30a3a1e8c1a99393235215ac1bb86930d22504c65293150c0e51e40f7805b18450dde2da8c9d0b621ed410987f5095e1e343cc873b078633741a987a30a3a0f4c655868d0cee51e41bb89af0dd20aac8f181f308fe197233bc67714ed1a362da8c9d0f6a12bc1e18cdd0b6632dc4d745b5895e084c2da91b714121a4c28e91a88cef24bc45945b5895e113c33b868d0b6a1ce4962468d889e11cc8f04677842612bc33b87f506a246a41a386928cef12bc1e1867719111a2e41091308cf72da439d467786a21ed433b89af0c0e022497c81728cef1ed441091310b624be43c68799137a05ca257c12d095d136e3e18b6f071630da257c2130cee136c3fa84af07b2337433d817102de51e4905802f0ffe1a2c02f89af278a2c6a345c3d92576) (ReplayFast.packedGroup 6 0x172c5bb8119005231d42a683fd0826249c6558751135a35c495b4c7582ee1dd40f98c7498ef1b6c1f585cb10762dda629d48718a3172c5bb4bfd87b20e943fa86eb097e05dc3c186670e161cbc2a683fd0826249c2e58cab135a3f0c7fb885f1fe9249e499892715be0e1c63b472f8db61cbc67e4783a9821b6c05680a70d860fac0128023010a11b40b4872f0a991b5636a8bfc8ca71d64a1c878283370a2c14386528333066c0cc94e484e7342c1398f9d06524292615cf371c9e062c8234c25827e32225f2cdf71dde062c7e34bd7984a486a518cba3056a30420cec19d17c9271e0fa81f700e232c22c3c5871461222e39587350e6212fc9fb40978e3a025c1258d751d091c766d2807f1ba90bbe5e28c53111606146f08daf0e3a389a147c28f05de3aa47bf871d20e10a3e76f8e7d0e3a3c6a103c7b101ba49ba034c069185503161038bc3018a10a40f7887f08ee442c655828f1a162f5a23bc40b1a22314423b89c72455344681f818f1c9111de41a888718a211dc0958fb69a1f343c0c481911dd1343e6e181871be113c627881870312374a685c273064e0c947c24d099a12063c0c18dd49a13375c0c48f569a0f19646a4492f8d2646a41ec44e989d2341c4974a138a5e284a593d0311d4e319c82a4a839202325a508c3cb07aa1a4a480d0ef21923b0c7298209120105160a281491505051681f81451e11194e5088ea0801b08241ac8b2711b6273c3298327001a4c92275cf4521ee44a484684eb1f61341e9c981790bee3edc85a871d21fd32a66548fee9a0b43bc7f781891c91340636193da99ff3b0c7fc910b05f601fa34ecb690412291c62f82bd10da20cc34e8cf99ef2379c0c08f6099ef0f1c67ac3bf135131d663a85a31952060c4974c75a1de40fc0c18fee986b30d463a4069897e01a25a6ccf5169a381267ac183031e37c2629cedd1e3239ec38e8f1e985b30b47994b4d83123f02525d2b50192030c6d749c193822ca238ccb4d0e3217f236ac28718a50eae52586d507550a2685290bf05123afa677c1a118f64dca36ac33b0da9339e0a681451e71330e0a28cc2989b05646264ce39c723f8c0c0902c99bf3f940c08e3a983740ac7019029204a40bc7b48fbf202e00c419281ff029604a2446d3a318362232663c5f703063f924f9c3bf13e530a67138f190316406a000c033006a00047878f131aea39ca5f1c1fd041242825edc5f70842106c89b48f98f6e53aa38cc8f912962f6c38c8c290f962f8a662c28b256922e6a4a8a29043a22e43fa4cc3827e3b7265ec4670a9132e6a5c916097f32fe47004cb784c609d435c4cb58e4e1cac2a54bf39ca62fcc7fc4cafa1de3cc40c38fee995b1644214914c99533d8474f8fe70e3a3f6a641d0cf1d8a43d47d6871d215d317e80082d9a0aa060472d4297a4f62fec16c8cdd185e317c2fb829698bf3f3470890611ef200c462f4c2fa01a2d9e734818120d10b665948c2f06762d9c6548cb905b2320a431c12100e201cc431868e94433374282c9dd144205e41458505194717dc7a7817f2019141678490691e4200cc2824ca18d9224b264ccf4f21fe42442758fb6991b109c20d914099130c9c91a4c7f91b6106c627c3270005312e2999284982f3d1c0bf9004880f101c7d2492f9d4e40847bc903f0e3a40c2129cf79125e40fc784825320a91c5623885488ab32ca46178559189e19a435d8adf1aaa305c6a083870e2930f6a4b93af2936171c9858023023234ca5e3c5f1205d25665e38c7f228a109489d479b92b219649844007808a010c0038f7d1bb63e2c3cd8f86984b30946e681811de530960c5817f1bf52fe65fc8dbf03023b925fcc18b02fe37b25facc4b1f7d290e5fc8a42979f2f3c831842320b52f3e213842120b92f1e2138c8885f30be46fa8c8c96c33f640c08e2a84270bfc5b0414b8296084a5b6d049178e3fda5a7cbcf1ed9259e4b3838b070e124c5b64a4189262d3a1d3cbf5169a26cc2498ce5074e3092454cc3d1152061c5204c8da07a05140a48f0699131084214913e990f1074211913499031e447554c7f884610ac89e4c758846443a61ccc39209131ce02180411d1931868228ff102fe3cd20a3cff71ca2061479c414382863bfc0a39048986b109c21091108287052c0a18f389487290c8234c2f965231d461780211869243648681811ffe3f641968f5e96c73b747ad81851bc12d261ea949f04391a969df86a5125929165228b4916c530de8768fa1218a30dc760469d827e1a7262fc327025130fe3be8a4a979f3b740c58de0978f0604728488b9eb63a6c38e8fd485db0e8c1288bc6856f0e1c10782b712262f3a175c2ed11150ade15b820f187e061c24c42b798be0a2c15b8f1305d63caa62fcc5f05da0bac7394c5f9d32061c73c4c5385163ab25d7cff51e6e061472748e191c2092c7884a459e6e29145d74c4b830e3bea57fcc4b15fe060c0c78df89897393c7fa8181175d30ee10d81d898733ce40c58e50986f1c748534bf997f2060c0c68ef097f33f240c38f04948b062c72745a39d86168c7d24437948a10da5e4cbc91a412e0e59484e117f12c9e3498b27139e0f345c1428fa152442c1478ec2985b41040c58e4a9857521ca4a854a9847011c0208ebc983b109c18e40698242047c9c38068983717cc2f89046981f13042854c0da246)))) (q (q (ReplayFast.packedGroup 6 0x387c8f24055800200f43f5920f07ae0f1c1ea828100224c641e78177040e546c3f584bf0e9a06e43d8805519c207d429c8b0a80ab068402a877f15322a845fb8a94840f483c1409319111652f40ab81b90e9a046434780f5040e4d6c8f242078f6228ec51f934a83e31c5c26d89fc839f07d40e1c84300ab31045e28e350cfa0bac3e640118f62483c98c83cf0a26532ca0980db268606a4031937d2616029c36481c3004a008c0429501275a07c413c847d0d1e05dc00881cf186d00463bf83a700aa434c7d7912b1e863b1c0688491002101563bf80550ab1073e5878913056e2ab202ac17709260e9c3788aed1fc22b5201ec00107aa0f1c1eb920f26320f3c0bb87f500aa00f4a4393430a82079c06a838d147e040e2e585a117e500f60bb8103007a17246578bf3192e16844bf83aa8373104c14241038db64c640bb888b02ae06a4946811901aa00a42e58d050206104c0f992c119060eac2d14103871a0a145858a3f03e216842d140558fea00041e780db29961b6c0bb803d0b9233f46b68d77030e365201ec7510b964c32000c1770002040c02a803c835f2be456a8ac10d3e17ea02aca29079626a43de949f0e9a05644e5403d82ee00040818a29290e1f843f587b10a2600f41df83cd073e1f043df87bb16d249ec104811300aa047c0908863005600a4074807300e201ac0ec83fb18ca12b45b58cdd0e9225646128cf880ab05dc5b4927b0412521c2e8805508ea11fc3a48296822714bc62d4055a90e222c283805508da0a148bd930b00da4d6c6bd40558ba2015429f847d08f2104c29c92b70d7206e403890ca80ab158c0bb8b6924f60824a438296807b05dc08189a90b8e0004081817713521ef43d881af007a035c24081ce807b06bc00087eb101a06bc1e281770002040c51494870fc226a4280844d0fd622e43dc87bd11161ec42e88aff007a081c027847d08f21024209805501260b14089802f0f3e14e2103c2850efe0154374867b22f2124c0bdcaf915ea043656a8021158101561698fd0807b05dc4d485011116521c3d885d100aa043401e853f08fa11e429c91c311e500f60bb82b30a9a1d5c3bf83a702f60d8c5a68695007a199c37a8abd13660cec59f41af80021f84081817713521ef43d883d9035e4cb415183bc835f00043f08177020628a43f589a907b214043dc87bd035e11a4985811900520ef4190893e835f040c00087e102ee28a43f583d915fe0bf41d28177135214042e881af0cf5040e0bb8103040e0f2ca4f82fe840f040c00087e10fd6081c2ba83bf079a0e7c3e0872f01d62cdc5818ab716762b843bd8b1c8e5f05dc5ad91cd0412504c17c872f0a8213fc8e68a2106551cbe0bb8b5b239a082427f872f28fa034a397c32b19ba094c4ee4575840e040c0bb82ff8b8e2dda0d7c413035d081e27e8103800205dc081820714321d3425f94130fc21fac2e88b771a6a143c1df83cd0a5a03aca4d8b3715162adc59d8ae1161626dc5f84207943220ea081c0010e9a1f843f587b10f821ef4a60857502060f4c1e18207015a02ac03680250046021447193ad1af5081e3a68c3d28261ec40e1820709e60bfc3708956840f054c25f850d040e0bfe31f926e840f05dc52182ff08fa1b8431b854d086e1d5c2ac872f11521bc466393ca820700043f5874d0f7a040c93182070592099c3708d7a820705dc00087e10fd61d3461e85750f821ef4a0985d107b2040c29684f3074a05dc521874d12ae1b8433dc48708820d8a081c74d0f62040c05680ab290201b401286e12195040e3a684bf0f6219ec08143638efe1e0c2498b2d15ba2c641b18ab48f072be45768ab106c62b523bfcb37159a2cec0108ae08cf7150ca0a867a82071d3425f850d29821ec417e9501109e0fdc0178103077a1ccc9b683208aeb09c441d85010f7a1f043a694130fc21ec42ba826729e10e9e8bc8a73074d1cbe59d8aa5156e2744570457590760f6417e926f00da01ac08c92b7077a00a43ba8233270500060bb80010b9215d467b89a902d6317c1e5948724f61ca667c869d864e2b422bac5750d3a1dfa129c253193217dc195469d800217242ba83cd07960e8c13782fb077e05dc36d84fd239a051419c8cf1282632dc23c846919fa0cac44785048aeb00042e4817716ee13f608f93fb024100060bb800109fa0f2c2b844fd800205dc27e83cd0ae3172c4d444fd8002144c0bb85cb24f626a40b583a3290e091c3bf8cf70dd61a72000c001079605dc2e58b7704e34af4011863f014d000627e8bd90001034e0bb84e9135a32a2000c4fd074609bc12383cd077e05dc3fa86eb0e5214bc29685311b0215c406980df0aca364413882fb027647344ee8001164e52ac20d8c168ae315c42ba94c10db60f341df807713f61cbc385895b19de02046c88cfc8e5f09bc1e683bf0442504c053924b004a07da394c7f50db60e8c25f8d810e5201b406980df24960fac397948710511cbe397841303ea249a397c2852ad2249a394c7f50db61e0c385872f290e4c343948cfc8e5f1cbc25f854d08fe492c05380251a0e249e27489c08f0712fc3c19487261d13f60bb89270aea14b462980d301be36442e58b7709fa284a629c5cb16ee52c408c49278bd61fd44938bfd81ba0b34056492782ee1fd462984bf07b20e945fe806d00d6034c06f8c770cce) (ReplayFast.packedGroup 6 0x21b442680bb232e03dc1ae91fb084213aa058c00b046624b2005c005043e002c51487f48017001410f821d0002002c007c7eb0745002e36d86490faa05ac10e844f0bca1ed4123839f04be229c6478239046a003c250847508da173c2b187d504121bac15e886d109a002c48e816b043a1c2c1df8587143e0fbc5eb859509e604e40238c671719003e48e82470db61bac3248209043a1d243a783eb057a0efc436886910e6215492e88cb001e11fc05d81c117ae109c1f6849d17ca17dc13a8e0a801f287c104838d1a0e2fe4620832503ca067c00780b11ce236a40c58e72843f087c0008005046609f41d187c1239a113c1d187c12a560efc9b9830f10420b4a187c6e905a7210c0ae82b50efd09f65bb87f50f7a170c3dc80ab004e009490f4233843e000422787f5073e0c841ed421f8db600043da821f04431b04a40421f8db6000422787b5043e32dc1ec421f889e1ed4681421b8d861b7463d81510aa103360668bf5030606347734047857a47ec436884d0017011c020800b1846320473f41d397b62f3a07bc0430082002c7378e850f223a2a066d0271e3e05fc7ef4005800a03cc0b9808f004a0004a3a94b90b5246c40318071112e179401c80cd0fea1d3450c87bf05fa432a066c7eb191e0e8a051c14b019a0c3c81e40058002001405183cf06d252f2051c005000203dc3e08c0b0146047a07bc005046600041ec83691352047c3de87b9005600a413e921e800b0004002811f0b9e028e07b8cb2800b1fd437582330002028c1e79319078e055ca648119251a03540e985a126b6001410d850119fd086e98c81570fea0f3c08c928d299203540e9935b0b4200143fa86eb05a633fa0e9c7b5043e042c33c83aa814700043fa86eb0466521c3da80a303f2074c1d185a107b226a48fc94950b4e140428182970296086c1de81ad0e162dcc14f82208437086caa141d3814601c408c80e9004607e403680010fea1bac11994870f6a091c361833d077e074c4df85512a5602eca4a85010a06158c95b8b6b08f21a0c110865b0aca0d8c15e886d10d220cc92e847d074e47ea23ecb8d18ce4e6c3e18ffe86c715942b188b106c620243fe881b105e1fec75a8eb10f523a2223cc7b500e20eac95b43a782960334240436382960334817433d84fa0f62051c0010fea08cc3da80a3074626a42d385010a061b4a0d6c28316d630d40d682a5000f2dac3a482bb256a21ac4088006835b158c63992b48147000426087f504660cf41ec80a3292a32ca051c7f50f6a0e9c051924b114e11ac0d640a38fea0e9c260836319661ed42d385010a061b6412f8b6b0d861ae411c8645048e1baca4380a307c603a48e1875708a203b432a874908f211f45f182bd10da20cc42a848116c224349cb8ad3157e27445564481a07a414c3d48f7688fb337c60d447991061d240a5847908fa217c9d48c8723f511f6483905923f511e63a48ce310be306a228c70b08da1832204c0ed0caa0e321f1c11900c6332401743a789821fd41b18cb3074e03d426087b50a061cec1d5c5e50eed0e9e3da811900c611442d385010a0629321b1c235191d0cf636183bf04f90cc62f288b485ff390c4cb42338002098c11942fd8f6a113c9bc4263907624c427e4233800220ec3fa82331076098c64742eb80b613a455042d38a064882160c0f31c3908ce36187b504661b6493780df035908cea6583d9077a1b0c16082332afd02ce0598ae2856f03ac02c40e181c2532214bcb6d0662063c0c18dfa851f0cf457a42859c6a0a3c6208a9284eb061478142079a9e047a0aeca7f152229f40108a8c820718dc13b40b382ce2c7a008c0db02b900060bb80010bda0d0c3f087d30fae00441e7820704ea02cc06a847b02063d044ed40b382ee00441e783d5040e00041a185ed0fc21f4c3ec83d704ea01540818177048e172c64b89df259e0a2c10480b284eb52f43a88bd4843f03d4014827709724f344d3420780224df400880010686036c2f687d70d8e49ba008c011079a00042f687e102ee15c400883cd000217b43f0817718a2004400085ed0fae20ec069c26d01ba081a008c0010bda1f943f0801100b22ce2008c0d3000217b43f081770022521c10f426f8de21d3a008c0010bda1f843ec80110796034c0bb85cb24f61ca462f421f8b9605aa069d41300220f2c00085ed0fc21f943eb87d907460f8c06982f904de091c1a18177196e360423c8469239a33c417d8c670a0a26b474f4207868649ba069c3a304ea0d0c2f680d3196e49bc23c806b19621622069c3a304ea0d0c069930924dd034ea4383a304de034c4e3822081a70e8c0fa834301a611a465b40d38b96034a008c0010bda1f643e9834302ee0f6400889a9043a2d2428181b982b24ada008c0010bda1f643f0817718a20f64a4f8011043e294c8b9401187b205641ab40018bd600040088d8301aa223c07180db02be14b4297852707aa0f1c1eb920f26320f3c9b182071b2206e43fa859722ae1cec27992db29e106e637587eb0b961684480910a802317ac00841519e8251f201ec05b1085004600083cf007a00440a885430371081e51d8a3f090d06e63d88131282a1ee409640559a1e27da008c00107ae0f1c1ea803d0fd600449079319079e015406a81a902ae081c0dc84bf2a35081e347951b0f6234d43de8593265a)) (q (ReplayFast.packedGroup 6 0x11fc14189250dba1a9c35685e502a203dc9c992b5006a00c471140f7a49e37644e940e1815e2cac9c981790ad60104145896b0a55034ea3a91a900020dac66e8b29226644bc3be90f481a346c409c806b28ea46a4a43800106d60e4406892c70d822492068d12d0e921bac7da91431cce3b4451a90dd008616440188cc4801b00041b5836f06e20e4c3db800d079a0f2c3f285ed1716162c5f48b57148e0514104800f183220a428981a5237614b446d84f914a229ac627400f88d22dca006c00106d60dc43db85a90b6605bc1e683cb16e62fa40078033001a02162d487db17d22d5c1048c190e9200041b5858b02e216cc37587b706b2069409d807d0506249436e86a7057605444368869123a098444d896f13320cec1d7407d817617940e040338df61c0c47c400f8dd60014a7a800d8ea2303a002c58b16ae04ec006400180020014019800f01c20344042807d10760a5c06983690661034e00080050066003c068807d01c220ec4d485a701621ed438682cf058e1c0438486b91c3e245c103407d800a00cc00082cd01a6098c03e87f481a7001416680010066003c07080d1010a0a5c198836901610216a4a9387010a26a416585b481a3003c951812d000a00043da803301e602c438087092ab902c62f487f4810b056ca4a89a90d5e0472019c00507ae00042f48001000a003c008926300020014007801100662ff4164826704ba09b45bb87f50f720bf46bd4033800a000400780110b520f74019807d8bce1f5c0694033859a03da008c21d0b521a4a007c3cd000b0014007801104e2003c002863f015a00042f4800500ea18fc03e800f00021ed41e58b7700661fd41b487bd0f72029c93786e1004e430a019c00100fa00141e58b770b4e03341e1824700ea18fc00787b50dd61b0c4538081010a290c13d80b11a0210dc10c820f041610a41ab9279027221fc8fd8033093225aa058c7b50c7e1bec67e40858f6a1bfc5dd407580e601d41ab407d801e00141e183cb0d49003e00280010f6a0f541e5800f235205644d48db900fa1f4c95b407d800a003c8d483d5079626a4a4f8501000236e42e187f5189a550a02ed10710be4112007c3cb07aa2844951821c800b00042f48004801707bc175400580021ed40059319241e02c4081800f033e0da4140800501b6504c9be80a70d92009c0128087010a0fec13c874b02be5562002c00b000200140588103001e067c1e3920f06d24c643da812d0b4e1ef402e807d23ca4aa40ec802d07f501f69078281263228ec9ab92a924a254dc63181ce80bb067c0008005001602c4081800f078e04b43dc87bd0b4a169c1b481af241e4c643478281020e1ed408581f118ca20fc39d86410c9e494441280d1028e01f402e8967148106be058800b241e4c64347819f00020014081800f078e04b43de85a705020da43da8a3b26ae4944631879b0385067e05887f482bf1a3c63186511e79042e63186510f3619540d08c58820f223c6c14103800216a4058800b079e03de09687f481630004058800b01b61ed436d8cfc81631fac05840d1970a22cc1c588e105e501ee6ba807f00f637ea058c0b10dd6002c0028001001e015407b85a1178a242c1048103175e034408380d52686360c6618147084e042c14192b500862d8a085c6db0f6a1b044a341078b422f145d780d100aa082448586eb0216041c0208ce7028e109c66283c713f9041e2d0810b17e62f145d780d100aa082448586eb241e4fb4083853109e6330c63983c713fa331403f84211fe5042e73d8daf030a3a6a081c0f7001e02c4005800508ea1684946815f028e0154907931903ce330c5e2820912161bac63983c70e162fbc215819f0506292a07bc00f0162002c9078005000228fc3618a3b04ee03dc08581030c6a06bc2d285cf0a1a17949f641af8f4e3a5207bc00b001e16040588197000a1744247928d02be03dc385819f126618e44b086d7199e4e2a0cfc05513fa051c61f8bee81ef16041de40b18016554c46480010b6216a49ac800b241e4c6400280b1001e1fac2d090ef03b203dc0d78d8301aa067a0d7d2e121123cec8648e532226447422d8c04833f00042d4800b01620f1c00787eb0b421bac0028a8281ef002c00780b1000216a43f585a108ea001437583c7150502c600085b10b5216cc0059319000a1ed436188a728da02c41e7810b190a09dc31b863528b6143c1e3803c8163002c00085b30f6a229c2d48197000a1744247800f0fd60f1c38c8c96801f0f3c005c00500021ed42f2844f00164d642d485b101622fa4349800f0fea0e7c07b8c190f7e1eec1df858b033e1ba43708a1d0de21f6c40c82b11192487a0cfc58b18322d5c5f486b9044645e419786ef092606ba07bc001001616a400280b10d26003c3fa839f08ea11cc1df87f50d261eec3df844f0f6a557415486b9020200a412281a102a2195c6be400f800a000400585a901621a4c00780b10002002c2d486db000a113c3da80f708ea11b452886eb17d22d5c10485630d261b0c38587db083e091caae825f01f2247409d804681ef000400585a9000a02c4349844f0f6a0efc10d82470dd616a45f48b5704121d2436d8c190d861a4c2d89359089e17943da955d0552323c12f80f9123a04ec07b806f01ce0704970847f261e0cac0e986ad23f503de09d86eb057a) (q (ReplayFast.packedGroup 6 0x2cc402a80010726001402f917d13ca2ce20a8d48702a2067c03881ef035f2b44089c113064e0c946ed8f5903023d9a089c113065238a480e81811fad069645a85e70b91067e0908503256d05465b48c5f19f20c9c5f6410780aa00041c987f50fae0f2c1e6800500be30840b587d50c92287c19782b7033608f4966929923c6041c396873902a214342e7419b83362fe41928b0c833707dc96a85890b0e11b4137405f8002015402f417996a647e20afc68f1a5231220a8c62f09c609bc2c34107929a172a02ac7e500a9034e567855b15890156000800501a650243db8745243a1fac0839319078e4c4c1eb81ef03b20dec1be872d0e660b9435586b117aa494402a9301050a0bbc56189ed07162a3a083c7eb01a600144d480e101a6001410e89a9292a0a5c3f580010e8a502408388b50a021b0449f4147969a27520a2c13f029a3dda09ad2230bd904764b9896f06762662089cf6f1bc606047ae40fb81f61d7c3b28b3e81f72b3c3ac8ad281a7034ca4383cb079a0efc0008393079e1bac00287b701f6144c8b685cb16d2044c93d820918be2fec67c8a47064e04ac41b8871023a0aea07dc6c101f5047659e8ad106760eb455e410b962e156c59640fb8bda000400280d3089e1b6c3db86b901f60efc61083930722173c2818501127d041e28185ce820710243bb40fba2a6018c08e40f798263fb2069c3cf000a05ac000839301a603868b685ca81a71b042f6844f0db60f2c1e780050faa0f3432483bf143e000461083910dd61edc9ce80e1026a464c038806b02722f5c0f7894701a62fe42b1819b064a2f4c2ad8c7881c300042f6844f0db61edc35c836d04864e741e7800502d616941e6864907961f5410483bf143e30841c983910dd604ec0708bd701a603dc3a487130e9e30ec96a85f7084e24745fc8937050e4ad207bca1f0e16161c3be8cd1167d0386135858d05da13d4279873b10460f9a069c64904121bac594877d0b0e1c2c61d874f123a109c3a48987249d03465a283e0818b02442d98174800b000400b8b8b0009017e1db8084806b1fac5c54005800a00d402f83d70002005c00083c70fea0314a368089257617a463640c5a63200041e39479112e1fd43eb80d103b21f4c1ea80fb018a03dc64b8103262a0d6c0f7805b020e162407080d30926121c4da86b724060b941bc40e182ca03842f485eb09a1041e02d835b262a065c2e8846d01a6124c2f588c7178215545f34103a1de432479d8e531d8642246a2824b05162d0a07bc001112e485c1bc808f098a4c3a070c35b2632483c0cb85d1091e079c23685fd0a9a17a447e88fb118e23dc47594a314ed034651f91e0818b1fd41e3920f2a624fb202fc03507ae017c01a9319000a00043f280d10f4e031436e80af047a4aec23f82ab0e66112c8ad870325b9034e7a581911ccd0316a3680010fca0f54a3c87eb0e8a1bac98c8897018903460008005006a017c3f283d528f21fac3a286eb2632225c23a80af018b2a0c56181ef192e016c4f6838b1695017e1e380358002005c00080050d2600d4a5c80c5125e03448d8806328ea03cc3fa80d300be4aec70d80e123a2298c34994752362017c14187c7027246a41ac80c1178603dc205931506b634441d88493113a25ec4bc826081ef32ac59540e18c5e112a069c001000a1a4ca5c80350fea1f5c062892f01a251e48d8806300e201cca3a80f30d2222641e481ef1c36034c9ca9531000251e48cd89c481a7475c36383f70b39034698591b0818b000401a87d9010b005c3fa4035800a1a4c8d8813900c601c4a3a91a9290e00043a287eb0fca00e42898035125e51e4a3782c70e1a1c3c0ec80c514c500d634987b7006901e65d48a63041610a42b186470a5647ec52d838b049a344426f8e6880831bec381875a806b03cc36d8cea801b1bfc383875a800b0f3c0008393000a003401a94b90082140c2778a030fa61fd2020c035236201c400680f326ea216c002800106d60dc41c983cd0fea1f5c15781ef00b62aa201ac00107262e2c006800500020dac1b883930f6e1fd42c583cd07961f4c3eb8be916ae00d460c804126ea03e408088db064e2b3437887db0c5a4cb2020cc1917d22d5c104800106d6162c3fa8371139e0abc145803305f201045d68427114238442fb8aa0806b2d5c5f4800106d6162c3fa837108ea273c157828b006600d42848b83175a54c4161403580021fd4019846911f218bc3ed8bad0efa2a9a019c2b7154900360028001072602c2002c00106d60dc41c987b7001a52e4ab3858b00660f341e587e517d2291c5ab81450bda0824289800f183200149ba847f01f231fc528400580020e4cab383cd148e52e45f483cb0dd60dac00281a501f21504646803480670034a5c800106d60e4cab3837107221edc2d9816f079a0f2c5b9803317d21d245ab8c190fb610a401a808500f22eb43be85f7051e384203ccb290efa2eb201acb570412162c3758001015e273c0028041051653d45c182f9175a33142fb92f2801b1bac000837107260e443db800d01e646c48d4947500e200d442d937502ea076403c809117162cac1e68b7300660bec9c980d31aea05e201ac00d00020dc43db85a90b660f345b9803301a616a42d980d10e9246c409c806b28ea46a4a4386eb00020dac1c983910f6e32b451a80e1258e) (ReplayFast.packedGroup 6 0xefc2c583cd17d204dc3fa87d70fa604040b980891b12273c14588430066303a09bc16b02ee4eac3f285e5020f1b0409a40d1841a07fc102907281171ad48dd808a812f056c40186970cc1022e35886ab14a900f635886b50d5602bca40803c808f12e4186403d879a00041c7804701b6052401e86b501e20c14184839d015e1d4c17487e50fa610c439d805524f62da410480d1020e022c04b8113068a222467c8c5f008611245648acf12e2201c2b0900c820f1ad407880db00021d4c39d805516d2041c0d0811317da2b32083c6b500021d4c39d91c30d6e01340da8107047e00bc90383e5061a4c2c1f94107836a00043a986ab119d036e35886b50d563252023c3cd00020e3c057803d008e4a8c0a48a1f0f8e0ba4324815107961f5406d808b17f20a1c1928acd056e0be4a6a888111360eca06dc001071e0e7401e804725461f4c35a875301b6505409b84c90b95036e2b18001071e02bc1ce803d008e4a8c0a4815107961f543e98649143e1ad43a982e902d20a0c11d823f0342013406d82b717ae0694903850d0e760fdc12840db8faa082408380da82d3287c0b48bed033606d40894169959a12d457041518fca00f20a4c7d9007901ee5d888b70489011e35886ab00021d4c0b587d3146500f635b86b10d6a1aac000838f073a1d4c01e8047060a015439d807b038e1fd4951847501ef0384674407b877e00043a986b5007a011c1828149073a015439d80f106120e3c95183cd0fea01ec0d08ad10226054407b407ba54603840da804d25461adc00085d100f608fc081811d08da173c08a89ba82bf082415d9265068901ee03d8c3301ed0546424872515cd01ee59e86eb0d6e040c3328ad1091e07e40a881cf00f6337c38c415194ca042a03dc1cf00f60c9c748414989ee52fa0a2c4f70b19047628085ce81a305240a2404780020e3c01e92a30d621aac1ce80af05d21fd437583bf143e0f2c1e687d50c920824023808b17f20a1c04b82bb10da2214a6a867105f214c4068409788ea1d22023c001071e00f4951839d077e0f3432483cb0faa082450f87f50dd61ad41748563012e0a0c11d823f03420aec026886d110a036c08e80470b4a4a742f6411d8c921f5410486b10d5600041748543072e03442c38bd705f21df41a5404785d2192444280db0ac61f54104838f0ea63be44c59513123a45e42a08bd705f20fb41a58be50ac201fc6d9804681b71f54104813b235e0c9c950871d0302062c76b4097800200f41ce85cb00020e3c01e92a307961ad4057809701b61ccc2a183191762008c09b4107910e21bc15d40dba2da262a04bc03d0b4a00041c792a3073a0efc1e6864907961f5450f87f50dd61ad405780970e660c6459e8bb1004e45b42d280010ea6036c5eb88b50efa143431b858681b707042c684f32a86542c3b49196812f08241c7839d1df227ac5688327012d00f635a8001071e1d4c17480db02d60c2418280f124f600f42f68513237633e45fd83bf079a317c5b48327233e46ba01ec6b502d61adc35886ab0b7654ac398830d00e2018c03581c5128e0efc1e686650079036e35886b50d5600041c7839d015e1d4c15488c902e6091407482e101f203cc08082830fea1bac1638be9077e162c1e58b57063204ec10480db08ea022c0768c190e9218dc33c917912761ddc29c91bb03a6220c95a40db97d208242c58563057621b441987a911b502be1cd800080ab16946c740058f6a46aa000c001002e036c02a8005000202bc1db8106815f036c02a8001281200143db80af10a202b4055872d00da07643fa811d013104e61c58aba823b1bec3819500815f1fd40008237015e172c2d387b718e1036e06d8a15015d036e02a800500021edca6083bf0fea0e4461080ab0046090c0b486c10fe902be0578055000a000408383b7078a036a083d17d108d036e0008055015e0014a6091550f6e1fd436d8cfd01be036c63b8b770e06234c41d40af879a00040029413015e0edc3eb91e3072213fc1e587e5079e0154610883b015a02ac5ad806d00d6008c0f7813105d60cbc07581c0815f00041c88055000a504c1e787f507960efc1e684ff0f4e308405780ad015601b40358023010e25240f781310bda0bac296838c810b1ccc3b34055800a554c0008017000a000402a87f5076e24b41c886a480ab00144968b8b000a01543528005010602142459258810b0f0c00087b7000a08dc1a387e50d8604d4a0980af16fa083c16680850a5e017a042c00500021edc5be82cd068e1b6c36183eb0eb618d4080405f89d22caa02ac001000a0e44496400580aa0014000805f22fa041c9079319023a4874042837d0d560dec3968c2103b2057c31e411d879e041e002800100be45f402a87b7020e487410e837b0e5a1ccc17292b7257a1292083c0050002017c61080550f6e0e4c3fa87d3079a0f2c3eb810702a208f496691e305561cb417292b727ee01c40f9847b023a079493d411d82a2015400083930fea0f3402f87d723c61edc08387d3000a4b3439692b708f63084a43823d055601c40f9813927ee0b941418c5b0f8e04740e181e58a02024c1f141cfa0a63ffc0c08e5883870f341ac8b69041211d462f8a4719f228b461783b1064e109c44f8971100d054602a80050002017c8be8393020e1fd41e58b390fa61edc1e68c2102a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e00f806302350016003800b001a00143d887b50b920a52002c00d0fd6173c002800d0016001c5bb80010db6397c67e806b023600ac686400d800e00140058001001a00d616e92fd10a100360068bfd0009003600680350f62052201ac00d0fd600d42f285ca806b002c00087530fd60014a09800d0dd617b42d385a50db633f406f81c1071a0d74286803507b20c0439d81030eee00f4647815d003604d402d9108806b0ef44538220801b00145fe800700160a540058001000e309c5bb8115000a504c00683bd07b24f8c67981f50069003661394130ea61b7400687a7008202b403681370d564d8c156853908263382020c6c3120a480c453400d8dba49d2003c005000e0004041800b001a010401d93c500d6075c0524041800a020c02080dd014d01060028007001a002c02091a1118a24b2020c001000a001c00687530082002c98b932b0fd603cc99080830f6e0b748dd93af28261d8402f4041801a03cc06293212826002ca608347031600e2006c00b000221d416e83c3258a211a003c0050106002c000875327564a8c0bb817326b2504c16085b1003e0b842728b750432001c006864107a20f0c01a8267163500d66778034801b163401c40078a162eac0b08132800b1f9400383d300161fac00289a901c2002c00287eb02a226a40068041052e001c0a382c7008e083c08980d31655011e005800500021fac0a889a9001a51bc0208297000e051c50682cd058e0b3c375935d0226034c02a404189ee173a002c7eb1716001c1e9800b00021d4c3f58007059a0b1c006804100ba2f0c38780c102a203cc1cc87010e1a0aa40028a63062a10a410780790c7601f40238cab17f6144c43f8d11041a11da023c039009e018c3068777008d01f618a81d11652138468c89e7278d01e60008753156646ec04b400585520b7c16e8245000901763888006801b0f14003c00b0fd600344d485cf0016001c00083d9001a26a40a8875306161404910405b80ba2cf45688849021501568bc867700b9006e1c48ae4800f002c00689a90fd6173c00580010fd6054400689a900aa006c3f2800701ee503a003c00b001a26a40a8850100021d4caa1800b001a26a43f580e1001a00040a8801b001626a427b8501000e1c0c18387eb00aa1f9400589a900021d4c3f583bd0b960d0c05882a30b4e040c39d400782f20f0c0a38209052e052c3f287eb0dd60ba418a8737000e25641de8b6b0e920a5c0bc8283035a4ad40218d08800f26a437d87030b9626a437585a70d720ef40bc82090e920a5c141829f035a057c0038d090652108c21390b080370004005800d1352054428087530e16550a006c7eb17160004005800d003647043a9815107b20c04045932b0fca4c440ac866327c603cc9de92df00b61e9c076807d01ce48ba02dc0010ea61c2c04c40419af236540c78d668037002c0a8800d07b21f94000815906024f8c07993ab018a036c0b98b73011202bc924801b006b016c54a8a9715560084553400d82a203cc00580010ea61bac01a93ab018a1f941e1800d00822f0c3d3816905ba4cac18a820f00fa062c01c8539269e01e203ec00b01124dd403e85e5007101e643f8bfb00f1062e517838c82d300d40a880f3275600343f281770bca02be079817301121e9c0058039147202ba0a8c00b0d2600d410e400b879e002a00dc1f503de00a400d41378db6520204bc0970eed00160029562815f036c05840878a8614eca07407f888a2ffa01ec1a10cb62c2a005c0870002002c1888309073a02bc1df83cd007a1ecc3da87f50b961bac6bc8d771b0e0bec6ce807f030235a49b98d66807b00040058311060a0e7401e80550b9e140400087530e761f4c91087f4826b4924619403d879a0efc043800100160c44184803d015e1d4c09a87d70fa610c417480f1026e4dcc05680ab09fe0abc2e082ea826f2da493d8c5f02a233e209ac3cd077e021c000800b06220c14184803d073a02bc3a982e90fea04d417d813682a304fc2248fcd1bfa3f4c1258012826f1bac07885ed0db614e48dd800f026e4dcc9b19480826f2fec3568b6924f6317c5238a2d026e32344c2924e826f33e45168c2f089217dc7e64135889e021c000839d0fea00f42dd84c70d8202c2099d1bb0b29021e0058001071e0c143a98177275616c439d87d3010d041e65d8b40810f4eac000875300160c141c781770b621cec07880f3018a23249518963061200f41ce80870c8214bc1df83cd0fea2dcc92481f705d5021e000839d0fea0f349d58001071e002c079803d0ea60c140bb85b10e7603c406293592546258c18483bf16e649241c6835d145e4b7c9e28073082a196c175400b8002002c043839d142900ce3e981008017021c057803326e600f40df80ad015613fc0128023077e0f2c3eb82af2a6201ac03681c10266002a043c3cd010d02c61a18134810f0f2c01e8001071e0e743fa80872546172c3da8106810f0efc01e80af00664dcc000839d0fea49243a9892d015a02ac27f91cd16b6021c4ee8209016217b41c6833919e214b429c8541261a0c0c12940b193ba16eca959517098e0cac66e8ca317d500ce0008033073a172c000839d01620004019839d026e05263da85ca826f1f94000838f00664a8c01e839d0b96041e8b68106806700f4000838f073a1d4c0b581772756) (ReplayFast.packedGroup 6 0x13b428085bf0fe2180c16e84d302164c5c016838310a24a043f986370ae628da016c0350a2624b416e85ef0fe60e3c9958459026e050c4858761011e1d2460189930059042e16e814b0706214450b810b1681052ea078035071e4cac094892d0eee482c940820f07a60f0c61c8a17169e191431b8c291806272428c82871355052606e8b38826f307c8b2402d985630e461481fd1839009e013802d08a624f209ac11f0f3a048201ac38f006a0872099d25900d6126a094c38f10e901a63f9806880b71b0c11b805a82172c542ec8b208207040c58f40f99ab237ca039cac7075a2a7a034cb3914121fc403985bf0c061f9c5908d5101ba12fc5a08af728a632ec56883590d761b3c4ce89a1167a134c2b98b331c82189c5548a61076a2aec034853d127222644a084bd09762a3c46080f90d41040e5c78ada80d31cb43998069252103e6222809d114a08ac11383f108c503765a086cf01b903de079937481c303c446c40df9bae3dd422d8f7081bb2c8458a8b5915ed01ce59c80c50fe201cc30194c70b9a03742638cb90a961dd459e8ad1166615cc0108e4114c103763f880730c0604142e68763167a2c1c58a84b10aae115c46688d51296235c4a191e923b245743c0844f0dc2120c1fe869d0a49036e044940c81a72e2456b407394122ce403980c58fce2d02057cd3f167d023e615808f146d01ce03986030fe232ec05785cd265601d40b280c115a22aec59e8b0715ee2a3c19d81090716027443d8742815f32ec3e380fb0b9a02bc26380b515a22aec59e8aa909560cec16b83ad0f961e044a88775286502c6056926300da02c2060c3b526560e443528086815f32ec2e68075015e02d61c782dd2502417c10c83c3258a4baca3c86ab085902be06080b5125a02ba05ac76323d20e9444c872d291102be5478b3d162a2aec5838b6f15ed023e3788c0280e7173403987f10c06023ca6384c70a9615243ba84330d1e458403893c4811f1f9c03987f10c06173404781070ea61ed41c7807505ba00ec05785ab0b5a1cec3bb86310c9e20c2047c11f2972133c5114075a3ea0efc62340738fce01cc3f8857f0fe201d42e685dd011e45b42d6918101c20dcc5da83b50169023e3f8807500e60efc1e680db0afd01ce3f385cd00ea177426387f10f6a034c04780dd03aa038406280df00e60d3c9e9868f0626417c07c8631237a1944aae40dfa4b2152c2a486552612468a062c753098e239410e85bd0c82031206ec4c7079645b406e873305c246f42a58433026201c4a29868e81bb1d4c60f83190c8218c4347919100e64b4a047c3c3078a0efc43a905f0d1607541de82e1237a05cc3cd8433011e022434786510559034e3f885cd00ea177406e8b3701a6037c0708ca5159a1c5c63783172219037e59b85cd07962f241ac8391188e0c5c496832f1859034e59b85cd077e2f241ac91f5062e16b40698a1681bb1fc42e680750bba037c06e80f71612038626391f5230205bca3c85ad01c103de3f880df1612173403a85dd0fe203748fa918106e62ed41da85ad016b17742bb844d2b1202d206dc5cd0bba036a06fc7f10b9a01d42ee85ef01ba144c2e6859901be2b9455d8b0715ee0e1c0848f370286136477f84950bb5037e2e684c723ea46040b785ad01be51e4070c02f07ce10cc8e592c323ae0f6206fc0fb01bd03763f885cd00ea177406e83a322da15dcac4868f0cfe01c492c8cb481bb17741e683bf01b7311c1b783710b5a177462381710aee1134ac480db016b07acab4868f039606ea03ac075141102be8fa85ab0b5a038203ac7f10b9a180c3f38075015e02d40ea80dd0b5616b408380e1a30205bca079479005e1ddc32a83e681bb1a2c10e8c4707a6033459c860b0162057415a8842816b01d41c781068163504c05580ad0342009405a40af87860efc43a810680eb02bc058807481a74efc06e892c80eb17342d685ab16722d043b180df24161a9403a83d302c632ec4e4918102de51e401783e708660b14069407587b201d496180e11975039e57183a9159d03868c0816f28f2077c01740df8cce0e941e28af70d761bd465d85cd076a27942d680dd277e4b1c51d848881bb4c2437091e08163173405785ad079a0efc07d8b391682030436791e701620dc406980db8dd2120c3cd82aa81a72b441d68aa8818325444688abb162a2cf49338b06815f1734060821d2826113c51184890802133435880ae818b4c2435740c18b9a0efc62380b199762c22057c2fd0e4102962ec84b680a305fc0284099929245d204bc5ef17c1022e2ae89d8802704f4009405d87120172043c3910d21020e36193a480fb18446b2407987221d1202fc74707e90176461819280b71edc8bf4055828204a2023c41d0abd010658d8b76807b1864946403380ce0184256400d99421f12002c00b0002001401e800d0066021c905400d8002002c01e8005001a00ce3a987df0f6603c40a98b7720be1ccc4c585e70b9500360068032807b001400580010ea600f43db80f102a621d201ec005001600f402080470f621ed42e58294808f002c002803d00021d4c07881530626417c170813100d602b4133800b000a00f4000875302a603c482f82e1026201ac67e86dd07b5010607c8e1c807b00cc078821c80674a8c0788692800b1f94002400d81061ecc3a9803302e5)) (q (ReplayFast.packedGroup 6 0x12ba117c017045e27bc41687e902d215fa117c7ed045d08ce30186170c36184c0b1422f8ea620b4505817f0fd61fa45028a070d9e1af43ac89f50afe4cac4f889af0f960ad411289530dea218443389110cce0a4c02986c50c7a1e4caa441ed8cce171433389cc800f001c0f640ff800e03fa0a4c0070291050e003814282c7001c0b14127800e049a016c0070059016e003805a804f001c0134075800e01d2115c00714dd089e00386868133001c04c417d800e05f2110c007082100e60038038843f001c5ba4211800e26ea0fac007278d020e003808283d3001c0f441f3800e311a0f8c00723e907ae00388e483cf001c25441c5800e07aa0e1c0071029070600388388353001c8a940a7800e493204fc00722a901de003920280cf001c8fb4065800e24f2017c007005d018e003807680c3001c40e404f8fee436a026c7f721bd012e0e181c521f90126a51859f088a2baa019c5cb126a173a00fc6bd0381007681981e72059001e024804f006612144d187e11346018c4ae8061009606a400f8033003a1e9c2f687c10b52170c00380a70439012e019806300c20194033804b03e22692025c03303e6260c10889950d9e007c4c08b5912f9007e00f803303e9007e00f91ad009601343ee89a2809b00cc04f87a68097007c2f282f0803f00cc00f85eb1371007e108806300c2013c026806500ce1fd410f899b134a4d444bb8975003e0e941da948f12da254c48489112aca263423786670c5605a44b4401f8422012c3fa899b00c601940308067134a4d444bb8975043e2574027801f044226343348e4112da23d495d80011a2508869c286b12382005a025c21112ba002c02580eb1329087e10889948067268c10887ed0065086e1ff905e842b1ddca0742118fd6268a106c6cf0ded017602e8c26840f460c3e441f58bc226e20f9c5df137107c62f189b882b34a2c3ac815883db45b40b8816f089e17943da86db0d821ae440781e90482103409389c314ad03fe07f82e302e506963ac9449291d05560f89239087e47fc10a87750dc2508c0f6851502aa01dc0d28485016e286a0d2c1ed0a2a055491c81f30a4247fc10a803f067e1d440d241f38f4248e20f6d239097e31a4265873523fe1dd4370942300d607cc241920303da120c3548947090907ce91c870b261507c691c843f23fe08543ba86e12846197c2bd849f00ee120c24280090d5202dc50d820f0e56190a0bcd19b02f101ee43a807a83cf17d45e341498292182a0a1c605028507962ea88ef12a648c42cd40cb88b6032a0ebc6e908c904e63f6805c820749ac3aa405d8fd6075c2e8916d03ca1f843f4800b000205fc3bf817b09261fa407d85d10d76040c5918ba700ba48dc09c88e908d2079c45d856683cf28fc1eb8afe8207489c5cc810283cb1fa43f08a0513fe27e45038a0b1622111494586cf206d05261fb814883c30354a6441dd81c645ea0ebc1d705ba005a0ebd3e9097e1d343d8873b02be14e43ba839306fe0dec355823d0fd60f0c0eb919722f6542c95441d78fd64c24094c74d0c76005c2808128834b069429b931e82ff2b240bf85d1102628040eb8b290656000400581dd165a00849458add12a61edc16e932b12122a84ab28b2528ca17b42a38b2a83af1fa4595417f82fe2caa043c3b50c0e504c043417f8fd22ca419587e103ae0e4c26a88ad15de05a4543817f2656005a0bfcac91632204c596875915420eb4481916302fe2c920ebc7e916521f840eb8b2c82a71d342e1815314f5077e2d5817483af311456e40a5888a02920ead2770255074e2139400839f146409541cb8866341c32c8856838f18cc0798089231a05d207bc5a901ed07162fb9100838717d42f990f88383089415a8290837f1b443348a6d2ac906d637091ff0d7247f433241ad82ce29c41b2871b0e4623c42b686a30d36560a0d2d41523a9052e108814a833710ec9e441938c261e94359418b8836116c9738d2e82732c8c22287ad02da1fac5738177174e2cec35d8ad306422aac1de81390cea1b441178d7323b5017602e839d168103e691f800b122901765a080f90fd6017207cc0f902da2d0207cca91013a062c5738b0916821fac3f68b3b165a124c9ec944b02ee03e202ecb3b15a6062c5488a27125a2b9c584862904520b6c55580b1074a0d844498b4106d21fb4591805d1659062e5488b41071205b4573404b80964a520bfd52117bd05e624684e3090505a61ca801682c700b4312415f8ede1d1c25f873a82bb1d649b38159a71e491a0a9c685181d054639c84ef20bd052e107935c829308e464f41438c0200b209cc75d166a2b9a09bc6c3236504ce0b28bfe824f480c551802e82171fa4546402d8fda00b2083ca9b0a2e303206ecae5167a2c1c00c8ad0805b185c01640c582ce2b92034cb1f17962bf2016ca090fce1fc40628cbb005a180c034953707d21fc42e68b07020e037458a4107967a4ce446a894322ba113c4cf84830dc215ca06ec54900ea16b4099402d8fe200b408340c182ce0d7a01acad900422b12016c06909da14042df87f10c0600b468a87f3006a2aa459c8b411576037459e8ad128a61e0425540358722030490e402d80d213b42df87f10c060fa40168034811f04e454740358fe6052459c8b2115ee2a3c55d8b3d15a2078414694530f02049c45f402d80d2) (q (ReplayFast.packedGroup 6 0x2c1848fef06223f4c1748dfd1f9a35dc0788f61027a010c7ed8329008e40343cb807b201211d4238900f200a147c0958827106d01ee03d84170836108480290030a660f7ca86808480f708140638d5c808f3d847ed8329040a00566fe8fcd018e3d8409e804300620054802847108fe402480780cf039d002e02a8dfd1f9a031c4d4816b01e23d84018800b00464af408c811f1fde056c269900d008e03bc7ed832900f503be0b5800b004604640388025012607ba05cc015200901ee01f8015201211c4802404783fe08141048fdb1fa609947f3400b80aa37f47e680c702d603c47b0803100164af408c811f1fde01ac0ad84d30176403402381ff04123f6c14c8fe6808f00fc804847508e2403c80285f3008d00fe09e8043084e17dc023831d200a146423f900e8017015403d9003007e11d48048fcd001640342fb842702d603a40788f6108fe401428d813509a6048a03dc055007e11d48048fcd001640342fb816b1bfa031c0788f6108fe015e802851b0315002e02a803f135235dc0b587970c121e2c005403f82d603a402a8dfd1f9a031c078900f00ae01540b5938709f6400c4d48d770f2e03a40788f611f9a04f40218dfd00621e2c01f807b0bde17d480484711ac640142898419033101ee8018dfd006205fc30e807b201100fe4d4816b00aa35dc3cb878b270e13ec801815b1bfa07e401f900908b62bd4558834103a5015e8078f611f9a04f480685f30a32496c05c405580aa015c67a408582b60c8a02bc3c700ab05ac078811300ae05ac1e7827901de0b640428b67028206241e5927b00aa0c9c3d48e11106e20bc444884106921de40ea81a3079a291a0eac5ef00160dda0c4c18903a70f2c93d408580ae044c1e7816b079649ec0c4805702260f3c0b58c6b04f20b641e68a4716d202140ad80ef24f61ea42248837106a0ba4438811903a60a0c15382a105760ae412389f328fa1efc3f6827b0d7205fc9ef824b08d6125c73341d380462ecca2d405582260f3402b8113079e05ac13c804324f604fc07782d90f5206240c0882f03a628b40188327148e0154238906083130814104827b04ca2da2067c427106a20bc91581d3019e3842089c16b135203540ab81131a0a0624078826f04d604fca5e811904da532426987ed004617bc30786230c420f5c05d8275045a1a345b8910b224a447419381d48313359c0c48d9484d70ba40898057045a0a640a5411387aa26a202bc05707aa05ac139805701e2044c17483d7045b3414137826b03122e548854113879e015e0b5827313520c2493d831104f6081417480f104f2044c116805684e705ac13989a9290e0f2c4d4927b02262b441c987ed0fd22afc00581670b722b1a139c16b290e03540ab94bd04da532408c84d30bde183c3118621079e1fb41eb83d5004609d413780bb02821a9c9ab85a1224a447413981d480af05ac72d80f11f5a0624885830921ea04fc188908b040a0ba40778057068909ee80a81811c4509e66f381811ef109d67348189224109be1378de684e310fc4ad422d81de0c9c09f822d0f5109be0c48fa4818b0314590426d81aa055c506811900460b949b580ba82d705ac13683cf17e6160c0c48dce84db3bd46fe8105012a06445f983cf02d509ae6f38e3d1bfa396c2248e4884cf03fc974426381aa036a130c3cd07ae0872122c6eb261508fe2f9817e83eb0a641e44187830e060c0c68eec83a31d4caa181d103e908d611a88952aad07ee47685fc83c748f428441d5884e14640ea419d8c3200b20b4c19d19c905462ea8493041904a63678493088a407c0f240cb8d8a0414a1640498fda0e4c024951a80f7108406540738baa05fa024c3930e9a1fac0b687b1025a005c99588ad00e6097c2ea81e302a21d5c11f807b02ca0124478895506ca489c5dc407b8f620e4c3a6812d002e05440fd932b05ba05a4362933106fe0f0c35b8243025201ec31b8655022a084211fc7e90fc21dda0a8c2dd0e7608ac1e1815083c701cc0b6825f0baa0e4c456801726560b740b486c50e9a1fac3f487b126be4c5c4678757177e1f244a98867121224440f1824504fe08fc578826116fe500c64942618cd255943158b5e83c705b42ea87eb002e4cac5df87c912a221f43f48b37159a2cbc5dc8aa5072604b400b81fb02d2289c36284d302da078c72086670cda19ac094833707aa0f0c1858333203a38a43828f1a84bf1fb40bf40738fda05fc3f58073163907eea69850103f501ce12f8017265605a4362874d02da1fa436786bd00e630445188cfb14be08940298493013a248445e885d08be4d8412a407382da1d6400b932b153e097c0b48393002e289c09686c50e9a0ad40398667025218f41ea83d30616300c4ff407384be0ad435e816d0dea005c995807302d9097e00b932b02d205b41308b47075a097a130c7eb0fda1fa43e3801702d22e8c5ce8b791742523c13089531736244498b942f0cd22e7a130c7eb0fd2005c0b48ba316f22e844ec86bb0926156c5158b930cd24c5c5cf425f82d22d9212ed47f263e4e3498740a98e7a1d943d58699063e02a20e2c1710389094e5578021155909461c392b8830f3f140c38f008097012c81e903b0be241020b1c57902c509162228493203d05562098154847f2bdc4c88a98845f08bc50442358dae2972117c22f105a) (ReplayFast.packedGroup 6 0x293c073932b19a101763f487ed16521f84174800100ba01240598177197e046202ec2e9002e1fa43f587e100ba059459b8ae3167e0e1c0748ace80bb1fb43f487eb166e2ca43f0805d160a2bd459f89d722da2c4a088c8e70a0204b205fcc5d19f502d62eb855b13b101c637d87030d71019e35f915e801f1f9400787ef05ba4cac37f870b00ce0f1c1ea92f123824cc443a8315048618cc05f822b041e1ddc207866080cf1fcc3f587e5001e019c01c85cb00e251bc3f280670fe6003c01c87070dfe02d403a85ad106102d699582dd00e20c5410787e5001e1fbc0e18451042901c63f280670fe6003c01c87070e161fac16e92c507860d348e0933128f2172c0f485cf0222088418d4063952229f41d68a78801f0b74031837f00e2019c3db9259001d018e38887f3046e13fc03187eb06ea45b42e58cf7045d018e038811503ce1aac08b870b023e02d421a8062823f1d4c185863c822f4a34a37411580e201b46c593e282230fdc216407788ea1c52038c34f0fde019c16e87b710ea0c540a7811702ae044403881b1001f2dcc0078cbc80e3128c383870b0dfe01c403b8137085a54dc2a48005045d019e21d82dd00ce417c0b0831b0432018a033c43b02b6019c031c4a700c502461948e2c80cf0b740ad87ef0ea61edc03386b704860904048819b022a13ec10840918876312c9ea406785ba0dfc07987b7069a0c545b981c90122019c0ba41198026403c1c387c11ff5044e2228493293a079202ec5c300ba547a081c1ef239e119201bc037131d03f604489c301fa00bc411848281fb02244e18aa3005d029e11987f4808351e44644027a2e200e200ac7f302fe0f5c3f787f3000a0b3401383cd00821c441688c9d24c6056c4d480a7002a2782013c7eb004e1fcc2e5402787ae1fbc06182c7004e0f2438087112905009e5fe82610fd6009c1eb9495005a05fc3f780c3059a023c38883cd1119009e07e802728fe1fac1eb82c7059a0f341e983c524c6051c0a581ae804f1fbc1eb80c301fa1fac119810302fe12cc27785cb022e029c13481150fd60b1c16883d7141e16f401381eb01e21adc22a802f233215240dd84670616012c1e281ae820713dc0a291c71abd03f69d583d7276a00b40bf83d7276a00b407987ef01860b1c16683cd07a61c0438687090fd61c4444682a9011e03f416e831503a2173a07ec2a919da130c35c40c38286001205fc1b1176200bc10f80f31419028605f81191ade02fca098de7013e05c40b78fa528f200bc26688df01420f248b788f525761ccc1178191031e00047708bbd1ef1028605f94131bce3e9405081031dc1028604f817102de51e401788df1f5a02fca098de71f4a02847bc818f07b2414498891a9257608ac3e989ae817f027c6b78e9302263eb408f822f01fa030c97b92f11ef21cb43998407017e529495b411f813e3e9408f80a11ef208bc0c78a491bcd047e1eb81231ef1044e1e280fd023e044c091c407045d047e1ca8e93013e0f1c8d88f7900d60ed49df8fa51f22379c13b818f1362083c7c641199f4a504c6f3822f031e044e1e38f7881fb027c0b88fa501fa0284aa68ee11bce040e0c8822e81fb3de4117809f1f4a063c4968de68187028477095531d263e447d6828b1f4a379c51d819126aa27c2050c89701e6098c1e78fa507ae3e4474980a101863e6a050c3c71f5a3a4c14580a11bce0f3c7d2824d0192082407e40bf848e379c05f8f9104ee0a2c33187551f36207c10486cc81870f5c7c880c30cc60f047c08fad0142080c124828b1bce03f608182b881eb22fc23140ef8fce05fa074c3a901f9035e0c38c6081ab4eacaae40cfa66208c200ac7510029031e39f923a8173019c0e240858baa06b203dc1431715015e0b0819280ab0554a2940478c22067201fc0c90d1100561fc82272a85004e57187e915c9002e39587390e6207041bd85ab09a1000ea098003078e01540b5800300163f6c0098fe701e23d84800832d050e00540498a94802b01540098fe702d6000c0058fdb20020a1c0788f61065a07f46fe80c901aa055ca6480bb0dd20aac35b823b007e402400a9407023200bc3a9860f0c424914241401581e23d8400a813f07aa3fba00ac0f501d200ac02180311aee005429584270836404480690050ed20ffa01fc61f08e202e4806401580864ab441a812480270f5c001400b81aa01ec06a94c91bfa461c01880f11ec203540ab94c91fce032431190090bde010c0a084270016256c3ff843300ae400a005d0091fce40445aa820b249d000e023805502d626a400583091fde0c447e9820505d23f346bb80f11ec237f40019009007e0054806879700263f9c06b807b853202ec012812e80270814063813d008600c412594f30026106c2149001200a40441528533039500fe02a80032012011c0b589a900160c247f783111fa608141748dfd1f9a031c0788f61027a010c018832720020a9403d8025005206ac05d806b01ae046c5b484d3049600fc288900d109613ec402900280f701548048fcd1bfa00c409792d516d240445aa824b085231f2001c04700aa05ac4d4800b06123fbc1888fd3040a03c47b080d908e2000c1939001054a02ec01281f70b122e92001cf6108ea403c23890050a3e03646fe8fcd018e04f400a8003201a107c0ad82712021011e02a816b1352)))) (q (q (ReplayFast.packedGroup 6 0x2d43ac808b244e254c488942f0cd22c043208afa80570e742a38048804b17543ac80a92561006600487eb0fd20e74009822f004a00ac010817f00a232440368b5f0032151c05f406d80260024010839d045e1b244988c8b0baa059c0428235074a46545e840518026002401087eb159a004c0048021045e0e7401e8547158d00f602e922c805700240098759007a00ac6658cd9088a1f1c4d6917900e62ffa01ec025073a151a015c22f00121fac009802b15b6330466684450baa1d646038bfe80572b6c1178009002648b402e8ad4804b004c00487e906561fac3a9822f004a034c015803d00da0564945866912a22b7c36285692b120142036c00900af1fac3f487c70efd0146004801315d6022c66a403d845e009401580130fd200243f580d306561f1c18b803d15be19a48ef8941122250bc0bd403d80121fa41958025045e00ac2eb958915b100ae00987e900121fac0698b5d0b320cac010802b15820024367801300420e743ac86bb092619bc096803d23d20e9402888bf11fa248c2ff942f00a6065c33382b323ca4aa499a83d907d2039c185805708be063c61c40518d8a004c004839d0ea61d6447b8787285a491c19b81050cce417c3998d53159500f6362849300121b3c009875305d21d644a98951129e2554460901f0a8a50b48b488010d46111c39184d70bfe01441b3818f08bd00ae0098a67001100961ce951a80330e242ea89e924590026117825f0fd61f8459d93e10012027412385ef0fd2124c00c802500564c2c27f803d1ac204b41e781d4807b002412393e1013a124c00c8025005613fc0b6917102ee45c43f0816d174e37f2015ce67211e4df4056892d00da01ac4ee935b062204b2012c01327c2124c004809d0032091c2f787e102da1fa43de87b90f82009498584ff0056171c0cd803d012e39441c48cd319ae15a445f892308be1fe429a403d89261afc8b685e52b12059401e8cd30cde2b7a01ec09d071208a47288a5922ce17cc9dd402b8f821ef40b6944b02ee00f425f87c10f7a512c01593e10fc20094009800902da04e402a806f0cd21bb46a580c115bd01be25f93e10fc204e402a87c10f7a512c004824709fe17bc98587b9013a05b43f48ba7251a37fc514843d022100f63e087bd28960024123802509fe17bc9f0930b002602743f0816d0fd2358401e806f00fa542c07182970ab6335c696838902ce37ca03ece5725521404278406f8f821ef4a25816d02ed00f63e087bd28960024123802509fe17bc0b68667255210d4280828116a100ae0048247004a13fc9f087e10f821ef42f7816d007a01bca25802b0cce203495481dd180501be004824709fe17bc9f0930b0fc21f0404e86bf02da004c3f485c7033601bc5ae809719a645b42f283890452059452c85f304ad01be7288e3b1b9a0f5c0c68e0e807b0024123802509fe17bc9f0930b0fc21f043de816d0fd201f403785c7278a00f48b68097052d01bea2585010f0a00aa012c7c10f721ef49f084930012006412385ef0fc205b43f487b1015e03942e380b326fa02b449680ab290201bc0368a43004a140407490790056199c21640e98d96091c15a80fb018203a460a40fb82d203a63718fd081674f842498009013a1f840b680b281cb1f049f084930012027412387e102da170c07380b39c9e0e2457340af8f821ef49f084930012027412385ef0fc205b400982b307ae0f4c9318a4515fe391472793b5071239945ae877d19a6512c0154019a7c2124c004809d048e17bc3f0816d002606f400c80af01661f042e180e701ca393c71c838907ae334c5228aff16ba278473240e58b861f049f0809d0fc205b400987e92616066c0728e3b1c662d741c48cd281cb03948f240b38166399c71e8585079a0f5c01340b389fe498c86e40af803206f49f084930012027412385ef0fd209240598001015e03a49be892d09fe20ec4ee40e98bde1fa47298e67079e113c98581d5229e066a057c5ef0002091c3e085c301ce2edc0578a592616065c2f98121033630e2073d37d125a13fc72f8a4281674f84004809d0fc205b43f4839d27b2512c58440af976e257c7034019837a4f842498009013a1afc12387e102da1ec400c802b04921b14a6983e908be230c49486f30d9652045d38177246637f2015c493013a1afc37c8921117a2174a08846119b61a8c48d40198cce4792004c0af073a2e441d080b327c202bc1ce8b910d92073407384930d761f840b680130012006464d93711a1a193435882390056300429481bf1a3d006633793711a1a19343588239005614a45cb4009a7c202bc5c886c9073a1d4c07384930d761f840b680130fd2025c00480e90032335c2b493350c9a248c3338c57152d03a63a98ca7266a19342b4866717ba248c62b40098bde4dc430593350c9a1ac435b95370872199c600885927a21744a0c8008815f039c3f08a910fc205b43f48b090d920e7c3f093e102da004c3f4944b0a462e9c0bb8ae7164617bc000849325ca2af458b8387097e3fd402a80af1ffa4c24a8540e78fc22cea059c7af12560b841e981492841004e009822e80bb17545cc40138166293c3f4805d15721fac59b87ed16521f8457a80e702161b3c56780fb23d2254c4a7891122d2014caca82b5147a004a073c0fb23d2254c4889399285d02ce3f4805d1572) (ReplayFast.packedGroup 6 0x63c7bd4045a82634241c1807903ea011417b80d1031e377a03cd035031e37741048dde808b02240ba817305360f2410b844f00820a7447a80b903b10026a0986930466002400a83d900f2029c02286db005616bc00a83da814f16b40154079a8261a4c0448009002a01e451f85ad02fa023a03cd4130d26002400a83d9014e21d403c808e814f02249ac821f1a06023a022c01507b2504c4858c0301120a0c15283b5054630a4953807116e6011409d8a370a5630aa030c08901e603dc053817280b300bc093840f07ca0852027c5d700e5011e00f8060807f010c018813f007d00ee0ed8a69009d007e02c89090fca015c01d806f00da011c05787e702fe016448887e500ae00ec03786d10ee21b7c30a87e3074a0edc00f80ab007200f435d849303da1bca057c7e70fc617a42f5806900e61f9402b817f00264b9401e404780ba5594023405981de1f9402b8059092600f2046c1db23fe013a02cc0590ba2224411780b3015e017c01d806f00da19d43f18165011a02aa057c05f007602bc03740b380b202dc03485d3179a01ca02cc05900be025c51280690f5a016402f88ff11de17f401e844524fa48dc38f8165007601bc3f28057045e06040c183b722fa214c01c405980b20d64448803b00de08bc057c0af0cea01b202cc8ff0bf217f42a981970fc6004c4f180730bce1dcc11780f10dca1a045ec8a1680771f9402b803d0076025c3f383bb0f1e05fca94807300d24b94023403b80761f8c055403b905600f437387e500ae01cc02c83b90fce05fc3f1801325ca01a42f4844f011a54a430a8727007605e407980b2808f1f8c00940218ade178446c802102c6186c05e4021808e008205ed3810c1e038205cc25b034e237205bc5e9014d01360ff804c816b1bac00440a78a9e025e03687e50e66029c1db87710ed602d4373823d29c24cac1e682ab03b6015c009809700ba015432592cb0a7902d63b8876b00ae004c02e8039120601ba053c3b7113100461a883cb0021002600480a680670024019408f8012023a059c00903c502be00480c4815b00244b240ab80120372054c0090239006e004801a8143002465d40998012279204bc0090ae501ee004807a8123002428e408b80122982042c009252d020600489a080fb00244ce407380122c52037c009155101b60048ad080d30024590406380122c1a030c0091681017e0048ae480bb0024599405780122ce202ac009157500f60048af680730024547402b8012172a011c1a9184202641c0845308aa0b9401740118f6a1e343cc87a50f461fbc1e183d507a61f8c3f88355004622ac01e80390b521694a38805700224cbc8be80ab00a900461aa87b5115600f401c805718aa08bc2d48011086e035c06693af0e2e1bc452140238f6a0d543cc88ab0f4a1e349d3802309821fc41ea87a50fc6019401c402380120f543d287f10fc61e343da83550f3222ac9d38039078651c4011819f00ba01d4a3c80b900be173a011c7b528e21e343cc835307a60f0c030802b016e1ed40d081b70206113c01182e6805701843da947107aa1e943f887e30f1a0d543cc88ab274e00e41a983d30fde1e8c01581b325b6083caac950900c6121422794c514765062031c08101b228ec51f8482805700243da947107aa1e943f887e30f1a0d543cc88ab274e00e43f7819f00c601742e78353078651e40f7932f102e1e943c687b506aa1e6445593a70fe20f4c1ea850d017a041c01584e3111a05fa015c02b15390176004805d18aa03fc04685b680c700243d18063080a0e12031c3d300ea018c49683472826084a032c0090b9d018e00488dd011e08ba02ec7b5099a4a0a02bc7b50371015610e822e80a3002432e404f80124b42026c043027e19ca004c7ed001100762208132802f007400b85f3009d012602e9208807b1794a26403b8dca17a40b980d501122514200842f0fa1002e16e800b007100d635d8112805323dc43c853d23a6031a011c02900460404032401380262cf2015c6d505110086078882904b9006600487f4802f0134819400d8202077ca07400b8f161e9410d400980160034009810d0011002e1178013001a002c0048019004205fc00b87c70fd200043f5877f007a02d40158ada803300640bf822f00161fa400080130012005c006803d016a2b1c015c03509aa03ac0a940198fd62b3200bc009001a015c3f4800d0016004c0048b8701a61aec249866f16ba094c094874b0d8a01a41178001016a00d426381090e820154565400d802e002e00c822f00921fac1ce932b0ea6002c5668359062e00240098bb926ce2bcc4a882dd00562c0c2e1893109820da4087800d15160f1c1e18693013a0c542be80f1041e0244050402b91ee004c004839d0ea61d645ae8865066e032c43a400b8026002400c839d26561b3c015800b04fe2ba4a478b5d0e7a254432981a511a20cdc3338875020a13741f492a88017006402487e902fe00ac1178753073a4cac16e80090f8e004c24986bb016a01442e881f1007605bc0de820f00da248448f88bd10ba252ca4783a5238251e408792f1108e002c8ee82230d6e07a4031940f013a03f422f825518860fa42268a9c80db0e74024801300121d4c16e802b00a217440f880b50d9e4cac3d8942f00a6199c33489ab025a0e5436282b50b5a2a140da8a8880a3)) (q (ReplayFast.packedGroup 6 0x1d940008019006e017c1d491e912a61fc41418003000a3904540805c800b000402f804700da1d9400c8037075247a44a987f105064e640014001800200f2001c04700da01bc1d6891110ce007c01c862b12320144333803a8003001400380750ba2177c117800302fe124c00380050d76011c0368765241208344a982b3118200041c880390132027411e83b508c2117c0588023070207cc610844107d2024c0eb806505ca11fc108400182fe011c001806d2412254c488942f0cce124c11786cf0eca081c2a986bb041a001c002921d03e2026411b92fd06fe00040089428800f000c35d80470d9e01b43b2808100fa01a4222800702fe021424981e5006a009c904820717322304488895508465044a178801019207ea003c069008e000c3678079000a001c99583b5243a45f40588383045e00e404e8008800f011c036806f075a1d94a7e895310ce001400185e1011a246401c8391046e50241bf952105aa1ccc39c833500b900161178003008e0594002806900da216c003932b076a005404780b100720274004817f010a0122004c05500da08cc3f88e5300260f2c19d8e48800f011c03480a500e601b43b2806f075a53f40148953129e242447595212536017403195650042004a002c005000e0054023806d00de0eb43b294fd12a62444460823700061b3c00487f102fe014c159942f0cce124c005845f07d2110a005c09511b90026023806d075a1d94a7e89531212004cab2805d0d8e0bf2003c22f00720274496800502de000c35d8359008e01b43b2801f000e004c02880b500124cac0458099075a53f4112895310c209540de918d13110026117806d00aa023c19d8e3f257a2842003c22f00720274496800502de000c00f80470fe205fc249800700f60194004808f1c9e395412285d70262236403940098006124c35d87b7008e01b43b282dd2656057c04c80730bae0832003c22f0f6e399c7298245011e45c4946800a800b08bc0b7800300da0e0c1c8838f06de0dc41b58039125a027400280110fe20f340bf849310ee01bc00380091cb6399c19382450262379a004c03300f616b4393876d0ede1e2437482ab00d630c2003c17f008e3924019807b0ede013c725400580aa01b400f80130676014411983cb1c91000e023806d0eca00dc003802b004a01bc1d694fd12a6253c430883d003a00e435f8225001208bc04e844f00060e0c1e583bf071e03e412c805502ca24b40de8a750329000e023806d004a01bc1d6802b003a00e40038009045e130401b801f0006001403a916d078e00040678214800700ac012806f008e01b41d6801d00720024117844f005e027401b801f000605bc0b8892d28f2396c726807b011e003c02c80668013011c0348085002d001604f807500ee08ba001c3c70786007401c804700da009403783ad0eca53f44a7883d005600dc00687b7003e05941ba8029089e08bc038804d013a001401f8009020a000c0ca4029808e01a4042807e803b011c036802500de0eb43b2802b0f6e0e4411b804100b6012c03480850039009601280451b31009611780390d7e0ed411e8031001a0aac995947d00da00dc0098055000e0274047802d0ea2190c021802907d2110407a4007806e004c006806d0056018c023817f000e0094034400782fe00b43db80470eca2d740178007089e01cc40786b90bae01bc36b83ad040e0574247866700c101e65ac807280af0bd40de8404801f003c02b407180e2015a03bc0c300ad01ae3758178800f001c02b400d801a015a033cb8100ad016e02d8056800b001402b406181da015a026cb7300ad012e6388056808b020c02b4043a73a015a020c8a300ad00fe2018056806f1fbc02b40318dba015a017c6db00ad00b6360805680571fcc02b40278d76054200cc0a1008d003e1c7800e802f111436b87cf129e23ac2cd871f0e36019a00ac391010d003600a822e8007009c00182330056113c0564003804e000c1c1808901e64ed44878173005a16b42d5800d138611c405483e704cd003601380030706003400b80410112243c2d585ad276a00b4079817300c20f648d49051262251c404891c10a02084407686fb00b1005e04480f3070605cc1e488f5057e023a006c0270112243c2d585ad00064ed40798173006203c4a09829b06e60dd401780bb00d6046c8d885010a06003404b82e90e9200b402183830786028c18a820f002e1de43ca87ef040225640bf804b0696221c01b922a802f0064375807102fe256410087490086005c025803f008a0bfc026880b1c5e1df471540459c2638342f88e0e805f0e0c04480f302e60dcc974402780060e0ca0989a918120224079802f02e605d40208045004e4c144f04027870618941db8026808b000c1c19413135202240798c0902e603fc97489c2806300c4001c1e1038e186c001403181e2504c68480790062375c6f393b5005a08fc6f24031a82603c4684808901e605cc03c8383031e3de49da802d1eee00c48d4866320a24c447b28501049e01147ba80df0be22dec97b829b11b9011606c80da8063063c07894131a123de49da8f77005a022407981750b5a00c40b980790146029c06c89c308e202a403b823d09ce3dcc4de8f71083a2bac69786fd013622bc02287fc814f34240c78f79276a3ddc01680791eea17c40bf40799bd2) (q (ReplayFast.packedGroup 2 0x47a44a989110fe205fc01e942f0d9e014c105866709261aec4a7916900060154422803912aa20044a8887911820b6c040807d13a20e1c12885fb0d46118422e80c90302061421292bf0bfe053402b4003800601bc023806d0eca000400c803700be0ea48f4894f22d2193401c858f003608ba001c04700da) (ReplayFast.packedGroup 0 0x45e011c03687650002006401b805f0752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36235 : (runProg 6 (evenMask 217) (s36235,get4 s36235 0) p36235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h91 h96 h102 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s36235 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,(R Z7366 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u39 39),Z5276,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2481,Z6780,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z202 65),Z3581,Z7516,(R u65 Z202 65)⟩,⟨Z1128,(R (R (R Z4909 u15 15) u79 79) u102 102),Z1128,Z1128⟩,⟨(R u103 Z2023 103),(R Z5417 u62 62),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2697,(R Z6897 u46 46),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z431 65),Z3762,Z7724,(R u65 Z431 65)⟩,⟨Z1317,(R (R Z5016 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2180,(R Z5689 u102 102),Z2180,Z2180⟩,⟨(R u128 Z2894 128),Z7073,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z654,(R (R Z4088 u15 15) u79 79),Z654,Z654⟩,⟨Z1499,(R (R Z5136 u62 62) u102 102),Z1499,Z1499⟩,⟨Z2279,Z6457,Z2279,Z2279⟩,⟨(R Z3074 u64 64),(R Z7211 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7419 u46 46),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z4787 u78 78) u102 102),Z1018,Z1018⟩,⟨(R u4 Z1831 4),(R Z5305 u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2499 128),Z6801,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z250,Z3613,Z7583,Z250⟩,⟨Z1167,(R (R Z4930 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2062 103),(R Z5476 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2732 53),Z6933,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3827,(R Z7759 u46 46),(R Z492 u78 78)⟩,⟨Z1343,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1343,Z1343⟩,⟨Z2209,(R Z5784 u62 62),Z2209,Z2209⟩,⟨(R u57 Z2927 57),Z7109,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4115 u15 15) u62 62) u79 79),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1544,Z5168,Z1544,Z1544⟩,⟨(R Z2320 u46 46),(R Z6673 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3095 128),Z7251,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,Z7441,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4844 u78 78) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5356 u102 102),Z1871,Z1871⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6830,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3675,Z7644,(R u4 Z339 4)⟩,⟨Z1212,(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z5505 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6995,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3862,(R Z7823 u46 46),(R u4 Z555 4)⟩,⟨Z1409,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1409,Z1409⟩,⟨Z2233,Z5818,Z2233,Z2233⟩,⟨(R u57 Z2956 57),(R Z7141 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z885,(R Z4341 u91 91),Z885,Z885⟩,⟨(R u96 Z1638 96),(R Z5196 u102 102),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2377,Z6736,Z2377,Z2377⟩,⟨(R u128 Z3200 128),Z7296,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3531,(R Z7470 u46 46),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z4881 u62 62) u78 78),Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R Z5388 u62 62),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2662 u113 113),Z6861,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u68 Z377 68),Z3727,(R Z7678 u46 46),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z4975 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2160,Z5571,Z2160,Z2160⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7049 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4042 u62 62) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R Z5092 u91 91),Z1469,Z1469⟩,⟨Z2259,(R Z5871 u62 62),Z2259,Z2259⟩,⟨(R u57 Z3010 57),(R Z7184 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z928,Z4656,Z928,Z928⟩,⟨(R u65 Z1692 65),Z5232,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2432 103),Z6754,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7334,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,(R Z7384 u46 46),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R (R (R Z4749 u15 15) u62 62) u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1796 103),(R Z5283 u62 62),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2486 128),Z6784,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3586,(R Z7527 u46 46),(R u65 Z212 65)⟩,⟨Z1135,(R (R Z4916 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u103 Z2027 103),(R (R Z5445 u91 91) u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u114 Z2705 114),Z6905,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z459,Z3789,Z7736,Z459⟩,⟨Z1326,(R (R Z5020 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2184,(R Z5706 u102 102),Z2184,Z2184⟩,⟨(R u128 Z2900 128),(R Z7078 u46 46),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z660,(R (R Z4096 u15 15) u79 79),Z660,Z660⟩,⟨Z1508,Z5150,Z1508,Z1508⟩,⟨Z2285,Z6509,Z2285,Z2285⟩,⟨(R u128 Z3083 128),Z7220,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7425,(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4794 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R Z5312 u62 62),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6809,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z277 u102 102),Z3633,(R Z7593 u46 46),(R Z277 u102 102)⟩,⟨Z1176,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1176,Z1176⟩,⟨Z2073,(R Z5481 u91 91),Z2073,Z2073⟩,⟨(R u117 Z2740 117),Z6950,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z517,Z3831,(R Z7772 u46 46),Z517⟩,⟨Z1349,(R (R Z5039 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2217,Z5792,Z2217,Z2217⟩,⟨(R u121 Z2931 121),Z7118,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4161,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1566,Z5173,Z1566,Z1566⟩,⟨Z2325,Z6717,Z2325,Z2325⟩,⟨Z3102,Z7259,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3475,Z7448,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z4860 u78 78),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z5362 u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,(R Z6835 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3692,(R Z7648 u46 46),(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),(R Z5524 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2788 117),Z7009,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R Z7838 u46 46),(R u4 Z563 4)⟩,⟨(R Z1419 u32 32),Z5066,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2237,(R Z5830 u62 62),Z2237,Z2237⟩,⟨(R u121 Z2976 121),Z7158,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z892,(R Z4368 u91 91),Z892,Z892⟩,⟨(R u96 Z1644 96),Z5204,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2397 u78 78),Z6740,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R Z3232 u64 64),Z7301,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3545,(R Z7479 u46 46),(R u68 Z165 68)⟩,⟨Z1115,(R (R Z4887 u62 62) u78 78),Z1115,Z1115⟩,⟨(R u103 Z2005 103),Z5393,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2671,(R Z6874 u46 46),Z2671,Z2671⟩⟩,⟨⟨Z387,Z3733,Z7685,Z387⟩,⟨Z1288,(R (R (R Z4992 u15 15) u79 79) u102 102),Z1288,Z1288⟩,⟨Z2164,(R Z5586 u62 62),Z2164,Z2164⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7057,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z618,(R (R Z4052 u15 15) u79 79),Z618,Z618⟩,⟨Z1473,(R Z5098 u91 91),Z1473,Z1473⟩,⟨Z2266,(R Z6088 u46 46),Z2266,Z2266⟩,⟨(R u57 Z3015 57),Z7190,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z942,Z4672,Z942,Z942⟩,⟨Z1712,(R Z5250 u102 102),Z1712,Z1712⟩,⟨(R u103 Z2441 103),Z6761,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7340,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R Z7393 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z4754 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5289,Z1805,Z1805⟩,⟨Z2491,(R Z6789 u46 46),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z219 65),Z3594,(R Z7557 u46 46),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4920 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2042,(R (R Z5450 u91 91) u102 102),Z2042,Z2042⟩,⟨(R u53 Z2721 53),Z6912,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z469,Z3799,Z7743,Z469⟩,⟨Z1331,(R (R Z5025 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2188,Z5760,Z2188,Z2188⟩,⟨(R u128 Z2905 128),Z7085,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z669,(R (R Z4106 u15 15) u79 79),Z669,Z669⟩,⟨(R u96 Z1528 96),Z5156,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2291,Z6547,Z2291,Z2291⟩,⟨Z3087,(R Z7234 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3424,(R Z7430 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1853 68),(R Z5322 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2599 114),Z6818,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R Z304 u39 39),Z3644,Z7606,(R Z304 u39 39)⟩,⟨Z1180,(R (R (R Z4940 u15 15) u79 79) u102 102),Z1180,Z1180⟩,⟨(R u57 Z2086 57),(R Z5487 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2745 117),Z6971,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3837,(R Z7791 u46 46),(R (R Z540 u79 79) u91 91)⟩,⟨Z1364,(R (R Z5048 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2222,Z5798,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7124 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4175,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5185 u62 62),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2334,Z6722,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7268 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3495,Z7455,(R u4 Z150 4)⟩,⟨Z1095,(R Z4868 u78 78),Z1095,Z1095⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5378,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2645,Z6843,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z353 4),Z3710,Z7657,(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2131,Z5544,Z2131,Z2131⟩,⟨(R u53 Z2810 53),(R Z7023 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3883,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),Z5078,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2241,(R Z5837 u62 62),Z2241,Z2241⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7167 u46 46),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u114 Z899 114),(R Z4512 u102 102),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1649 96),(R (R Z5210 u91 91) u102 102),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,⟨Z3237,Z7310,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3550,Z7492,(R u68 Z171 68)⟩,⟨Z1120,(R Z4900 u78 78),Z1120,Z1120⟩,⟨(R u103 Z2010 103),Z5399,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2684,Z6886,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3739,Z7699,(R u65 Z415 65)⟩,⟨Z1304,(R (R (R Z4997 u15 15) u79 79) u102 102),Z1304,Z1304⟩,⟨Z2171,(R (R Z5678 u62 62) u102 102),Z2171,Z2171⟩,⟨Z2878,Z7062,Z2878,Z2878⟩⟩,⟨⟨Z645,(R (R (R Z4061 u15 15) u79 79) u91 91),Z645,Z645⟩,⟨Z1481,(R Z5113 u62 62),Z1481,Z1481⟩,⟨Z2270,Z6256,Z2270,Z2270⟩,⟨(R u121 Z3036 121),Z7194,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z966,(R (R (R Z4734 u15 15) u78 78) u79 79),Z966,Z966⟩,⟨(R Z1736 u50 50),(R Z5255 u102 102),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2459,Z6768,Z2459,Z2459⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7353,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,Z7412,(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4767 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),Z5294,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2495,Z6797,Z2495,Z2495⟩⟩,⟨⟨Z242,Z3603,(R Z7574 u46 46),Z242⟩,⟨Z1161,(R (R (R Z4925 u15 15) u79 79) u102 102),Z1161,Z1161⟩,⟨Z2050,(R Z5470 u91 91),Z2050,Z2050⟩,⟨(R u53 Z2726 53),Z6921,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3806,Z7751,(R Z487 u78 78)⟩,⟨Z1338,(R (R Z5029 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2196,(R Z5772 u62 62),Z2196,Z2196⟩,⟨(R u57 Z2920 57),Z7097,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z771,(R (R Z4111 u15 15) u79 79),Z771,Z771⟩,⟨Z1535,(R Z5163 u62 62),Z1535,Z1535⟩,⟨Z2295,Z6581,Z2295,Z2295⟩,⟨(R u128 Z3091 128),Z7243,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3430,Z7435,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4824 u62 62) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R Z5338 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2605 114),Z6823,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u103 Z323 103),Z3651,(R Z7639 u46 46),(R u103 Z323 103)⟩,⟨(R Z1203 u32 32),(R (R Z4949 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2097 57),(R Z5493 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6976,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z546,Z3858,(R Z7799 u46 46),Z546⟩,⟨Z1396,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1396,Z1396⟩,⟨Z2226,Z5813,Z2226,Z2226⟩,⟨(R u121 Z2944 121),Z7132,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4268 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1588 96),Z5191,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2345,Z6732,Z2345,Z2345⟩,⟨(R u128 Z3196 128),(R Z7287 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3506,Z7461,(R u4 Z155 4)⟩,⟨Z1101,(R Z4876 u78 78),Z1101,Z1101⟩,⟨Z1931,Z5382,Z1931,Z1931⟩,⟨Z2649,Z6851,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z367 68),Z3718,Z7671,(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z4970 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5559,Z2151,Z2151⟩,⟨(R u117 Z2833 117),Z7038,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z3973 u15 15) u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z5084,Z1447,Z1447⟩,⟨Z2247,Z5851,Z2247,Z2247⟩,⟨(R u57 Z3000 57),Z7175,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z911,Z4622,Z911,Z911⟩,⟨(R u96 Z1653 96),(R Z5219 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2413,Z6750,Z2413,Z2413⟩,⟨(R u128 Z3247 128),Z7327,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨Z175,Z3566,Z7506,Z175⟩,⟨Z1124,(R (R Z4904 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u103 Z2014 103),Z5411,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u114 Z2693 114),Z6890,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z424 65),Z3758,Z7718,(R u65 Z424 65)⟩,⟨Z1311,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1311,Z1311⟩,⟨Z2176,(R Z5683 u102 102),Z2176,Z2176⟩,⟨(R Z2885 u64 64),Z7069,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4073 u15 15) u79 79) u102 102),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1495,(R Z5130 u102 102),Z1495,Z1495⟩,⟨Z2274,(R Z6336 u46 46),Z2274,Z2274⟩,⟨Z3052,(R Z7198 u46 46),Z3052,Z3052⟩⟩,⟨⟨Z970,(R (R (R (R Z4739 u15 15) u78 78) u79 79) u102 102),Z970,Z970⟩,⟨(R u114 Z1752 114),Z5270,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6773,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3323,(R Z7358 u46 46),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7373 u46 46),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z5277,Z1789,Z1789⟩,⟨(R u128 Z2483 128),Z6781,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R Z7518 u46 46),(R u65 Z206 65)⟩,⟨Z1129,(R (R Z4911 u15 15) u79 79),Z1129,Z1129⟩,⟨(R u103 Z2024 103),(R Z5424 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2699,Z6902,Z2699,Z2699⟩⟩,⟨⟨Z436,Z3763,(R Z7727 u46 46),Z436⟩,⟨Z1319,(R (R Z5017 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2181,(R (R Z5691 u62 62) u102 102),Z2181,Z2181⟩,⟨(R u128 Z2896 128),Z7075,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z655,(R (R Z4092 u15 15) u79 79),Z655,Z655⟩,⟨Z1500,(R Z5137 u102 102),Z1500,Z1500⟩,⟨Z2280,Z6473,Z2280,Z2280⟩,⟨(R Z3075 u64 64),Z7215,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7421,(R u65 Z28 65)⟩,⟨Z1023,(R Z4790 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R Z5308 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2500 128),(R Z6802 u46 46),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z251,Z3620,Z7586,Z251⟩,⟨Z1169,(R (R Z4932 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2064 103),(R Z5478 u91 91),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2735 53),Z6934,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z3828,Z7760,Z493⟩,⟨Z1344,(R (R Z5035 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2210,Z5785,Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z7112,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4116 u15 15) u62 62) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1551 u78 78),Z5169,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2321,(R Z6696 u46 46),Z2321,Z2321⟩,⟨(R u128 Z3096 128),Z7252,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,Z7442,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4846 u78 78) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),(R Z5358 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6831,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3677,Z7645,(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),(R (R (R Z4956 u15 15) u79 79) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2117 121),(R (R Z5506 u62 62) u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2783 117),(R Z6997 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3863,(R Z7833 u46 46),(R u4 Z557 4)⟩,⟨Z1410,Z5057,Z1410,Z1410⟩,⟨Z2234,Z5819,Z2234,Z2234⟩,⟨(R u121 Z2973 121),Z7143,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4343 u91 91),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5199,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2380,Z6737,Z2380,Z2380⟩,⟨Z3204,Z7297,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3533,Z7474,(R u68 Z161 68)⟩,⟨Z1110,(R Z4882 u78 78),Z1110,Z1110⟩,⟨(R Z1949 u46 46),Z5389,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2663 u113 113),(R Z6865 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z378 68),Z3729,Z7679,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z4976 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z5582 u62 62),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 Z2845 117),Z7053,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z595,(R (R Z4043 u62 62) u78 78),Z595,Z595⟩,⟨Z1470,(R Z5093 u91 91),Z1470,Z1470⟩,⟨Z2261,Z5993,Z2261,Z2261⟩,⟨(R u57 Z3011 57),Z7186,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z935,(R Z4665 u62 62),Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z5233 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2435 103),Z6755,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7337,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,Z7385,(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1799,Z5285,Z1799,Z1799⟩,⟨Z2487,Z6786,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z213 65),Z3589,(R Z7535 u46 46),(R u65 Z213 65)⟩,⟨Z1137,(R (R Z4917 u15 15) u79 79),Z1137,Z1137⟩,⟨(R u103 Z2028 103),(R (R Z5446 u91 91) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u114 Z2706 114),Z6906,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z461,Z3793,(R Z7737 u46 46),Z461⟩,⟨Z1328,(R (R Z5021 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2185,(R (R Z5707 u62 62) u102 102),Z2185,Z2185⟩,⟨(R u128 Z2902 128),Z7079,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z663,(R (R Z4101 u15 15) u79 79),Z663,Z663⟩,⟨Z1517,Z5152,Z1517,Z1517⟩,⟨Z2287,(R Z6517 u46 46),Z2287,Z2287⟩,⟨(R u128 Z3084 128),Z7221,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7427,(R u65 Z32 65)⟩,⟨(R u53 Z1033 53),(R Z4795 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1838 4),(R Z5313 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6813,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3637,Z7599,(R (R Z279 u78 78) u102 102)⟩,⟨Z1177,(R (R Z4936 u15 15) u79 79),Z1177,Z1177⟩,⟨Z2076,(R Z5483 u91 91),Z2076,Z2076⟩,⟨(R u117 Z2741 117),Z6952,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3832,Z7780,(R Z518 u15 15)⟩,⟨Z1355,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1355,Z1355⟩,⟨Z2219,(R Z5794 u62 62),Z2219,Z2219⟩,⟨(R u121 Z2933 121),Z7119,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,⟨Z1568,Z5174,Z1568,Z1568⟩,⟨Z2328,Z6718,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7260,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,(R Z7449 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4864 u78 78),Z1088,Z1088⟩,⟨(R u53 Z1891 53),Z5373,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2635,Z6836,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3696,Z7649,(R u4 Z347 4)⟩,⟨(R u96 Z1222 96),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R Z5525 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,Z7014,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),Z3880,(R Z7843 u46 46),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z5071 u62 62),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2238,Z5831,Z2238,Z2238⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7159 u46 46),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u114 Z894 114),(R Z4484 u102 102),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5206 u62 62),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6742,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3233 u64 64),Z7302,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3546,(R Z7483 u46 46),(R u68 Z168 68)⟩,⟨Z1116,(R Z4888 u78 78),Z1116,Z1116⟩,⟨(R u103 Z2007 103),Z5394,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2674,(R Z6878 u46 46),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z389 1),Z3735,Z7688,(R u1 Z389 1)⟩,⟨Z1299,(R (R (R Z4993 u15 15) u79 79) u102 102),Z1299,Z1299⟩,⟨Z2166,(R Z5667 u102 102),Z2166,Z2166⟩,⟨Z2859,Z7058,Z2859,Z2859⟩⟩,⟨⟨Z619,(R (R Z4053 u15 15) u79 79),Z619,Z619⟩,⟨Z1476,(R Z5101 u91 91),Z1476,Z1476⟩,⟨Z2267,Z6125,Z2267,Z2267⟩,⟨(R u121 Z3026 121),Z7191,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z950,Z4720,Z950,Z950⟩,⟨Z1723,(R Z5251 u102 102),Z1723,Z1723⟩,⟨(R u103 Z2444 103),Z6764,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7343,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7395,(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4761 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1808 103),(R Z5290 u62 62),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2492 128),Z6790,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨Z225,Z3595,(R Z7562 u46 46),Z225⟩,⟨Z1153,(R (R Z4921 u15 15) u79 79),Z1153,Z1153⟩,⟨Z2044,(R (R Z5451 u91 91) u102 102),Z2044,Z2044⟩,⟨(R u53 Z2722 53),(R Z6913 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z470,Z3801,(R Z7744 u46 46),Z470⟩,⟨Z1335,(R (R Z5026 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨Z2908,Z7086,Z2908,Z2908⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4107 u15 15) u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 Z1530 96),Z5157,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2292,Z6549,Z2292,Z2292⟩,⟨Z3088,Z7235,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3425,Z7431,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),(R Z5326 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2600 114),Z6819,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3645,(R Z7619 u46 46),(R (R Z306 u15 15) u39 39)⟩,⟨Z1182,(R (R Z4942 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u57 Z2089 57),(R Z5489 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2749 117),Z6972,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3840,(R Z7792 u46 46),(R Z543 u91 91)⟩,⟨Z1366,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1366,Z1366⟩,⟨Z2223,(R Z5800 u62 62),Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z7125,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4188,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5186,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2336,Z6724,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7274 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,Z7456,(R u4 Z152 4)⟩,⟨Z1098,(R Z4869 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1914 117),Z5379,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2646,(R Z6844 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z361 68),Z3712,Z7658,(R u68 Z361 68)⟩,⟨Z1231,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1231,Z1231⟩,⟨Z2136,Z5550,Z2136,Z2136⟩,⟨(R u53 Z2817 53),(R Z7027 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3884,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1438 96),Z5079,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7168 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u114 Z903 114),Z4593,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5213 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2402,Z6746,Z2402,Z2402⟩,⟨(R u128 Z3243 128),(R Z7316 u46 46),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3551,Z7499,(R u68 Z172 68)⟩,⟨Z1121,(R (R Z4901 u62 62) u78 78),Z1121,Z1121⟩,⟨(R u103 Z2011 103),(R Z5401 u62 62),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2689 u50 50),Z6887,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u65 Z418 65),Z3741,Z7700,(R u65 Z418 65)⟩,⟨Z1305,(R (R (R Z4998 u15 15) u79 79) u102 102),Z1305,Z1305⟩,⟨Z2173,(R Z5679 u102 102),Z2173,Z2173⟩,⟨(R Z2880 u64 64),Z7063,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4063 u15 15) u79 79) u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1485,Z5114,Z1485,Z1485⟩,⟨Z2271,Z6257,Z2271,Z2271⟩,⟨(R u121 Z3037 121),Z7195,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1738 u50 50),(R (R Z5256 u62 62) u102 102),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2461,Z6769,Z2461,Z2461⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7354,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z7413,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4777 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z5296 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2496 128),Z6798,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨Z243,Z3606,Z7576,Z243⟩,⟨Z1163,(R (R Z4927 u15 15) u79 79),Z1163,Z1163⟩,⟨(R Z2052 u39 39),(R Z5472 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2728 53),Z6922,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3809,Z7754,(R Z488 u78 78)⟩,⟨Z1339,(R (R Z5031 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2198,Z5773,Z2198,Z2198⟩,⟨(R u57 Z2921 57),Z7098,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z773,(R (R Z4112 u15 15) u79 79),Z773,Z773⟩,⟨(R u96 Z1537 96),Z5164,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2316 u46 46),(R Z6585 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3092,(R Z7244 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3441,Z7438,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4840 u78 78) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),Z5339,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6824,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3671,Z7640,(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R (R (R Z4950 u15 15) u62 62) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2100 57),(R (R Z5501 u62 62) u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2756 53),(R Z6978 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3859,Z7803,(R u4 Z548 4)⟩,⟨Z1398,(R (R Z5053 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2228,(R Z5814 u62 62),Z2228,Z2228⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7133 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R Z859 u113 113),Z4285,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1594,(R Z5192 u62 62),Z1594,Z1594⟩,⟨Z2346,Z6733,Z2346,Z2346⟩,⟨(R u128 Z3197 128),(R Z7288 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3527,Z7462,(R u4 Z156 4)⟩,⟨Z1103,(R Z4878 u78 78),Z1103,Z1103⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨Z2659,(R Z6852 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z371 68),Z3722,Z7673,(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R Z4971 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),Z5565,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7042,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R Z5086 u62 62),Z1450,Z1450⟩,⟨Z2248,(R Z5852 u62 62),Z2248,Z2248⟩,⟨(R u57 Z3001 57),Z7178,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z917,Z4624,Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R Z5220 u62 62) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6751,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3263,(R Z7328 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3569,Z7507,(R u1 Z176 1)⟩,⟨Z1125,(R (R Z4905 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u103 Z2018 103),(R Z5413 u62 62),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u114 Z2694 114),Z6891,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z427 65),Z3759,(R Z7719 u46 46),(R u65 Z427 65)⟩,⟨Z1312,(R (R Z5012 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2177,(R Z5684 u102 102),Z2177,Z2177⟩,⟨(R u128 Z2890 128),Z7070,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4075 u15 15) u79 79) u102 102),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1496,(R Z5131 u102 102),Z1496,Z1496⟩,⟨Z2275,Z6453,Z2275,Z2275⟩,⟨Z3062,Z7199,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4741 u15 15) u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u102 102),Z5273,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6774,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3325,Z7359,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3351,(R Z7379 u46 46),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R (R Z4747 u15 15) u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1790 u39 39),Z5278,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2484,Z6782,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z207 65),Z3583,Z7525,(R u65 Z207 65)⟩,⟨Z1130,(R (R Z4912 u15 15) u79 79),Z1130,Z1130⟩,⟨(R u103 Z2025 103),(R Z5428 u91 91),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u114 Z2703 114),Z6903,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z440,Z3784,(R Z7728 u46 46),Z440⟩,⟨Z1320,(R (R Z5018 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2182,(R Z5692 u102 102),Z2182,Z2182⟩,⟨Z2897,Z7076,Z2897,Z2897⟩⟩,⟨⟨Z657,(R (R Z4093 u15 15) u79 79),Z657,Z657⟩,⟨Z1505,Z5148,Z1505,Z1505⟩,⟨Z2281,(R Z6477 u46 46),Z2281,Z2281⟩,⟨(R Z3077 u64 64),Z7217,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7423,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z4791 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),Z5309,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2502,Z6807,Z2502,Z2502⟩⟩,⟨⟨(R Z275 u78 78),Z3625,Z7588,(R Z275 u78 78)⟩,⟨Z1172,(R (R Z4933 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u103 Z2065 103),(R (R Z5479 u62 62) u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2736 53),Z6940,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3829,(R Z7763 u46 46),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5037 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2213,Z5787,Z2213,Z2213⟩,⟨(R u57 Z2929 57),(R Z7114 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4118 u15 15) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1553,(R Z5170 u62 62),Z1553,Z1553⟩,⟨Z2322,Z6714,Z2322,Z2322⟩,⟨(R u128 Z3097 128),(R Z7253 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,Z7444,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R (R Z4847 u62 62) u78 78) u102 102),Z1070,Z1070⟩,⟨(R u53 Z1879 53),(R Z5359 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z341 4),Z3690,Z7646,(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2119 121),(R Z5507 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7005 u46 46),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3866,Z7835,(R u4 Z560 4)⟩,⟨(R Z1415 u32 32),(R Z5058 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2235,(R Z5821 u62 62),Z2235,Z2235⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7148 u46 46),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4344 u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5200,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2395 u102 102),Z6738,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3209,Z7298,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3534,(R Z7475 u46 46),(R u68 Z162 68)⟩,⟨Z1113,(R Z4884 u78 78),Z1113,Z1113⟩,⟨(R Z1950 u46 46),Z5390,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2665 u113 113),Z6869,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z379 68),Z3730,(R Z7682 u46 46),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z4977 u15 15) u62 62) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),Z5583,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7055,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z599,(R (R Z4044 u62 62) u78 78),Z599,Z599⟩,⟨Z1471,(R Z5094 u91 91),Z1471,Z1471⟩,⟨Z2264,(R Z6013 u46 46),Z2264,Z2264⟩,⟨(R u57 Z3012 57),Z7188,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z938,(R Z4667 u62 62),Z938,Z938⟩,⟨(R u65 Z1700 65),Z5234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),Z6759,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7338,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7388 u46 46),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4752 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1802 103),Z5287,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u128 Z2488 128),Z6787,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3591,(R Z7542 u46 46),(R u65 Z214 65)⟩,⟨Z1140,(R (R Z4918 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u103 Z2029 103),(R (R Z5447 u91 91) u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u114 Z2707 114),Z6907,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z462,Z3794,Z7738,Z462⟩,⟨Z1329,(R (R Z5022 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2186,Z5757,Z2186,Z2186⟩,⟨(R u128 Z2903 128),Z7080,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z664,(R (R Z4104 u15 15) u79 79),Z664,Z664⟩,⟨(R (R Z1526 u32 32) u62 62),Z5154,(R (R Z1526 u32 32) u62 62),(R (R Z1526 u32 32) u62 62)⟩,⟨Z2289,(R Z6520 u46 46),Z2289,Z2289⟩,⟨(R u128 Z3085 128),(R Z7223 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,Z7428,(R u65 Z33 65)⟩,⟨(R u53 Z1036 53),(R (R Z4797 u62 62) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1848 68),(R Z5319 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2597 114),(R Z6814 u46 46),(R u114 Z2597 114),(R u114 Z2597 114)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3641,Z7600,(R (R Z280 u78 78) u102 102)⟩,⟨Z1178,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1178,Z1178⟩,⟨(R Z2082 u102 102),(R Z5484 u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2743 117),Z6961,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z519 u15 15),Z3833,(R Z7783 u46 46),(R Z519 u15 15)⟩,⟨Z1358,(R (R Z5041 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2220,Z5795,Z2220,Z2220⟩,⟨(R u121 Z2934 121),Z7122,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4164,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,(R Z5176 u62 62),Z1571,Z1571⟩,⟨Z2330,Z6719,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,Z7450,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z4866 u62 62) u78 78),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5374,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,Z6839,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3707,Z7650,(R u4 Z351 4)⟩,⟨(R u96 Z1223 96),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R Z5528 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),(R Z7018 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3881,(R Z7844 u46 46),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),Z5072,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2239,(R Z5833 u62 62),Z2239,Z2239⟩,⟨(R u121 Z2978 121),Z7160,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z895,(R Z4488 u102 102),Z895,Z895⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5207,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6743,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R Z3234 u64 64),(R Z7303 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3547,(R Z7484 u46 46),(R u68 Z169 68)⟩,⟨Z1118,(R (R Z4896 u62 62) u78 78),Z1118,Z1118⟩,⟨(R u103 Z2008 103),(R Z5395 u62 62),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2675,(R Z6879 u46 46),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z392 1),Z3737,Z7691,(R u1 Z392 1)⟩,⟨Z1300,(R (R (R Z4994 u15 15) u79 79) u102 102),Z1300,Z1300⟩,⟨Z2167,(R Z5673 u102 102),Z2167,Z2167⟩,⟨Z2866,Z7059,Z2866,Z2866⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4056 u15 15) u79 79),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1478,(R Z5103 u102 102),Z1478,Z1478⟩,⟨Z2268,(R Z6156 u46 46),Z2268,Z2268⟩,⟨(R u121 Z3027 121),Z7192,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z956,Z4728,Z956,Z956⟩,⟨Z1734,(R Z5253 u102 102),Z1734,Z1734⟩,⟨(R Z2450 u79 79),Z6766,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7344,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z7407 u46 46),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R Z4764 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1815,Z5291,Z1815,Z1815⟩,⟨Z2493,Z6791,Z2493,Z2493⟩⟩,⟨⟨Z228,Z3596,Z7567,Z228⟩,⟨Z1154,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1154,Z1154⟩,⟨Z2046,(R (R Z5453 u91 91) u102 102),Z2046,Z2046⟩,⟨(R u53 Z2724 53),Z6917,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z476,Z3803,Z7745,Z476⟩,⟨Z1336,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1336,Z1336⟩,⟨Z2193,(R Z5766 u62 62),Z2193,Z2193⟩,⟨(R u57 Z2916 57),Z7089,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4108 u15 15) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1531,Z5158,Z1531,Z1531⟩,⟨Z2293,(R Z6556 u46 46),Z2293,Z2293⟩,⟨(R u128 Z3089 128),Z7238,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3427,Z7432,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z5333,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2601 114),Z6820,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z310,Z3647,(R Z7623 u46 46),Z310⟩,⟨Z1186,(R (R Z4945 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u57 Z2091 57),(R Z5490 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2750 117),Z6973,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3841,Z7797,(R (R Z544 u79 79) u91 91)⟩,⟨Z1367,(R (R Z5050 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2224,(R Z5809 u62 62),Z2224,Z2224⟩,⟨(R u121 Z2940 121),Z7128,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4208 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),(R Z5188 u62 62),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2342,Z6725,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7279 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3501,(R Z7457 u46 46),(R u4 Z153 4)⟩,⟨Z1099,(R (R Z4874 u62 62) u78 78),Z1099,Z1099⟩,⟨(R u117 Z1917 117),(R Z5380 u62 62),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2647,Z6845,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z365 68),Z3713,Z7660,(R u68 Z365 68)⟩,⟨Z1235,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1235,Z1235⟩,⟨Z2140,Z5555,Z2140,Z2140⟩,⟨(R u53 Z2819 53),(R Z7031 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3885,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1439 96),Z5080,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2243,Z5846,Z2243,Z2243⟩,⟨(R u121 Z2982 121),Z7170,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u114 Z905 114),(R Z4614 u62 62),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5214 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2404,Z6748,Z2404,Z2404⟩,⟨(R u128 Z3244 128),Z7322,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3563,Z7501,(R u68 Z173 68)⟩,⟨Z1122,(R Z4902 u78 78),Z1122,Z1122⟩,⟨(R u103 Z2012 103),Z5402,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2690 u50 50),Z6888,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u65 Z421 65),Z3756,(R Z7701 u46 46),(R u65 Z421 65)⟩,⟨Z1309,(R (R (R Z4999 u15 15) u79 79) u102 102),Z1309,Z1309⟩,⟨Z2174,(R Z5680 u102 102),Z2174,Z2174⟩,⟨(R Z2881 u64 64),(R Z7064 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1487,(R Z5128 u102 102),Z1487,Z1487⟩,⟨Z2272,(R Z6277 u46 46),Z2272,Z2272⟩,⟨(R u121 Z3039 121),Z7196,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1740,(R Z5257 u102 102),Z1740,Z1740⟩,⟨Z2463,Z6770,Z2463,Z2463⟩,⟨(R u128 Z3311 128),Z7356,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,Z7414,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4782 u62 62) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),Z5297,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2497 128),Z6799,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z248,Z3609,Z7578,Z248⟩,⟨Z1165,(R (R Z4928 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z2055 u39 39),(R Z5473 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2729 53),Z6923,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z490,Z3823,(R Z7755 u46 46),Z490⟩,⟨Z1340,(R (R Z5032 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2204,Z5780,Z2204,Z2204⟩,⟨(R u57 Z2922 57),Z7107,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4113 u15 15) u62 62) u79 79),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1539 96),Z5165,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2318 u46 46),(R Z6588 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3093,Z7248,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3452,Z7439,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4841 u78 78) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R Z5354 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z6825 u46 46),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z334,Z3672,Z7641,Z334⟩,⟨(R Z1208 u32 32),(R (R Z4951 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2102 57),(R Z5502 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2757 53),Z6985,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3860,Z7806,(R u4 Z551 4)⟩,⟨Z1403,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1403,Z1403⟩,⟨Z2230,Z5815,Z2230,Z2230⟩,⟨(R u57 Z2949 57),Z7134,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z864,Z4287,Z864,Z864⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5193 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2347,Z6734,Z2347,Z2347⟩,⟨(R u128 Z3198 128),Z7294,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3528,Z7463,(R u4 Z157 4)⟩,⟨Z1105,(R Z4879 u78 78),Z1105,Z1105⟩,⟨(R Z1945 u46 46),Z5386,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2660 u113 113),Z6857,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z372 68),Z3725,(R Z7674 u46 46),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R Z4972 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2158 u46 46),Z5568,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u117 Z2836 117),Z7043,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1453,Z5087,Z1453,Z1453⟩,⟨Z2254,(R Z5864 u62 62),Z2254,Z2254⟩,⟨(R u57 Z3002 57),Z7179,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z922,Z4636,Z922,Z922⟩,⟨Z1680,(R Z5221 u91 91),Z1680,Z1680⟩,⟨Z2428,Z6752,Z2428,Z2428⟩,⟨(R u128 Z3291 128),Z7332,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3575,(R Z7508 u46 46),(R u1 Z180 1)⟩,⟨Z1126,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1126,Z1126⟩,⟨(R u103 Z2020 103),Z5414,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u114 Z2695 114),Z6892,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3760,Z7720,(R u65 Z428 65)⟩,⟨Z1313,(R (R Z5013 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2178,(R (R Z5685 u62 62) u102 102),Z2178,Z2178⟩,⟨Z2891,Z7071,Z2891,Z2891⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1497,(R Z5133 u102 102),Z1497,Z1497⟩,⟨Z2276,Z6455,Z2276,Z2276⟩,⟨Z3072,Z7202,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z5274,Z1765,Z1765⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6775 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3327,Z7360,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7383,(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1791 u39 39),Z5282,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2485,Z6783,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z208 65),Z3585,Z7526,(R u65 Z208 65)⟩,⟨Z1134,(R (R Z4914 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u103 Z2026 103),(R (R Z5429 u62 62) u91 91),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u114 Z2704 114),Z6904,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z453,Z3787,Z7735,Z453⟩,⟨Z1322,(R (R (R Z5019 u15 15) u62 62) u79 79),Z1322,Z1322⟩,⟨Z2183,(R Z5699 u102 102),Z2183,Z2183⟩,⟨(R u128 Z2899 128),Z7077,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z658,(R (R Z4095 u15 15) u79 79),Z658,Z658⟩,⟨Z1506,Z5149,Z1506,Z1506⟩,⟨Z2282,(R Z6480 u46 46),Z2282,Z2282⟩,⟨(R Z3078 u64 64),Z7219,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7424,(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R Z4792 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1836 4),Z5311,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6808,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3632,Z7591,(R (R Z276 u78 78) u102 102)⟩,⟨Z1174,(R (R Z4934 u15 15) u79 79),Z1174,Z1174⟩,⟨(R u103 Z2066 103),(R Z5480 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2737 117),(R Z6942 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3830,(R Z7764 u46 46),(R Z515 u15 15)⟩,⟨Z1347,(R (R Z5038 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2216,Z5789,Z2216,Z2216⟩,⟨(R u121 Z2930 121),Z7115,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4120 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1564,Z5171,Z1564,Z1564⟩,⟨Z2323,Z6716,Z2323,Z2323⟩,⟨Z3098,Z7254,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,Z7447,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4848 u78 78) u102 102),Z1076,Z1076⟩,⟨(R u53 Z1881 53),(R Z5360 u102 102),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2623,Z6834,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3691,Z7647,(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2121 121),(R (R Z5508 u62 62) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7007,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3868,(R Z7837 u46 46),(R u4 Z561 4)⟩,⟨Z1418,Z5065,Z1418,Z1418⟩,⟨Z2236,Z5829,Z2236,Z2236⟩,⟨(R u121 Z2975 121),(R Z7154 u46 46),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4361 u62 62) u91 91),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5201,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6739,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3211,Z7300,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3540,Z7476,(R u68 Z163 68)⟩,⟨Z1114,(R Z4885 u78 78),Z1114,Z1114⟩,⟨(R u103 Z2004 103),Z5392,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2666,(R Z6870 u46 46),Z2666,Z2666⟩⟩,⟨⟨Z384,Z3732,(R Z7683 u46 46),Z384⟩,⟨(R Z1282 u91 91),(R (R Z4978 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2163,Z5585,Z2163,Z2163⟩,⟨(R u117 Z2847 117),Z7056,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z609,(R Z4048 u78 78),Z609,Z609⟩,⟨Z1472,(R Z5095 u91 91),Z1472,Z1472⟩,⟨Z2265,(R Z6016 u46 46),Z2265,Z2265⟩,⟨(R u57 Z3014 57),Z7189,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z940,(R Z4668 u62 62),Z940,Z940⟩,⟨(R Z1706 u113 113),(R Z5248 u102 102),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2439,(R Z6760 u46 46),Z2439,Z2439⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7339 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3359,(R Z7392 u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4753 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z1803 103),Z5288,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2490 128),Z6788,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3593,(R Z7553 u46 46),(R u65 Z218 65)⟩,⟨Z1146,(R (R (R Z4919 u15 15) u62 62) u79 79),Z1146,Z1146⟩,⟨Z2030,(R (R Z5449 u91 91) u102 102),Z2030,Z2030⟩,⟨Z2717,Z6910,Z2717,Z2717⟩⟩,⟨⟨Z464,Z3795,Z7742,Z464⟩,⟨Z1330,(R (R Z5024 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2187,Z5758,Z2187,Z2187⟩,⟨Z2904,Z7083,Z2904,Z2904⟩⟩,⟨⟨Z666,(R (R Z4105 u15 15) u79 79),Z666,Z666⟩,⟨(R u96 Z1527 96),(R Z5155 u62 62),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2290,Z6545,Z2290,Z2290⟩,⟨Z3086,Z7228,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,Z7429,(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z4798 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),(R Z5320 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2598 114),Z6816,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3642,(R Z7601 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1179,(R (R Z4938 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2083,(R Z5485 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2744 117),(R Z6967 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z523,Z3835,(R Z7787 u46 46),Z523⟩,⟨Z1363,(R (R Z5047 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2221,Z5797,Z2221,Z2221⟩,⟨(R u121 Z2935 121),Z7123,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4173,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5177,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2332,Z6721,Z2332,Z2332⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7263,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z7451,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4867 u78 78),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5375,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2644,Z6842,Z2644,Z2644⟩⟩,⟨⟨(R u4 Z352 4),Z3708,(R Z7656 u46 46),(R u4 Z352 4)⟩,⟨(R u96 Z1226 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),(R Z5531 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),Z7020,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3882,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z5076 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2240,Z5836,Z2240,Z2240⟩,⟨(R u121 Z2979 121),(R Z7163 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u114 Z897 114),(R Z4495 u102 102),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5208 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R (R Z2400 u78 78) u102 102),(R Z6744 u46 46),(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R Z3235 u64 64),Z7305,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3548,Z7486,(R u68 Z170 68)⟩,⟨Z1119,(R (R Z4899 u62 62) u78 78),Z1119,Z1119⟩,⟨(R u103 Z2009 103),Z5398,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2683,Z6884,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3738,(R Z7693 u46 46),(R u1 Z398 1)⟩,⟨Z1302,(R (R (R Z4995 u15 15) u79 79) u102 102),Z1302,Z1302⟩,⟨Z2169,(R Z5676 u102 102),Z2169,Z2169⟩,⟨Z2869,Z7061,Z2869,Z2869⟩⟩,⟨⟨Z644,(R (R Z4059 u15 15) u79 79),Z644,Z644⟩,⟨Z1479,Z5111,Z1479,Z1479⟩,⟨Z2269,(R Z6220 u46 46),Z2269,Z2269⟩,⟨(R u121 Z3028 121),Z7193,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4733 u15 15) u78 78) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1735 u50 50),(R Z5254 u102 102),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7349 u46 46),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,Z7411,(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R (R Z4766 u62 62) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u128 Z2494 128),Z6796,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨Z236,Z3602,Z7568,Z236⟩,⟨Z1158,(R (R Z4923 u15 15) u79 79),Z1158,Z1158⟩,⟨Z2047,(R Z5466 u91 91),Z2047,Z2047⟩,⟨(R u53 Z2725 53),Z6919,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z482,Z3805,Z7749,Z482⟩,⟨Z1337,(R (R Z5028 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2194,Z5770,Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z7095,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,(R (R Z4109 u15 15) u79 79),Z758,Z758⟩,⟨Z1533,Z5162,Z1533,Z1533⟩,⟨Z2294,Z6573,Z2294,Z2294⟩,⟨(R u128 Z3090 128),Z7242,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3428,Z7434,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z5336,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2602 114),Z6821,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u103 Z317 103),Z3649,Z7633,(R u103 Z317 103)⟩,⟨Z1189,(R (R Z4948 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u57 Z2095 57),(R (R Z5492 u62 62) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2751 117),Z6975,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3854,Z7798,(R (R Z545 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5051 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2225,(R Z5812 u62 62),Z2225,Z2225⟩,⟨(R u121 Z2941 121),Z7131,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1583 96),Z5189,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2344,(R Z6727 u46 46),Z2344,Z2344⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7283 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,Z7458,(R u4 Z154 4)⟩,⟨Z1100,(R Z4875 u78 78),Z1100,Z1100⟩,⟨Z1928,Z5381,Z1928,Z1928⟩,⟨Z2648,Z6846,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z366 68),Z3716,Z7665,(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R Z4969 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,Z5558,Z2145,Z2145⟩,⟨(R u53 Z2821 53),Z7037,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3886,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1444 u91 91),Z5081,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2245,Z5849,Z2245,Z2245⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u114 Z908 114),(R Z4616 u62 62),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5215 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2407,Z6749,Z2407,Z2407⟩,⟨(R u128 Z3245 128),Z7323,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3564,Z7502,(R u68 Z174 68)⟩,⟨Z1123,(R (R Z4903 u62 62) u78 78),Z1123,Z1123⟩,⟨(R u103 Z2013 103),(R Z5410 u62 62),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2692 u50 50),Z6889,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3757,(R Z7708 u46 46),(R u65 Z422 65)⟩,⟨Z1310,(R (R (R (R Z5000 u15 15) u62 62) u79 79) u102 102),Z1310,Z1310⟩,⟨Z2175,(R Z5682 u102 102),Z2175,Z2175⟩,⟨(R Z2883 u64 64),Z7066,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4068 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1490,(R Z5129 u102 102),Z1490,Z1490⟩,⟨Z2273,(R Z6280 u46 46),Z2273,Z2273⟩,⟨(R Z3050 u91 91),Z7197,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4737 u15 15) u78 78) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u114 Z1746 114),Z5268,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2472,Z6772,Z2472,Z2472⟩,⟨Z3317,Z7357,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,Z7417,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),Z5303,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2498,Z6800,Z2498,Z2498⟩⟩,⟨⟨Z249,Z3611,Z7582,Z249⟩,⟨Z1166,(R (R Z4929 u15 15) u79 79),Z1166,Z1166⟩,⟨(R u103 Z2061 103),(R Z5474 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2731 53),(R Z6928 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3826,Z7756,(R Z491 u78 78)⟩,⟨Z1342,(R (R Z5033 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2207,Z5782,Z2207,Z2207⟩,⟨(R u57 Z2926 57),Z7108,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4114 u15 15) u62 62) u79 79),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1541 96),Z5167,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2319 u46 46),Z6653,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3094,Z7250,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3456,(R Z7440 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4842 u78 78) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z5355 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6829,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3674,Z7643,(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2112 121),(R (R Z5504 u62 62) u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2763 53),Z6992,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3861,Z7810,(R u4 Z554 4)⟩,⟨Z1404,(R (R Z5055 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2232,(R Z5816 u62 62),Z2232,Z2232⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z869,Z4288,Z869,Z869⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5194,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2375,Z6735,Z2375,Z2375⟩,⟨(R u128 Z3199 128),Z7295,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,Z7468,(R u4 Z158 4)⟩,⟨Z1107,(R Z4880 u78 78),Z1107,Z1107⟩,⟨(R Z1946 u46 46),Z5387,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2661 u113 113),Z6858,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z373 68),Z3726,Z7675,(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R (R Z4974 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),(R Z5570 u62 62),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 Z2843 117),Z7044,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4041 u62 62) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1455,(R (R Z5090 u91 91) u102 102),Z1455,Z1455⟩,⟨Z2256,(R Z5868 u62 62),Z2256,Z2256⟩,⟨(R u57 Z3003 57),Z7183,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z926,Z4655,Z926,Z926⟩,⟨(R u65 Z1689 65),Z5228,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2429 103),Z6753,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3292 128),Z7333,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3579,Z7513,(R u1 Z186 1)⟩,⟨Z1127,(R (R Z4907 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z5416,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u114 Z2696 114),Z6894,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3761,(R Z7723 u46 46),(R u65 Z430 65)⟩,⟨Z1316,(R (R Z5014 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2179,(R Z5688 u102 102),Z2179,Z2179⟩,⟨(R u128 Z2893 128),Z7072,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z653,(R (R Z4084 u15 15) u79 79),Z653,Z653⟩,⟨Z1498,(R Z5135 u102 102),Z1498,Z1498⟩,⟨Z2278,Z6456,Z2278,Z2278⟩,⟨(R Z3073 u64 64),Z7206,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u39 39),(R Z5275 u62 62),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6777,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3331,Z7365,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36235 ok36235)
