import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26164 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 1135002771931119662) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434569) (lf 6789095451536813932558) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 999906881227489328) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 981883683739484212) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 12617969311018801217558) (lf 6789077440436839301140) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8121147495) (lf 1044957174105440348) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147957909) (lf 1080980467727859796) (lf 12147957909) (lf 12147957909)) (node (lf 1107989974287270038) (lf 138553901154406) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610245001371) (lf 999895884366217238) (lf 122610245001371) (lf 122610245001371)) (lf 2072825)) (node (node (lf 4228128783) (lf 8855274919476792344620) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 104460248924220) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8560118000500578123808) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 9298140893534214635566) (lf 11611234443) (lf 11611234443)) (node (lf 6107586627) (lf 8560009904213916385294) (lf 6107586627) (lf 6107586627)) (node (lf 16175194321) (lf 1044957171689521208) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 1116994971229945914) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 8265123232001670463546) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 7010510426915794632724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872496543863466164312)) (node (node (lf 3825410069) (lf 1144031962157006934) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 1135030259721961550) (lf 12416622761) (lf 12416622761)) (node (lf 15101305045) (lf 7969930271034297679894) (lf 15101305045) (lf 15101305045)) (lf 3178761)) (node (node (lf 3422871587) (lf 8043735273822407524396) (lf 3422871587) (lf 3422871587)) (node (lf 56630151012419) (lf 6493893502061884063756) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175145191) (lf 8117459193125526880288) (lf 16175145191) (lf 16175145191)) (lf 3244369))) (node (node (node (lf 319495) (lf 11543085061) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 9371783757939645825076) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995510293) (lf 7969786151448175050766) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 7674737351848366751806) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 16107044942) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297449857048) (lf 8117423157731438084116) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2072827)) (node (node (lf 3959644179) (lf 1117019160485757030) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 8265123247394833252438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800609) (lf 7674674281662374150170) (lf 53332555800609) (lf 53332555800609)) (lf 3162391)) (node (node (lf 12148056227) (lf 9298194935630231552044) (lf 12148056227) (lf 12148056227)) (node (lf 7047028805) (lf 855760899175579660) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 8560081973902582349860) (lf 909387) (lf 909387)) (lf 3440987))) (node (node (node (lf 1187973) (lf 954858787574546478) (lf 1187973) (lf 1187973)) (node (lf 91277957880799342247591950) (lf 8265105214304626065460) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 134704738771093) (lf 999906878945787918) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131093) (lf 999913479639531588) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403094675) (lf 116557292929102) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 136353804124246) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9150562459341049888920) (lf 8559982887014198624278) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1720444884832141374)) (node (node (lf 14832328853) (lf 9297942734051098345516) (lf 14832328853) (lf 14832328853)) (node (lf 2089151) (lf 9372081019704308629600) (lf 2089151) (lf 2089151)) (node (lf 123709622460577) (lf 999889287967440928) (lf 123709622460577) (lf 123709622460577)) (lf 3506479)) (node (node (lf 15503581351) (lf 8855274920576303972398) (lf 15503581351) (lf 15503581351)) (node (lf 5302214723) (lf 999880490666328078) (lf 5302214723) (lf 5302214723)) (node (lf 1126030764565676202) (lf 855775192826740774) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 8855392014166615818286) (lf 15637815465) (lf 15637815465)) (node (lf 12396644407632502259728) (lf 999883789201260558) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 8117540266714912718896) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 1080962875676033076) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672337) (lf 136351925076026) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 5903651739295679725588) (lf 119311441748119) (lf 119311441748119)) (lf 7986798679)) (node (node (lf 1237015) (lf 1135023663256404052) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 139654083887216) (lf 1515577) (lf 1515577)) (node (lf 9224362949183415074970) (lf 999900282412793878) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2040049)) (node (node (lf 4228046863) (lf 116559775957036) (lf 4228046863) (lf 4228046863)) (node (lf 945866985711370435) (lf 138003609010238) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407143297191) (lf 990879885126238240) (lf 131407143297191) (lf 131407143297191)) (lf 3162431))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 9298167915131978907694) (lf 12550758563) (lf 12550758563)) (node (lf 14698586323) (lf 8117306060842591354894) (lf 14698586323) (lf 14698586323)) (node (lf 16175145169) (lf 122058541875260) (lf 16175145169) (lf 16175145169))) (node (node (lf 95667176464518) (lf 1089614) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466419) (lf 8486511182484352008250) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 999895884231999508) (lf 1777753) (lf 1777753)) (lf 16712130793)) (node (node (lf 5973155865) (lf 1080983766396960858) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 1135043453861691470) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025195735) (lf 999917874599100438) (lf 123710025195735) (lf 123710025195735)) (lf 3293449)) (node (node (lf 11476983971) (lf 9298113870836938735660) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 999880490532110348) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 999913477223612448) (lf 132506789404873) (lf 132506789404873)) (lf 3391829))) (node (node (node (lf 1368199) (lf 954857688062918700) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 119858847760436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974708232082422267924) (lf 7674674275065304383502) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056437) (lf 7969930293024530235454) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 16107217008) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 117661971955796) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441764505) (lf 999913476418306068) (lf 119311441764505) (lf 119311441764505)) (lf 2072701)) (node (node (lf 6107389979) (lf 1135039056553410672) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 9372062999808240975958) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401323098144) (lf 7969849208440028119066) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553)) (node (node (lf 1368103) (lf 9372080991117006307372) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 999906878811570188) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 8560118002699601379364) (lf 614443) (lf 614443)) (lf 3244381))) (node (node (node (lf 1253521) (lf 1116988374160179246) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 8855446060660679245876) (lf 97318524477583) (lf 97318524477583)) (node (lf 134704470204565) (lf 999907978457432078) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 8560226107782356140102) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 126452763508814) (lf 12013723795) (lf 12013723795)) (node (lf 12416606359) (lf 126458467762266) (lf 12416606359) (lf 12416606359)) (node (lf 50033349713947) (lf 7674566193072293806102) (lf 50033349713947) (lf 50033349713947)) (lf 17114783935)) (node (node (lf 14832377997) (lf 810742496161595436) (lf 14832377997) (lf 14832377997)) (node (lf 17114325167) (lf 972855591482097678) (lf 17114325167) (lf 17114325167)) (node (lf 15906709669) (lf 7674593220167616217120) (lf 15906709669) (lf 15906709669)) (lf 3309873)) (node (node (lf 3288670247) (lf 117659421818926) (lf 3288670247) (lf 3288670247)) (node (lf 12175256455500754599946) (lf 6493929531958414721038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389500973) (lf 999913477626265638) (lf 8389500973) (lf 8389500973)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8043744282121173909550) (lf 3154485291) (lf 3154485291)) (node (lf 131955422724240) (lf 6493974567954688507918) (lf 131955422724240) (lf 131955422724240)) (node (lf 16040911023) (lf 936849882932019256) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 12483338298) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1080966172667134010) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415303) (lf 7305631310497920057364) (lf 135804250415303) (lf 135804250415303)) (lf 17114783975)) (node (node (lf 14429659287) (lf 1008923973335646294) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262794264) (lf 963886874261880910) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725987057755) (lf 7969849206241004863510) (lf 68725987057755) (lf 68725987057755)) (lf 3227907)) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1130524466708447312) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720617126) (lf 7969849211738563002400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342661))) (node (node (node (lf 565253) (lf 9060335621) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 9298276001523035996206) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 7305658328797149446158) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 122059749982268) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 14228168788) (lf 2214731791) (lf 2214731791)) (node (lf 11289668610479358230546) (lf 9372026955618059157562) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526426882121) (lf 999900282278576148) (lf 66526426882121) (lf 66526426882121)) (lf 16712016089)) (node (node (lf 14563877015) (lf 1117012563415990362) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 8265123246295321624660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1144037465621479638) (lf 6493974574551758274586) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3260685)) (node (node (lf 1351717) (lf 8265123224305089069100) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 7674566187574735667212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016073) (lf 999920074293477408) (lf 16712016073) (lf 16712016073)) (lf 3424599))) (node (node (node (lf 335889) (lf 1035922481221517356) (lf 335889) (lf 335889)) (node (lf 1062944631225090188) (lf 136351522422836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 972855590743670798) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 8117540274411494113342) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 16644104312) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 131955623329876) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 5903651740395191353366) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675347516)) (node (node (lf 14698111115) (lf 1144050653854679160) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 9371954915616207143002) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 999913476820959258) (lf 15101321433) (lf 15101321433)) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 8264952088618760306734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 999920072951300108) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 122056797028388) (lf 1941707) (lf 1941707)) (lf 3473761))) (node (node (node (lf 1646745) (lf 12080021509) (lf 1646745) (lf 1646745)) (node (lf 105015105904783) (lf 9371981916323250487348) (lf 105015105904783) (lf 105015105904783)) (node (lf 9002984002601856041108) (lf 8560226076996030562318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072821) (lf 1044957172629045318) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 136348502523982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 139652607492186) (lf 12819259559) (lf 12819259559)) (node (lf 104576584816600607743361050) (lf 8560009908611962896406) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9408965512754617893054)) (node (node (lf 120957017735308) (lf 8486313016404165951532) (lf 120957017735308) (lf 120957017735308)) (node (lf 1515697) (lf 138003608682518) (lf 1515697) (lf 1515697)) (node (lf 134156258181316) (lf 7674638256163890004000) (lf 134156258181316) (lf 134156258181316)) (lf 3211577)) (node (node (lf 3825541157) (lf 131953073193006) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 7305586271203111387150) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941677) (lf 8560118009296671146032) (lf 1941677) (lf 1941677)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 8265123225404600696878) (lf 3959775243) (lf 3959775243)) (node (lf 1728595) (lf 7674566188674247294990) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 8117504242315940200504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 954865384510095418) (lf 9731940491) (lf 9731940491)) (node (lf 11879702673) (lf 8855392020763685584954) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 7010501419716539875348) (lf 135804653068487) (lf 135804653068487)) (lf 2023655)) (node (node (lf 2214797335) (lf 1117010364258517078) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 1008926169741606990) (lf 16711622837) (lf 16711622837)) (node (lf 123709890978005) (lf 7674737329858134196246) (lf 123709890978005) (lf 123709890978005)) (lf 3416479)) (node (node (lf 1319065) (lf 139649520484396) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 138003609256028) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 7305793446681575456800) (lf 66527500755017) (lf 66527500755017)) (lf 3408207))) (node (node (node (lf 1613957) (lf 138547525812229) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 837768491972378676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 792711603769704462) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 127558247841852) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 14362001486) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 122055723286548) (lf 66526963769417) (lf 66526963769417)) (lf 1024123)) (node (node (lf 14563942553) (lf 1117015861816655968) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 9371954912317672259668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139653010940118) (lf 999887088541499418) (lf 139653010940118) (lf 139653010940118)) (lf 3227925)) (node (node (lf 10773096719422698307588) (lf 8486511174787770613804) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5973286983) (lf 7674584201973245181964) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 6789194542823244169252) (lf 893003) (lf 893003)) (lf 3277145))) (node (node (node (lf 1187975) (lf 837765197262700590) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1080962874132250676) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007239381) (lf 7969849201842958352398) (lf 134705007239381) (lf 134705007239381)) (node (lf 1728691) (lf 8560280146579838173246) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762026697) (lf 7674539171474529533974) (lf 136903762026697) (lf 136903762026697)) (lf 1139548161054703836)) (node (node (lf 10805797013) (lf 95669054717996) (lf 10805797013) (lf 10805797013)) (node (lf 1564859) (lf 8855473106447699329120) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 6789140497428692369440) (lf 15101305049) (lf 15101305049)) (lf 3457325)) (node (node (lf 15503532199) (lf 9297969756748374245422) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 6124985643284297842702) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 792724797909237798) (lf 1958059) (lf 1958059)) (lf 3408231))) (node (node (node (lf 1006739467) (lf 954862085975212084) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 9372080995515052818484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 8560280120191559106574) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007221) (lf 999920077514702928) (lf 2007221) (lf 2007221))) (node (node (lf 10182981044251920580612) (lf 981901276059746388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16577454247) (lf 138553498501216) (lf 16577454247) (lf 16577454247)) (node (lf 122610379350171) (lf 999889287296352278) (lf 122610379350171) (lf 122610379350171)) (lf 2089209)) (node (node (lf 2214813711) (lf 9371756731943835041836) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 138003608764448) (lf 4765294659) (lf 4765294659)) (node (lf 134156257886372) (lf 828750296393383968) (lf 134156257886372) (lf 134156257886372)) (lf 3359035)) (node (node (lf 7046897705) (lf 981880382318821422) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 999881590177972238) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523751535) (lf 7674701315354766327856) (lf 8523751535) (lf 8523751535)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 11879653541) (lf 1144009971320078382) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 7010456380421731205134) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 7969930285327948841008) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 1008905281503756340) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 123157785346106) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788950) (lf 7010438369321756573716) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121147479)) (node (node (lf 14295441557) (lf 1080980467862077524) (lf 14295441557) (lf 14295441557)) (node (lf 1107986675349635222) (lf 139653412798566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029675210) (lf 828744798835245078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2072817)) (node (node (lf 1812127759) (lf 9150422824656682041388) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 118753900298300) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 855771894291857440) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522875))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 9371927869829187059758) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 6493992582353198022670) (lf 6107586579) (lf 6107586579)) (node (lf 16175194289) (lf 936853181466918972) (lf 16175194289) (lf 16175194289))) (node (node (lf 5301985295) (lf 1135009369739460666) (lf 5301985295) (lf 5301985295)) (node (lf 16174686377) (lf 8855419042361449857082) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 792714902304587796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164280)) (node (node (lf 5972893717) (lf 1008926172224684122) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 1144037459110920270) (lf 16711622837) (lf 16711622837)) (node (lf 16980386013) (lf 8117504223624242528278) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 639588116927201292) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016103) (lf 999907979665391648) (lf 16712016103) (lf 16712016103)) (lf 3342673))) (node (node (node (lf 581639) (lf 11543814188) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 12080234548) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 8117360104038119899150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 7969885257028256448574) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 15436128358) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 16643981390) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 999903580813508628) (lf 123709622509781) (lf 123709622509781)) (lf 2089211)) (node (node (lf 6107127827) (lf 1135033558861054054) (lf 6107127827) (lf 6107127827)) (node (lf 33539064504365) (lf 8486511197877514797142) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555735073) (lf 999900282681229338) (lf 53332555735073) (lf 53332555735073)) (lf 3408159)) (node (node (lf 11611218085) (lf 9298239971626505338924) (lf 11611218085) (lf 11611218085)) (node (lf 5973352521) (lf 936825693676208140) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 7010591500505180471332) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 1253509) (lf 981880385204600878) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 8265123228703135580212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 7674737325460087685134) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 999920076709396548) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013707411) (lf 117656804573262) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 138552827412566) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9150593986187843141784) (lf 6493974572352735019030) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1720444884832075838)) (node (node (lf 14832328845) (lf 9371729710346070769708) (lf 14832328845) (lf 14832328845)) (node (lf 17114325167) (lf 9298276032309361573990) (lf 17114325167) (lf 17114325167)) (node (lf 15101272225) (lf 8560027928508030550048) (lf 15101272225) (lf 15101272225)) (lf 3522863)) (node (node (lf 8486285992611741450374) (lf 9297996778346138517550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 5682272792713718054926) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 8117423167627042734118) (lf 1941613) (lf 1941613)) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 9150539919346505515054) (lf 15637881001) (lf 15637881001)) (node (lf 12396716465226540187664) (lf 8559982882616152113166) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 999917876343930928) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624270987) (lf 1135006071204577332) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 138550948364346) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 7674539170375017906196) (lf 122610110881991) (lf 122610110881991)) (lf 16712130791)) (node (node (lf 5838675991) (lf 1135023663390621780) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956382669815962) (lf 936831191234347030) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2040033)) (node (node (lf 1288063580436119566) (lf 117659287601196) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1613893) (lf 138003609059396) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996358) (lf 122056528592928) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3350935))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 8855473078959908634670) (lf 12550758539) (lf 12550758539)) (node (lf 14295916739) (lf 999889286759481358) (lf 14295916739) (lf 14295916739)) (node (lf 16175145137) (lf 122058944577596) (lf 16175145137) (lf 16175145137))) (node (node (lf 95667109314694) (lf 638983) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959857203) (lf 8855446063959214129210) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 7010591491709087449108) (lf 53332287348821) (lf 53332287348821)) (lf 16712130777)) (node (node (lf 10268893333) (lf 1117012562409111557) (lf 10268893333) (lf 10268893333)) (node (lf 33539064487979) (lf 8043744303011894837332) (lf 33539064487979) (lf 33539064487979)) (node (lf 140202833862875) (lf 8560262110191096102934) (lf 140202833862875) (lf 140202833862875)) (lf 3326217)) (node (node (lf 12013854883) (lf 9371900847131911159852) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 7674521151578461880332) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081641) (lf 8117540257918819696672) (lf 16712081641) (lf 16712081641)) (lf 3424597))) (node (node (node (lf 1630343) (lf 963864887183458348) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 123157382692916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 102762974726248130400518164) (lf 7969822180245194080270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007251) (lf 8117504245614475083838) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 16107044871) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 119860995244116) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709622509769) (lf 999917874464882708) (lf 123709622509769) (lf 123709622509769)) (lf 68727329235005)) (node (node (lf 12550627475) (lf 1144046255808168048) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 8486511200076538052698) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585320401323032608) (lf 8117423161029972967450) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244321)) (node (node (lf 56628003282983) (lf 6862999539014284247086) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399367) (lf 999907978323214348) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 855774093315112996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 1384593) (lf 1135002772669693998) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 9298167918430513791028) (lf 105015240155279) (lf 105015240155279)) (node (lf 9003002018649834406084) (lf 7969930266636251168782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 999917877820325958) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 131950321729614) (lf 14161207443) (lf 14161207443)) (node (lf 12819308695) (lf 131956025983066) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388745191374922) (lf 7969714098252183502870) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 17114718431)) (node (node (lf 87971266199692) (lf 7822230229749414133804) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564857) (lf 122055320952846) (lf 1564857) (lf 1564857)) (node (lf 16443580613) (lf 7969741125347505913888) (lf 16443580613) (lf 16443580613)) (lf 3326257)) (node (node (lf 3825541159) (lf 119858445107246) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 6789077437138304417806) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 828759092486406192) (lf 1974509) (lf 1974509)) (lf 3539307)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 8265105211006091182126) (lf 3959791659) (lf 3959791659)) (node (lf 131956429430928) (lf 6789122473134578204686) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114718383) (lf 990893079265771576) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887652990688889487364) (lf 12482723847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 1116994970222968890) (lf 11879702701) (lf 11879702701)) (node (lf 119311441649815) (lf 7674566191972782178324) (lf 119311441649815) (lf 119311441649815)) (lf 17114783959)) (node (node (lf 14429642899) (lf 1035945570965700694) (lf 14429642899) (lf 14429642899)) (node (lf 11511308765289616048152) (lf 1117009263874179150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718605909) (lf 8117423158830949711894) (lf 68725718605909) (lf 68725718605909)) (lf 3260675)) (node (node (lf 6509830169) (lf 131952938975276) (lf 6509830169) (lf 6509830169)) (node (lf 14295802051) (lf 138003609157712) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 8117423164328507850784) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 1155205) (lf 116557292929029) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 9372062977818008420398) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 7969741115451901263886) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 990910671452045372) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 14227767303) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 9298276008120105762874) (lf 1482931) (lf 1482931)) (node (lf 66526426882073) (lf 855765297222090772) (lf 66526426882073) (lf 66526426882073)) (lf 16711884985)) (node (node (lf 10805780629) (lf 1135026961925505114) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 8855419056655101018196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123160269373654) (lf 6789122479731647971354) (lf 123160269373654) (lf 123160269373654)) (lf 3326221)) (node (node (lf 29140078338083) (lf 8855419034664868462636) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 999887087601975308) (lf 1646665) (lf 1646665)) (node (lf 16712016041) (lf 8560280130087163756576) (lf 16712016041) (lf 16712016041)) (lf 3473751))) (node (node (node (lf 335897) (lf 1080958477495304236) (lf 335897) (lf 335897)) (node (lf 1062946280693858444) (lf 138550545711156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 990869989521588238) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 999917877283455038) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 16912449541) (lf 14027202705) (lf 14027202705)) (node (lf 93091568007182266614972436) (lf 136353669906516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622493385) (lf 6493947550754970746902) (lf 123709622493385) (lf 123709622493385)) (lf 14020088513050675216444)) (node (node (lf 14698373275) (lf 1144052852877934716) (lf 14698373275) (lf 14698373275)) (node (lf 8523341883) (lf 9150621008329054142554) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 999920073890824218) (lf 123710025179297) (lf 123710025179297)) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 8486313017503677579310) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 5534689832924518449166) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 8117423166527531106340) (lf 1941675) (lf 1941675)) (lf 3490145))) (node (node (node (lf 1646761) (lf 12080685108) (lf 1646761) (lf 1646761)) (node (lf 131403384938639) (lf 9150666023434607001652) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 8117540248023215046670) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 8117540284307098763344) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 138547525812302) (lf 1220629) (lf 1220629)) (node (lf 12819259543) (lf 126458870415456) (lf 12819259543) (lf 12819259543)) (node (lf 12765696388194831515674) (lf 6789140491931134230550) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114833121)) (node (node (lf 120956615032972) (lf 8855247897879028072492) (lf 120956615032972) (lf 120956615032972)) (node (lf 1515681) (lf 1130524463084568602) (lf 1515681) (lf 1515681)) (node (lf 134156258181284) (lf 7969786161343779700768) (lf 134156258181284) (lf 134156258181284)) (lf 3227961)) (node (node (lf 7046766629) (lf 136351119769646) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 7674521152677973508110) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 855780690384879664) (lf 16980484269) (lf 16980484269)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 8486484154289517969454) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 7969714093854136991758) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 999913478834225208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11610988683) (lf 954865384644313146) (lf 11610988683) (lf 11610988683)) (node (lf 16174686383) (lf 9150539925943575281722) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 7674584206371291693076) (lf 122609976533143) (lf 122609976533143)) (lf 2023639)) (node (node (lf 3825410071) (lf 1117010364392734806) (lf 3825410071) (lf 3825410071)) (node (lf 1515689) (lf 1117012562409111630) (lf 1515689) (lf 1515689)) (node (lf 15101305051) (lf 7969885235038023893014) (lf 15101305051) (lf 15101305051)) (lf 3514795)) (node (node (lf 1319057) (lf 1008900880974069804) (lf 1319057) (lf 1319057)) (node (lf 56630151028807) (lf 138004280361064) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 7674728328156437577760) (lf 66528037642281) (lf 66528037642281)) (lf 3440975))) (node (node (node (lf 1105927) (lf 139647037456389) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 7822257255745224917044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076869) (lf 7010555459613533536270) (lf 51133264076869) (lf 51133264076869)) (node (lf 974931) (lf 7969876249829001691198) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 14630469710) (lf 1532083) (lf 1532083)) (node (lf 66526963769369) (lf 7231979442191768993812) (lf 66526963769369) (lf 66526963769369)) (lf 1040507)) (node (node (lf 14564139161) (lf 1135030260460388448) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998078618) (lf 9298239993616737894484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139652943790294) (lf 7010555466210603302938) (lf 139652943790294) (lf 139652943790294)) (lf 3277077)) (node (node (lf 11342749859) (lf 8855446056262632734764) (lf 11342749859) (lf 11342749859)) (node (lf 7047028807) (lf 999889286625263628) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 792723698397610020) (lf 892971) (lf 892971)) (lf 3293529))) (node (node (node (lf 1253511) (lf 11678031918) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1135006070466002996) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237781) (lf 8117423154432903200782) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126035163149123762) (lf 1044957172092174398) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 9150593986187843240136) (lf 7969687076654419230742) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 2089087)) (node (node (lf 10805797005) (lf 8486285994806401679404) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 9298194964217533874272) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 738678303845810208) (lf 15101305041) (lf 15101305041)) (lf 3522861)) (node (node (lf 11745419427) (lf 9371756733043346669614) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 6493920524759159963662) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 8117360117232259432486) (lf 2056395) (lf 2056395)) (lf 3424615))) (node (node (node (lf 1812045835) (lf 954862086109429812) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651726) (lf 12482887738) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 1044957168870948878) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 8560280156475442823248) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981059645284720644) (lf 1008922873689800788) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16577454231) (lf 139653010145376) (lf 16577454231) (lf 16577454231)) (node (lf 121510733439131) (lf 999890386807996438) (lf 121510733439131) (lf 121510733439131)) (lf 17114734817)) (node (node (lf 4228128795) (lf 102266124582956) (lf 4228128795) (lf 4228128795)) (node (lf 5033746499) (lf 138003608813606) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7674674284960909033504) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 11342766245) (lf 1008901980485697582) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 8559964868217642598414) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 7969849220534656024624) (lf 7584211023) (lf 7584211023)) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 8043735274921919152174) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412305) (lf 7674539167076483022862) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 8117504237917893689392) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 1035926879268028468) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 126456320278586) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419007622332438) (lf 7674521155976508391444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523800679)) (node (node (lf 14295670933) (lf 1117009264746889300) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974287171734) (lf 136355548954736) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224371956933029675162) (lf 7674674279463350894614) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072801)) (node (node (lf 4228079639) (lf 9371783753541599313964) (lf 4228079639) (lf 4228079639)) (node (lf 13624729795) (lf 16846143548) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 936836688792485920) (lf 131407277777063) (lf 131407277777063)) (lf 3244349))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 8486511175887282241582) (lf 12550791339) (lf 12550791339)) (node (lf 102157552558725185994768402) (lf 738668408241160206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175177937) (lf 972881979022753852) (lf 16175177937) (lf 16175177937))) (node (node (lf 783705509597364358) (lf 1144016568994218042) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 9150566947541339553850) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 7010555462912068419604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 13872496543863466033208)) (node (node (lf 3825475609) (lf 1008926172358901850) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1135033558256894030) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 999913476552523798) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 11476967587) (lf 8855392013067104190508) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 7674485122781442850828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 7969930276531855818784) (lf 15638257833) (lf 15638257833)) (lf 3342675))) (node (node (node (lf 1171591) (lf 11543085063) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 116560312827956) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762089264516544363790356) (lf 999895883829346318) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111830139851395718072385586) (lf 8117459209618201296958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 15436144742) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 16912449614) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 999906879348441108) (lf 119311441764553) (lf 119311441764553)) (lf 2056411)) (node (node (lf 3959644171) (lf 1135033558995271782) (lf 3959644171) (lf 3959644171)) (node (lf 68723570860085) (lf 8855446079352376918102) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 122056125939738) (lf 53332287299617) (lf 53332287299617)) (lf 3490079)) (node (node (lf 12148121765) (lf 9372026947921477763116) (lf 12148121765) (lf 12148121765)) (node (lf 7047094345) (lf 122055186415628) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 7674674287159932289060) (lf 811083) (lf 811083)) (lf 3490139))) (node (node (node (lf 1384581) (lf 1008901983103090734) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 8855419039062914973748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 7969885230639977381902) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 7969930297422576746566) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 119855827861582) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296204436) (lf 139652339056726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9150593986187708924056) (lf 6789122477532624715798) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 14093884496544902529086)) (node (node (lf 10805747853) (lf 6862999537914772619308) (lf 10805747853) (lf 10805747853)) (node (lf 12819325103) (lf 9372081023002843512934) (lf 12819325103) (lf 12819325103)) (node (lf 8302034753247350751392) (lf 6494001599448057430048) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211569)) (node (node (lf 1384489) (lf 11677581358) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 5903633721598635327502) (lf 5302214667) (lf 5302214667)) (node (lf 8389533805) (lf 999907980068044838) (lf 8389533805) (lf 8389533805)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 9298113871936450363438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131956429430984) (lf 6051252710184853962766) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194287) (lf 999920075367219248) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 1144013270459334708) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 139650460008506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 999883789603913748) (lf 135804653084887) (lf 135804653084887)) (lf 16712130775)) (node (node (lf 5838659603) (lf 1144030862645379156) (lf 5838659603) (lf 5838659603)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 122055857504278) (lf 1810525) (lf 1810525)) (lf 1974497)) (node (node (lf 1288063580436086798) (lf 119858310889516) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 11953868501719538221060) (lf 138003609075782) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996326) (lf 1044923081459990560) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3547567))) (node (node (node (lf 172037) (lf 98965106622469) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 9298194936729743179822) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 6494001589552452780046) (lf 14295916691) (lf 14295916691)) (node (lf 16174948529) (lf 972891874627551292) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 1105998) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 9298167921729048674362) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882133) (lf 7674674278363839266836) (lf 66526426882133) (lf 66526426882133)) (lf 16712114409)) (node (node (lf 10805780631) (lf 1117012563281772634) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 8265105231896812109908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862871) (lf 999920073622388758) (lf 140202833862871) (lf 140202833862871)) (lf 3195149)) (node (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 963880284776317062) (lf 999881590043754508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175145161) (lf 999917875270189088) (lf 16175145161) (lf 16175145161)) (lf 3490133))) (node (node (node (lf 139271) (lf 981879285692973100) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 126455917625396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237843) (lf 999900281875922958) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007219) (lf 999913479236878398) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 16107233392) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 123159530176596) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930391) (lf 999920073488171028) (lf 136904298930391) (lf 136904298930391)) (lf 68726792364093)) (node (node (lf 14698111123) (lf 1135043454465704056) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 8855446081551400173658) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 999903581216161818) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178789)) (node (node (lf 56628003266595) (lf 98967723868206) (lf 56628003266595) (lf 56628003266595)) (node (lf 14564270279) (lf 999913475881435148) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 936838887815741476) (lf 1958125) (lf 1958125)) (lf 3375457))) (node (node (node (lf 1646737) (lf 1144009971924451374) (lf 1646737) (lf 1646737)) (node (lf 131403519221903) (lf 9371954894725486215220) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117540287063797563540) (lf 8117504219226196017166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114389) (lf 8560262136579375169606) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013756563) (lf 131950455947342) (lf 12013756563) (lf 12013756563)) (node (lf 12416508055) (lf 136354072559706) (lf 12416508055) (lf 12416508055)) (node (lf 12765696388745191374874) (lf 8117288050842128351254) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114718399)) (node (node (lf 990879889287708812) (lf 8043591158634331406380) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564849) (lf 138003608616974) (lf 1564849) (lf 1564849)) (node (lf 16443580581) (lf 792721499374354464) (lf 16443580581) (lf 16443580581)) (lf 3277107)) (node (node (lf 7046766631) (lf 123156980039726) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 675618013457858574) (lf 14698504331) (lf 14698504331)) (node (lf 16175177901) (lf 7674674293757002055728) (lf 16175177901) (lf 16175177901)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 8855401021365870575662) (lf 3959808043) (lf 3959808043)) (node (lf 1080987069898621072) (lf 720654009731645454) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 122058139205688) (lf 1974385) (lf 1974385))) (node (node (lf 1206973497100812292) (lf 12483354682) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030849709) (lf 1135009369000886330) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804250415255) (lf 8117288049742616723476) (lf 135804250415255) (lf 135804250415255)) (lf 2089207)) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1515701) (lf 1008923970718318670) (lf 1515701) (lf 1515701)) (node (lf 68725987057749) (lf 999903580947726358) (lf 68725987057749) (lf 68725987057749)) (lf 3293443)) (node (node (lf 6509830161) (lf 136350985551916) (lf 6509830161) (lf 6509830161)) (node (lf 14295834821) (lf 1130524467245318232) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642343) (lf 999903581618815008) (lf 66528037642343) (lf 66528037642343)) (lf 3342667))) (node (node (node (lf 1220741) (lf 117656804573189) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 9372080992216517935150) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569923) (lf 8117315068041846112270) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 122060286918716) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 14228185172) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 9372080998813587701818) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 936830091722719252) (lf 66526963769429) (lf 66526963769429)) (lf 136904835801273)) (node (node (lf 12416393365) (lf 1144034161180262490) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 9150566961834990714964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465621479638) (lf 7010483408616565243930) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178773)) (node (node (lf 29140078370853) (lf 9150566939844758159404) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 7010501415318493364236) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579047833768) (lf 1044957170078908448) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490135))) (node (node (node (lf 598057) (lf 1116987274648551468) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 139650057355316) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 122055320633358) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 8560262132181328658494) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 16912523388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 138552693194836) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930389) (lf 6789095455934860443670) (lf 136904298930389) (lf 136904298930389)) (lf 14020088513050138345532)) (node (node (lf 120409073868947) (lf 6641611587432091074604) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341871) (lf 9298239996915272777818) (lf 8523341871) (lf 8523341871)) (node (lf 15101321377) (lf 6125057710773940551712) (lf 15101321377) (lf 15101321377)) (lf 3309863)) (node (node (lf 11342766243) (lf 8855247898978539700270) (lf 11342766243) (lf 11342766243)) (node (lf 15638012101) (lf 5682263785514463297550) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 999903581887250468) (lf 2056431) (lf 2056431)) (lf 3514795))) (node (node (node (lf 7379454317793767374980) (lf 12080021511) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 9372026952319524274228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834291348) (lf 999917874062229518) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549813) (lf 999917878491414608) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801155093) (lf 139647037456462) (lf 46732801155093) (lf 46732801155093)) (node (lf 12013854871) (lf 131956428636256) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350227) (lf 738672806287671318) (lf 122610379350227) (lf 122610379350227)) (lf 2089213)) (node (node (lf 120957017686156) (lf 9150395803058917769260) (lf 120957017686156) (lf 120957017686156)) (node (lf 1450145) (lf 138003608715290) (lf 1450145) (lf 1450145)) (node (lf 129757942939812) (lf 8117360113933724549152) (lf 129757942939812) (lf 129757942939812)) (lf 3277113)) (node (node (lf 3825606697) (lf 138550143057966) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 7969669057857863204878) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1957999) (lf 936845484885508144) (lf 1957999) (lf 1957999)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8855419035764380090414) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 8117288046444081840142) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 999917876880801848) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11611021453) (lf 963872583899070522) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 8265105217603160948794) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571270) (lf 8117306064141126238228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2039929)) (node (node (lf 5972893719) (lf 1135024762768031830) (lf 5972893719) (lf 5972893719)) (node (lf 1515673) (lf 1035951066443415630) (lf 1515673) (lf 1515673)) (node (lf 14832853205) (lf 8117459187627968741398) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 1843361) (lf 1116987273641574444) (lf 1843361) (lf 1843361)) (node (lf 56630687899719) (lf 5903597691702104670220) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757367775272) (lf 7674737335355692335136) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3457359))) (node (node (node (lf 122887) (lf 810742499852582956) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 8264979113515059462196) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076821) (lf 7305703364793423233038) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 8117450202418946539582) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 15033172046) (lf 1466531) (lf 1466531)) (node (lf 103971162662587912732344344) (lf 7674701299961603538964) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1007707)) (node (node (lf 7969822190145161576596) (lf 1080990363332509798) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998013082) (lf 9372026969911710318676) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 7674638252865355120666) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 99517413499043) (lf 9298167914032467279916) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416069) (lf 7010555458514021908492) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 7010555471708161441828) (lf 909411) (lf 909411)) (lf 3359067))) (node (node (node (lf 1384583) (lf 95666437734446) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 8265096207105371308084) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771141) (lf 999903580410855438) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 7674737355146901635140) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 17046757502) (lf 5570256915) (lf 5570256915)) (node (lf 828761849185206420) (lf 126458199326806) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265118743802991411352) (lf 8117261029244364079126) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 1720444884832141422)) (node (node (lf 14832378011) (lf 8855220876281263800364) (lf 14832378011) (lf 14832378011)) (node (lf 17114325179) (lf 9298240000213807661152) (lf 17114325179) (lf 17114325179)) (node (lf 15101304993) (lf 7674584212968361459744) (lf 15101304993) (lf 15101304993)) (lf 3359023)) (node (node (lf 127005338427555) (lf 102266258800686) (lf 127005338427555) (lf 127005338427555)) (node (lf 8560262142083443769540) (lf 7010429358823966933006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056363) (lf 8560081975002093977638) (lf 2056363) (lf 2056363)) (lf 3457383))) (node (node (node (lf 5033385995) (lf 963869285229969460) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715618958) (lf 116560715481146) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 5682272796012252938260) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1044957173300133968) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1035944471454072916) (lf 12147925139) (lf 12147925139)) (node (lf 855785096216887446) (lf 131956831289446) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 121510733373595) (lf 7010555464011580047382) (lf 121510733373595) (lf 121510733373595)) (lf 2089201)) (node (node (lf 2214780943) (lf 7822257251347178405932) (lf 2214780943) (lf 2214780943)) (node (lf 5570617411) (lf 138003608895536) (lf 5570617411) (lf 5570617411)) (node (lf 57731273252903) (lf 7969822190140798730272) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 11879653543) (lf 1080959575597367342) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 5903651735997144842254) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 8117423173124600873008) (lf 7584210991) (lf 7584210991)) (lf 3391859))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 8265096203806836424750) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 8117261024846317568014) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 999913478297354288) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 1080962875541815348) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672361) (lf 131953878499386) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 999881590580625428) (lf 122610110882003) (lf 122610110882003)) (lf 8523800663)) (node (node (lf 7822230218758660702340) (lf 1117009264881107028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989973884518550) (lf 138554572243056) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9224371956933029609626) (lf 7969822184643240591382) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16712081633)) (node (node (lf 4228079631) (lf 11543363628) (lf 4228079631) (lf 4228079631)) (node (lf 14161600707) (lf 972881979761164350) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 972865486348320800) (lf 128108608413863) (lf 128108608413863)) (lf 3309885))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 8855446057362144362542) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 7010501416418004992014) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 990896377800671292) (lf 16175177905) (lf 16175177905))) (node (node (lf 79174434898054) (lf 638981) (lf 79174434898054) (lf 79174434898054)) (node (lf 8855234388183685070992) (lf 9298140900131284402234) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 7674638249566820237332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 13872496542763149099064)) (node (node (lf 5972959257) (lf 1035947770123173978) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399027) (lf 1144046255204073550) (lf 34638710399027) (lf 34638710399027)) (node (lf 1135030266232520916) (lf 8560226081394077073430) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3260681)) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 5903624713299868942348) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803303) (lf 8117504229121800667168) (lf 136905372803303) (lf 136905372803303)) (lf 3375445))) (node (node (node (lf 1237127) (lf 954857687928700972) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 8560081961807954444302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 999907981678657598) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 16107044869) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286643) (lf 17046683726) (lf 33538930286643) (lf 33538930286643)) (node (lf 136903762043093) (lf 999907978860085268) (lf 136903762043093) (lf 136903762043093)) (lf 2056379)) (node (node (lf 6107127819) (lf 1144040758250029158) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860077) (lf 9298167937122211463254) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401323098192) (lf 7674701303260138422298) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 9298276000423524368428) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 999903580276637708) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 8117396144929766834212) (lf 811051) (lf 811051)) (lf 3539291))) (node (node (node (lf 1646725) (lf 1080959577141149742) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 8486511179185817124916) (lf 97318524510375) (lf 97318524510375)) (node (lf 134705007206549) (lf 8117459183229922230286) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 999913479773749318) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 123154362794062) (lf 10403111059) (lf 10403111059)) (node (lf 12416606375) (lf 123159932829786) (lf 12416606375) (lf 12416606375)) (node (lf 1794139) (lf 7010483406417541988374) (lf 1794139) (lf 1794139)) (lf 17114783967)) (node (node (lf 14832378005) (lf 98967589650476) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 138003608600588) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 7010510433512864399392) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 2751782949) (lf 116559910174766) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 6051207674188580175886) (lf 6107521091) (lf 6107521091)) (node (lf 7584194605) (lf 7969930279830390702118) (lf 7584194605) (lf 7584194605)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9371900848231422787630) (lf 1400875) (lf 1400875)) (node (lf 123159329702032) (lf 6125039686479826386958) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114718439) (lf 855785088431390776) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 12482723845) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 1008908577555464250) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 7231844334202947633172) (lf 122610110881943) (lf 122610110881943)) (lf 2040055)) (node (node (lf 10256777027746147745798) (lf 981902375571374166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423310975000) (lf 139654889193596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332555817045) (lf 7674701301061115166742) (lf 53332555817045) (lf 53332555817045)) (lf 1144052860462170336)) (node (node (lf 1288063580033433614) (lf 123156845821996) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1459205866317692932) (lf 972891875365814352) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108013067185733798) (lf 7674701306558673305632) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227973))) (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 9372026949020989390894) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 747675607495917582) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 990906273405468732) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1140973581) (lf 14227767301) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 9371954898024021098554) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 8117396136133673811988) (lf 66526963769431) (lf 66526963769431)) (lf 16712114393)) (node (node (lf 12416393367) (lf 1117012562409111559) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 9371909876321398472788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1044957169407819798) (lf 140202699612375) (lf 140202699612375)) (lf 3244301)) (node (node (lf 801734203301724323) (lf 8855401020266358947884) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1035937878814244998) (lf 6493974566855176880140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145129) (lf 8560262115688654241824) (lf 16175145129) (lf 16175145129)) (lf 3408215))) (node (node (node (lf 335879) (lf 1008900880973791239) (lf 335879) (lf 335879)) (node (lf 1062946280693907596) (lf 131953475846196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 855761998687207438) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 8560226103384309628990) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 16644087928) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 126458065109076) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 1044957169273602068) (lf 136903762043081) (lf 136903762043081)) (lf 14020088513050675347548)) (node (node (lf 12550627467) (lf 1135043454599921784) (lf 12550627467) (lf 12550627467)) (node (lf 4228341807) (lf 9298167939321234718810) (lf 4228341807) (lf 4228341807)) (node (lf 15101321437) (lf 8560145018799807512602) (lf 15101321437) (lf 15101321437)) (lf 3195173)) (node (node (lf 10846892702916925472774) (lf 8043591159733843034158) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 999917873928011788) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 990882084149493796) (lf 2056429) (lf 2056429)) (lf 3408225))) (node (node (node (lf 1384601) (lf 837768495663366196) (lf 1384601) (lf 1384601)) (node (lf 96218744414351) (lf 9298194940028278063156) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 999913476015652878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114357) (lf 999920076843614278) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 136348368306254) (lf 14161240211) (lf 14161240211)) (node (lf 16577405079) (lf 138553095848026) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388745191309338) (lf 999887088273063958) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17114587327)) (node (node (lf 120957017735316) (lf 8264952087519248678956) (lf 120957017735316) (lf 120957017735316)) (node (lf 1564833) (lf 138003608666132) (lf 1564833) (lf 1564833)) (node (lf 15637979301) (lf 7010555469509138186272) (lf 15637979301) (lf 15637979301)) (lf 3424565)) (node (node (lf 3288670245) (lf 126455514972206) (lf 3288670245) (lf 3288670245)) (node (lf 119860392116362) (lf 7010438366023221690382) (lf 119860392116362) (lf 119860392116362)) (node (lf 2072813) (lf 999900284157624368) (lf 2072813) (lf 2072813)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 9298122879135705120814) (lf 3959775267) (lf 3959775267)) (node (lf 1080987069898621072) (lf 7010483402019495477262) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722499121) (lf 999903583229427768) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1206988890464952324) (lf 102263641718842) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879702697) (lf 8265096210403906191418) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 999887088138846228) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975)) (node (node (lf 1677910037) (lf 1080981567373705302) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 1117010363385823310) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489067604) (lf 8560145016600784257046) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3326211)) (node (node (lf 1297089471455625232) (lf 138550008840236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 954873085387358340) (lf 138003609223256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129454243913) (lf 8560145022098342395936) (lf 62129454243913) (lf 62129454243913)) (lf 3359055))) (node (node (node (lf 1351813) (lf 119855827861509) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 999890386271125518) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 122060555386940) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 14362386518) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 14227767374) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 990873288056471572) (lf 66526426865689) (lf 66526426865689)) (lf 9187586568371679461560)) (node (node (lf 14563877013) (lf 1035951068658057312) (lf 14563877013) (lf 14563877013)) (node (lf 102816351084699) (lf 9298167936022699835476) (lf 102816351084699) (lf 102816351084699)) (node (lf 139653010940122) (lf 7969714100451206758426) (lf 139653010940122) (lf 139653010940122)) (lf 3195157)) (node (node (lf 88253503491431971867082756) (lf 9298140892434703007788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 7231862344203410636812) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 7010510435711887654948) (lf 909421) (lf 909421)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 837765197128482862) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1008905279020580916) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510599237829) (lf 7674701296663068655630) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056371) (lf 999920076306743358) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 16912449543) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493337) (lf 7010456384819777716246) (lf 123709622493337) (lf 123709622493337)) (lf 114852565098911132447113276)) (node (node (lf 981886983751221386) (lf 6862972516317008347180) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1432213954964701230) (lf 9372026973210245202010) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709890961617) (lf 6493992592248802672672) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)) (node (node (lf 11745435815) (lf 9150395804158429397038) (lf 11745435815) (lf 11745435815)) (node (lf 14564335817) (lf 5903624714399380570126) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 6789194543922755797030) (lf 1958091) (lf 1958091)) (lf 3359079))) (node (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 9298276004821570879540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 999920073085517838) (lf 1761367) (lf 1761367)) (node (lf 2007253) (lf 8560262142076933308496) (lf 2007253) (lf 2007253))) (node (node (lf 10182836929063844724740) (lf 963886877550231636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819161239) (lf 136354475212896) (lf 12819161239) (lf 12819161239)) (node (lf 122610379350219) (lf 7674584207470803320854) (lf 122610379350219) (lf 122610379350219)) (lf 17114800369)) (node (node (lf 2214813719) (lf 9297969755648862617644) (lf 2214813719) (lf 2214813719)) (node (lf 104465954111648) (lf 1130524463487221792) (lf 104465954111648) (lf 104465954111648)) (node (lf 134155989450916) (lf 999895885037305888) (lf 134155989450916) (lf 134155989450916)) (lf 3309881)) (node (node (lf 7046832169) (lf 139649654702126) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 8117243010447808053262) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 122057602334768) (lf 7584211047) (lf 7584211047)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 12550774955) (lf 9150566940944269787182) (lf 12550774955) (lf 12550774955)) (node (lf 6107619411) (lf 999887087736193038) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510795824) (lf 999920075904090168) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 1008908577555300357) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 9298122885732774887482) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 6494001592850987663380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66527500640313)) (node (node (lf 2214797333) (lf 1135024762902249558) (lf 2214797333) (lf 2214797333)) (node (lf 2039993) (lf 1080987063388209230) (lf 2039993) (lf 2039993)) (node (lf 16980353243) (lf 999907978994302998) (lf 16980353243) (lf 16980353243)) (lf 3383707)) (node (node (lf 2617548835) (lf 1135001672419491884) (lf 2617548835) (lf 2617548835)) (node (lf 47834057990211) (lf 6051171644292049518604) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282196226605859799080) (lf 7969885240535582031904) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3490127))) (node (node (node (lf 188423) (lf 837764097616855084) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8855274923874838855732) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 7674638246268285353998) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 999906882167013438) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 15435874382) (lf 1466515) (lf 1466515)) (node (lf 103972048106303450790821912) (lf 7969849205141493235732) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1007675)) (node (node (lf 1269787) (lf 1080990363466727526) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 9372062998708729348180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332555800657) (lf 999895884634652698) (lf 53332555800657) (lf 53332555800657)) (lf 3326229)) (node (node (lf 11611185315) (lf 9371954890327439704108) (lf 11611185315) (lf 11611185315)) (node (lf 5973286981) (lf 999895883695128588) (lf 5973286981) (lf 5973286981)) (node (lf 1007727) (lf 999895885305741348) (lf 1007727) (lf 1007727)) (lf 3391835))) (node (node (node (lf 1646727) (lf 95666571952174) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 8855392017465150701620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307415701) (lf 8560145012202737745934) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389599349) (lf 999907982081310788) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 116557158711374) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 131955757547606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9150593986187843240088) (lf 999883789738131478) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 14093884496544902529086)) (node (node (lf 10403094669) (lf 9150368781461153497132) (lf 10403094669) (lf 10403094669)) (node (lf 1564847) (lf 9372063005305799114848) (lf 1564847) (lf 1564847)) (node (lf 15101272273) (lf 8117306070738196004896) (lf 15101272273) (lf 15101272273)) (lf 3457327)) (node (node (lf 15503515811) (lf 8264979110216524578862) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 7969660050658608447502) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 8560118003799113007142) (lf 1663147) (lf 1663147)) (lf 3506535))) (node (node (node (lf 9597722763) (lf 963869285364187188) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 117660227125306) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419557713788998) (lf 5903633724897170210836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523817079) (lf 999920078051573848) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 1035944471588290644) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287270054) (lf 136354877866086) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610245066907) (lf 7674638250666331865110) (lf 122610245066907) (lf 122610245066907)) (lf 2089185)) (node (node (lf 4228128791) (lf 8264979109117012951084) (lf 4228128791) (lf 4228128791)) (node (lf 13356277955) (lf 138003608961080) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 999900283083882528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723)) (node (node (lf 12416524455) (lf 1116988373153202222) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412361) (lf 6493947546356924235790) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735143) (lf 999903582692556848) (lf 8523735143) (lf 8523735143)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p26164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39341f98e468e3f1ae438f48139eda204a36fc6b90dbd3c366db8259184d1b4635c86d08eb31fdc3ac4e9387c63a4a369c6b90da53a9610a8ea48b4f169c3458fa68dbf1b4478686de8f3b1fdc3ce4779806a00cc009801102ea05ac27c81568e3f1c7c3bc4fad806a00dc7d6424d806600dc14a821b04993eb619182dc9d933b24322475d90421d727cccf9900ad3eae02b8f99012d3ea618f835905fd3e9e304858c8f7b1ef441087cd0a8d1f6e3ed88090f353e9615d82fe9f4719ac2d585709f43131c24e4f9f8bfe15fa392c8010e4a015a3d0c7a100ad1d0640687409db31b143618ed88ffb20543fe8644901f144475a47278e4e015a39bc80f0e6d3b662988b8c8e5b1cb476c82909f3b0d144bf498592f20d144c24f9b80ae024c7cccf8b0e451ede3db88011f2f1d2c0cb4f958a22144c5664f9395de2be42878ad48ee71dcc3b34f91808e012418347ff90121ffc3224f8f90021eda7c6c6850bfe128c1cc86e51e5a15fa7c5c80f0e593bfe1a3834510791d3e02b81b90e9e1c8a393c72701f21fb439d47b980ae3bfc3dc47a18e4a20043d0475190021d427c4c2a5054601d27c3c213068e0cc27c2c2951f07183413d4f819d2619942dc86ce9eff1b04292867288eb0c1c17f80e7025e0452236c46d0c9611d27bec5090bc210dc21a8221043a00a23c1c7830f1a1f1a760cec10f791ec640487b09ef71f543cf4f7981a601d27bbc78d0f053dd61498276903f0a4c13d47dd8fee1f7236fc81f0ef21aec36f863d06593dce76288109ee3187414082769edf1afc0a484ee9edb20543e74f6b82a60cf27b4c1531d311e5e41087969e2f159c78b4f678d0a17fc36e4f65874615fa795c7d31e553ab636382251d593d8e06380a68dc70d5430286bb0fa61b8a745c3d500e90cfe3638e89067e3a2c16082c31e613d8677f80569d131b1c2ef822904563a227afc74b0ee720043b94f5d840e16d23ddc7bb0eef1f2c3bb4f5b883e120a7a9c5f91ea53d662fc86dc8fd31fa42e54f2f8d8e196416082c31e5e142a7abc43d1ca51c6638c88128e3f1c7c40886d0867b1b1c112835b06793d4e35e87d31ea63caa7aac64d0cb211ba7a9c7bd0dba1c7c31888110d9d3d4641087bc9e571af427784ed0b823caa7a7c6bb0dc53d3630186e29e970d647a4c6c705760cea7a3c0a318b91f4e35c881f10461c7c38c88110f7e3d1a38dc71b0fa53d1e27784ed0b7218d43674f458d8e0cf27a1c4ab09053d0618484df85020dda26dc4db00e2137a252c42b085a00a224fc4a50ca2127a79fc6bb0d0a17fc36f45838ace160a79ec4c30ac93cee10081fb0ae51f9638f87e50b951f1638d87c49e73135c03a4f378d8e0cfa75ac6bb1e6a1b3c408871f0f7a207c75a4f3587c6180c35d86310c6a1b7420984ea9e6720543df4f3187da3cbe1f580288827104c3df4f2d9e3a2092795c63b0db93ca634386dc9d5b0d6c7564f278c3a3c9640988150fe13c8e74787ee9e37179c78d861d0eba20843f74f218bf23c7e35d86de9dc317c477047639e1a207a38ec71d0ec50ce615d83389e3b20243ed4f1b84220a0c12f4f198bb2173412547e78fce172a78bc3a30b051ece3ee87f70f650ce62ec85d506b20ce278ac40304ca17241fb4f13883611fa788c5cd1e211b7635d86dc9e2319c42b94f0f8f7a3c3641088108ebf1fdc3af4f0b8d7608541a882650dca1d7c3fb88269e1302ac054801d00d20452783c0df020d3c163478f03863e1ada780c31100ae1dd477fc7ed0e4d3bf615f865b01d60c0277dc37f075d0b9601c8085013d0b7616e864d05c93be6217850481c70394071865a9def0ad419c4ef58d360452779c2b306013a1634c8e849b4b0f2c2084d9f890e123432d4d9d9b3a367c1db8da49b3b0ee41e18d9c9de300d409a80749ddf16242f04eed8346071c775c67905c13b8e0258ee29dd30d1c7514ee79dc2178436281569dcb07f40fd824a9b3336641db83b51b3536666ce83bd1b313b8e1c283ac9dc31b1c10f85e09dbf04ec1ed8ede9aab07a40f78d549dbf01240ff80749dbb07d41874edb8a02178276cc80f0ec93b5e1e584149dab012c1e780749da71b0c348865a9da30dac1b88d6e8e9f203c3a74793901a1e4a767c335031e1dee3bd88150e853b3635c87790f021c7c38d88110f8a13b427786350b721b5a765c34f0146062a764c7ff10121df2763c41b095611fa762c8210ef13b0e75885469d8320843e644138e32208a206c40d00da104a743ce870a153a663638e989d7f17cc1274ebd8956151a75dc69b0cb53ae61bb81b1050208e275bc10502dd3ad635d860307c61b7431d84ea9d67052419a4eb19d1e1f32757c6670bd20d243684ead85760ce2753c6bb1d593a8e35d8ea70e3e2044751877b0e32208c756c6e10dc618c42db86d09d470cbc31b8ea29d57208c754c8150ef53a9e35d8779103e0cbc31e86e09d4b0aac1964ea3866216ec3684ea185763a7e36383389d3b0f542da4e9b8d761ef43df871f0e32204441186cf0b6e1b7274cc21f06793a5e0a4821509da190c19a4e958cfe1aec10982ab06860d4c196877b0e32208c37047e7902a1f9a749c6bd083a144c2754e918d7a05241984e8f9042207a339c6730db13a3638d88289d17142432c833e9d131424743c435086e00a2742c61103c21642741c6950de1) (q (ReplayFast.packedGroup 6 0x143437c845320fa20447a88fe72095114e15d865d0cce197c539831505c2114c32d507d8d9e17a474f821f045208ac42984a50cee196a83dc6c90a9e139c29350798cce197c5395077883a13b283ac1c505c540fe082903e8e3b104c27745cb8e3a172a7efc6791fbd41ce36790718ec61b82837c7a9104541b634b865aa0d719e42b850698b8a13aa82dc6670bd2416a81ac6132069419e2f486cea0cb1814515505386b6414a825d04b09dd418e25684829d373a6c7955061856a3cda82fc1c50ae541762f48992a0b70d2436b50598fa61b82776c6071dd9415e1158f44a0ab052419a85c91edd414e1128ef6a0a31e44352504f8146181c131504d82ee05ec68847858f0a1ce407b4f4388363d0a825c3e3158141262ef824ea08f0f8c051860707ed411633d810508dd410e33b846ea083109c237503f8cf60b8281ec2291d3d1dce1878773052140ee15a82e0a0731a4c378503786ba0cea694cd2902fa31d281ac3630de140ce0e290318be215e2817c06909c940b610982ab066540ae2f986d8a0531a1c25586e1204f3ac42a45025843e3a7a164c78b0f221ffc22382c90d491e861e281f908171e8420550238cfe197c80b5021811202aa80fc2290456129280ec1bd0495402e20e900aa03740442a4501987060e5a7edc35b1fb5405e74d84eb0b72170436787630db9402e3328513100e3a6c2758823201540562f186cea02705ec2a450118f9e1f3438c8e8f201f1b3c2db86dca01b3a3c275900b8b821b72804c593200f0e642c550058f8a13b2801c42908d540063b186d09fff069c0e3433f82a60cfa3d2c7a510353ff615583451ff13fee1bf83ac9f533ea440d4ff98da23dcc1974ff78c1e1a441e683db0b153fd6213846a9fe7206c3674ff181ce3bd27f7cf3309d53f8633b8fe09fdb0e343c480569fd71fd43508fe98f1e200a7f3c13f06753f963fe88229fa717bc7e94e55810e0292721c71910091f7e10585b48fb30f8c20f87d90fbe3ccc7bd87ab09e60fec0c184849b5f346c0c48e428eab1d543914d2b9b5e34ac0bf8e549fc7021c0554fe18b9a15c2147c7230eaa0a3a7efc1c505bd3f7678786d69fb7089474f4fd983f207ac3cf48079e661c64403466f8cde0b827ebc10f0e821c5a7eac6770ae13f4e33885709fa3021c053429985320a5c03a4fcf8852140a7e6c2ab06693f2e78786d29f933c3c3674fc7819202a27e1c4b50a1e151a7d7c1790a953eae24584e29f531c6c2a34ebd8a2a3af27cfc41d1f1b0f8c2754f87853e0a7403a4f8188861e2c3e04f7d8cc212d43504f6d8e461d541484f658a5210bc2814f1b895e1a82785c21506693c2610485b48f371e6c3d8847e9e03031c0544eed84221e8a768c37f07613b3e0928f009d6712b43504ea58d763e3274bc02b1f553a1e3628f7c90431afc7674815869e3a5a406c0451f85202615f8f6c88eb3e4423a48078d723e02400c2831e351fee3628e868fef00dc77647f58d123d923f6c6051e151fae35f8eb28f3f159c3cf47e98d8a3eba3f1c6bf1d491f5e2b38f9e8fab0aec7d447cb8d7e3e1a3dac0471e111eb61b98ed086631afc19840f7805a03da2bfc5670afd06e601781b8836f00bc0db438f80620e3a1c6c0310719024e0158092812b00ac04a40978056025a087c03f021d074602081d083a701040e941cf8082073a07dc02d01f503e601680f8874b010c1d246e18d761b822c0c5670b011ea640a87a88c8b2084322478f90421f5a389c7ed0e251cc63f687308e232004388478d90021e3a39cc8010e711d6e3c6875a8f571f543da47a58faa1eb23a2c7d50e891e8e3fb87e88f2b1fdc3fa47919012201a3b7c8090edd1e2e40487aa884b1e2c21243e98f160fa23c4c78b0f211e1e3c587e28edb1e2c3d147698f961e1a3aac7cb0ed11d4e3e587548e5720343c44729901a1d4a322c7fb0c89172e3f585ca884b1e9421243e98f2a0fa2158c76d0561015e39580568e471ca402b47218e46015a38bc72100ad003e38b800e8e271c4c00747158e2a003a388c711001d1efe41188150f7e13ca7a6c6bb1e990cb635f832c866b1afc19a432f8d7e0cba199c6bf06651b3e35c86ce8daf1ae436b46d58d721b52277c6bd09dd13ce35e84f289d71af427544ed8d7a13b2278c6bd09e13ee60258fb89ec701147b14f8584363e1277ac0471de919ce36086729e0f00d47834efb80963bea7e2c6031e513be63628ef89def1b1c77b41e38092078a1d8c04b07610ebe02583ae875b012c1d646f18d861bc2741c6c31d05141e36285068a0b1b1428243418d8e0d02285c6c50a15140e36285028a131b1428440ab808a02aa08ac047022902a602280a8814b011405240a7808a029a04fc033013d041e01a8106838f00dc0e3439780720e5a19dc6c706753abe35c8eae8db31b0436c4fb7808a3eda553c6b9154d3e8e2f58fa2849b17b41264fc3814a02247e0c08b0bc13efe02b80f70e6e1c8a7dec22b0452196c7ddc431086600a2746c17502de020404f479f8bfe1602372c6bb0c060fdc3728e8d0f3d3ede0648fb69f730e141d74fb78116029a13cc045009209e22d3c1e10b4d2a9e35e86bf154d3ed6025849e9f67109c2384fb1879a0f4c1c44faf8cda10a432d4f6d9f22008c07381e3060d35866b08c97059e35fa663ccc917c20fcc6634e4798ba) (ReplayFast.packedGroup 6 0x4e4245855321e60ec27ccc07b01763e648d651b98192029a8dbc3d5072d094e39e87770625092612485d304a546d601181e3225b0afc89645858b0a078c30685b4a367458c0e343ad879e0eb2840c2b3210146c61bf83c9072d46be1e984dca35b02ec04a51ab8a3a46a62148508a34f031405351a5a226045217dc2f305f6196a8d1c3cd075946863a48196a33f037c08a51758852141287dc04321f5002605c80088ee3004c00c80748623004400b8074801304840fa8235059a0c448878771001245d287fc121059a3b7416dd0ff01f50b56889918e810b041c16a82db0cb5020e04180850bc146762479198a33700b40cb87490e961cdc392800301f145860fd91608e4f00b43935199826242a28cbc427094d032e01980cb00e93e5632f86d09f273e547c98ae70a2a2b2a7cacf951f2546560348071081d464e03780710b0e16d28c8c3cf0b0e3ee28c7c131091e0452391c7230eee0c3a8c6c041077615f4391875303a503ae24b80eb0229462e10582050ae5462621384c70cda11c27fdc3c91ff5461e13481e3003e02923dec41d0f79461605d8096a3070b3409080f6a2fb0f5c88240c3818645f28c0c037006609428bfc13708b61392390c7210e6e03ea8bec07f014945ee3d1877f066545e605e8f6ca2ef107c27651759f16024a880c3d1220145ce3aa828aa2e31ca438b516f83fa078a8b6c6710db145ae0a8814d005145a62fc867f1e3d417e33c905e8f7703b40ab47b98f7212f225fc3110f7612fa8b3c5cd0ba609ea8b2d16122c717c42b850e79dea439a783c12b1e0d45860d181c69bb309746ec50cf883e433a81ec2bb0d320c02160c2c12079457e2bc82070ae1457620189e4a0f71a2c83d865aa2b72f146e882331bed45663168376a2af031472a4f2f8cb23cba8aac5df045208ac3fd5051a0a2209288cd119100519ee213867aa2a7200c35251518d0e107c80b514fa0021b7280bc511202d1fd62b387f49d1304b408a44ff8cb213d427f8e8906811ef63de8f8c9d833b047e14e438d9e390c3504faf88060f8c2fd85e50a221b3c40c881110361e747a8871b07ee3ebc277514d8afe1a841cc84a9093907460f981d0a29714bc378513ba276186a7f5c5fb0ace16547f5478f8f1e20428a4c8190f2a186a797c50b07da3cba8a3c42f093945160ef83029f2f1c947cb51438d1e428636390a0a28320943c886a0a1c7087411090e29df314a477c513f83c60bfa3b2c0b90516024c7c58764a27b1a8c89dc7910fe544e63bd8f1ea26f0e8c7e288270f3a0fd289ac6c30d2a44ce159865aa263084c196512f8b260a0430e512d8d32196a895c65305bd44a60e285f10495434e8698824a24f109c27151258eb61fe2891c2b901fa0b82890c253049e06f41108028a23f10a428e9044a23b1e5430e511b8d1e0c6477951199d1e1b7288bc667068a1b4282fc5f120bd445628a89b78cca1b3a4d0d115136e268428889a8936f143c28a89b6a22b268c4d885131379444e07580e90cb544463088276a1d704c4875510f81ee443618790ff8eee1cf21dac3b506f203e487f838c8f6f06fc02ac5f10ae5014e000809480a3015402980510f6e12f216cc2d9020d442e33c85788e9b010c01f8d1e8b2f183c37841d18082067c2cb81d10e521d340dc4733871a1e2439951098b6a441e03784e2a20b034c20b510380d2138a880c0cf082943fe3c4873e8e9f04e42714597805e165c3a750fd80e601ac20a46b58d6a16d2793c5e51e4d43ee1dd8724a1f30acc86d50f78d3218440f0858ca1eb17442ef824a860b19d436c42fd860a194c17e50f389c61374336868b0cb543c6227845d0cb5436606190d8a1df03b432d50ed81b203e2875c493022943a617782e90cb5439e17a865aa1cb1d443978092a1c70ae401450e180fe030c05350df9e3e4376755832c9e4f3c9c36750db8d1e0bfa82cc51120b13a2e01c8e8aa1b301fc04f50d783d2074a86ac42f0941434e3c886a2a1a31eac40550cf8d0612bc23f50cd8b6e3c7a31ec63d0659432e05980b11ae1432605f80b51821431e2f486650da143166ba8e090a8a3812861c6851e7e3cb43eb4ed187923b423bdc79110490cc61a782151d961dec19850c19e9e3ac42a5445388a613e47a550bf8d8e0aec75d50bd8836111a539c0c50151114e2298a72a17707dc7b650b98c0a3c7a85bc183182d114e22984f9206d42d615d830088a7114c57550b38d0e3c7a858c65f0da540de15d90368e631cc439d50af8cfe1b82856cfbd1d3d42ae0f08306a153039c08a50a78c76170427550a58422413a337c3190cdd428e7a786e10b6e18c43674e91842a3a42850c2bb0cb5427e33f90728cf719ec32d50958f8e1f147bb88292129427615d83591d3d426e2e48334a1333aa43f5509786aa1b8284ac3531e9e1b842e1863d066942361aa908ca1270c54848c2b31dd5423e1a287e2a11b18147a7466f856619ba83dc6ad0b15114e273845314e7153c29b445388a629ca83cc6810ffd412e15e81e288a7114c83d86f9150e0524286904b0f8a206c83c908b862a0acc81f5079a0f21b4c1a28a4ea1130d3c10a87eaa10f0d3c10a87c71eee1faa842c21b049d420e10d827aa10319e432d507f82920cca83ec1bd03c53f9e4f0834513a9114e2298a738dea2c1a229d07b05761a541b38f910d86))) (q (q (ReplayFast.packedGroup 6 0x27ea97bcaa11d262a3a97ac0a318e94a8e21a843725461782979c39907463a145ad52f1827e4b1a977cc5b1a2605f46c952ed8a86380a975d1cf14cd4ba60e382bd060d3b062018ec125cf143c7cf43178566040418b82e0a5cb183c2c547d18f2a1f42971c419253d4b862f78578a4c300e401b8578a217498488552df8d261272942c41b2509363634f8d8ca5bb0e8c23f52db8836418a96cc135020d03c6089843301e14b5e34c82fea5ab168487b50798ace41e2969d2c308853ef634d8fbc8573144c57842b7856e0ae2968c5b1072d4b3e080919ea59b199435c928988364a22965c6191cb54b26266868d21a944be08481c9060d06be15e81af03b606942eb924a83bb077489752c78a2641da926c51324994b1608a8300a587164c1c58570a5831a2c2c546538c9a194c35b52bfa36e287295ec6070f454aee024804b0b2145562fb9154a57301cc0f152b783460c0a95ac1a303c54ace2fb85950d021602958c5f10ae94abe15d836720494ab628d81531df14aae06d80f6a553165434086a2a54f0d9c92152a5829249aa944c56725111d4e09f819102dd1c563a98714a547089c1118028a5430fb41f591ed005206f416f529f81e6111a94ec6810afd4a6e3fb82dca53310bc32d52978a52451a94ac2bf00513ace3308eb2a52707242c752918d32163a92cc66124b148f6330923ca51f078417f528d8d3207841814eb38d063aca945c5c50ffd4a2634487fea47b159c340923ca50f183c348858ca50b12b4223528381c2041a940cfd104fd171e35f87c10f8e1ffc7bb85c7066949fe1e983968fb30e8c3ec87f4a4fb026c0b852678be23bec9339274a4f743840b851c9a39243bc2f0822702ad49e601b8033049149de0ab80e102e90cae19587fea36f184c1b48e82a217442c8db8572a0c71a0c83152759df646dc82f5273804a055a938d0ef02ad41d633c9074a4df1a5c7d3526d819a027a90ccd0d02fa3152705cd7f24323422700ce0d1c1610ec700526b883a49a61f184f2a2ab165430e4f37844a3d12797d1551e5e3cda65fc441197d499e1c085e0a4cb17f430e526382ea03347465261838200a292fd237248a0e5a3b6c381072d102602b876d0811497628d8ef8a4b737f4652843d1bf5496634184ad0d49495e09b8106a4ab012c1d5802883ff07fc0f1525387561272928cfd104e9493e0988114a223078488850ab8d3242aa926c41d09e1492e13b8f6304fd49262da85729e23457c2da85708b0b45842c28f10a48b48dc03983d52489491e79d81e2a48b071c2b952439d42176474152418d0217dc2ca85811fd21a8a91fc5e7047548f635e841d0ff948ee2b98e9d0af1473e33091cea47345547978340a46f15e48af81c69fdf3ca420f8fef104544ae323912aa03b087480e523583c2488418382ff004a04bc08a512f8c2209dc897858c9e63164c30e41af8446076c0d742b98cb20ae4798850aa467146c918d22b22d614142838437245f0fb4014522d83be06ba915c43507d6140a914c3eb07da45ac01480fd02dd172e1f185cb209d489e8699168a2f71afc8bd4f718c2243dc0f085931ee1484e80088110b86484a912c21f1d41488e10d85ed0bc1488674283ad21ed487e28d833ea43b3abc3b1908ca27b44f430e521b8eb62072800d0011e3d480e88b8f73211d44c615583432261466e08f919a897f04a425f50ad8d8e42b2752c5671d4947262ed921aa31b07b48c64085826a0212887c121221d3fae3448fea9f7b1b1c7de48158d7e20528c3c67f239144de3019136a2130f6c88448018bfa20023fbc1fb0fed45b63499202a1f30c548b645858402161235ac0c7230d082e10586b4900f144c40350cb8256467a16cc13505b10c6618c90f88feb18043fa50c9816a432a82ec0c121913f663428fd8a067179482e479f8d0a1e7a3ebc6850fad1f5634787d48b2f1a442cb4efb8cf240ca1e4c3c91df5486e877808f02ad48660be8c4ca3db0ae48f65217852a421290acf77103a1b4a909cec50659484628f86d8a41f46c42c5520d8b6e16ec86f520b85660c547ef52098d321642903c0a30c0e0d5478f88270ebe1e7413285c907f548161ed84e4a407183c2cb849b0b21480610181c6a3ff19dc2bb445588aa11a432d506b8d2e163a0dcd06b038d067e0cf81b8a3fb19ac2b94fc1844e09cc7e051fb8092077c014478d899a127a1c6c5ed0c5d001e018878d0e4a001c1c651f9818e39528fbc615082147d634684a6a3e7032405251f1819e027a046c08f011a17828f7c677238147b615b8028a3d7032420751e9818e20328f3cf250c3d45b615982dea2070f2c1d7427d80da440a13ac27d0bb209d23f2c5670bee1f9277bc5a321ed1b662f7916c8ceb3bdc33a85d30db1479610d829322ce093a8e6c68f2399478e4158f4ea3c3141c284842f0a71477e63a847b18d1477615d83592049476e1a78e24a3b306fc0d751d785760d648e651d5885e14bc28151d3862a3bca8e8c64d060136be1ba862e98cb36bc63251cf8d1212b47f551cd863e0c028e5c5e5222d472632f914e9eaf3d5c6614e6b98ea39d41f98e6aa38f18242c550ed822e43b28e2cef501d6196a8e1c49b022947062f58572a1df03bc87751bf80f202bc04a423f847e17820e7c19f039d46f61e68074a377185420650f38d5e1aac8894553879a) (ReplayFast.packedGroup 6 0x248e037831b2589227e21c85131342298c9908b411d5e289440b4645862a467a2e2c08506ce0aec19286950cc2409437e8339213a3d2c7ed82c12486174c1159021027e052c0d985c50c8a1794367881910221e547a8907713f6227c4918b19255e181c14192551e62162a44fcb1d06120bfc0e493208c8b29a458f89bb144e0d24051845318a5171634a831523a60bfc0889324836710e47c9408586c20214330869d08722a9c4dc84db0dfa06cc1f885c514522ab45358b5d168e2c841a780a30d7e0aac20d84ad0d062e1c62c86451e023f1c4018dfb1c92186475945c58d2a0fc437e889f0c1e2a0c2e285e51426289440b91171495289634184ad08361ec43c8847f20123aca44fc6fd262a1bf41f885c50bca284c44f8817222e4bac52b489f8d721a7421c84db0f62299c1a282ab1555171634e843909b629a45a28a27068a12b48ed43f18436184c149827b21c217c412741b3810a2a9c33089b90dfa1a7421c84db036626f45568a6b168e492459086bf0556106c256868307e228a41a78b871d9244c21f8c683095a106c87b92f30b26171423f41b38d2a1bf41f88aa922f61794512889f12fe28f454789df153a08441a48eaf0bf60a0c051841b095a1a0c40c88170eb21d7c3ca87b10f2248fc11c82610c3e1874831847f24b202ec0d9811b231928965a188170f621e44509841b095a1a0c759847f0b264bea509ca610ef2284a1f8c6b90dfa2aa48bd85e525f22d0c40c881710221f743ca87b10d3a10e426d866107e2299c20d84ad0d060aac3ff9079170e0d3c5124aa98d2a1bf43098aa903c248d47429221162b193415e8ffb0042492c2e9923695534c5455485e5162a2d0e88b8e9112dd2c562f286b90d3a10e426d8819102e20443ee87950f62299c1a282ab15560fc658a89ad168617ec10986810b2a1f9430d83f10afd2aae330841b095a1a0c5c187fe955326ec5348b4516b23a4415591c8937314bc98e914b0b2e1bf42e685d90bae17d48ea93130a1a05740b1813f1372093c1408af920fa2aac55485951e4d41f686385e50d9e431c2f28819102e1e543c88f41149641f451250c794d2289c83ec34f0b3526e657c917b20661b3c40c881710221e543c88ec51e8226e45544f418b2a4aa47a0861c937326e4512834f0f952a9e0428695154e474c80ad2cf21253b961a780a318b13a461a390c6954f0acc34a852f263a452c2cb83150b9a17642eb82ff23aa4c4c0b0929b05ba3b9483e408586c202123f1cf5120ed166e1a287e2810b166c04286610dfa2a9c7488b4f155a29ac59082ab254a1f1c7bb908914522d6e10d829322212a9e330859b0dfa02147488aa70cc22d3c5568a6b16422d6c20e82ab254a41e43e04e9195ce144c80a8e910bca1b3c4088f511d264b1c0a48a8e9d232aac5348a27068a05247668e90a02b144c10d861305264bdc84187c521c2206c80a824e9f970d147e54f0f9e1e4b1a2e2d0d11d65166e90580858dfa4c8c1b08085259a1a7421c84db154e19842cd8b4f155a29ac5148b47083a0aac1a79089095a1a0c5c38ec88b3719848bd85e5263e107428988070d9e201440b88110f163d4427590770b8a4ca425686831d66496422382c90b36036c887532982922a72966c361010a14cc8db524996ba2c845a391cf16b54726966881696973b1483f4b1d8bca1984367881710221e447a892a916963e7c58e4b8182de05d404081568b97071c9229248810b021499186fd154e19848e48b4f137a2ab45358b5d164228a410983430bce0d3c30382831702172a8e4d17b23921794289931f954228643bc8a62a39345ec2f291c88d6b07f435a51c9a6521b3a8bdc9bb155629a451385e90ef30d3c9014085a6461a5436184390c2646dc8bd931f06e60dc43bc827704ea174c1138223008a43847dd9331060e193415f91c9010a05aa998cf0702264cb60ab816aa63f4c8c8bd86130d2a1b0c21c82ff05fa1934783931f06ea4cb42e9924b04fe021c870816aa65b4724293816ea63f09dc13a8377044e469a8bdc6fd03c24c7c5a789bd155a29ac5ae8b2116b6084c1a182ab0bce17ec0a483e30ace45ea98fc1e103921984990851325ee1f1440d86cf0bd217944dd52f7a63e4bda990c9b12642298c3c78eaea6474c8c996532f83fa0a9a996c31505661a541b082ff233f4a6c080919f23a54c8e18a82b30d2a0d8417f929b01fa04048e986c3264619e499291c5265717347415329903220443af8f5125ee4c7c4d88b4d16322864993c213069e0a0c82753258d8619e416f91c50382165c923532386c21a548e986c3206a125c8405321969a4acc5a54e91869e3a4298fc149258d4c7629791b6a637069c32d5295857a4a5298cd0e1049d46062ef83eb07da460401453178d26196a885d26122154c5697c8aaaa62710bc297850aa623177c284530f806e00d4171530d8c26452e349914aa61735bc67e817d1875483e30485a1241e15c2984c149212a13b2834c7ff1e6641a2983cf6708fe2aa41cc8e84a5474a8c28453059d1e45a27d3c6991f4d4c0e0fd81e2a42b19c485047e3a42a1f8a980caa1155a2abc97fc67f2015488e3069222a5fb192c25352fb87324b9297cca9d151e473c5544fc98a263f2474952dd8b4218ba533ca6114ae299c20d84ad0d064b72957c9b1255e2a824fdca191d26)) (q (ReplayFast.packedGroup 6 0x4bae2f286cf10223a3c7ac4e438d0217942ca8e428f1f1794959878f0d9d3fbe1f18feea1a719fc8698b42940717ec2fe8a02a5cb06741bb501b8a2a199425a867f20354b7634686b6a5a70a844d852cf85d20dda938c46b02ce11c282cc6671f5d3fce04692709e571cc487647d38fa63cac82c8f4f0f8a18c42db8ff2a59b007408a52c9810e055a963c6fd0a6d4b1623b853a9fdf180c7f752c38d0e3d6295ec4030bca151c40986ce8dbb19fc36e52af9e9e201c41150e3884e131c2504f298ef63ca2863c7950efd41d60828efb218e41d41c990e2a5370364393528b8a4a1b62942d31d244144462f59110a4931a1c8364b5d8d8a2d725adc35f16b5097e342825ea48714a4964522d857a48b2105c3db04150b2633182c8a18f17c40828efb038a094483a8393013647b2339c293218d17ce29285f30ce548fe3288502a45f144c5754f7b9ef61e02909c5d304fd483634892e493930d0c4e44fc38f9a3f0a8edc5ef24c140be036902ea1eb06fc87a473f8bee165439f51c98bca3fe289dc5fb0806186a3b0c60f0b1a4b940e4839904ca0fe47bd87608f1317bc33884b50cc21e2c3c88b308e7f44ec7be40f78f121cfc07b4b31a5a63df214ac29507192cae59884af165510967548f330849467e33b9162a2f7100c30f512b8bf2186a894c5371cad444630492dca21714444c650dfa022151a107c80510061c64747820ea13714748ba4f398cee11cc23783951e71109684d84f2801f109400747a38d7e181410a87a289d318fc27490d18d7e084c2f387a2a19b0f4c23950c78436092a852c521084e130c82250839eee20ac3c087c5083e3c7c2e084f2a0fb0f2423850738b2a1fd2838c4030a8d41b63018f1e940318145004f579eae395a500c603140116a62d486970c120ea42c5506985064292831c5dd04f53d062fb8f40a06f16543eb50098bd63fee33c910a9f9748348004fc78c121a5c2d0858a9ee70cb47b986d69f2325fc7578a3c9e6349542c84f278cc24a1240fc613103d3b262f286ce9c030f4420a4c5380d20a9a161c8231e6649ac59041558586055419d4b8789ca128a5c1c15326223d125a8c29316a11f8e10d87e296bb10bc83641dd844607725acc34920012d4610d9128969b084c1a38e911ee60cb25a2c5950afd2d0e33f8f5896831af436e882520d2208a591c7910f16198422592c30d412c7608a82fc96330d4c8984a278c121f0634c8a24882712b420d86610f161e44209844889bf0d44302821521bd104e9618eb2810b021420e8a270cfe1f0458c850d082502160428a270f821b6c36c86710bde498428f8aa1124a42741ac82bb1f7a137a209ca831e960aec7ed813f13da425c20984ec8f832c743e08ae6963b021428f8b198db202123e0c41d144e021436c850d261113ae3ff87c109d5289e5138afa95570acc18a82fe944f1bd4042477d82921afc84485c70efa4a2c27949fba296175c8ea447f87c64af20d9c41d2611021657c81b306b2021423f8afb150619fc33089fb14951dd62ec824e88ff02140d98afb0cfe0b141a686610d3a10e45138477083612b426d86e1104a1e2c3d8879108fe418c92c8eb30086042c08681f90a720eec187910f0eea111c224836d0a1a0e2c018836f1c023d8405e8dac944f289c56d4a678d3642024efc5eb0ae1142e32c929507d6142a322c6030bd2461a170c8170f16111a107d0cd0d9d06ce0d985c50d3a10e453384db041e19fc33082e113be191420d84ad163a19fc35c8661170e1b8441282c91495277e170820f14ce19fc3308aab06a60d5454e89df083612b458c86cf0bd2482c4bf4aab85c2083c33f90710cc21b3c2f4920b131d0b861078a670cfe1984170864515562c761a98a829633205c40887b11d1e4c1a555c4ad0d3a10e453384db010a14e47294645953a27ec53042e18a1a021453381b30c8a0c54159864722560b8498792cf05fa01240d18aaa8c8b0c541598a67036602147c891d305fe4b3c32282dd006e06f4555c539246112de33084b7061a1a92554d22b245e140a533c1b30b8a299a553c15107da142a0edc1db249529a630186dc944f1a6c51381b294cf06cc10786610cfe299c4fd8a8294cf292c52bc69b144f10bc3629080942707e488749b18bda093a3f1c293049e43848414583854217b47c2821b2631083e0428afa836706cc1ac81b3010a083c15d866109be107428990230a2640944df85e906761b3c09f87e31021137e34e843909b62d445a084ad1d5a286429a83551ca5083e0d98085041d097e2ff8582841f1a6c330820f083a144c81185130576409433089bf0bd21b3c4088f511d262c8a107c2bb204a2d444d8867f0bd23a84756833b041e2864302835520023c7c1a4882714c61d7c18a82ff03924a6c12f815909bd26e614983768367021498081b30cc2284c289841d1371284e5a88a630cfe27ee1a9834505564834909911688eb0d4485c41b3810a19840d98475083a052481192c70f8a206c748920b137d11d690584749373052481192c71f9629b223acb51136219fc1a985e920e5021657c80850b8a11d244fcead0582078a2e2c1531e9511d604283670d2a1bf42e282bb0cc24094756903705820ce409f814b08ea0724322889f1246078c4dc85e50d9e205c4088a251ea24b1c5a049b9969a2d1483b8a250f81) (ReplayFast.packedGroup 6 0x5403391b706d24c74942852b21521ad427083b1267622dc45488c307463192353c74d0d4e23be47786f5129923be37e8b050dfe24e498088111ea223bc2f2931925ce246498e892c91f70e8c78946a78dfa1a9a46fd06710851a9e464874d25ee1d34353881726021bd446a46a78e9a1e4435387658d0216547be46a7896a19843b286a70b2643dc13789428d4f0da48db8f1b0d4e0c2446f86f51285237e74281e105fa09bc24d891c8ecb0da48db84b50cc239843b28f1b0d4e0c244748e8503c20bf424d88b68ecb164c87b88c28e9b241437f86f50dfa23ec48489010cbe17943a688190f2a1d942c9859521ee23f23b2d13b11bd1d3601a80331d9214340b946b580c24eb22c4c5e9139115a6149927884e700d401c84c308d909be33891da84870d4c15583451f9506de33c82b3261d022e02480470cb21944183404f809201142ef85d704fd0136063932e800b01342f5803d17f21d340028d2501923692002c005036e022c5d6804f009a00f45fc804119f608042b48cf9108a08cc68080c7054d06de2f8804c800b34bc00288ca8117013c01e80c317f1013e686804119f600f45fc82691a02013c01e8bf9045e08d486c8bac809f00f45fc804119f609a468082550002013c3b290e11759013601e8bf9008233ec3a68b71009a01b4045826f04e617848c890f71f71022e01e8bf9009a01ac036804119f61d345b8808b007a40845fc408b83be078c7778089811602aa026c03d17f2010467d874d16e201340444005800a18646804089814a008400f808901163bbc95c83ae809b00f45fc804119f62dc47e080a6800b010467d803d17f22dc43a685890c2a010467d803d17f209a40fe80c7054e00141b88d08800b09145d6803d17f208bc000804d009e43940208cfb0e9a00145b88589045e090c6868cf9059606da2c4c2690d6a16248f4428b84b20a2a99fc5e9267d4ec678393af88a2118432d430f83ea0c3a730c5152579397e73083f31cbd12fe34f84bea75b004405353ab879a0eba7b0c3b71ec1468607d8737234109ae063826a8e4f036c393407f80fe021c0b953a9859a03ea94dc1172535296e1a386d6947328e452d834712d14e9e09690a8a74b2bbc0a48a8aa217011c02584a2a20b265c885898e9f7f18b48824f73826e0f5c271407b80f602e40494ab5900a1a82135c26b1ca929e606c8fbe94831874792935a9393084c7b94985930a2ad44e48a78930b26141a4834714814e8e9cd8b60a74307d405e8290a73f075c106539d8a2a2b5a9cdcaf10a222bea187c0bd061d45be8b782fe9b9f0b341678dcea7330f5c20a4b3995ee021459c5397884e19dc85f539389460e649c953958bca3ad29c9cf671e5a097a9c8c08515ed077e01381df075d4dde2139376a71f17c42d191fca2a719fc2878661267640348a9538da6761a9275dd2951d754e2e20f9022a713191c325937aa70f39e463b83f31cdd390e32f8e42a70b10bc34d84a6a7071a4c217937aa703016c02f86f709c61394349842726f54dfe30186dca6fb183c34892ba9b4305f46d083f31b4d490e084924316094dee023804b094d4de634d82bd0cb54dde33690bea6eb0d4c84b8eab1e150f9e1f384f2a6e71a3c3f451bd809646f29b8c1f522f14c4e98985d722954dbe09790a8a6db04fc787536b868e084c1a893698c0a1b7a7c6cf510c7e3e325acc5e916b14d9e916856d0b194d9633c81bd21f1415e0528e5520ad359e12c8d66a10705e462e4425883e420c21283351046170c78f53639e7e3cb43cf53618c6e1b4278bc6891e2d0636084818c969b0aac5a6535f8d8a141428483eb07da14e494a86950cb54d760ef92089ff710d421b84290ba23fea38fc71f06654376150921706be05941bb46df8dbe4d7431b90dca6bb3c7c31886dea6b7179436843ad8b2216341c283aca6b30e4c33b81c7246e47fc2e885eb0b6a0f3c1c451358cee1a5436185d30436089c25291350cb648dc1c99294a6af17949014f7584363dd29aac67922694d4e1c984729e2f180478b5351a41a15ac1c444ef87c613ba7bac6131ee94a66362929896bf0d7c13b829902220c7417e4b49a6762d7c2558b489ff70fb47fd534f86c2474a23fc6bf08fd4d361b1914aa0ff052483f864309d911fe0a483e308fe1dfc3e18ecba112190c279474382920f8c76587431e663aa427986431e154d2e0678ed6a23b17ec88e4f1b8d063c6a90bc5ed242d1c4e09f8f4a85631c4c1584e939d262b1a9a4c1a504594536340914ca68f146c7b253458dfe2b329a1c6fd15a14d0637e8adea67f0d4c1a39000a01b3d44806533d8a1a140a99dc4b501094c46304926f0b16481e0e492069ebf14340a9931120c10c3e09281971ebe0c3a99cce57030231da903c399240d18f67628e8f06a618f299ac60526694cde3b18f4ea17b12ac85e533586a23d3a31ecf4f0dc2170c31e512fa25e121223fc21508fd171e2e384f28887106c2215333904e4232998cf7710563d32221c4ab08854ca61a98a88a5f74bec1814ee986a63ba2992c36b06054c8e343900aa643208c98fc5f91e9d4c66201911510263af23ecc6890fb14c5637f8af6902b3d447628814a60f164c87b53018bca44521c7c3610b2d03de07b838ea5f707243f652f9805a00c42254f0f9e1e445297bc6ff01094bce306829b0c5d)))) (q (q (ReplayFast.packedGroup 6 0x100c29f85431106012c022805f0a7239ac443874f0e12233244cc4731182011402389010a7222646378da91a4a06241b78e4c920323f400b88b1118211cc28a88770cce180c441c42f116a23a4468867f04864e5c44a4473918222c447e8017008a011c441853908e621dc201842f0c06012c33388cd1f8e23143428243112a0d645c144739a4631b402584731b4122c645688c1002e01240238a570a7222c2239c04b008a011c48083f308e63472480c04b008a011c691847383120dbc23948fd91b2484400b48eb8d36128a474c04b008e131c34684a291bf049c09286a491b719fc8a08a68919f0dbc17e48bf88f639aa45dc04b008e10bc8fa40178a6e237445d892511ce0f8c45f8887119e3d344118f33002e012c023817d11ab347c1f98d24802f249400c8017008a011c5fc8177181213cc0ab8419083e24449c490be919f011402388c9830205fc5fc48bf80960124022837506de391c13a835510c922ee36c8049008e22c4022804711ca23cc2888c771a5a05f40c48db106de395a45bc049008a011c1af82fd06e209d2458c8831132221c454c36f06e60bf244cc045008e150c448cc6f02fa3492443c04b008a36a460f83f31b45221629f8da89107012c022938691034c043b192c290fb0bcc32d44678cf2119c7834879825e03ac8744873856621ca03dc23500f521ce34d867a839f07bc12b81ce90b71a3c35b4853884e1a347d048438d3614dc24e481d80da01ac2da47f18d0617ec1d185950fb715fc3ed83f48f030bf482583008ad319fc3428b5289e3197c3328b3488e7391462d83f31c95112e336846e888b096c12c8de285bf310c61a825718b509be2f38211050608e2128c67905bd06de22586350889019e3c08f770f8a207427885b90da9019633285131fba4932031c031077a3fb2008c1b7002101862e685d904a100e6608825d1ac900de5ed8c9f04ba3292008c853119211cc37c88cf11520184033885308e61bfc20a86f90022018c01b803900ca09bc2b4859310b622fc20191ff0aea139445885f126760a9c42182831c0509be13785e511a915a645484730dfe21cc13788d5117e44ec3f887191d5e472c2b4486f8cce3b22431c5e50ef121760c0818919c5215e34a83671f49214e37e847388e6236a428ce5f18c111ce137847290573ddc415931e88e711cc46a44df8556137a423c345109511ce428835508e6211c99048518022216a425c35110952136343914e88e711cc464891d1161212e10a93688dbf0d1c36f447391921c2442584730cfe233a425c823108f3aa438c81b70022216c43980351d5e15a644891dd108511ce008847321723c7c301885c88e7004484b83532016215c2e28862806b0d4484740158ec63b22008c84b08e61794008803508e6199445d8fc9115100467b58569002a3eb40088473006a2244421884710e5212e464801500723e8a423c353169920fe64b8cc90a8a332a239c47311a920f61a9931e8b03209c3ca912a88e71c0400a424d8bf2187201ac26f108e235400a866d007200d48c48fad0b0221342f2824d107e10a4239850d0d9e199c2b4883c907f00542c0866d109a179401c8015006a46242c0824d1f5a1c2c41f86d10daa199c4418511110120fe75685691dfe20fa126c011103220443ca8e8f1ece093442885f925864c7c425834d04363dc2428c0150b4e2d6c429424d80222144489824d258624f22c0c015007200d48c4801110de16047b389131f8a23a22c0c039002a00d48c4886f0bd219b47d68011006e209c41187dd0f2a1c64757887d110a1a1c2ff91ff1f4615e42c988870b9a174c2c0861d03920a041af827690df3bdc00a484784de00547d6801110f2242443788471d5e20447478f671dee23f2437c26f121221bc00a8fad10f2199c008821b049a24042fc85e50da2453c40c88110d0a1e5474788fd116e3d3a437c0151f5a21e41a28ead1131213600a803700723e8c2bc85f110a5146601f929a802b004400a88111d1e3d9c4678011002a2044747937f109a4b54474401590de00542f488cf0cbe3ab40db8518909b00444678b4326fe23aa00ac015109a15a4423484d91be15a4008886f119e19fc19e81532016213246fc86f11be15a441f81b71dfd237e008886f119e197c33f88df0bf217948a748df9086093446448b7869a3dc2437c26f11a9146675786d1068e21ba139c4290a32142200ac8cf002a004401b803904de47fc33b891d11aa164c46f88c90cbe17e4139850d0a32250c45d42738cfe00d401c846d04e612a445b8f290d41250e75a88a8927300fc7eb492d9d624dfa00ac8cf002200dc01c826f0cee15e448e892d0be2143446a88431192197c83388111d1e2d0a008c0150022236a496c063006a00e4033846d224e11ca48ec037007219dc2f58578923308d46df48df8bc64982019c5e50da9004600886ff117d00460088035007211b403180670a7a1be42718427002719dc23940118a3a237c75680350066004c008932c91bf149446a850d0a3a1be42b4815d067a233c46f88111d8a3d4445d8891120a422c77f49059ede172483f48df8cbe237a477c18319dd230e6ac82d11af11d3632c84728d6b191c32884728d4f34d485b8ce6802b005437c88da876319942f28fc886d3179498c401591b622c475686a711de004c008815700c6) (q (ReplayFast.packedGroup 6 0x9e62ee85d50d8e225413c834f10cd03165c28b8916fa17742ea85cf019601d45b3824f018a08d45b6827b04b625726d7c6c30baa173c36084d907b636bc3874f998a7a3cee79d86c50d823e6279dc6c50d82149a795c5cf1e561954327937b0cae192429e836f06e60dd40cd82ff1f8e3cec03a432996ce2df45bf8b7516de2e2411a82cd02420ca28a9c1fb00e93f1e361864f0baa173c32486c11f8e18bc3878373099e1ada89ac31b00e93f1e32a864f07b60f3c24e4f999f262e62795c6550c9e04b409c84a09dbf0ef47cc4ddf88b6149a6eec65b08aa19e47834dd7848249b26e1cdc31bae07dc0f48dde9baf370c6eb81ed1be1370e0f581f903ea3772399c3bd00f21cca3b4c2cd05a2370a194d2ab06521cf43b4834a9a6b0aec76f4cd79bde386c30c8e20969b10745a6427fa3ba0d6413f4b1d883a3f1a2e5cb0508062b0a13fc5ef0ce24a2c160925f004a48dc922901904fd161634b84a28703462c1bb9201041215ca13fc2c104fe19c438185ef0e02485485f86990b96491c037831b163909fe1ad82c11e6e089494586d90e061b1c0b18381052609fa1c0c6710bde1c0491b924524be0e042f086110b0a172c035829724a11c7638e86dc9807335c69a817d18052fbe5f7818702f606145f24bef8d4e05e40bb8bee90fb122443e48ef984623bc0bb8bf8984734e44778c1e973f2e7c61c8ba1046e308a049cf2b012544ce2758b408fe71fcc89d5127872615da196c347042617a49b0832ca24719e434c9132a243086c87dc5f10bc11b7e10986dea1f3053c1158f4506de05c2872c5e926d506960d281c6a1c707e4016812121f5433606783d1081d41c68898e88966310743308b30925b24b483848ef82f223ba629c06f18a542de3af90689a632ffc698817d19a542b61d187fd0f5e3c4a6b4cc191ad209646b850a783561642260c3c30981428e0638074a0ff1b6c29b8e46a0eb011c02482fc9d871f342a44bbb8092080403a4ba39d864c7a1f7c3ef17450cd610983349233456c48c8231046e2efa48cc91917751b9605186e4854f01b403982a6a0cb1a348714c25950e2f0e541840314f52e8e6e6823317852e7e5cf8c2504662e8a5dbc031005e00ac5db504b99be05f46044e0f904a3cfa138c2711f6e17824abc35512ad272e1aa89ca9967372c70782cf19653afe1a98ea28fa70d4c0a487d290270fac1f680288ceb07d47cb457f8a96204c36a44798d063c743c890790afe11e4350436586b23d2c18a867502c2253219ec661271909fe10f8ebe83a71844112836503c20cf4925808704fd003600681d2a077422c52a4015802a4b0a815c5931e05407e866846ea00b17fc2fc90649fbb08748ec489981b2460a3e8c34511311e8628f902a8b8302fc35286a111be1e822dec5fb08061f42275c5c10b7a13aa399c73323593f5e4ac80a3130d3f2e02481a31cc13f26335865a9f8f40142d34fc18b4e1b847a787c5214d2c962f891fc94030acc1284631826e117c8d745a790523d3c414931f0c62169c3018ac08c6320a440d85112145169e4148f4d0c621c0c4148f3f164a169c50046318e0620a485786311e9e180c5944631905242bc40d85111e9a1b847a786310b6e1b3c5944a0194023d3a7dec1290e453eee07983091dd52cc625a8b309f5b0c0c1288fa383f64ad27d0c083013d1f462a387d10c353e2614192649f0f450c6d0909c8b5716ac82f4f2d8fea3cb47e24787819a0a9a3b5c0e324ad167e2cf87870ed53de634692969eeb147419f41cf805e01048b881ce8f370b3488743f58d120e8c30083e3083e1e6c1fa4011802244d27b7c01123793aee0088eba9ed7004491c4f6180224d7a5afc01116bd3ce600890749e63004479c4f2f80223cc2794c0111e5d3bfe008929495530044554450b8022142a777c01125453b7e0088fbc9dab00449194eb580224a82746c01124a93a1e00892629cc3004491842b780220ada72fc011243d391600892289c0700448fd4dbf802247b219fc011067d3696008916a9b4700448904da18022407a692c0112159348e0088fba8533004414c4d1d80223a3267dc0111f0d33e60088e8699cf00447c444a5802212923fdc0110ff5332e0088ede993f004476a4029802200a203ac01100e92ee6499891f11e61e3c4a24b9f846a08c45cf43ef846a08c45dc408f811e0fba632c6c3262d170e2dd85c3266e1b3a630d33726b52f6e309860f03c52d4e00883d71ef12d3629e91529153010c45444258d0e10923a1c34f0e85296e3328fc88fb317a452d43ad8bae0eb23c7c6010fb1108632f878e81b7036c8c1404d84d201321f3c42107cd2cae34a934e94070d8c7ba49c98bf2280a031c36300c503c615f80f0862f19e418b494d8cf240ea4a1c67921f124f633c912285c719e417148e9884e23a2002c03f0009247629793828ec31a443b0477d869e1df21f8c36307e11cfe340873e92271a6491a4909a6762caa480c3551e8d166e333859a91fb17448c048b18bd6483a40fc67f244d018e10d881e8003001c39780950002002c03148a9817e3d8244cc7191d520aac88b85bb065913fe008815309fe48e2441c69725751d5621384c70895005e00b88dc876b110406c811707690a2e0f48755051511ce02480471151005e45688b1118223f400b860308e6145443b86671132) (ReplayFast.packedGroup 6 0x1dc6c28bb11aba33a411b8092973b02b47e88b9c9153010c4544cd199962f0c5b782ab0bfa085430e90c70665332e525840314851cf639e8c7a98fb025463e40078236001a65ed17d06ed324e010927285e34a1c1788ed297431bfc00586150df20d8435a85970cee47fc2bc91090b9a40e23a6c00b0d6b117c22b817480171be4845861500161bfc35a86ef0dce1bac5d0874d192304ec102867719222dfc644842705ce3192648c67722c62e649744a03984232446784809879a3eaa3a6cba10016202404e874d199647fa3a6c8090d6a1bbc373800b1406030c3a6857290131be437f86b5174204ec00586c310120b9c6474c918312365a647c67723fe367c5bf48098d6a1b9c377800b10121d360af81630e9a0c1a404d0d91011322609d820b16fe122c2c84ba18d6a1bbc5d086e70016057c0b18c88990b030c2b94ba1a1c22e825fdc5111c852e8635a88098dde15ce5d085728d6b002c5fd815f02c6020435a90350e9a32141b585970de217642eb8e9f1906140c0ab831b101132160058bfb02be058c6428c8b8d6a3226180874d8c9a1d32448c8911b5132165fd81630016057c1ae8013190710b42148b8097f72fec1b58c828c2f185c5e18b6f0506265c3bc8966990743846414bfd8d2a1e025fdcbfd06da2fec14980c319072e846114bfba116185437c800b17f62ff61b0837697f71bfc1b6926d0b2e008400f920117f6131434983af232d2fee88491fe97df0a9c62984e297271a545c94b9b9aea18646d94b99a33e458207dd0ed01f52e362da820725c11a9e05e8b8c8ae71a9c5f78bfd03123342122c0531719002e37f800a813305dc0bf8d4c801711741e9844f08ae117c37c86c30132026c0b783610016138c34989fb21de42fc0ab400b88ba026430a86f906c2027409d837700160904122857281f72f5407d4b6d823e2e62348cbf30c322fea11ecb9b1a01026622e844f08ae117c37c86c3047a016404c827d0d2605bc877869113f642840ab46918d26319437784a706fe3bfa11ec45708be3472041c6c30b9a1744378850306ba05bc8778b8080a703045b6400b88ba0f4c227845708be1b0c78482090d224df43078ed302de347474590ef047a09141c984c921f6020c77190a6800f001c029800a812b07dc0f781f518fe3722005c0310e4a1cbc04a800b1fd9014e397805298fb31fc63e4c81811a00a263fc1e522ca370a63ec1f103f2370260cc2cd1b750b6e0f882cf05b5300e16682da97e32fc46c081f31ab12fc60f881f91ac52f8e101931b23652f6602481fd00e92f565ea8cf305a2340a461c8c3059a0b3c6ad4bd5859a0b3c67a45cb8c2a172c57b4ba5974a34ec0c48cd2974b061c0c18cfc96e3100c4564733974a2dc21bcc733191e0de46484721805a1c825e9ccdb02fe3522189c3db0d622d9c387429986260a625d3c01f0046055a399cc93174e323c3998bd686230c440ab4baf808a428a5d2cba502f205dc5e94ba598fe060c5eb4ba197de300c0c0817f17c52e2e0c18cfe815f2e2c60880af175d2e765d08ba5017602d45ce4ba5976202bc60c4ba1816e02fc0588ba4973705f46224b99824a04646404b978d86045449186951df92e4e81a80c2971b432482e8c3e8e4f1c9c9768e088e4f15142a08e0488e31c9c2388bd2971702dc0588ba096ff0f6c2714083a6fa183c04180289483179432f8a4096fb0f541bf85a3075d05b674683888107020c046816c96f7263c20189868627184495d42db82420b6c1894b7197aa32240be8c7c8ae315c46424b6fa2ba27b25b6c0b318312d9e2da937d00e9284e1db8e6c92471b0c08a86e9222522a601e8bf08eef02cc05c8b9c821f0364087473d82fa34ba39dc17d190d1c9e0be81811905105e08f91a084f3066c20b8e0104f115c664581851979124e879811488e305fc5ee432984ae096c5ec427987ae11c2135c121221a03ea06bc5f1014b19ac2b840018002029436286c10a7a2e4c5b785450a862e5c6ef8b9880030294000853d01ae2e4c2a28b970d6603141b58b7102fe2e2206bcb7f014a000429e8b930a8a2e5c5c282cd04d62dc406290eb0d62035c5098b9a84d72e14166811f113205fc0be81770e7a2e245b68b750eee09ac76e8b7c814b02945bc40c5879a124c09884e2800309e406280a50d8a1b0c360853d16f22e4c5c6854300860edc5cc800106e22dfc0928727173607e419447278c561ac4387400197262e341db80430caa193c5be872716fe1acc09d84e522fe138c5b784a7023e00040f482ed16f51c9e5c683b700861b1436081f5024a0ca62938001817e10e422d845716de2e2c393800116ea058c5b34279818a175405286c30b9e1b0429e83b307a60f6c13c862f0e1e1a7426786b31db2010c5bc8b9317162e6c5bf80bf006207e47674279818a14f413c84c51e7509e629e86c1014a03141b883db07a61b1476c8b7917262e2c5cd854300622e645bf812503f222a439d827909b2149a13cc37116fe136c21c845b170a4ea45b740c5814a2de45c98545172d02960528b9306ea0dbc1b98b97170a14fc5cc815d02d2059c19440a59f323cac5c9853d06ea36bc3a786b1173604e42ee85d50b9e2df4317861906de2e2413c80c5014a248c0eb827692471b0c3638a2f06a62782052c06b1712195c327825504b62db4052801d1245))) (q (q (ReplayFast.packedGroup 6 0x20e13d80070356059422f8025211603ec041837987de47fa041c3f1010506ae13d84c5004a001c09c836f033606ac188cbbb05f90bc633b93528357001c2b1827b098a04e401284c703360dbc4fd86f506ea422c0d580fb06220de40b990e107de18540cd8415087201dc17843798c2a105409c84a9211610e40ad837907df458417e437980ee0bf4024807503ca0de41f7897712e225bc4b68bfb12e911361f7844c8623001c01281ab21160c448b088ce878319dc9a98028862309ec00381390ac6009426281ab06223d2c13d80070272158c01284c506de06ac188817321c2066c37a83750d860f0430991671f410c460cd836f0dea0dd4349823f13f6113c18840fb81f64832227d39f0783422c16acccb1786185c5b782d5069e1da465243118ee20c420d5c007004a09ec1b781aa85e315c417e804900ea07941358d051892060c6a041ab8336131409c81ab02e64384031805505e24df48a9928685e3070c5fe40558cee01520d5c19b02b63f448f2919f084e11740d5808284f71be413d42d59b7637ac1678ca284f7001c2b1836f0e9e3fdc039805f004a09ec0b3846108a205645fe91b71ec214ca13dc74f1fee01cc13d851d053314cc8db8bfc84f71d3c1e98c8a821f043c124424794a629242888a4a847f0d9c85a420d9a7a2e2c61f41aba41a0bc407dc48b0b2d0246123823e81072ff417e81fd03f60922012c6f9000e04e42b18083091e06ac8c780e901d61b0c0128553241a1b9c37782ff003a008c375827d0e9e01cc1ba81e3014e123c8ce804704f6459c2ef82d508b23bbc2994083808e001c2b186c30df20dbc0cd80c50532125481a86f1015217642eb809108b205740414091a1161b0c00385630df203141b782990336125481a80a90de217642eb80910b2e011c09c84c500ea079430a8415084e1bd41ba8191087227ec10680fb1e3219dc85083c100ee0de42268283139911364ac844d12d10f066658617195237bc1678c188123109c023846108be05640b2838901223aea106c299092a04e4254867713f60794213859703221b0c84584392226439c850820d08e20de40e18e31078228e4226844f13ad11c684581c31996185c6548def059a37da227c9d913a2274c5fd89ce889b0a0c4b2874312d90f061e0895906920d0c4f143c1850625ec1a78e4c8703271c1a2898286f3329c6fa8ded059a09aa14cc74f1d1201cc34a8e83004603a45ed82fe8107113422b81690cb60e240488efe800f001c37f82990106001c84586c305d21a541758e830bb2175c9d8837902de116422690e886f30ba4073936f084e319422c91d5213a2e02189c029094a0e22173c3c107763972041c0070106154414cc48f233a432c299851d02dd08262888aec83571ac45bf4083800e422c30a82090df21bfc17384950106117c1b081aa81070d8404180072116082437c86ff05ce125430a81ab8b2e1bc407d8fe08107001c84582090df21bfc1738495098a109c09880470d86115c22e81ab053243c404181a707023ffa173c13116fe138c03983d30416008c08a420b8cee46ca07dc6b101f508261b082090cee4cac2bc4077841601dc65a82cf1b990a6667d8376841701dc16682cb1935082600381ab08ba113c22b845f02621b0c5cb849513f6444c85f8b80840717942f3899683e317948a480928357117409886c30dd221f449140938cce4d6a03bcdc5195a0b44708400b8086010401e8c30800f422c30a86f90016001c03b86950dfe0d8404986eb0d6a3242049c3610d6a3a0c2cb85cd04163f5203bc00700161be4361908b0c2a06ac2a886ef0dce1bac35a807708c2114409b880901260ddc1018be30cb60c4c14f8ffe812717cc8b08591012501de30a908b0d861be400580070356154437786e70d6a01dc28e8459089a0ddc1018be30cb60f6c2da8fff26fa33ec264853283570d84845874d000e185437c859701f6043e5cc82fc81f70f6c7ae40939fa60f6c5c64077801605d2026c34f16dd001e37c80071742154437586e70d861854026845700ed013637c80071742154437586e700161b0c30a804d00ef04ec8ff8c8f05ce3222026c45f02e9001e5d086ef0aa2185465e800700162e84373804d08c2117c37c81370dde18548ff903100ee0f6c1bb8f0904120a645d780931a162fcc5d58cf7046e3f5a049c17f02fa315a003c00b1742013422f845b02e22e7437c8551026e202421c8d99000e01de005804d08b605c409f86f91742154409b880908be03fc22884610dd61b9c37786c3211618548ff90310db215e4647859307b617442f1837707120a04784937d0532164404981ab21f200a2003cd9b176235ec6748077000d024e6658bc319a20d0c1a2899680ef35ec0f88d5c809b2e8437586e70dde154400586f90d86422c30a817502d61164226845706ee2e7403b80930b260f6c78490ef206215e42e9804d0916161c13e928117dd01360ba845708b215e42f185d120621134769937d16da05ac28e8b9d0a4a1434254908b087218542c8838903560134014814f0a6611dc23880fb0e6a1cdc3a08749021e065c5ea85bd199628e4685409382ea115c8ff40778c2a01dc245880904fa3f448ff9193206215e49098bee80ef1b0c21c861523fe0f6c784937d0b223b4c87790310af206ac02685d106f20e2446180291996) (ReplayFast.packedGroup 6 0x2fa463ec53111092fa607282a10bda318410f824f02be2fa2635ce1f1d021a7c73f4c618bda0a8433b8c6108df320c2374be997d205d2630c15f01c2093c11081568e4f1d8c98046ad8e4e43143568d70987735a439385411bce0964635418b8a86062a356c53f1ae51aa635686a90cb528fe214844a8b03160498f49c794422c22072c0e5138d26064c08349147d2c760f082fc93c3278458e46218c4230ec29f85411b1d30fe1dd8e6497f72e5c2a0817f03022fd2072c0e508192f761418a0e85b305d416c8248975731cc0c08daa96c74e745874a9f819e027a54ac11b19d528ee0af846c81cb0cfc07249cba69208b40d68250930b19fc25a90de87a30d1426f43cb87a20f2c1c44449896a19842244625868e0d2451d40e581ca271a310cc3b1c92150c6c840e5930a272c0b886c50c4a46542f682a10c4233e4072901d1c8903960b7810701ca2f724e5c9c7139605440a689850d8a14e48ca922b0c4a05d4804810693c70c7489a49cb938e0a842f68151029a188429c8e61043a43d47734985930a18b44e3c539110926165f18151223e2fec21487030e1214e428188850bbe3edc4c2835f1f0526161e08985110a30644f1922b1dfe0ff4214850307be1b144e386770cb61a645b18bab153e44dc54a495793c60d4c4e5834912ad30ee7288e4b0a8a364a4f1c35313c5308e32f909e93c70d544f14c19981e28dc1a4897a981f0d141a3896696c72a144e08a6f1d2a2d8a602c67f22321a8a5fdc2a10a7210a42818505110a043c0af8be9a19a11b2442c88517d110ae2158bfa87830f0471b4b499b2a394c2a08e56865f0aac1974b2f96922cbc25784ab167d3006336900297ff3aa438c832c97f738cc6c485451c5d2fa65f48db097e735d41188d5e8c4b1884312442b885615042a18e2c97df08740144be99cf2151473f4be388522f7629c850497b743a442d488597b622146d64bdb8a82150c73a46258c4a033c7d04bd59e6a45425dfc3e30f7e41b2216c4ab1cd510ae6c3853f1b090f066c585411c690b8e82281051d6e1964216842b02ea0b8c04083c09763307c0c48cee94ef150c72b49c7956629dc4e38b2906a64cc48984bab932e2eac5294bafa04e4dfa4f0c35313c10ca61948ca104b22f725d3c50f174d2eae8988eab215d2e9e20e9132974b061c0c48cdc97432e9c64980e719012e6e4f5851113e92a3e66a8c0102fa34ca536c149169d26fe5b08a6d173626fa4bfc5e917311916556897f0c8a2a3a5cec6e110463aa438c8b9d17421f44196896e974329ac89889bc973b3e445564b9b8cbe17a41558b9984261c7a5cbcb9702fe05f462d4b979a2606045fb4b8d817a02dc5df4b8b83ee07d4710459b869e166a5c4c1d705f92de69c88b3696eb3ddc8f14b6d8d761a147f28f668f7b143c3de4b55883a3e0497349e186aa2782599c5110a8d2c76558834f145d2ad62878b5494731444599426d84da3c02510cafb08062b1a425c5e5109528662f28f52940f17948f380328b7b1ac42de487d974a21f2502caf7010a2b324ebc8ef2096308a285caa70a15217642e8b7893a72c845b08901145127462fc8c608023088c0084983a432362a4b8c50f163923be09f88ee8fa714443e949698bce3e224b2c5e522750b9e1e282e685e310ac178423f8d2a08fa029c0bd00a5256e33b9126833f079c0cf4761899a3de20d1c1fb03450a2e303876080830104145492388564d623edc6972621180630087da8487199c12148cf8cf23ad2461cf3924cd22a634b8f2e90fb30ec5f4818517fd21765c4817b16e920ae985885d17d205fc608432f86a60cba409d3391b610cbe415832e8edb1db45038a0d0a222812170c6d50cca0b82406d0192362129a3bec6b124091dde32392fc8eeb197c9ad4771a756129a04acc7f01291db63b6850f0a2a28823b6ca190a2628a22cec3c50b3902c605880bd18851d367908f2304991d0e72692cb1bfd09de2e685d304ed01560e180548e8302fc0588c6e8e7b32a4667861919911cd66fb8e390c3238c2373cc771b6205f469646b5996e32bc1658c9c8d4f204c8d4445d88ba36c230bc0c91ca916f61ed8f108af306fc2bc45718e7a36d2138c271101908f611e8d76815f15c4057427b84f635da2c8ca8512e2256c90189c0810701540df80828b0f432c2b94571817a1dda122c6a70489154e12092b089170c8c128425d84ba336460281891a8d0976245825d17e5122e0c381831a1d11c620f877c85bf34c416f817902ee2fa216fcc110306338a12ec18518ad081e10382df04ba37f222ecd5302ee34b222bc659060511466768189183911160038444813f020404f444f89f2149a12ec25d1bb511366df8eea888b1be437f84da878306f40144379807e22a2188c3d30ed901be039806e85ab01b403484e080df01bc27041a383462f6a13dcd0102ee34fa04acc7d012a36e40f98df084f32e6c6d3420d80e6441a103c44505bd06ae12b825b181d043e2e8904881f717343ba4083894a0f02012c6630ffa2ad2003c00706e6001c2b181390322422c30a802504f6109c26384c50106149428e845b08b2115c0b4815d04f20dd41b7819b01f62eec5b3820722be09242e685d31e8a09dc16a80a900ee113410640fb81f6422c1bc40fba116043a041c00706de001c13d84c5004a04e4041819b0621)) (q (ReplayFast.packedGroup 6 0x205a4e9c66d094a450a4dfc7c510524dfa4cdc699228908ee2f38283042208ea4a6c56716d924267f492a89123197c350476394aa482c4cc4749837e47021c2d37f0ec642c2012c2ab004907160e2938e811f0e1404747398fba1ec439c473b8cee277a39cd12f1e2d02961c580a4860f07fc183404f87da0fac02780288e6f0e8c300442585561092398c59303624702396c59514811ab6362842922450f067558c7e81330f0404c8d948ca72c4425a8b168c8b19b48a182bb0c8911ee23d8515156919166d083408c5f081417e4579962612bc5884507840a071a260c251159212d4570447b94722cea237c46f18b6344c0c18d4a88df2e94603818517ed117679b9056816f02dc69b8d91030a33aa1adc45d06b606145fc40db9c0e35447188bcd1992036c70d407b817207d403d446d8b5e16b403a445d830e0d6a03dc2350e5a01ea06dc0db0e6201ea225c5d10bae18ba1e0c0990d590d6e62e8d4d03063452197c68f2101099e1ea8bba835306a4133822c86172eac72840e581ca05ec84140e59a9a0604604409981ca0262171c29b23f1026604c8cde85b303ec1c642b78ba6176431742419bae090400f920084a312bc2558ad281cb05ec0bb8d14816f41345e940858e762f82001c6d9010a3d2c042833f0a72000c1288e7f1b62049c0a780e502be2f4405b81970e923e2c8658d2d17a236c471b83c102fe395c1ad91f923e6383473c823523090396756817501861b9c072881284a3021419f82b704a204147c94251810a0adc865833f0a72000c12893a3048e263c57c83491b1634340bf8e2906b648744f642c398ba34540be8d94856f021429c800302ea0b0c15b8e351b1632e421e91dd05b22a7c71842d9824e02fc1e18417032e466c3a4874b0e6e3e3c87684c11a1a0c2c9b78e148587021418a894c856f021419f8251056e3ab400189a105b22cdc5b08b470d0e2d3c09f876d0586425a16cc34914c6144c52e42b78006021412881750a723d547ed80c3029e11b48f8814b067e027c9d1824724da27b40348355022a224415b835920fe274c1a4899a856f08f476882d915ea1c3c30c85a30ae109468ee808481c30adc77540858a7203846c580851a8a0cbc0b740e1810a05bc29c82e30a7202140b880e1000626f475b825102de2684550834716c2432c53689d706a6030c1af8d4c84a3141c7fd850481c302140b7853901c209446a28d8b065f432c0bb8d0c81c314e404280e102de3adc7c982e284a302140b7853904a20b8e865845c84a3000c29c808501c22a0c123834514da0942070c17102de45d473093651e0e1ce2042c32f05c6021429c800308963e4c71b80e117d1112e33c810508dd0cbe00182e3010a14e44de8e3727462a0c12382ab150604fc1a98ea314790b8e042853900060cbc1718f931cfe112c070c323127a03845c0444b95ee2ce49c88b7912124e2c596432f810a14e4001832f1f2638dc73f8b770ca603845c08ccd01ce10fc6968e6308f646c4737432f810a04fc29c800318c2112c71b8af527462a0c1978246889704fc630825101c21c3c641844a81c3038496483c084a34e8c541824705560d4c1a28a3c810b1914001813f0af214e488f8085064648ac0a88e611b7e07060e082508c8b000c32285790a7204fc4de840d1c6230945258af9131e0aac81986671731194e5a38a9d068a29822bcc5390c8a194c09f80030a7226fc9158e610cd606fc2bc92d11649194e7e783ed0e1e28fc600815f0206194a4d1cc2514960d1457c4645827e14e4001864514d61c24042caf71672021459b8a971dd2268a535c709137f26fc9b28e60937f2bdc59c8085166e2e4454b4645827e14e40018bfb223e1c2457b89bd137e26f4535864497f73f3c15090f51cc111465cb845125dd194e18f93731dfe194c2b7839119f609222bcc5f10af12ab6313837695432a845568513152d2e761bb831f0e1d2abe34791d6937f26fc5574a6b86a62e72425c345109528f65a78425168d26f651e89bd06923e7251eca6b147a0d1c4b749bd937a0d0c5564be9a7222de454b834713452e7633f8b9c979f199c155871e972b32fc71d4b919d7e2dde59b8a97068a2972001cc6b110a000c381840c966b04745bb490992122cd25bbc12919c92d2609281191a0d193e12d82571865000e3278003219605ba324cb770c922e4239cd0e113ad193e001817121c2193a356cd39030a33ba327c00318d6275a324c5451729167e327865706010a463568c3b0a8614fc60d82591ad5039607383591701000e0018c6b110a2a7c0ba829101ca053c8dc83c081cb31ac0018885153e05d407080e5259231ac0018885153e0a440ba83c1a1961b9a148c00318d6221454f8175078203947c99105020a167c0a790cb0c9208d439c91b905211ce61b6835b0c2e08f2324cbb30a822f3a2cfcc1915160d0c52942d9a2223b42001c0e5000631f2148cb4917f62ec2001c003081903e6324864f0d6d000e0728c7d05422fa4072859f18d603e47c990cd000503e60ba80e105b1000e31482a10c2a08bc0af8e811c1a36c473f8e63199a07dc09380bd078e00c421f82911eda1d9c001873901f131ae07285308b3f039429a862917d23e4c1508615045e31ac70f8e811c1a36c473f93a103ea0f1c2cf4be981ca2fa463e4c7f86a23c2a5f4c40d01ca) (ReplayFast.packedGroup 6 0x37c7838ef509124202591c0fb021e448258ec1110d36132425048d591aa2fe2589c5451c392b9670c869f1cf52b8e4288cc7087e39aa570c1031625269e26b84d319cd25d64ba908b134d2b7e0a483e31d952b6e32f8fae8b330e6c2cc90c294731ae451c42398bd22cfc90d823894d719e469a909c9197011c7da48c787ee1e74999480b8346250a3c4c34309bd1cb62fb872c8b831bd456b45238b561a1c3808ad908361b6428685230a3e4e4438185c11eb220944148a470f122bb22e0c4ab08361a1c58288cb118e2bac3308fef148e29ac806880b0b823f0a56cc70115b216ac3808adb15be2b842f9908b1efe1c0c4c98a4f0ba6427474a8a8695c316ac3808adf0e062b4256fcadb095e1a1c7ac88292516484436c8acb0a1a1eaa56dd28b15a52b663828a7fa5162812523c4ab0a1e1eaa4c5c13f12e116ae2d5898b0e0a2b8a4f4c6ff0b55262e2d588b90dfe2b9245cc8b90b5627a456f85f90bca1c2c8c38ae0917316ac56c8a7f23ba1c2c4c58ae1069219fc45c8a4695b327a456f85f906a616241a2898b2416291a4f4c70d0b5522e62d588b92116397c564900b15b119f60d985648b5716ac37a85ab0cfa1c0c56f467d95b62b942d5870115c22d0c412921115b21e443c5867f0ce217bc9458b31159116ae2d58a4715c619f45728add14fe47744c58ead243a27a256ec35315730d1431e87d11022208c753467d8b56291c5718adb0dfa2b7c33e8a7f10c6472c4f488190df21e545708ab912ca164c2ca90f715b9241628889048cfb171429992a68b5716ac57286f90b562b949a08ae115b6422c2608ae315b62b2428a865f257a2ae22d5cae315b619f44f4908d10461c6458e8ae121162b2428a86652602419c56f85ab13152c7656d867d13d24234411871906aa2c748458ac8963b197c28a877b20ce164c82f898a8cfb2b6c33c905314fe0d4c18a909321160d7c07990cb15922c748e9911b0a2a2b7433e8ae10982308c79f85e316462092535c41d14d50226810808898370c5486e90929833109c32d477b8cfe42bc3bd8f7c8f1f16543c747ab8f8a1c6c3d591770a9205dc7ad4bef88062aea5a5c31516c12cfe2f486d08813014c20441ab84422fba01cc1ab007128460b089d692fb49b40b547b3a0c2041a36bc6651d9118963d988fa8b93193417f44f18c4a25f41a2896a8843488c7db8f84881717a44c641b38dfe148c28d81b315de06cc28d8aeb081606cc2a7851b0a421c2c28684f11d92204474785c90a1a13c476488111d1e4b0c40b87911d5a42747a582290456052c01486d706aa284434d84211a46494a36bcec910223a3c8b48f4d163517265a1931f06a62a92205c1b30a362bc20d9c5230a42143436b840b0366172420e930920461c2c544440b8dae1484291850d08162b543858c1a88171b5c290870b0816107428688072046208c8468ead13e5102e2868ad108162b4a36bc523161e1484286870b167e2b5c60c8b088b93172456841b3951606cc56a45c994fa052450c40658292199415583450dae019440885c91695306e58589bf1589306676488111ea23a4a609c5f9255d301e53e8a89095a29fa5fdc315092d2fde21392de8fdf4c143f747378d121cda372c3550dc92fae2ca912a97d317948954a1b8bd226622b4c2151f9910862b49097200a287450f8a1b1e3e4aa4210834d0612072434d8fa497bb07a48bc4bd5a18e25a259fc65f0cca2cfa05fc0bf15390a56306829497a7039c7f8914702292f3e7f891a4979b07a40f78db6921324245a2c681168902160428c96968b17dc5a24bab9a5236b25d2d0f7150916362eb83ed1c0616325cdc1f722e52e661d58e028fbf1f7c784837681cb2e640728d39030e307a5ccc0e51b292e461a28bce86b704fc1ad4b2f8a7a2cba5aac51117a92d062878b548a1719642854b318a1e2cc2275c4eb168116fe0168ede89d716fc2754923804e248a36fcb9b13d916262f486de8ac300749364415868e1622068c0d107ae1584384841496f31be429c4b7780be016420743b7816a0eda5b6c4db00052d867798a0105fa1a649814b3b9e0215ca251c3db0945125e34d9081092e3bca1dbc3f3076d298632f8a608ca7049459d45798af2194a5a7c6c51db52d2607d810f1dc1022604485e0968f17ac91b4b3b823604a46754a8f951e2cec609818319c92cee0bc817717d50c1e183830096730bf481e81e285230a4410340e9825a03a2509c3c50786284a589c4c902792a565898b49152a35f2305c60b0a6d2a5e34d830281d3045401180e9227d096e12d8a96966f19fc89c86a484c718141314b35884e128a12dc25704b52cb66f08df304b2313a592c69b0f01297652e8e3483cf35546b281e71aad2c5e01083ae9627049c59a4b11982218646104ab5805a00c4662476989a2133c03a42cb8ed232641658caa84b7096c6174aa1884e41f496f4a9d87861ee2020c0b300812a5e6ec8c3894db332c52741cf83d2073a4dfc9bf1f3d23ee34488fa8fe73c742dc87f294d740347614a639572100c56f4579895615e2530c5951d923c944b24a5d9c6215146c54a4183f21c8a51fc5470d420ff42c992f2881719fc32f92ea876f0edc20549ab8f22170235bcb3d17ba26aa2d8c2c91049035e33585b101ae0f4c35b4a3d8cbe3b2251cc5e91dd91ce61d188190e72))))) (q (q (q (ReplayFast.packedGroup 6 0x474184861d080e10041818723056620b208cc3b112950066386870b014a05dc1cb80190aa210b40f58705023107ae0258047128e24842138584823310b408c84e70a76012c02384270b0a231208cc04b008e046429484270b0a249a08cd08b0bf6247c48d887f121e17949bf918710460d1438c889d02a6046200cc1770b5602940bb8705085a0e5c2a881eb0aaa14a41d884731282249c00c88fe88e702942a8804b0092011c835858511061a5c2c986590c2211ca00cd37f10463ccc33f805b0032011402383e3083a26fc80584f3087a251409f814911061ccc45185d90f650ec64a9893507622432239c0a50a521c142aa853d0076011402384731066241c47c890b10c219fc1f185e50cbe028c1aa86070e9a434c5f28401127111ce024804708e619848698309060511ce4a789310a264e52216d37d0a5a24521cbc5510096011c48b893f160a14b42948585129624a4213867f1206402c382894882ef23340bb88d086571c144a74177814a15440f58177095a22d20f5c04b008a011c6908bf507e6346a0bbc0a50dfe4b14845887711ba1c143418fc510461c6408c813f02a6225415591cb26ea22dc43541198096012413985d70b8a22548e592091289029608c86ff023202942398177254e225a0bbc047008a05dc1b082c282ef0d3c8db885e814b0464052817726fa012c02281eb18d231bc20186fd18c20e8c49f41eb808a012c02388d502fa0624443836f1c8d05de9be804b008a249449b891d12220e8c63480a3236e2192052c11926fa238402d804b008a23040bb81eb1cd6029420180071cce1ef43be88ff18f631aa052d38100b6012c023805f122e2524349919709ca1df4481866514b62d042f180a483d704640bb804b008e12a424f89e882ef2304022804b008e235423b81770806111445f8e6682ef2304466804b008a1bdc9c08e6b095e234208cc8ad065604640bb84e111b905de46e811911c20cac21688ad117205dc0c88017119612a428681eb11d223045d788d083d7232c02d8049008e017c1cb4177865622b408c805b0092011c02f88cb02ee07ac1cbc6b309c907ae2868045008e180c1f188e911a223bc38e4177802e0466470832b085a22b41f1804b00920114023839708fa232c3c68c5f095215642b193870a26243441989070cbe19fc9bf88d5110e20944118741023205dc3c88f330d4a1a842798593084641ac0bf88ff0b3231ec0f58de488fb22e44904397865622b40258045008e23541cb88dc885b22b40258045008e254c46a847d12161074365842d008a012c02388d507c6232c3c68563129e221c9bf81770f7d1b2e485895312761b2c47b92e7123e1a343e2937b11ce169a23ec0450096011c456895311aa11f4365891f0d36465a365c95309c33fbc26ac50d002d11f662f842d923e0e5e1f1804b008a011c7e2841f10463ccc27988ef0306158c8ef432b91c222b40258049008a011c1958933072e23b428e8fcf0d96175c2b184c3110e247c46a817d18d248241d18944872f254c456890b085a24ec1cb8016885b242c02580490a362cc448f8fc5104a1ec4216885109521ac447d9291128910b648f890b00b6012c022805f129e13842568e6a8657012c023842d065611f49c288f888fb232c26188ba865710b445e88b5065623b4492432b915a10b445e88b50d72012c0248045008e14841958935106e243c7e28687104a2354085819d0aca221c25484d50e8205f44988b6b186e31a432f88db08fa46340d087fe865714848ba8153112a22b4195882311ba1b361a98f4c865722b446e852122ea054c36588950ac63f3c1ef813f009601149c383530656221c3e8874110fe105c0828cc68d9710a429091750aca0564821432b9f8a209434380450096011c46a86030d72158c44a888706a63a8c0be86cb0d9a2dac63487e708fa0caa45ec53d116a22ee47688bc885b22b402d804b008a017c21c8c7d0a7a14549c3839711ee22ec48784dd085922ee024804711961ace34686b326f6196454b43978a7a10e402d801b00be0e5c50888cb11761392508c05f00b610e429e84dd009601140238ae302ce284263ec8c1115a22f428d8b310872214402d805f0e161382598c04b008e4e12428c04b008a4e1c21c801b00be39ac21d839710a123b628e801691cf0d3404548e18e0a1c0438186f518fa23d447388ed11e219fc5a188250f161e449088671251617bc4728b3111c131f64608701251623da63dc049008a15f461b83f31bd131ae02580451ce231ec1f98e7c98c3245c48e892891ef012c023805b00be139424f80451cd6318448384af11ed318699d84ab1235317e26188ca96fb3ea436a48538a5e10bc36284c70cda41944298bdb16fa14746004c3b8bf645ea61cc677208130ce21786c50d1a3f22617c67f228245a23d5c7ab10352fe633c8dbf0cb52f7633c82210356038c2264321a0be3bec7ef83211d392d1e3349288918f181485946078c06028c4634587815624021d2c58702dd09960518607209e2f74132400d877615f400683a49273049405e86748c3b07d40fc861c8917345c0c18c5e856b106498442278a5e11120eec2b50915044e34d8f7103c23a1430881dd044e0eac4548eff022642aa44cc67700520e4c5a341eb83d624e2233c17108ce05aa129c2cd04a6226259fc1372196) (q (ReplayFast.packedGroup 6 0x29f20f5cad10e1a02465688709159a2b540f5934315ae024453e8add0fa61a9a048c091159e2b5456981eb26862b5c7b388230e32197c340860915963e4c3898e9a8c13197c21786b31d5e419c7af8a4483d72b345698ad1159207ac32f8091159e1a042ff91511ece2b2c41187190c1229f48ee898920ce14340a346098cbe2b7499f8a45065b482c4c4409195a202443848ad30dfa2b5c33f832d148a18244f385a10fb62ada304c70315aa2b740e98a7c886b14340a38f92865b07ac3848ad315b22b545648683148a1c34566832d13120f468ee8b5b14fa0f444f3432d8cc617a41a48eaf109a205c302879113ce4c1c78d409195a202443818ad4812319e40488697116107ae37e8ad681232b2437e8ad70e122b4c36486c50d06182489183150ca610dc21a8a7d06a61b844118ea90e320cb44c48943054206ac4d881eb01211b265648acb0d921c2456986cb15ae1bec56684db1f2614cc29384c11cfd1b2e32f91510e1a2b32359d1dd13111a9e5228a5715950d96984864306c90ad653e82b514fa29143808ad30556484456587030db22b442868b4310463ccc754836586a6415215ad2110bde0c1428686c115962b6434d82b5210109fe1b2827e83470d1c10982388203424c4a18b2b26aa187408080eb03461bc20f4c21b03d119f675686758cf21b1c84e8f4b06b214ac18b8229179e2d2a329c3590a560c5484990cb2079191680a8b2a8c3b1a54555455d81ce00a22adc6630cfe2d622accb8d1aee02e45d943c387860f1c73444938262124a2a7c54f0ab615742ac851e8beb136c44240e381c64b6200bc01717f115fe00b8bdc8227005c0894563802e269a2aac0171ee914b600b88988a57005c535451f802e19f20d5c017035506ce00b81b281c3005c070450b802e2db227fc0170ed1138600b89d289ab005c322446d802e11b2001c017000512ce00b89e2895b005c5d044a5802e142a24fc0170d4d020e00b8082889b005c2264313802e0c4a23ec0171f0d11ce00b84fe885b005c5a94011802e0042204c0171d75101e00b8f6a8803005c7b043f3802e2d7a1d8c0171e610e7600b8f288737005c77f4397802e23f219fc01715510cae00b8d348563005c76a41eb802e233a0f4c0171185068600b8e6082ef005c72f40cb802e032a0a3c017067d050e00b8da4823b005c6d14119802e3682052c0171a49022e00b8d2280eb005c67d405f802e339a02ec0170949016e00b87fa80b3005c7784029802e00a2029c01700e9012e5898e1a8093394c2a28e4c808f100c2bf401ba2923e5200bc0170e1a006a022c6650a2a261201dc54d1d62423200bc01700b2017c208401b96ee005a00cd0b7104d005e01d8019014a012402988cd002e1bbc37c8af7003624c447885e514b6241c845905914a1006e9be894100960114023852f11e2246c20183a31c8234640c48c62802f237400c803b0d92014c38780a5119a017402d8017263e42341a988b710b1005e26a88230e32006c764886f0066199400b851d10f6226c93a83471091016e364805b002d01760238aae80b714d4474852680a7012438488d0809300ec00c80a500922334364869d0e1e23049be86ef00b6016402e805f16ce2dc44628045008e16547278c710312349a024c019014a1bf434e801700b6012c023805f0a6e14e428e84f50d362e1a01dc8d9014a006437a80170a3e14da00cc05300321c1438689488033014c052801901161c2c2a8832b00761c142ca8f67104e1f74024804711e6222c8398663123e434c1848a970d361964885403b9ece209c3ee92b3206e208c799803b058a422c3828839121623cc8e783a1123e14a449992a524d648f40a3814303420ac2029c0a50032022c08e80530bca3d9c4128791104e1e543ee85550aa214f401d8045008e046432f9073206e4aa42ca915510620e743298fd9081244aa08cc70b11a1014e052801901161c2c08e85550aa205dc02e80190af60294045870b00be047430a85b50bca3d9c4128791104e1e543ee86850aaa154429e803b008a011c08c865f206e4aa42ca91550ca61a84895828100a607a41dc852911c620d41f98675162107a601d8045106e23941cd867507e630820bbc5e51ece20943c888270f2a1f7441186850a7a00ec0228047100e2344456882f0cbe40dc954859522aa0e6c3298fd90d42014c3dc411d8e1a233208cc9310a52246a045c70b014a00643868119011615ec379852b0a5a253c4a485951771046637f86c9014a1c342a8804b008e0474490852911ea046421388ea823b00644a8870d129605dc486908b023905de8e788f4823b029400c870d12a2197c4a585950d0217942fb883b00ba15ec02f85b50aaa154429e803b008a011c446811d06120dac1b89241121244f46958a03048a07a41ce84b31f2d047645b907510da0d341ac92031149006600c88ac81171c144a9401980322314052937d01160474382870b0e1a253c58285e500960124742920910d2176484e88a121ca211c42a920b14a10476385895081174df42a888dd0e1a1c14024804b241217d42ec92910b261a647428047213a04742c28659264a022a08ec89526fe208c75488250f2204744a4891710ce3acc01a89032116222208ec8d926fe208c38c88250f22209c3ca867f009200ec023865f0bca224488b8c052256) (ReplayFast.packedGroup 6 0x4dc00147b3807e00b453c4447883a143c80688030f4e198499d8b4d1efa1d9c22381f905560abc88747a1902e2094807478da1c209d23c2c21b049e173c591477d9b9e371c1688e128bb74ebc92b4135826a4a0a246cd8d1b0d10b69cd8b0e802f04dc152805f0df61df4386813700be0a8c14d870906e20db437e84db0b52281400b85db0919005e2d48137085a005c000848d967e2c92243c001167d005e09b848d090e14dc7d886c523c2054400b92828efb1c0c386845b02c20dd429386c5167e0db42b9434b8992131402f404980923652147c78506950486090828e8ed3084c1a381491d9a241419987c50c6e206c3ec4739829242c4383cecd10223d4448243659f82208c75485a70f8a0d922abc65f135620920d9c5570365182686590a902d5005628a801516c507b63628608801b07b400646fb8cee1bea2e4c0730b91133638384cc88e711cc5c143c387720f0a30ec3610c391afe2138b1c8d131a2439c40258d7e00923b3c6bd174d11f6336847c8ea342f42d5444199721104715474d829e00a2393c16b089e05d2391c53913ad137e5298a8b09be27d206bc0d722c11c76393931e8e270b047568b388df70e5423689de8def0d4c1aa89dc8de7266452a8343151919564ed8a350692258a2e4c677072a46cc8ff42cb8c96195432c8651084e41c4180428d859632ca12cc6470b9107ce1b08e8283a30f6c5dd407f80fe469a0cfd0cb14ce3c1a059c0b30ece1d440cf40b383e602cc12c81d105191b2e7c587e08d93330c6468185190d18e630183f68c6709bc8928968899b133428f45c78bee44f223fc34f07c6052423f863f0c6618e432085c68aff17742bf40658a260192360c2fd0d673fc417f46a78456053c7a24671a13a1a6408c90a08ca72c641a98b748c5f296c7d785f3153518262178aa7002d17ce333865f211629422e0c4d300a5159e2908f3c83ab06fc7ee922d03aa48ea2adc1bf00510f061e0933489e3106c2b3868921590f4632391d0823b008400e809b023909c683b814083e307c437a82710ce21e8457842718be6050413886f503e21c0458642718dea07c413885f307a212267608ac6886b49dc0b841f18e0207c454481f1086a1c1457685f3140a0d4c0a48971028107c60f884358ce21e82164c15b021d07c60f882c90be61c141e8933b04e21b64286892d15750b262f982c9146e10741e8850f26110b2620e86610cfe09c42fc86bb0be61c141e8933b0dba2e9c28788250c820b22138c5f304e20f46380870514090df67268a771b290d760fd862e865b143c52442ef856619e486591a505de3baa025c04b1afd09c63818270860b1b04182908121221434971427184e2484457542718dea07c48ee850f083a2c249848a8683e317cc0a041dd819209c20a0c14115ae0d841968a7d03ba279c1a7814115ae1bd456a86f915a6197c37f8acd03e227a40f58615156e10342018faf1c9a14bc565432d82822b5c37a8ad50df22b4c32f86ff159a07c44f481eb06ba10d455b8a61159e183c8a58faf159507c60a08ad703d611dc0f88ad5065a2b3437c8ad30982197c1be8a7d086a4af455b437d83e22b540a08ad708ee07ac2f281dd13ce1de43228a44865b050437f8ad683e305042e041dd83e2077456441f182822b5c37c8ad306c607ac98686ff0dea2adc5658acd15b62b520eec14115ae1bd40a08ad7268a07ac55b85fb02822b5c37c8ad315aa197c23b83630a7a100c2608feb257a2b3c21a891321ee2d6c159859309e207c45224141802a279c0a08ad303ba414c53e835f03d60d4c8b488270fba424c15a81c903c24acc56742b5862a2aac17e869b2195077600a89e703ba3ab453e41dd948a0504569867f03d617e419282430ca505063808ad502821c2c21a8a7d03ba2b7452241418e022b540a08acf0d0a0ad433381dd14890ad656a92eb03d507763808ad5002a279c0f585f920a62d4453e8989038b0d4c2c441418b46005487b89e6802b07ac0a081dd0b260ad456a85e5065a2b4c34581c5148a199c4238a7d0cd61c2c21a80150b564284557831f0912216a0e2c141065a2b4c0f582b515aa09542fc867514fa0d442c481c513110cb615a8ad503ba164c12a832d20be2624872867514f90cb60f582b515aa17942fc8a4506aa156c4238608856b09fc15a41dd83ba0df453e835103d60f4456a870115a645a4413879512d20cb21e8c1eb0bf21624196437d83ba095433a41dd86aa29140f581dd14fa0df4569870110962b521bec1eb148a0d540ee8a7d06fa26240a0867f07a2194e15a8ad486fb2f5489841dd83d647744c485e7050620043a681c90cfe1f54569414183d62b3c342814115aa17941be8a7d03ba47744c4828306aa1d320eec37d14fa050456a81dd148a194c1a486b28ca7050456a81dd148a199c56781eb0bca1a142fc83552001077656781eb0b2a2b4c1be8a7d04aa07747d187d488f3164c82f437d83d6050456a83510bf216244c485e5108e0df2142c68506a242e441387950fba1794423865f0b2a2d149599155185e207c0e5828507723ef20a0cacf0d0a07ac2fc86bb115e22cc3808ad30b2a0d5484b93632186209c4128823039a1e5475489691312477453e821502820df69058a448283198c1558fcd08f21fac83c8141028a0df400741eb95a21c0c0f546098d66))) (q (q (ReplayFast.packedGroup 6 0x6ec8fe43b1a33e01541d883950206014a243c74300f50fbe3e2912882cf121c502413383360674099407b9bfe353470b807b178d04ce09986f902661ac43848373219605940ac816706ea0dbc9cc83ef0cb2473222ec80115f50fbe5bc850507de10b42bb8743030a0d4c22e8a83150214441ec457795ea2bac288846687df387c7408e791c6e354c5e88e0d0c3201ea099d0cb06de18c40998b7f09b61184082837322c60fbc2bb426d936626ec288826c8b9f14443b4411f8b9e177412540bf8a4205d2016c11f005a02fa2c7c225204116162a88b6887570eac2c2448b982e315c2a28c58830b097443e86190916163c60581850d21163e0c4818719c1122e43e825d0c32122c2c740bb9a1a2f1471c8cb91bee38c405d81f70f6507c60f887be8cab07c432a401583e2005226fc1f109bd1c9e0f88726812307c4048447b83e211ea401c1f112ad20060f88b628ff707c45ce47ef83e226f23b6c1f10ed916460f885908fcb07c488246df83e21b7a216c1f10859113e0f8844e840707c4101438183e20e02123c1f1048d1f7e0f893a48f8b07c47c947b983e22682387c1f10e1d1eae0f888d68f4f07c4516477d83e227623b9c1f1142d1d060f88b0a8e5b07c4594472383e22aca38fc1f114191c160f88a308e0707c457c470183e22c8237ac1f114511b760f88a348db307c45b246b583e22c3a2bfc1f112ed13a60f88a6e89a707c4562446783e22c1a22dc1f113e910fe0f88aee887707c452943d983e22a2a1c3c1f116010be60f888d285d307c44cb42df83e2258215ac1f1133d0a5e0f889c084db07c44e1426983e226a20eec0b91f3506f60de81dd1c7a10f465d41dd887e10ec66041bd972a3942097c1f11345037e1e283c7187d02ce11880b2813310ac27c8a5c80d7031c2cb885d01ca026474191b7172609b405480ab02d601ac034801f03c60ad496780de818f0394870885d0132031c0de8377025e0c5417480df82d6119c30480df0c36041a0dec29b1e01031e0de81dd01ca438404c80c71ec60a4c14b8269003e00740b8816b0256432c15a8ef52402041c22d842708ca127464f91fe837b07c407290e1037907760f880e521c23c040decb9d0a9e05c2057c3d90fbd016e849805b0c1a1bf42ec8539015e0a8486580fb0186057c4eb40af82ca0dd44d8405b837a405418a8c1b16c20dbc15090930dfa1c2427489b1021e02bc15b805b09a62dfc001405b83e208840de81610f7e14e402d40af854213a44d885dd062a06f480a8c1b16c2424c37e87090bda08bc31481dd1ee602bc001816105be0be47d1857f21020e1c2c542df9ee62a5416286151b860b7c3b98a8e89d3306c84990150dfa057c061872289af0bac865909089a704cc3dc448f857a4ada1f4c48f09250dee3da8fe301310a263be86b4850f135c2698074811b188c313808c82530f8c82d881910223e3451c407d8a22197c34184af0f563b2202bc7910fba17a4109871f0d7217dc34085950e5a1f9483c8b4525521a84143828906f601f427483b902520fa402b46978d2e1b645de823117691b6611b82351b791a5e6e58df304662f02293c1f10a4d0bde34d82f709411536340833c890b03042a6403f808600fc2424637823e048c6c84625931e261c20189928beb27ec2fa44378c4a3c5a027c5df0bae0fb41f581db0736013c21b865a8b8f04c42e341ed8a5e07b231ac51d26e60afc15e849e89db14440a4881510223b2431a8637210e13b22c0c4030b01198696188290d0e291a31fc1510735186e34d8c188b631a042d845ef8446076a0f8c70503e1171e34791a48b8317e43f7861a882301cc03584108b6316542e3448d891a35e22d3cef90a5203b424445258b2616545d289dc84f7473c542423d84f63f8c11e41af8a5210bc9a382b1154e06ba212c3530292109200cc3550032231a19fc683067d11c618a82b30d320d7c947433f8cc60aac23840ed8cb20af4076833e8a3f164c2e4421d80ba0ec408180ff0a3d075610e81d48a3f19dc014805d072611ac8af85c083ab0af40ea416d8052022c0b640678da61b5431a86370b76019c19944eb98de151463a44898d364a620f6c693245607b212dc25b16590e9693d83a48037179400d42cf83020b3a223c3db07b2147a182cdff188a06046bb40b58e8236a405a8c1e84ff1c3428f41f184fe0c142238a37088e1c0c0f884890b4e1b642868525150e05042fc84ea888f4a2c2d384890cfe16c422381f08a474dfc54841f18912169c18281f124222a044c68e9514910c162d884890b4e0c5484592110c7e148c34d869715964cec3308a810bde20f483783048d2f050499d850e8a47148c244463fa422422c38185a7091216c433f8a870c7e111e22381408c7f1c0c57545b18e0229fa287c50f0cc219fc3b3841d169a0aa480683091dd61e9c94f44eba676198c33f86bb083a1b742d8863f0c8213aa244c6f50e062c2494581410b4e1c1457d921109122bc22d3d2110b4d0bbe52b82ee8b4f1a5c38085a704fe4ca234bc7010dea2c322d3c6f50e022c343808aed0d2e1c043828af70b4e1f14973870115851a5e94581408b1f353c6a386191a75128e8498a5087531a5c1d484a30b1d0b3e6268be1059e30aa3f3c5d520c51ece08b87b2837300a41c981b88f7f041429342298bbe08ac11483128f73) (ReplayFast.packedGroup 6 0x11ac15f83930286127a0c7c0f10a3a044c543859323de1cec33b81bf0726122407fc143057e127a00ac113150e0f640788a57146e0d244bd82a10e122a2403e8a8d002a06440ce8a832036050484d851d05923f3a00ac113150e0f640788a57146e0d244bd82a100fa2a343848a890cbe19fc447889301fe0d341af89dd212e209c412875f0f161e440c782cd061a1c3454181f90d42164c13d8141002a011480d81b70b860ef4110427b81e2044c543807d151a14747e78a7b07be112c1fe860683f303c4217869b0d8a12a499d90d5028219dc17d418f80fa2a340898a870e122a2433f83d906be277484b88250f2218141a680f1085e1a6c32f86c5166e1a8c254859321aa0bdc17d926f150a1c342a68677028103fe0898a8712f60a8403e8a8d07b21c24544865f111e224c1bb83090e1a2a0c07f8113150e01f454690e114f6160c48089dc81ff485c2ac89dd0dee18146ca8b371bfe30140c983c7217503c654080f1028210741ec851302262a1c03e8a8d20461c2454440f180fa2a340c78a8907b207e432f867f01e225ec2f4914f0c0629ea078ca8100fa2a340c78a8907b2197c33f8113150e08bc3868a830a22454480b8e9b0f4216ac321876f0f2203fc07841f980fa2a341ec8a81031e2a2432f8113150e07e42d5915104f507e60fc8a8102262a1c1ec851104f71c3454141f987b201f45468a81031e2a2433f865f0f421e443b78e9b2046190c0898a87211628dc1a4897b01fe1c3407840ffa11628dc09f807d151a0f6432f867f02262a1c1a682a10cee01541bb83090d461cc40fc40f182262a1c4bd83d91502063c544807d151a0154541908b146e19fc32f8e9b027e223c44980f103aa0d7c4ee40558332066c37d846d00aa014a078c6770cfe197c3d087911d3604fc213869b03aa03c42c985a10b5a16bc4488a8509523a9408882fb00a6177404e92d281e319dc33f865f0f421e443b78e9b027e408c32191c113be1d240d8839303f20c3413d8891095203c407f846524fa00a213dd0af104e1d7c32f85c30cfe404434f8b330a920f14110c2650aad07e635282d3095203cc07841d58a6e01aa078c677054217b40788fb3072606ac969824b0136156a0c7c1130e122a1a089c07d151a29ec0ea868f031e050433683d90bca422c51b866709ee14343858a83101e044c540834926e618d44bd80ed0a72131c3aa8c011e06057c08183d50ade01d4124411380fa2a341ec8a370cce17e42f286d1109a453c4e888190b561a141a686f70f2a044a0eac18f028201f454683d90bf2179430a8a890cfe197c0fc8a8107da2a0c5a1914f104e422c2908795146e0d240ce897b0be219dc0ea827b0be2422c00e809b04422e041278103050201d428f824c84f729ec30a83d900fa2a34544867f0cbe17e42f281f91502453c0c78141211628dc1a4897b0cee17c40ea83ed150606745a188250f22209c3ca8521111e224c21a805d21c202741d8821d0b26079420885a5053a30145f48891048a2a141868f2d153907e636283d91512197c03e8a8d0cfe063c0a085f90bca185453d84f714d2453c28688270f2a07e42d58a57146e0d244bd85f10cee07542d3861b15060afc4b2849f0b26050c1c9916283f301f454683d9151219fc53d8a69104e1f7432f85f90bca453c27b850d031e050421486c50c2a11dc8398a850d5a28dc1a4897b0be219dc0ea912d0342127c29c814307261544801418f87b2199403e8a8d031e16ac53d8fc510461c6476486870bf217948a788811506185413d864b058e2a1438581f8858f194432585ab00fa2a347e288250f6210e447d8f2d095240ac603427b94f60f6403e8a8d031e16ac9918a810d8a0b1c197912304f62a22163c3d90cca01f4546818f0b5629ec7e288230e323b2428688250f22209c3ce86870bf217948a7932315022204541841b08721ae451b870b1512301c7599259239e164c29282c7150a43dc2d980a30ffe140c2848fe30b09063e03e8a8d07b217e4209850d0a2a144c5418a811eca29ec280882710521e743a2818e882729ec1ec866500fa13dc54643ed8a224baa1f5c6650a2a4baa03ec07d0dfe2a0a03ec3d90df22a241f685ab07d62a0437e807d150d0fae1f685ab07b229ec1f5814106d218c21f5ca7b0df22a241f685ab095e0f6432f86c308521a5437e8a87088a4af41f5850d235619dc0a890030cb60e4c1cd43ed87da104c318c6fd150d104e37f83d90cbe104c5408a831f5e29ea209c3d90dfa2a1c1f591d50a1a4d1c28e8a830282199437c8a8926764af453d41f9950e145454186ff15122a345a188250f621e4434c92db24b23acc512810d03f217343cd84128b67028c28a8a8307be175c1fd83a3150a1c2c3e08a88831f0f7c2948ef90b4e04fc0d789dd0dee028c1fd818f073204243bb41af86be06ba280d08d263e3f144ee834d035e16aa27bc5fb0bca3b2440c88110f2a3a3c846931f1f8a3d9c4ee834d0b56044e0898a8487d71bfc54183eb02821bfc1ec8615184a1454980881b0e36151c99d83ed8df22a221f5c6ff0c2a175c1f689dd14f64d341f543ed94f60fb412a80ab0c2a103461283eb014614bc63743eb8b5630941f583df09ee277437c8a890fe2488454244f7888a103461283ed04aa02ac21480a318de13dc28086ef04ba432c82141bb8b66)) (q (ReplayFast.packedGroup 6 0x1b0c18a84972246044c0d889428227106414185e70c6609bc2c987570eb648343d887f9073230ec2bc848081e303c408982830dfe2bdc2f3861514a2046404988190f2a30ec0178a92823300bc39141138dfe2bdc0788a510e820a0c2f391cb10321e5461d8ac281e31a541b080df95563e8c4a140d9869e44c43bf875f264e1cb2059c5f3141502c67478f5113fe2774534863b1e96171409f9269143d01de2fc81c4808f1bf40174041960a1794023402f9d5a00ba01cca1301be0f0c73b402f86ce0aec81286c3213a3d2c19c81f30582177c115814b005200e4017837118a608fc42b91c501d6470c0fe935103c500e61b382bb008100be84e822b1e96052c1b386ff058200a42ef833903e61714361802f02ba05840b18377063a00e443c80eb23860e24231872680730d9c16082bb0d2a0c1c293867108b202c2017c6f9213a08ac7a5814b06ce1bfc16080290bbe0ce40f982bb0b8a19f48128695005e08fc42b8377233a45840968159274e066c07591c30712099c2c5889f21fa00e49cb87c480730a245368a5115ca39ca017c02f00ee1be484e822b1e96052c1b386ff058200a42ef833903e60aec2e2867d204a1a54361831b063a0dcc28380b3233a4dbc17680eb238645b41c48e9d00722814941817522021f14148842b04f22fcc4ae40398a0e0dcc17681e7238600f421c84551a3a10340568d9d007236ac64a8d5f1b12048c05ec2d10e4100e6176837300721b7c6b387ac81671be41b983670dfe0b0415d85c50d2a0c1c228882b016602f433b8670817b050c50240b18d2a0aec1b382c1060e08ac014833903e6046405840b38d2a0aec1b386ff05820c1c84e822b1e96052c014833903e6171481287b904da046400380b080ef1be47a5814b06ce1bfc160833903e60aec2e2867d213a409434a83250d8601dc078831d06e6141c05e8c11182a30342ed919d04622f5c05980d905a2045c14740f1867207cc1b3823f10ae0ddc8ce916102b605646288c731882312c5cf8bdf0f7210e487f4077a13a08ac7a5814b06ce1bfc16080290bbe0ce40f982bb0b8a19f48128695095202f411f885706ee4584096815b02b24e9c0cd80eb23862e7c23b838904ce162c44f81e521fa0f0c3128c7100ee31b462484bf065a25ba05ec22b06ce0b04014833903e619f415d869506e6141c60b8c11182a307460682310f72046401c830701630eac299403985da00e436f402f8df242741158f4b02960d9c37f82c10052177c19c81f3057619f4812819106ee0c6c18e8507016200bc415919d022a0bb407591c322da0e2474e80bd188230f46168c470a8215f457940bd86ce060405e8dfa805f0aec37c85c506ce1bfc812831d1e96052c19c81f3213a00bc0c0817d017a03c40898a050f72050e3b6828308f5044e1158367058200a41c9822881e320248e18d10817b1be484e86ff0d2a150405e8a04805f0aec37c85c50cfa0d9c37f82c1204a141c18e833903e63d2c0a5909d0d2a00bc6278c2704621ee405ec1190cee4282017c36705821a5436d817f005e02cc8ce82ed0c9e1b7a059c2bb06ce1a54361830717ea3fdc272880921e208a2017c0bd0582141c115802905760c9425481270a822bdc5029391032e04643a3874b0e563e3c1ab825701660c1c5f68be7075600bc11881ef135a213c25887248167045417691c308ee30c41dc84bc816306445cb80f10162467408a82ed01d6470c185916d0712049c74e80b318b631e46148c67186a0eec0e740b38302389c6e98e590166378a078cdfd0302310a03ec1530a4d01062c78fe30681005603e8a8d02262a1c3848a890cfe00545428a7b0b42063a00ac0f1028616ac52b8a37085e1a6c00a807d151a0f640898a870e122a2432f867f111e17fc53d8a69070a062c8a78827104a164c2dc85e90f3a1f743c88c0511b61f5c3cf897b229a0c341dc82a10a522a0c99d853f0c7215040a08055008235b20c5c1430b56005403e8a8d07b2044c54387091512197c33f80f10d8a29a41c2914f105216e42f4874512f60a840c583fd0dca27741af84208317143403e8a8d01e210bc0898a87052a112c4ee86f70a123d940518607027e062c5414143802a01f454683d902262a1c3848a890cbe19fc0a18593036e2a142ff8f67229e209c2f185b90f3a29ec1d1913707f60ff497980a313b906de0a1859300fa2a340898a870e122a2433f81b68287044c543870903f22a2200ac113150e1c2454480150b56050c0fcc221150a16840fc422180fa2a347968a7a83f301f4546867f02262a1c0dbc18f14f5050e53d859300fa2a3400a85ab07b2044c54387091512197c33f80f11f8a209c3ee81430852063c54283a304be07242f5873b072a06dc4ee835f05364bcc13a870d23d506de1d18fc510461c64413879d0c06028c1fd870d0b720f7c29c933d0d9d063e34c90f71f4e471c90389dc828716ac03e8a8d15123f1441287b102262a1c0a08c07144e23ec542401580fa2a341ec8113150e1c24544865f0cfe03c4447889314ae28dc1a4897b0bda00542948a8314f629a44138825104620a43af87910e321c6c0a18141222a14547be84b5008a406c19e84b70b7628fc1e2937113ba1bdc827414380fa2a341ec867f14d220943c880f114ae28dc1a4897b085e1b1428e818f112212a433b848926f2) (ReplayFast.packedGroup 6 0x60462a408f86da188c1ba8aad018e1c3402586fd01a20a84047853701ea0b040a5814f00520e9c35f805e81eb1fbc0908982811f1c3437e853706da18ac3118375155a456406380d105420a8c000808f0bc206948f740c78dfa18b438680c700960d2c315870d084e040c02f83dd08d20e44421863f0911031e063853709f20a8415283751a39031e025834b084e1a6c24e40b585c605c2025c36d01a2012c37e856305420a6c1ba80b501ea031c8fc85391306086c16140c786ea012c1b686fd0ac606dc06340f58262046a05ac2a306da0dc438991991e95012e37e81050a3a1484068843905420db408b805f020604b416092010e1214d40258af705360db41ba807f06e218b431580b501ea394c72d869f1c2d03d607a8c9703022f8207ac0f51ac22fc41358d7e81eb0b3c20b404b85360db41ba807f06e218b4315804b14ba20fc02482cd04d603d45f8412d822e017c08181050a3a148406885350c5a0a6c1b6837500fe0a8418e8aad027a188c08f812104362972090c7ef01ca2e14256411f80921fbc714411b822a1584304411780e20a9437d40c78a62031a082c3750dfa1c3400140f5830213aa068c2a105460a941ba83710c4e18ac311893d020a40fc16e8657034e06e47d0808d02d5024e04980d081d3260c70582cd010903860a3815308a60e7206dc6150f0d024e0498a5081a30e0452840c1859a10f413540bb83de050a05cc4030e6e1fcc3fa40958c2a1c3a03fcfe300d501ee408881b1d8a1c6c80983328027100c269400984121d02002c19d000a0024068874e8013066c09c800500a607940ce84dd08721d3c336869d00260dbc099837506e61c24004815d02d2147429986b1018201ec7a489e101c22e2203dc07b1c51002603f819d026600143a7813909ba066c029809506ea1c240f284390cda1a741b980bb03a207ec16e80c10012171c3638001170a047c3f74009833a04cc002874f027213740cd80530172079421c869d06de0dd41b980db02b62464004824904d9036e06d86c905b6300c6e840db9c2e31340c38d4281831cd466b8c030e7902ee0ce80050e9e0dcc1b7813909ba19b417e83730b8e195c86d407f826601fa05cc1a11f9e17440dd40978782116a04ac19d002614e2002c013026606741ba837307660f6c1e983cd0452136c34e80bb02b605749d386af0a72050400487c502a248ac2268095012e11040028def1a0232a408d8252812f2ea45e58bc9076a2eb2002c005017208d474b8097022e1cbc6438d2f1a12438c68f400997a2383470f8ccd001238da05dc13906ea06740cd83d70452136c1e683d307b60ecc009836f02660dcc35780bb01b6095407090e106f214e455a818504ba21f4364835b01822e2c0908d4281c3171c09687e681b702ec0b4819d0452136c1b9836f0d5e1aac1e683db00e6004c06180db0b8e03a42ea92c081b701cc23787812582175c8f087c481770674009853906e60dbc0ce822909b60dd4099801307b60f5c1e9870902e61b1424986af01c2025420383b301b602ec24389c706a6309205dc005178a38ac6a28cb91bee02ec68680b90b7e03d428c41738a4e05ca114c013033a1364387819b02721bea009c013033a1be43a7401384520dbc1b982cb0452004c22c851d033a0dbc7fb80730d860dcc34a90710531004e099822907a6004a114c19d0df2136a110ca8509d20d0c14b41178236045c658421d942a28ac4fe84f11411086e37b86f284230cac75041fd858213540a784e083870a4c10d85f10ce6093c0df81c30a42027404d821c83f30d1c4bf41f38d762d1c70741e78f46209c23a40eb86c21b0c18a861d092e03aa0f1c3c906222f4a0efc5df0046009c916856d0b1907762eb85df0d36129c25084cb1f72077c9b341cfa55e05020dbc51d17c506d6989815d13f5065e52581412602293a0c7c1050a3a19e4214901f223e0acc18b8a5726e6138a0c5c6c5062e0bba0a1c23303b904b696680a682470dd459d411985661a3c18f831909ae0c0a02dc05b1285044e12a8ee50f6a3f8c53980b68203164c5f440d99e4e3eec92c40b18f2e1d742fe80a31e29014603b8994805b0144016409386920d0c3914077812601dc58680b10b56006406c90e5243a294433e8a92816302c406cc355211a209c3af90690e5902c61aa90e501b229441a480b081b3295c2958aa52116304c54d40b1842217f414185e71d5e199c40c900104721d643af87950d0a06d411d826312d204b430f4077812628cc06c88110162024c51980770e0903c618a8eb9128503663828eaf14a2422c33a8a0b1d222772049c5e70c2a0d8437f8af701b21c140788a510692024c40c88110f3a3d44762802f13ba084c8988b91027e24140c3817b143e4c4c4ff85ab0bf6100c02083f706d214341ef91a9141503c634a810081d7202c0f940d98d2a0d84361861501b203c418a91d321022aac50090931f4604ac075859681e329441a183490231036610885fd05060d8437f85e701e215ec0898a51024606d406c809310321d643af8795047625a430f85930b3a4a1c3f081c91f1646fc13040d986c21bfc078811314a2185406c8118825b46fc365859c82470d8437f80f1022629441418af70bce09bc3ac875b10321fe47578c3b0e59044e2cb8af70d860c5424b85ab21161a548e981090b2e)))) (q (q (q (ReplayFast.packedGroup 6 0xa240eb80d70195012602f80491611017e032846700be1f4c56e8353064a027c40b88110f163a3c31e908d1ece0d1c57e809908ce01845ad8fe6813f017c23385150a7a199421c91150fb216dc7a788250f16065c04cc46700be14543328315212203cc85e920b1366295c4d7406580be01242338515002a477433e806514ea271482d88111ea203847a592f116ad01968ee846700be1454332806506aa026457e8f6710461c648338ead12b90266032835500be119c8ee81d312ba17a40708f4b26da2872032c06510223a3c8468f671e9a023e04c8afc80cb017c23391dd0a2a199488a90670b6e4abc7a581531365012602486f9160901263618049011a0d8404f808f17f6293c233806515d5023e04f8049011a0d84349846700be145481a80eb016a023c539807e816b119c95f806513a9027e024808d06c2119c02f85150a5e295c98e93131fc627c4047c4670b360d3c7a38a58809310e434e805f0a7a136c017933b0d2a0d8404790350b2e394c04f89dd1522012497a409f88ce017c29e933b0a2a199421c86b9069e28544fe8a2b043a106c15483270d121b4a047c4390d3a017c29e84db011a16ac34a802f08ce017c28a8665010e1ea438c90bd216203cc1a29093149d02360178014810f1a0c29e933b0f5e1f3c4028f430a8e152492c810902fa0ff40c8817f061202dc2458e510602021c27c87ba80bf02d40468b0900be027c233932308ce29940478add1545023e23391dd213a26cc112808e816b0acc0468b0900be1a1c04f84670cfa02d4582900b15460d4c37088250f161e4491780d8816b1c2c57a409f81c22a1c0468b0900be1a1c57a819d011a2c241a9809f08ce2ae4370882317fe264c52789f106be0c544dc409f813e017c0468b0908ce0d5446388231d52423c05a920b149d02d60468b0908ce43944c9405f80be16aa04fcaf502ee2a1a04ecb5b24423a140f089130c222c5204cc1d313f9017e0468af500be1c2c52b8aeb160a119c97f8b0880bf2bd4046846700be144c20e8099013a29d204cc41d08ce144c57a808d00ca026404ed0230e162c1204cc4671562477475689c5145e04a45934065829201941a282ab0b7616e419987832499017e0468b0908ce017c07091dd1d5a29944d9808fa43a287202fca4f150e2bd41558aeb035e497456089f1027e028c02f408d8dfe2bd2040c6f9140901864c08345068e25ca025c35f0526012c3c2405f842a0d549ba88210cfe490a012c663083e1af434187fd004a1ebc2c99007219d01661d685088097056c3fd404994e60dea010cd8b18aa0604714401d8d261bc42ec85cd00d6165c00e802100922fdc1e481631475012602584c9098a0ddc1258205013a014a010d2a70df21bfc024902f2732281402c85f500d6007434980210102165c0ab8c9301ce1dc202cc06b02c60072024c6ff00d6007437c8a0500424b7c9a5802782c62212010c0810866016200ec6930de2184c2cb80fb00c20dc47d1801d0cb20bfa00ec5970d261bc407d80610092008400f805f053e01ac37f802727324eac25386ff0df201ac00e814f02a2059c2938b80804f1bfc37c8a050d26009c0a8852680bf0a7434986c3084e012c96f83c9075e0f3c10586790cf60b5c55040598cb210bc81281568097132426280748093165c03586930de2184c07d8371053a01842eb81bf0092012c0988bfc8097022c14e829f00ea3dbc7d8855d094d0126045869300d6128496f80e700520e9c0888074804f00041ba8885093a034c76b401781ce03bc2cf82fd07a246d2000c36d000218b4384804b0e1a281401386db05420a6c152837520ae01247438473002e14dc44240498002012c38685c50a4d0006316870900961c3450280270db60a8414d82a506da0dd402c809f23f2000422787270a16005c310842b1006295c29b40018536009c37b80590c5a1c24025870d140a000404686270c460dc4150829b06da0dd41be80490a4e136c27d84fd0bc208b40d4825926f101661b6837500d618b4384804b0e1a281415082a506ea016429387c50c163a1c02f8171002e189c047405980961c34150829b054a0db41ba86c50c46189c8f48fa10e4e05c427a819f0ae5009e025829b0e120db41ba80590dfa1c345028801004e149c963807f1025023e3248fa0804f189c1508623054a1b147d0842f00960db414d8375004e023c0b540278c4e0a9414d86c50152188c025836d0dfa1c24502880106ea009c2f08b4f09fa204a013c15102a6189c150862b0c5a0dc4384804b140a1bf414d8375139608b49a486f3004e026493f8574811f067c091405f85420dd486c80b480b31bf4384804b0e1a136c502829b06da0dd42858b2f0a4e1b1431686230c4e47a429c804918ea06046d6404b85360a8c1b6804b00b216a402f83711649017e1b8836d0e1a18ac1ba915900b2023c02586fd06960a8414d82a500be05c406180e509360f7417291ab0a6d017e28e81d480b3023c068837500be0164095862b02d609048f7405980be0a8c15280c700b2023c1b6829b06ea32140b540c780960dd4570408f85360a9472a8371018e1c341b6804b0dfa0d2c06882a105360dd48ac808f02a6054428e80f50132086c31040f586da18ac3118375155a4564150829b0e122bdc3f7848d01ea12645a7822d035206b417f40f5823e) (ReplayFast.packedGroup 6 0x3f8c1a7847f0146178c62e86ed0dd219dc7f940a1a08e3dec84440638ee61e3c3d340418dfe00340048a05008202c450280091d821f1420185fb07c6052427787c30f8e3d443ce8f770f9a411c06c854b0e3e02840c0806304d2434432083348163281426980418292144451e88111ea209c2006c43f0dfe0024565933b140a2b2c28a930110361c6c5f7854680134c543a0802f00122a9454985e50c5d00263a086c3001214440f2814900660d14528908b03d6184c0f4400996360024497892b03b61a4c23b87410bca17ec20180f10daa01045038b7d01be20644088193032a1e743ca913b206a07dc1e38a1f0e2e0d3c05187930e5202c400683f881e31d042f28345068e29444da908b15964c0440c879508f244ea06fc4030bf6076c34987410bca1b540208a0716fa20644088191032606543ac87951d8a44ec1e380df136a0144109836301e22944898817b1721037e2c9892f125608bc5cd8255069e08543bc80a30dde294414580de83b71d0437f8af715da14442d585e5005e19140ed88111ea245dc0a4801483d717940a484ed1e1e282a0f2c1490bca14447878033068e0d144ba41db818e1b3a0e9c1d30585075637a80a30e01074e4648bb08367446c1af81b2803717dc2ca801a83a3176c0ba41899cae31dc0c48d2c838f08bc0ad81c7123100ce38380328387000402a8376837f199498087a5217906ee33b804e8373026c20440f98d1e07243cf93930b260bb407c8bda83670acc7d641ad81da1f8a0d4c2770f1a4212059c5c10b7217942f382b50c0e0b7a02fc615016500be30a802e8097185402f40358c2a012a00ec61500390006000803480b7016c01a41a7a3de00d20d2c5830069015602a80348083185402041978c2a065a057c615015d04be30a812e830b18542234091812200d20bfc615036505f630a854e82ef289c01a41738a5a00d20b8c73b006905a630a8a6282cf4bcc01a416585b200d20aac2b70069050e9698034827b18543fd413b8c2a16f209cc61518a504d630a82a68267185440e41318b5200d2096c9df006904ae3ed803482531bf401a4123916200d2090c38d0069047e30a85b48237168401a41178b5e00d2082c5ad006903ee384803481eb18a401a40ef8c1a00d2076c5ed006903962f5803481c31c3401a40c78cbe199c528408d8282263417485131432266203bc70d006a04d418480ed01c205d40618e87213a177c036814b02a61a9c160804705aa1544108869b0cba03d406380ef01ca01dc046899c81eb07fc176880d02d903be25480c70cfe414407740c7860a008435b8655018e081a077cb43006903b668e80e180fa1c342a7405d9e9603bc16086a700ba03840a5802901ea00d401780ed0a420e4c33b82f108d6057c4fb80fb01ca0a1c5a440fb895219fc5a188250f22041435280fb06120a1c1bb41058cc6197c3be40fb8d4a1a84184859306ee48044ad40f5a13a03bc000870d06ee1bf40a5855501c2177c19b80f500021c341bb813b05821a9c02e80291f62138c36380fb0d3643c207dc13b05821a9c02e80291f62138c189816d018a124418340f58582087c283810501ea057c07d41058582087c283816301f714dc48c895881eb30e400140ef8d4e0b047a5814b02ba0564178802881c30c7c0fe85c501c21c2c38480350df21db47a5813f02ba05640778289057648943fb87d481c31c24353837701ea15540a98f6902aa0384629810681eb0ddc3858709006a1be416082bb204a0cec9008c53027e052c0fe876d020e03bc03e828881df1df44ed8a19139d02ce05988111d1e00d401789f301de2d0c50740ef8166204474789f301ea00bc07740f5805e288c33f8a6913f103be97f89f6816700d42f28ec9136e28f405940ed805e1c3a072c07712bd03861ba8e9912f9036620183f681af12d428740d18a221ce2065c35306c900de194803680cf088c03340c785721ad204fc4310755026607684a4812301c437d408f9dea1632046c2550b0d019e00f81da80932e6408a404380860eda01ac08f1612023401a84e700921bfc2bb4049806a0524024846700ce20447a88ec509de241437f8b1e809301240f58467011a0d148458a4e811b0234584808f88ce027c845809123ba3ab423e8b050cfe031c4ea895d0692023c04c40c788ce024404f91dd2116293c90e89928123005404f908b012102de160837f1e92052c3a6409988ce17a48a78667149d00d601a8aeb013e295c2e2851d00c20262048c46715ba293a030c36113f500d6575804908ce02443858b050dfe00d42e28061167a282454c8353215e2ae44118a5f17fe0acc2388321134901862e2803508ce1c2c58280b72116031c4118719019601840e18fe6819719fc233865f0da216dc2338a4f04862a1a063cb05215e0d4c29140b78dfe2c2204ec35f0139023e30185ff011d00d601a809f809207aa01ac2550dfe119c3858b050aaa27848458b090cfe42e44118ea9002a00d4527409195ea02448458a4f0b561714543809f06c21be458284af08ce0d1405b840d13e2166c1a78e231c4a150c0028d82816f024428e809f0df22c141f884670cbe264c2338345055610a44bf80b5827e19dc200409f8122155404cca4f1612119c56e8a86812301240484065868e0b8202fc2930e1e1fec591868f063e06640b281690f1a)) (q (ReplayFast.packedGroup 6 0x2c0248d6f1bf2496c652802d805a37ea024c28313ee01c4869403d80420d6415d91dd0d8e3f6c16080e1213a02140bf822b011600f40ba9397033d00f68ee8a9e804347740108a9f06b20b04073909d045600a400b91dd0042054c2ef8ead010a022c1e5869b042219f40398617004e0aec023807d176e05b41c48537013e031471f8d951baa31745e38e53096600f403c8127077e034c05d8304804301242868ead027e19f41ac91dd002e011c2e2909d02c605841608073011e40840108dd5178e330c11b82d112da15fc4bc86e312a90126756802706b2477402385c5010a14dc1ac801706fa4e5c5024027a3ba19f43ea916101f60c7c38583590576005c02386c71fb60b0484e833908fa08ac783828d004e0dd40ad869712d625bc4bc871d0afd005e363834d1d5a01bc8ee82bb05823d2c84e83390456005c55787d5004f1a3c18f80e7010a027c088808b009241ea00bc34d00de005c023807f004e017c0e94027a13a08ac2ef8f4b069a0b0415d91dd00de3ab407380850d3602940b6802706e2027a013c34d1d5a01bc8ee8f4b010a0b04073909d04560ddc035807f002e011c09e808b005219f403985df0ba60e2406283a70966009c07a8574804f03540b9802714090216042936f014d029684e834d058208ac7a580e70052005c0238383014a02a404a80010ad60552054cf4b23ba01bc756834d0d8e00ac8748085014f00041bb40a5869a0b0484e822b1e96039c01483830bbe0aec03780170d8e0f2c866807d21d23efc1bb407d8d8e191c03e408f808e017a03ecddd02ea118c03e407f9e963ab47f140738a0e48041bb406f802e01ac7a5815d0332171433e91dd1d5a455c15d834d05820dcc1ba807f00de1f940c4406f869a0dcc15d8f4b03321b04023801700de025484e819b06ea42a403980530262227a039c0730402103c0aa407f82b2056c0e389190fee1acc1ae406f83323d2c15d834d155e1a3c854866b014901ae2e2801700dd017e2e28536802f0674070801700be3ab41a6806b00fe09fc30b870b03a64774160814f015e021415d867d213a1a6c045809f0a0e174c24e80b70ae901fe047834d00be074c756807e811f1c2c8ee834d00be01ac00b8ead23320aec24a867d09860b0403b809e802f0d34160801700be3ab41b9806b029e023c0e9936f01ce0bb419c88a8811f0d3403f4017833a0d3400b82bb25ad005e1a680e123ba3ab41bb8135027205f402f86c703b22f6415d86991e96036c00b80d30cfa07442b2405f9d5a0d34363819d01c205f42a891dd05763d2c84e86a702960b0419c85df0052023c34d808b012604448e183891bba05d402f88a924da0bb41bb405f811e1a6c1a682c105760674756805f013f45bc1bb405f869a3ab42a882bb05821a9c7a5814b0052023c049802b0cba011c07089c91fc604fc0be81470cfa1c2c8ee830906e20bb404f820300a2023402f85b1014e0d5412d8a7106921b62053cead13dd017e0a38ead0506017c60280718b2a27ba02fcead008e1b74038805e813f4e5c04740938d36027c183408f81c205f40a380470a7502169b790a902720dda038c2b9028101be023853680d30d4c8368bbf1046190c84c4031951e0b34399402b86b2084200fc529003d008e06386d0803f067400f851b0b4e19dc00f851b14ae00c4783802b01c2008c743925d268e0ac434d85a703be4ab40d78fe30406197409f86ff1a3a05d409980cf0aca12a403782eb0042086c034406f86ee0d3439a80698de6024c8b48c2f104616547548221150a1f2c2c840318a36169c9a382b1085e0772015c0e1003e146c2d3934724ba0ac434d8a5702223c1c0ba90f503be01d40f181850aa5008e00f81110562008c28d809924564d1c21786c5099a1aa43b0808f2205007e070806900e20ac400f802b23e6074c1a689d702a6146c37383fd00622eac37f836d0e160dac04c823d1306382c0fa80c1010a057c0e0806f0492043c91f848e80df0144379869f016500c62af802b8a3648ac2b291a300e20ac4011801f00d214f405581d306da1c2c070836b013208f412289831c1600ac2b88185006201bc4cd811e806310e47e790ff0ba2175c042935d08be118409d402b9c1607d41bc89d70c3236a418782c501d2057c09b810708be0b9c0928f97006200ac5e440718a3601c4158801f014e03242b2870b05aa3f3c2eb835f0bdd01c6034835f03a501a61588023022a493c034851b00e215948fb80e08113422c502406da67614542a44067828221cc21d406381320574252401186c6183c21381e122da0ea400883f2800f010403184270d26134c0a4908b07c6002436180a90c2602241b1800707e2019c33b801104063194058806d00e201cc1ca85c9193e3fd49388593166a143443c84ef06ee1f0c140911c81630fcc0eb82f512460ebc59a40a98dfe134c05485fb07c602c43cc80d90e0502c60a48f331d5213bc56f86de8153028c22d40898d2600bc81a80a919263f8c044800717ed022634990350dfe0e64881808918de100c38140a9884e1bfc3498007093a0e640448c09015202ac0368b168113028c0ea87a708061654340860080c71bfc299838f09a6052437f853300121b0c05891b700c60d3c23f80a31a9a178c60486ed011102c637f8533236e002426986ff0a66010401786c300c6) (ReplayFast.packedGroup 6 0xd44010843b0ad2005c07d8741005620a438d88250f22209c3ce875f070e0054155866300321c0c4a680dd027e19fc3c4821506a2181423b87ab05f21f7c0a4814509a6166405187ed03960734016814123560f7c1fd83a1001d00b682784b7096a09942428f6c805700a44118ea9104a008421d801701f61d0400c8005002a0aac36d85ab0056116c1a88569027e1f7c0db814103e605dc1c3402b802e03ec3a0867f004210ec33180190e0612bc01488250f221a9418486a10b260004002801505561aec1af90f7070e2d1c0a080e5038605c40d38167072a45848f582748053005c07d874126fe134a00bc019002e009e36d80948043006436d8021012a422c0a080190e0600843a080d7087e295c2d5841b212603cc33e80150cf20d4c857877b104a164c3c58449071604b2010c019002e03ea00cc70b01c21d0401085ab168620943c8802708b600a421d82b32116050492c83091fbe0ba400c84d2805300842d58b4310463aa441387dd000a00541a98687067e15a421f813f0a36067426983a502de028c83990cb0fda0e1c0e4869906d6115c02c40278e8200842d58b43104a1e443d888270fba17e40028015004e10ec32982e909a641cc5ad8386804f0acc845814124b24b6c75983090212165494683868043007c2698021087614f4002843f07c61eac17c80150fbe0aac1a986cd212a208c1f3926b09e613bc75484230a2e1fac3e4821704321c42010c0211d5a005400f843f0fbe42940a0909524d6134a010c45b01c219f400a8215003e10fc01087410fbe19fc03484d2802f1c0c010843b002e10fc0158141005216ac34392c30956009c41283870f623c4c0168f428053005c21f8c33002e10fc01085c5002a1c0c2fc843b0ca60ba4017801309a620f44118ea9104e1e741a9842f0c9a0af415f8029072e3c142c985810b7616e47e680d902f2142428690c0805f10ec15586db027e00d404b4017804210ec00b866d00523c1401b80310b55005e3818141005e3d2c00b898a805f1c0c27387c5005d00de2739377002a0aac01b84270bf21f7c41e86530782209c174845b0fba0a4c5ad81a901f20e1a01bc01506be1f7c04b40318e06164c2d183870172134a014c021087612a401484c70b561a1c96188250f6200ac21f8f5b02122abc212801480571b6c21d85f926e6155431a82a9002a04fc1e0865308b600d4174402989521c0c010843b028200a41c3802b0b561a1c33092c3083620943d88f13090600b61cc843f0d0e1a2c2e28e85002a116c15583c10306168c94987ec80571c0c01687c5087e00ac017c0cb002900b634584a90e061b145ae876b0552004c01580151dee0d4c22d8ba3078200ec28687528053008421d81410d0a009c2d584cf09a21a3421d81410cd21c0c2fc802b002a0aac3b3843f0d8a12243b5883d1046194c75482e900ea00541a9831f087600a4016836f06be116c26f8569027e05ac0618030805b0c7c17e8377051a07ec0cd84fe80531b1418f82f307d2018c1bb40278cd21c0c330841b087e253415585c50029008633c908b0e160c8c0a080210b260acc78284a9004e11c41af838721b6072438184d300261ef421b843f091216aa013c6790042164c78284a9211619f400a82b30db61c2c381814108b60d4426980130f7a10fc2448119004614345d14023856619e424489430a723f2a010d20b0e161c0c19182030cfa1a3c00a802308b60d4401040238cfa0054159847106be0e1c17f81c906a64d8a010c58109a5004e0098702801704a4010800b0a1a1be42e5836100461a54094840309a628f440b87910e3200bc3b28abf0c1e165c8a58227010e05a2011c51d0281008609480810042422c6654021825200bc5e18703068a179437c82c500462044762877916de020428e842906c627ec1f88b7b016a40b2005c1290806134c00581412116332c33380210252100c26985e51156229c0178bc3058a0aac8e583450ef2206440b881116de1be41f8809d0b96261c02b8abe804304a420184d30bca002c0a08429005e2f0c4fd81ed0a5e214c1a68ccb0a0a031c09f8ffc801704a40178bc30872009c010842f03da14bc66585050cd204fc005840309a617947fe402188720082013c34d13f600860408129088a100c0b4814109a64c0428a8665102e06fc3c580f308860e2c1b081bd06c21a5420184d326021c6428a802f178601348db86f9010e172a005cccb05562b34381812f0cd24722002cf4b00160d6400282c1033a052c3538029213a0aec7ed85c5008e00842a880930a75008681081d2800b17140058aaf06b2005c02380950002009c0ac815d00420dcc00285351c523d5c6618dff21fe385a013c04700160d6484e85c50a6e163c0e9400b80164e9c010c19d0b8a05749cb8359002e011c1f7400b81ce19f41ac82bb23ba1b1c010803d1fb60b04070909d010a177c115869b011600a400580271e0e05f40ba40278ace02fc24d8ddd0711002e8ee815f02c634740138021213a08ac073835923ba0aec7ed8085003e057c81082c10052084423b85d30cfa01cc19c80e1007a14f400b80ad019a0ddc17688a90266012421c856700ba130c24d825b006e002c01c8637005a2f3405e8f0c805b35bc0168df880930c240b1815f0cba14f409f867d06b2477400b804700a201dc2ba808d06fe))) (q (q (ReplayFast.packedGroup 6 0x44c422e817b1442152a006c0150002005c00c800c802f003c57d8af1085a052400b803302820d1481d401986be2d6c00786c50032295401a863508ba012a00cc31f0d1e062c0d9400d8002003c57d801513ee0d3c9ab84ed14aa2bc4001d08b028211743329301102e1e2c3378a5701e61d42000c0fb001e000457886c5002a2c3432f800d08ba422c52a82ab0006266450d81f90ef204fc4fb91ab036e19dc1af869b009d000e00780ed000627dc077835f0fc5000e007845d211629541a2850d161a197c57d834f24061f442db85b90f32201433b8055003216ac0db800304fa083478d814d02a2024402985930206020a00cc4290a1a1b1400793790c362b1c15f80a3093e0fdc09f854306610036007800115e200540078b0d001a29542cd89f701de0d7c00c81ad133100660078afb0cbe0d14369881b0e362044762859b13ee0aac3628213205a105409f817b00f601b425781410b5646ac34d81ba801b003c57d8a57031e424c2d5805b0282130407989991436106c03240018002003c57d801509ce05242e78511133203b407d8b0d01a20d1452a8679023a4074849805b056603f40f8869b0116196c0ab8b728013001400a800d0292006409480090b9e14442768017006605041a2908b12ce0fc44e6400982921be400480210cbe218c15581f913da0fc44c7400d80320054011812915ce1be45f7800d0012422c524834510c6006c4f5801115d1008e00c8ae70b5614cc094844523762fbc73a86f9095e002200cc0150252002c00c8141211646ec01385ab088a008c1b0802b095e39241a7802d00522732016c0270b5612bc09484452376422c00583f1181e38b2015d08b0df2031c2d58ac314a217ec15591cb10c6206440889f30f3a3b141f8809d132a2bfc0fc91310746061c1fc4029868a38b2013c51d00c1008e00a8129003205048458a4b068a002c37c8af70036218c579809d13d9006621c80810cca002c09485152602206c38d8ebd0b561a4c21786f90a5e40d45538019257a46ec055933b18de028c4f94019801604a4980881b0e363af42d586930a5e40d42f2801501d6290c3bc89e4802f1794787400f800a003c00a80170032008c159908b062a1c2c0a080e10bf20d4c0e292af241621044ca8959108a263433f8285031626447eb869925f5008e00b870b002a003c56e8017033a006400a800f14a2273443a88710cfe08541a89335104e1d7c013802314921b14070851b0bca0a145218a4d0146413c34c87ed03920eb401483c1027e05bc28482731e0e192c32c80e3060500a632082ad055e079c86b83e107ca1c52011c0150032273499a88231d523ccc0114027802a00644e6933510463aa47998017003e2924011cadf1485006600a8353002e003c56e80e10bf24c7c0e28827104a1e543c8870b001e17941af8017033a0064238831525ca0a04149824d132a16544c840198bca0d7c063896714a22d6c7a08a4c802f00541a98019001e005455c80170b560c7c07d931f104e208c3ca87190046065c263866d1996040496e402394ae422c0a087c50dad00660078015157200640138a51149a42bc41387950052008c2f28bea8047009c00a80170b56003c55c8a51215e008c00c8a4d0bfe16244b38a4b018e209c3ee8795104a1e44213802b005200bc8cf839300620afc1cd81ab005900c60118027001e005455c80170b5619dc52584891492091c065402f897212a433f887110ea1a6c00785930d462fa47528fd9022e04140888053015a3ef2014c00f002a2ae40138a51149600ac25d84a9002e16ac0118427003229342ff858912ce42bc414874510461c644128791104e1f7433f80c710e21a6c1fe85450a7e28f400080290b261a8c94e8ea51fb2010c0c640298cee109c8cf802902ca0e4c2ea81b88057005c2d58023084e009c00780151572006452685ff0b12259c52890af10521c6c41287910cfe031c52586a10b26165433b87b7233e0e4c01583fd005217542ec8409005b026c0a1402b8d36003c59985471492143407f9298805300040904023804e003c00a8ab91496008c0a04027802e16ac00a800f14ae422c50287c50fa62bb4611920b08150066013908b0db6025400780151572005c2d58a4314a242bc4118bff12ce19fc5ad80191399009e00b85ab02822814011800f02821c7434d86790245008e00785150cca005455c887510e22944521867f008a406c3bd84b5041e0ffc20288df14821a9200bc0170d0e005400786e115722094414878b0f621c6c01181410cca106c01f8027140a094444085151d7a40a485e92f90aae03cc25140278046005c0a0800f01f6220455e4023801e005455c80172116290a00bc015001e2ae400b8021001e005455c924910521c6c41287b10f161a1c01181410cca14547a18ebd1d8e110c85e810b021a0ffc1cf80f68047422c0078b55004600543018589157211dc36d89671492147400085391f9e43d40d04023802e009a010c0891495005e00780150c062ae492488230e3211dc36d80fb002e292c8458141039e1b5c573850d0046046200bc68f0d0e11dc00786db16aa0fac0a0908b149214743f485390131003e010843b000a005400b80fb0e82003c1af8e95034a0ba2007c02b002e03ec3a0867f08b6003c2698019823604aa007c02910463aa4002801508b6) (ReplayFast.packedGroup 3 0x1bac21d82ab004900162738001001e1ad437c8741008e005400187030d86134c00980411d82019c15580a1000e004422d4003801e000437f86b48003001400086ff002a000c0078a550e162c3432f819d062a250c0d880e10ec6068c140828306ee0d7c4fb400381c200542f282ab0cce0d140ce800f00062bc40a4870b161a1dd443181f91ff2206440b89f713320d343ca879116b63d045814003801e2b1c00f85ab068a0b143858b0d0eea218c40c89f70fba02748398b02800300140048001012a00540008017001e2bec00689990032000c52a40198426005c2f2800f15f6472c5c88811103604fc762871b0c6a)) (q (ReplayFast.packedGroup 2 0x2c00385ab229606d429780270c1e00740a0838704061cfa003c003001e000435a836109a61be43a08047002a1c0c23b84af088a1914089843b08b6198c04e8feb070d001600780010d6a1be434a8047002a00142d584450002000c3818741095e139c00786b509a6004c8dd804107ea39d45c7908b070e) (ReplayFast.packedGroup 0 0x1001e1ad4094800100061c0c00786b506c21be43a08005087e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26164 : (runProg 6 (evenMask 217) (s26164,get4 s26164 0) p26164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h64 h78 h91 h94 h96 h102 h103 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26164 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z5266 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2036,Z6921,Z2036,Z2036⟩,⟨(R u53 Z2818 53),(R Z7664 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4282,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R (R Z5524 u38 38) u102 102),Z1182,Z1182⟩,⟨(R Z2211 u47 47),Z7042,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 Z3001 57),(R Z7849 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4574,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1390 91),(R (R Z5700 u38 38) u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,(R Z7235 u47 47),Z2336,Z2336⟩,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u15 Z713 15),Z5111,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),(R Z6533 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7442,Z2635,Z2635⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z5290,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2100 57),Z6944,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2893 128),(R Z7730 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z281,Z4412,Z281,Z281⟩,⟨(R u96 Z1223 96),Z5559,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,Z7098,Z2238,Z2238⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z560 4),Z4620,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1431 96),(R Z5736 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2387 78),Z7278,(R u78 Z2387 78),(R u78 Z2387 78)⟩,Z3351⟩,⟨⟨(R u1 Z825 1),Z5149,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1777,Z6719,Z1777,Z1777⟩,⟨(R u114 Z2693 114),Z7470,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4141 u38 38) u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,Z5339,Z1114,Z1114⟩,⟨Z2154,Z6977,Z2154,Z2154⟩,⟨(R u57 Z2927 57),Z7776,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4488 u38 38) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2268,Z7141,Z2268,Z2268⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z611 15),Z4700,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1499,Z5789,Z1499,Z1499⟩,⟨Z2467,Z7347,Z2467,Z2467⟩,Z3422⟩,⟨⟨(R u114 Z899 114),Z5185,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u4 Z1834 4),(R Z6839 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z7510,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4216,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1152,Z5383,Z1152,Z1152⟩,⟨Z2178,(R Z7013 u47 47),Z2178,Z2178⟩,⟨(R u57 Z2949 57),(R Z7805 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4516 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1337 u94 94),(R (R Z5677 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2292,Z7186,Z2292,Z2292⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z685 78),Z5071,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5852,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2498,(R Z7408 u47 47),Z2498,Z2498⟩,Z3542⟩,⟨⟨(R u91 Z961 91),Z5231,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1883 53),(R Z6898 u47 47),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7588 u94 94),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5273,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2052 u38 38),(R Z6929 u47 47),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2833 117),Z7678,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4300,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1198,(R (R Z5529 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2219,Z7053,Z2219,Z2219⟩,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1394,(R (R Z5704 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2346,(R Z7245 u47 47),Z2346,Z2346⟩,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u15 Z722 15),(R (R Z5128 u38 38) u102 102),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1706 u113 113),(R Z6592 u47 47),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2658,(R Z7449 u94 94),Z2658,Z2658⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),Z5296,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2115 121),Z6955,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z2902 128),(R (R Z7738 u47 47) u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z4470 u38 38) u102 102) u103 103),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1235,Z5567,Z1235,Z1235⟩,⟨Z2242,(R Z7115 u47 47),Z2242,Z2242⟩,(R u128 Z3083 128)⟩,⟨⟨(R u4 Z566 4),Z4636,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5750 u103 103),Z1450,Z1450⟩,⟨Z2428,(R Z7284 u47 47),Z2428,Z2428⟩,Z3357⟩,⟨⟨(R u65 Z849 65),Z5155,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z6745 u47 47),Z1799,Z1799⟩,⟨Z2698,(R Z7476 u47 47),Z2698,Z2698⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4152,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5355 u38 38) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2160,Z6986,Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z7782,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4498 u38 38) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,(R (R Z5663 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2272,(R Z7160 u47 47),Z2272,Z2272⟩,Z3158⟩,⟨⟨(R u15 Z615 15),Z4716,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,Z5815,Z1518,Z1518⟩,⟨(R (R Z2477 u47 47) u64 64),Z7365,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3470⟩,⟨⟨Z917,Z5192,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z6860 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),Z7520,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4244,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,Z5399,Z1161,Z1161⟩,⟨Z2182,(R Z7019 u47 47),Z2182,Z2182⟩,⟨(R u57 Z2956 57),Z7821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4534 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1370 91),(R (R Z5682 u38 38) u102 102),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2313,Z7196,Z2313,Z2313⟩,(R u128 Z3244 128)⟩,⟨⟨(R u78 Z693 78),(R Z5077 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1597 91),Z6081,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u114 Z2599 114),Z7417,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3550⟩,⟨⟨(R u4 Z976 4),(R (R Z5249 u38 38) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1893 u38 38),Z6905,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u53 Z2762 53),(R Z7620 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5277,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6934,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2845 117),(R Z7691 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z225,(R (R Z4374 u38 38) u102 102),Z225,Z225⟩,⟨(R Z1208 u32 32),(R Z5538 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2223,Z7075,Z2223,Z2223⟩,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z529 91),Z4596,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5708 u103 103),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2351,Z7260,Z2351,Z2351⟩,Z3321⟩,⟨⟨Z758,(R (R Z5133 u38 38) u102 102),Z758,Z758⟩,⟨Z1740,Z6660,Z1740,Z1740⟩,⟨(R Z2665 u113 113),Z7456,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3930 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,Z5310,Z1087,Z1087⟩,⟨(R u121 Z2123 121),Z6964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R Z7756 u47 47) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4474 u38 38) u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1256 u27 27),Z5583,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2250,(R Z7125 u47 47),Z2250,Z2250⟩,(R u128 Z3095 128)⟩,⟨⟨(R u68 Z581 68),Z4640,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5761,Z1471,Z1471⟩,⟨(R Z2448 u103 103),Z7295,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3376⟩,⟨⟨Z864,Z5165,Z864,Z864⟩,⟨Z1815,Z6787,Z1815,Z1815⟩,⟨(R u114 Z2706 114),(R Z7483 u47 47),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4170,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1127 u94 94),(R (R Z5360 u38 38) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R Z6996 u94 94),Z2166,Z2166⟩,⟨(R u121 Z2937 121),Z7787,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4504 u38 38) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R (R Z5668 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2278,Z7173,Z2278,Z2278⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z634 78),Z4728,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1568,Z5822,Z1568,Z1568⟩,⟨(R u128 Z2486 128),(R Z7385 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3491⟩,⟨⟨Z940,Z5201,Z940,Z940⟩,⟨(R u68 Z1857 68),(R Z6878 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),(R (R Z7528 u47 47) u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4265 u38 38) u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1169,Z5411,Z1169,Z1169⟩,⟨Z2186,Z7025,Z2186,Z2186⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7830 u47 47),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z436,(R Z4544 u103 103),Z436,Z436⟩,⟨(R u91 Z1378 91),(R (R Z5686 u38 38) u102 102),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2320,Z7200,Z2320,Z2320⟩,Z3263⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5083,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z6224 u47 47),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7428,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3582⟩,⟨⟨(R u4 Z984 4),(R (R Z5254 u38 38) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1978,Z6910,Z1978,Z1978⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7641,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5285,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,⟨Z2878,Z7719,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z256 78),Z4382,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1216 96),Z5547,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2232,Z7086,Z2232,Z2232⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z551 4),Z4610,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1424 91),(R Z5725 u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2375,Z7272,Z2375,Z2375⟩,Z3331⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5137 u38 38) u102 102),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1765,(R Z6692 u47 47),Z1765,Z1765⟩,⟨Z2674,Z7461,Z2674,Z2674⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3966,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5329 u103 103),Z1098,Z1098⟩,⟨Z2136,(R Z6972 u94 94),Z2136,Z2136⟩,⟨(R u57 Z2920 57),(R (R Z7766 u47 47) u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4480 u38 38) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,(R (R Z7134 u47 47) u94 94),Z2259,Z2259⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4662,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1495 u94 94),Z5773,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7304 u47 47),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3415⟩,⟨⟨(R Z887 u50 50),Z5173,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1827 4),Z6800,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z7501,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4200,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5369 u103 103),Z1135,Z1135⟩,⟨Z2174,Z7004,Z2174,Z2174⟩,⟨(R u121 Z2944 121),Z7792,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4508 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z5672 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2282,Z7182,Z2282,Z2282⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z679 78),(R (R Z5061 u38 38) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5843,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u128 Z2492 128),Z7400,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3531⟩,⟨⟨(R u91 Z952 91),Z5206,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1863 68),Z6888,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R Z7568 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4274,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1178,Z5417,Z1178,Z1178⟩,⟨Z2191,Z7032,Z2191,Z2191⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7837 u47 47),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4560,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1385 91),(R (R Z5691 u38 38) u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,(R Z7212 u47 47),Z2325,Z2325⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u15 Z707 15),Z5087,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),(R Z6340 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7434 u94 94),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3589⟩,⟨⟨(R u4 Z990 4),(R Z5260 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2002 u47 47),(R Z6914 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2808 53),Z7654,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z5267 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,Z6923,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z7673,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4286,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R (R Z5525 u38 38) u102 102),Z1186,Z1186⟩,⟨(R Z2212 u47 47),Z7044,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z479 78),Z4576,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1391 91),(R (R Z5701 u38 38) u102 102),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R Z7238 u94 94),Z2342,Z2342⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u15 Z716 15),Z5112,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),(R Z6549 u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z7444 u94 94),Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5291,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z6947,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2894 128),(R Z7735 u94 94),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u15 Z301 15),Z4416,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 Z1226 96),Z5562,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,(R Z7108 u94 94),Z2239,Z2239⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z561 4),Z4622,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),(R Z5737 u103 103),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2390 78),Z7279,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3352⟩,⟨⟨(R u65 Z840 65),Z5150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,(R Z6721 u94 94),Z1782,Z1782⟩,⟨(R u114 Z2694 114),(R Z7471 u47 47),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4142 u38 38) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1115,(R (R (R Z5352 u38 38) u102 102) u103 103),Z1115,Z1115⟩,⟨Z2157,Z6978,Z2157,Z2157⟩,⟨(R u57 Z2928 57),Z7777,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4494 u38 38) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5660 u38 38) u102 102) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,(R Z7142 u47 47),Z2269,Z2269⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z612 15),Z4702,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1505,Z5797,Z1505,Z1505⟩,⟨Z2469,(R Z7350 u47 47),Z2469,Z2469⟩,Z3462⟩,⟨⟨(R u114 Z903 114),Z5188,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u4 Z1836 4),(R Z6842 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z7513,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4222,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,Z5390,Z1153,Z1153⟩,⟨Z2179,Z7016,Z2179,Z2179⟩,⟨(R u57 Z2950 57),(R Z7812 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4520 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u94 94),(R (R Z5678 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2293,Z7190,Z2293,Z2293⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 Z687 78),Z5072,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1588 96),Z5866,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2499 128),Z7409,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3543⟩,⟨⟨Z966,Z5233,Z966,Z966⟩,⟨(R u53 Z1885 53),Z6901,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,Z7601,Z2753,Z2753⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z5274,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2053 u38 38),Z6930,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2834 117),(R Z7679 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4308,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R (R Z5530 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z7062,Z2220,Z2220⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z500 15),Z4584,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1409,(R (R Z5705 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2347,(R Z7251 u94 94),Z2347,Z2347⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z5129 u38 38) u102 102),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1712,(R Z6620 u47 47),Z1712,Z1712⟩,⟨(R Z2660 u113 113),(R (R Z7450 u47 47) u94 94),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5303,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2117 121),(R Z6956 u47 47),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u128 Z2903 128),(R (R Z7745 u47 47) u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4471 u38 38) u102 102) u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z5568,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z7119,Z2243,Z2243⟩,(R u128 Z3084 128)⟩,⟨⟨(R u68 Z574 68),Z4637,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1452,Z5753,Z1452,Z1452⟩,⟨Z2430,Z7285,Z2430,Z2430⟩,Z3359⟩,⟨⟨(R u65 Z851 65),Z5156,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6758,Z1805,Z1805⟩,⟨(R u114 Z2703 114),Z7479,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4154,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5356 u38 38) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2162,Z6987,Z2162,Z2162⟩,⟨(R u121 Z2933 121),Z7783,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4499 u38 38) u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,(R (R Z5664 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2273,(R Z7164 u47 47),Z2273,Z2273⟩,Z3177⟩,⟨⟨(R u78 Z631 78),Z4720,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5818,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z7366,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3471⟩,⟨⟨Z924,Z5194,Z924,Z924⟩,⟨(R u68 Z1851 68),(R Z6866 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z7522 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4248,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,Z5401,Z1163,Z1163⟩,⟨Z2183,Z7022,Z2183,Z2183⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7824 u47 47),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4538 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1373 91),(R (R Z5683 u38 38) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2316 u47 47),Z7197,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u128 Z3245 128)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5078,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z6089 u47 47),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u114 Z2600 114),Z7418,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3551⟩,⟨⟨(R u4 Z978 4),(R (R Z5250 u38 38) u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z6906,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7633 u94 94),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5278,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6935,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2847 117),(R Z7693 u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4375 u38 38) u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1210 96),(R Z5539 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2224,Z7076,Z2224,Z2224⟩,(R u121 Z3037 121)⟩,⟨⟨(R u91 Z535 91),Z4602,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1420 u32 32),(R Z5714 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2354,Z7261,Z2354,Z2354⟩,Z3323⟩,⟨⟨(R u15 Z765 15),(R (R Z5134 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u114 Z1746 114),(R Z6664 u47 47),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2666,Z7457,Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3934,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5311,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z6966,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z7759 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4475 u38 38) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5584,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2252,(R Z7128 u94 94),Z2252,Z2252⟩,(R u128 Z3097 128)⟩,⟨⟨(R u68 Z583 68),Z4644,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,Z5764,Z1472,Z1472⟩,⟨(R (R Z2449 u79 79) u103 103),Z7296,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3380⟩,⟨⟨Z869,Z5168,Z869,Z869⟩,⟨Z1818,(R Z6790 u47 47),Z1818,Z1818⟩,⟨(R u114 Z2707 114),Z7484,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4174,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1128 u94 94),(R (R Z5361 u38 38) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2169,(R Z6997 u94 94),Z2169,Z2169⟩,⟨(R u121 Z2938 121),(R Z7788 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4505 u38 38) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1312,(R (R Z5669 u38 38) u102 102),Z1312,Z1312⟩,⟨Z2279,Z7176,Z2279,Z2279⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z635 78),Z4732,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u15 Z1569 15),Z5829,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2487,(R Z7392 u47 47),Z2487,Z2487⟩,Z3498⟩,⟨⟨(R Z941 u27 27),Z5203,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),Z6884,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7535,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4266 u38 38) u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1174,Z5412,Z1174,Z1174⟩,⟨Z2187,Z7027,Z2187,Z2187⟩,⟨(R u121 Z2978 121),Z7833,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z440,(R Z4548 u103 103),Z440,Z440⟩,⟨(R u91 Z1379 91),(R (R Z5688 u38 38) u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2321 u47 47),Z7204,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 Z3293 128)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5084,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6280,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7429,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3583⟩,⟨⟨(R u4 Z986 4),(R (R Z5255 u38 38) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,Z6911,Z1984,Z1984⟩,⟨(R u117 Z2788 117),(R Z7643 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),Z5287,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),Z6941,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),(R Z7720 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),Z4384,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1217 96),Z5548,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,Z7089,Z2233,Z2233⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z554 4),Z4612,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5729 u103 103),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u78 Z2378 78),Z7273,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3337⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5141 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1771,(R Z6704 u47 47),Z1771,Z1771⟩,⟨Z2684,Z7462,Z2684,Z2684⟩,Z3683⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,⟨Z1100,Z5330,Z1100,Z1100⟩,⟨Z2147,Z6973,Z2147,Z2147⟩,⟨(R u57 Z2921 57),Z7771,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4482 u38 38) u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2261,Z7137,Z2261,Z2261⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4668,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1496 u94 94),Z5784,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7334,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3417⟩,⟨⟨(R u114 Z894 114),Z5174,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u4 Z1828 4),(R Z6803 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),(R Z7502 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4206 u38 38) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5371 u103 103),Z1137,Z1137⟩,⟨Z2175,Z7005,Z2175,Z2175⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7794 u47 47),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4510 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R (R Z5673 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2289,Z7183,Z2289,Z2289⟩,Z3211⟩,⟨⟨(R u78 Z680 78),Z5068,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1581 96),Z5845,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2494 128),(R Z7401 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3534⟩,⟨⟨(R u91 Z954 91),Z5207,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),Z6889,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),Z7574,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4276,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1179,(R (R (R Z5521 u38 38) u102 102) u103 103),Z1179,Z1179⟩,⟨Z2198,(R Z7034 u47 47),Z2198,Z2198⟩,⟨(R u121 Z2982 121),Z7838,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4562,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1386 91),(R (R Z5692 u38 38) u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2328,(R Z7224 u47 47),Z2328,Z2328⟩,(R u128 Z3298 128)⟩,⟨⟨(R u15 Z708 15),(R (R Z5103 u38 38) u102 102),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u1 Z1672 1),(R Z6440 u47 47),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7438,Z2613,Z2613⟩,Z3591⟩,⟨⟨(R u68 Z999 68),(R Z5261 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),Z6915,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),Z7655,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),Z5269,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2039,Z6926,Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z7674,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4294,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1192,(R (R Z5527 u38 38) u102 102),Z1192,Z1192⟩,⟨(R Z2215 u47 47),Z7047,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z485 78),Z4578,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u91 Z1392 91),(R (R Z5702 u38 38) u102 102),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2344,Z7242,Z2344,Z2344⟩,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u15 Z717 15),Z5114,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1698 65),(R (R Z6560 u47 47) u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z7447 u94 94),Z2646,Z2646⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z5293,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2105,(R Z6949 u94 94),Z2105,Z2105⟩,⟨(R u128 Z2899 128),(R Z7736 u94 94),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4420,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),Z5563,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,Z7109,Z2240,Z2240⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z563 4),Z4624,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z5745 u103 103),Z1447,Z1447⟩,⟨(R u78 Z2393 78),(R Z7280 u47 47),(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3353⟩,⟨⟨(R u65 Z843 65),Z5153,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z6725,Z1789,Z1789⟩,⟨(R u114 Z2696 114),Z7474,(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3706⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4143 u38 38) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R Z5353 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2158,(R Z6979 u47 47),Z2158,Z2158⟩,⟨(R u57 Z2929 57),Z7778,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4496 u38 38) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R (R Z5661 u38 38) u102 102) u103 103),Z1288,Z1288⟩,⟨Z2270,(R Z7149 u47 47),Z2270,Z2270⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z613 15),Z4704,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1507,Z5798,Z1507,Z1507⟩,⟨Z2472,(R (R Z7359 u47 47) u94 94),Z2472,Z2472⟩,Z3465⟩,⟨⟨(R u114 Z908 114),Z5189,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u4 Z1837 4),(R (R Z6845 u47 47) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z7516,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4228,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,Z5393,Z1155,Z1155⟩,⟨Z2180,Z7017,Z2180,Z2180⟩,⟨(R u57 Z2952 57),Z7818,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4524 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u94 94),(R (R Z5679 u38 38) u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2294,Z7191,Z2294,Z2294⟩,(R Z3237 u47 47)⟩,⟨⟨(R u78 Z689 78),Z5074,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1590 91),Z5868,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2502,Z7411,Z2502,Z2502⟩,Z3546⟩,⟨⟨Z970,(R (R (R Z5247 u38 38) u102 102) u103 103),Z970,Z970⟩,⟨(R u53 Z1887 53),Z6902,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2755 53),(R Z7615 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1018,Z5275,Z1018,Z1018⟩,⟨(R (R Z2077 u102 102) u103 103),Z6932,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2836 117),(R Z7682 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4312,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R (R Z5531 u38 38) u102 102),Z1205,Z1205⟩,⟨Z2221,(R Z7065 u47 47),Z2221,Z2221⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z506 15),Z4588,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1410,(R (R Z5706 u38 38) u102 102),Z1410,Z1410⟩,⟨Z2348,(R (R Z7254 u47 47) u94 94),Z2348,Z2348⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z5130 u38 38) u102 102),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R Z1734 u38 38),(R Z6644 u47 47),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2661 u113 113),(R Z7451 u94 94),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3910,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,Z5305,Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6959,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u128 Z2905 128),(R Z7754 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z334,(R (R (R Z4472 u38 38) u102 102) u103 103),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5570,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2245,Z7122,Z2245,Z2245⟩,(R u128 Z3089 128)⟩,⟨⟨(R u68 Z577 68),Z4638,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,Z5754,Z1469,Z1469⟩,⟨Z2433,(R Z7287 u47 47),Z2433,Z2433⟩,Z3373⟩,⟨⟨(R u65 Z854 65),Z5158,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u103 103),(R Z6761 u47 47),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 Z2704 114),(R Z7480 u47 47),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4158,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R Z5358 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2163,(R Z6989 u47 47),Z2163,Z2163⟩,⟨(R u121 Z2934 121),(R Z7784 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4500 u38 38) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,(R (R Z5665 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2274,(R Z7167 u47 47),Z2274,Z2274⟩,Z3178⟩,⟨⟨(R u78 Z632 78),Z4722,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z5819,Z1553,Z1553⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7367 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3488⟩,⟨⟨Z930,(R (R Z5196 u38 38) u102 102),Z930,Z930⟩,⟨(R u68 Z1853 68),(R Z6871 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z7525 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4252,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1165,Z5402,Z1165,Z1165⟩,⟨Z2184,Z7023,Z2184,Z2184⟩,⟨(R u121 Z2975 121),Z7825,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4540 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),(R (R Z5684 u38 38) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2318 u47 47),Z7198,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u78 Z700 78),Z5080,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z6092 u47 47),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 Z2601 114),(R Z7424 u94 94),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3559⟩,⟨⟨(R u4 Z980 4),(R (R Z5251 u38 38) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z6907 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2783 117),Z7637,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),Z5281,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2081 u103 103),(R Z6936 u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2859,(R (R Z7694 u47 47) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4376 u38 38) u102 102),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1212,(R Z5540 u103 103),Z1212,Z1212⟩,⟨Z2225,Z7078,Z2225,Z2225⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z541 u79 79),Z4604,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5718 u103 103),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2360,(R Z7262 u47 47),Z2360,Z2360⟩,Z3325⟩,⟨⟨(R u15 Z767 15),(R (R Z5135 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u114 Z1752 114),Z6676,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2671,(R Z7458 u47 47),Z2671,Z2671⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3938,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z5312,Z1090,Z1090⟩,⟨(R u121 Z2126 121),Z6967,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),(R (R Z7760 u47 47) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4476 u38 38) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),Z5586,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,(R Z7131 u94 94),Z2254,Z2254⟩,Z3098⟩,⟨⟨(R u68 Z586 68),Z4648,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,Z5765,Z1473,Z1473⟩,⟨(R Z2450 u79 79),Z7298,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3412⟩,⟨⟨Z875,Z5169,Z875,Z875⟩,⟨(R u4 Z1822 4),Z6797,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2717,(R Z7486 u47 47),Z2717,Z2717⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4180,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R Z5362 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2171,(R (R Z6998 u47 47) u94 94),Z2171,Z2171⟩,⟨(R u121 Z2940 121),Z7789,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,(R (R Z4506 u38 38) u102 102),Z384,Z384⟩,⟨Z1317,(R (R Z5670 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2280,Z7177,Z2280,Z2280⟩,(R Z3182 u64 64)⟩,⟨⟨Z644,Z5057,Z644,Z644⟩,⟨(R u15 Z1573 15),Z5833,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u128 Z2490 128),Z7398,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3505⟩,⟨⟨(R u91 Z945 91),Z5204,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1860 68),Z6885,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R Z7536 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4267 u38 38) u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1176,Z5414,Z1176,Z1176⟩,⟨Z2188,(R Z7028 u47 47),Z2188,Z2188⟩,⟨(R u121 Z2979 121),(R Z7834 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z456,(R Z4552 u103 103),Z456,Z456⟩,⟨(R u91 Z1381 91),(R (R Z5689 u38 38) u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2322,(R Z7205 u94 94),Z2322,Z2322⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5085,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z6284 u47 47),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7430,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3585⟩,⟨⟨(R u4 Z987 4),(R (R Z5256 u38 38) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),Z6912,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2806,(R Z7646 u94 94),Z2806,Z2806⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5288,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),Z6942,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2881 u64 64),(R Z7724 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4388,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),Z5552,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2236,Z7091,Z2236,Z2236⟩,Z3052⟩,⟨⟨(R u4 Z555 4),Z4614,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5733 u103 103),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u78 Z2381 78),Z7274,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3339⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z5145 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,⟨(R Z2690 u50 50),Z7468,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4126,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z5333,Z1105,Z1105⟩,⟨Z2149,Z6975,Z2149,Z2149⟩,⟨(R u57 Z2922 57),Z7772,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4484 u38 38) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5656 u38 38) u102 102) u103 103),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2264,Z7139,Z2264,Z2264⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z595,Z4694,Z595,Z595⟩,⟨(R Z1497 u94 94),Z5785,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z7337,Z2454,Z2454⟩,Z3418⟩,⟨⟨Z895,Z5176,Z895,Z895⟩,⟨(R u4 Z1831 4),Z6820,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7503,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4210 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5375,Z1146,Z1146⟩,⟨Z2176,(R Z7006 u47 47),Z2176,Z2176⟩,⟨Z2946,Z7797,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4512 u38 38) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1335 u94 94),(R (R Z5675 u38 38) u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2290,Z7184,Z2290,Z2290⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u78 Z682 78),Z5069,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1583 96),Z5848,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2496 128),Z7405,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3536⟩,⟨⟨Z956,(R (R Z5223 u38 38) u102 102),Z956,Z956⟩,⟨Z1865,Z6892,Z1865,Z1865⟩,⟨(R u117 Z2750 117),Z7576,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4278,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1180,(R (R Z5522 u38 38) u102 102),Z1180,Z1180⟩,⟨Z2204,Z7037,Z2204,Z2204⟩,⟨Z2999,(R Z7840 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),Z4570,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1388 91),(R (R Z5698 u38 38) u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2330,Z7229,Z2330,Z2330⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u15 Z710 15),Z5105,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1674 1),(R Z6484 u47 47),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2623,Z7439,Z2623,Z2623⟩,Z3593⟩,⟨⟨(R u68 Z1002 68),(R Z5264 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z6917,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z7656,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),Z5270,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,Z6928,Z2040,Z2040⟩,⟨(R u53 Z2822 53),(R Z7675 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4298,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1195,(R (R Z5528 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2216,(R Z7050 u47 47),Z2216,Z2216⟩,(R u57 Z3011 57)⟩,⟨⟨Z490,Z4580,Z490,Z490⟩,⟨(R u91 Z1393 91),(R (R Z5703 u38 38) u102 102),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z7243,Z2345,Z2345⟩,(R u128 Z3307 128)⟩,⟨⟨(R u15 Z719 15),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1700 65),Z6581,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7448 u94 94),Z2649,Z2649⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),Z5294,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2112 121),Z6950,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z2900 128),(R Z7737 u94 94),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4469 u38 38) u102 102) u103 103),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1231,Z5564,Z1231,Z1231⟩,⟨Z2241,Z7112,Z2241,Z2241⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z564 4),Z4632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1448,(R Z5749 u103 103),Z1448,Z1448⟩,⟨(R Z2395 u102 102),Z7281,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3355⟩,⟨⟨(R u65 Z845 65),Z5154,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z6733,Z1793,Z1793⟩,⟨Z2697,Z7475,Z2697,Z2697⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4150,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R (R Z5354 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2159,Z6980,Z2159,Z2159⟩,⟨(R u121 Z2930 121),(R Z7779 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4497 u38 38) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1289,(R (R (R Z5662 u38 38) u102 102) u103 103),Z1289,Z1289⟩,⟨Z2271,(R Z7155 u47 47),Z2271,Z2271⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z614 15),Z4708,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1509,Z5800,Z1509,Z1509⟩,⟨(R (R Z2475 u47 47) u64 64),Z7364,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3469⟩,⟨⟨Z911,Z5190,Z911,Z911⟩,⟨(R u4 Z1838 4),(R Z6853 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7518,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4240,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,Z5398,Z1156,Z1156⟩,⟨Z2181,Z7018,Z2181,Z2181⟩,⟨(R u57 Z2953 57),(R Z7820 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1369 91),(R (R Z5680 u38 38) u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2295,Z7193,Z2295,Z2295⟩,(R u128 Z3243 128)⟩,⟨⟨(R u78 Z691 78),(R (R Z5076 u38 38) u102 102),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u91 Z1592 91),(R Z6020 u47 47),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7414,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨(R u4 Z973 4),(R (R Z5248 u38 38) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z6903,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2757 53),Z7618,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5276,Z1023,Z1023⟩,⟨(R (R Z2078 u102 102) u103 103),Z6933,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2843 117),(R Z7688 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4373 u38 38) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),(R Z5535 u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z7074,Z2222,Z2222⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z517 u27 27),Z4592,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5707 u38 38) u102 102),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2349,Z7259,Z2349,Z2349⟩,(R u128 Z3311 128)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5131 u38 38) u102 102),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6653,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2663 u113 113),Z7455,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3926 u38 38) u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z5309,Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z6961 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,(R Z7755 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4473 u38 38) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),Z5571,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z7124,Z2248,Z2248⟩,(R u128 Z3090 128)⟩,⟨⟨(R u68 Z580 68),Z4639,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,Z5760,Z1470,Z1470⟩,⟨Z2439,(R Z7290 u47 47),Z2439,Z2439⟩,Z3375⟩,⟨⟨(R Z859 u113 113),Z5161,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1814 u103 103),Z6781,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u114 Z2705 114),Z7481,(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4163,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1126 u94 94),(R (R Z5359 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,(R Z6992 u94 94),Z2164,Z2164⟩,⟨(R u121 Z2935 121),Z7785,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4502 u38 38) u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R (R Z5667 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2276,(R Z7170 u47 47),Z2276,Z2276⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4724,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1567 15),Z5821,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2483 128),Z7368,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3489⟩,⟨⟨(R Z938 u27 27),Z5200,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R Z6875 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),(R Z7527 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4258,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1167,Z5410,Z1167,Z1167⟩,⟨Z2185,(R Z7024 u47 47),Z2185,Z2185⟩,⟨(R u121 Z2976 121),(R Z7827 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4542 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),(R (R Z5685 u38 38) u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2319 u47 47),(R Z7199 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u128 Z3247 128)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5081,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6160 u47 47),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u114 Z2602 114),Z7425,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3566⟩,⟨⟨(R u4 Z982 4),(R (R Z5253 u38 38) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6908,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7640 u47 47),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5283,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2082 u102 102),Z6937,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2875,(R Z7702 u47 47),Z2875,Z2875⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4380 u103 103),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u96 Z1213 96),Z5544,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2228,(R Z7079 u47 47),Z2228,Z2228⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z548 4),Z4608,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1423 91),(R Z5722 u103 103),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2374 u14 14) u38 38),Z7263,(R (R Z2374 u14 14) u38 38),(R (R Z2374 u14 14) u38 38)⟩,Z3327⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5136 u38 38) u102 102),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1760 u102 102),(R Z6680 u47 47),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2672,Z7459,Z2672,Z2672⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3942,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R Z5328 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u121 Z2128 121),(R Z6968 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),(R (R Z7763 u47 47) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4478 u38 38) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,(R Z7133 u94 94),Z2258,Z2258⟩,Z3102⟩,⟨⟨(R u68 Z587 68),Z4656,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1490,Z5772,Z1490,Z1490⟩,⟨(R (R Z2451 u79 79) u103 103),Z7302,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3413⟩,⟨⟨Z885,Z5170,Z885,Z885⟩,⟨(R u4 Z1825 4),Z6798,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7492,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4198,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5366 u103 103),Z1134,Z1134⟩,⟨Z2173,Z7003,Z2173,Z2173⟩,⟨(R u121 Z2941 121),(R Z7791 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R (R Z4507 u38 38) u102 102),Z387,Z387⟩,⟨Z1322,(R (R Z5671 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2281,Z7179,Z2281,Z2281⟩,Z3183⟩,⟨⟨(R Z651 u79 79),Z5059,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1575 u27 27) u32 32),Z5834,(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨Z2491,Z7399,Z2491,Z2491⟩,Z3530⟩,⟨⟨(R u91 Z948 91),Z5205,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1862 68),Z6886,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),Z7567,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3784⟩⟩,⟨⟨⟨Z175,(R (R Z4268 u38 38) u102 102),Z175,Z175⟩,⟨Z1177,Z5415,Z1177,Z1177⟩,⟨Z2189,(R Z7031 u47 47),Z2189,Z2189⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7835,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4556,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1384 91),(R (R Z5690 u38 38) u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2323,Z7209,Z2323,Z2323⟩,(R u128 Z3295 128)⟩,⟨⟨(R u15 Z706 15),Z5086,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6336,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7431 u47 47),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3586⟩,⟨⟨(R u4 Z989 4),(R (R Z5257 u38 38) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),Z6913,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),(R (R Z7649 u47 47) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5289,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2095 57),(R Z6943 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2883 u64 64),(R Z7727 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),Z4393,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1222 96),Z5557,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,Z7095,Z2237,Z2237⟩,Z3072⟩,⟨⟨(R u4 Z557 4),Z4616,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5734 u103 103),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u78 Z2384 78),(R Z7275 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3341⟩,⟨⟨(R u1 Z814 1),(R Z5146 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1776,Z6717,Z1776,Z1776⟩,⟨(R Z2692 u50 50),Z7469,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4134,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1108,Z5336,Z1108,Z1108⟩,⟨Z2151,Z6976,Z2151,Z2151⟩,⟨(R u57 Z2926 57),(R Z7773 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4486 u38 38) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2266,Z7140,Z2266,Z2266⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5787,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2465,(R Z7340 u47 47),Z2465,Z2465⟩,Z3420⟩,⟨⟨(R u114 Z897 114),Z5177,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1833 4),(R Z6826 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2727 53),(R Z7509 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4212 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5378,Z1151,Z1151⟩,⟨Z2177,Z7007,Z2177,Z2177⟩,⟨(R u57 Z2947 57),(R Z7800 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4514 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1336 u94 94),(R (R Z5676 u38 38) u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2291,(R Z7185 u47 47),Z2291,Z2291⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z683 78),Z5070,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5851,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u128 Z2497 128),Z7407,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3540⟩,⟨⟨(R u91 Z958 91),Z5228,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,Z6896,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z7586,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4280,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R (R Z5523 u38 38) u102 102),Z1181,Z1181⟩,⟨(R Z2210 u47 47),Z7038,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3000 57),(R Z7843 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4572,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1389 91),(R (R Z5699 u38 38) u102 102),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2334,Z7232,Z2334,Z2334⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u15 Z711 15),Z5108,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1689 65),(R Z6524 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7441 u47 47),Z2634,Z2634⟩,Z3594⟩,⟨⟨(R u68 Z1004 68),(R Z5265 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2035,Z6920,Z2035,Z2035⟩,⟨(R u53 Z2817 53),(R Z7657 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26164 ok26164)
