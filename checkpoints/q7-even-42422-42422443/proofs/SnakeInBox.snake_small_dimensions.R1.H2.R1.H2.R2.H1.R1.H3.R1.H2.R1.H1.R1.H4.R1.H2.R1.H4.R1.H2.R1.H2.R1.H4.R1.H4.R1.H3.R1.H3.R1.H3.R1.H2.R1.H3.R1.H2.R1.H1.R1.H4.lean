import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s29627 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375457) (lf 7305793441184017317910) (lf 286725)) (node (lf 88859811120685952419553286) (lf 918828887084204060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 109964384813188) (lf 113255738097716) (lf 109964384813188) (lf 109964384813188)) (node (lf 130857454854310) (lf 846777891659677752) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 9597722763) (lf 9060384796) (lf 8560118000500578123808) (lf 9597722763)) (node (lf 130303739076749) (lf 1008919572671741980) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1144014369366687798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 7674692288364302270476) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190509587) (lf 9060712500) (lf 8117414170323392626744) (lf 46731190509587)) (node (lf 33538661720085) (lf 8264979109117012951084) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353741) (lf 9371873843126332932172) (lf 132506252353741) (lf 132506252353741)) (node (lf 3449251) (lf 7674638246268285353998) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 139646903238740) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 918829987535618094) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 139646433181780) (lf 68725718605853) (lf 68725718605853)) (node (lf 3473719) (lf 6936768486617095995412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3309929) (lf 7969714100451206758426) (lf 1335443)) (node (lf 3288670245) (lf 963865983540641820) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 131948912263220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007725) (lf 6493920523659648335884) (lf 1007725) (lf 1007725))) (node (node (lf 81000834017446539126980612) (lf 8926494748) (lf 7969930276531855818784) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 1035945568885194780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 918836584605384762) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 6493920524759159963662) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 819738705199775878) (lf 1144014369836744758) (lf 8560226102284798001212) (lf 819738705199775878)) (node (lf 101717107859607) (lf 94566322176044) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586579) (lf 1035940071327088716) (lf 6107586579) (lf 6107586579)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303))) (node (node (lf 4228128795) (lf 8926298202) (lf 4228128795) (lf 4228128795)) (node (lf 516143) (lf 95665833803822) (lf 516143) (lf 516143)) (node (lf 15034196172) (lf 117656066408534) (lf 15034196172) (lf 15034196172)) (node (lf 3227973) (lf 7969849205141493235732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3252619) (lf 7969840201240773361690) (lf 581639)) (node (lf 1400875) (lf 139646432870428) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 8855274924974350483510) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 6789095450437302304780) (lf 1663147) (lf 1663147))) (node (node (lf 927837190414786694) (lf 1080958477495304236) (lf 8117450188125295378468) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 139646433263644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730831) (lf 1035930175722389562) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 8117243010447808053262) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 112159112331340) (lf 8560280156475442823248) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 1144008871808630828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384919) (lf 1080977167783460942) (lf 14564384919) (lf 14564384919)) (node (lf 3359007) (lf 8117243013746342936596) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 1080987064797626464) (lf 6509830173) (lf 6509830173)) (node (lf 1144019321196298414) (lf 9371954891426951331886) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288929) (lf 139646433263706) (lf 6510288929) (lf 6510288929)) (node (lf 3440975) (lf 7674539171474529533974) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646727) (lf 3506559) (lf 7231862355198526914592) (lf 1646727)) (node (lf 26941055082509) (lf 102261292744732) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521035) (lf 963870381587464246) (lf 6107521035) (lf 6107521035)) (node (lf 7584211047) (lf 8117288045344570212364) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 7010609521500759752752) (lf 14026940559)) (node (lf 132503030833297) (lf 927836086473228332) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434513) (lf 1008908579434659898) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718399) (lf 7010483402019495477262) (lf 17114718399) (lf 17114718399))) (node (node (lf 102264984453258) (lf 117653516222469) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094124077) (lf 7600878309163263246382) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905540248) (lf 113258019979342) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3375405) (lf 6936696429023057936404) (lf 3375405) (lf 3375405))) (node (node (lf 55528894275619) (lf 126452763689062) (lf 55528894275619) (lf 55528894275619)) (node (lf 466977) (lf 102260621656116) (lf 466977) (lf 466977)) (node (lf 811075) (lf 139646433460324) (lf 811075) (lf 811075)) (node (lf 3473751) (lf 7010555464011580047382) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 8117504223624242528278) (lf 548899)) (node (lf 127005875298467) (lf 94564040146972) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834058006599) (lf 6040485940) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 936852083230507068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 8926216220) (lf 7969840204539308245024) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 113258019799068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 9371954895824997842998) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 7231979437793722482700) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840614172431630340) (lf 927841587722567734) (lf 8117450199120411656248) (lf 83418980840614172431630340)) (node (lf 11363464596172608667668) (lf 9371783753541599313964) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 132506252353681) (lf 112156897607756) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178761) (lf 7010591488410552565774) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521677) (lf 117656804606038) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548474) (lf 927837186387722286) (lf 1548474) (lf 1548474)) (node (lf 68725987057741) (lf 123153624596564) (lf 68725987057741) (lf 68725987057741)) (node (lf 3359035) (lf 8560081965106489327636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3457387) (lf 6789149501329412243482) (lf 1089541)) (node (lf 7046832169) (lf 1080959575597105180) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 123153624596532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727))) (node (node (lf 918813498284261508) (lf 139646903238684) (lf 8560280130087163756576) (lf 918813498284261508)) (node (lf 97318524510351) (lf 123151745499164) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 918836586887086138) (lf 1695823) (lf 1695823)) (node (lf 1085498367650955440) (lf 7674512145478718750734) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 1008908580172857402) (lf 7969876249829001691198) (lf 1253401)) (node (lf 101167352037526) (lf 8855401020266358947884) (lf 101167352037526) (lf 101167352037526)) (node (lf 51132995510293) (lf 1008918475039309900) (lf 51132995510293) (lf 51132995510293)) (node (lf 3277077) (lf 8117459183229922230286) (lf 3277077) (lf 3277077))) (node (node (lf 1812127759) (lf 131950321729626) (lf 1812127759) (lf 1812127759)) (node (lf 4228341815) (lf 963865984480493614) (lf 4228341815) (lf 4228341815)) (node (lf 17114521807) (lf 8855473100950141190230) (lf 17114521807) (lf 17114521807)) (node (lf 3162439) (lf 8117459186528457113620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3375485) (lf 7969849208440028119066) (lf 1630343)) (node (lf 3959808043) (lf 100061598367772) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 918834385179476022) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 7969687071156861091852) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 95666437521454) (lf 7231952430489609371686) (lf 2214731791)) (node (lf 3288719405) (lf 1144046255204073500) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 963872581550260282) (lf 113813078204559) (lf 113813078204559)) (node (lf 1777849) (lf 6936669404126758780942) (lf 1777849) (lf 1777849))) (node (node (lf 12416393365) (lf 1144026464464650316) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 837765192095268910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 8486466157483194499150) (lf 1777753) (lf 1777753)) (node (lf 3490079) (lf 6789095454835348815892) (lf 3490079) (lf 3490079))) (node (node (lf 10805772432) (lf 1144037459580928096) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 1080959576402952238) (lf 4228325425) (lf 4228325425)) (node (lf 15101305041) (lf 131949717749850) (lf 15101305041) (lf 15101305041)) (node (lf 3211601) (lf 6789122477532624715798) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646725) (lf 94566925828124) (lf 8117315077937450762272) (lf 1646725)) (node (lf 97318390292645) (lf 1144016568389681180) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 100063880314934) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 8117306059743079727116) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 102263641554996) (lf 7969840213335401267248) (lf 11879587985)) (node (lf 1080961229026328720) (lf 1144008871808237612) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553310987325458780586000) (lf 1144016568390025274) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751521) (lf 7969714093854136991758) (lf 8523751521) (lf 8523751521))) (node (node (lf 102264984453258) (lf 9060434004) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 819750798014988334) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584816600607743361050) (lf 1144027563506499662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3359023) (lf 7674566191972782178324) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414891845003001860) (lf 131950321827952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 102262903357492) (lf 13356277955) (lf 13356277955)) (node (lf 13134568226422340206628) (lf 1144046255204171888) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3211609) (lf 6936804516513626652694) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 6125039693076896153626) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1080958476085461020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 139646433132596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145191) (lf 5460875833932270125068) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 123154362794012) (lf 7305766425083811184672) (lf 13624369291)) (node (lf 1433647) (lf 123151745450012) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1144014369366769718) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 8117450174931155845132) (lf 7583965233) (lf 7583965233))) (node (node (lf 10201768068) (lf 100064484343862) (lf 8560145037491505184828) (lf 10201768068)) (node (lf 31339772698647) (lf 8265069181109560524844) (lf 31339772698647) (lf 31339772698647)) (node (lf 8855446076609906966672) (lf 963882476483821644) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293449) (lf 7674692289463813898254) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 1080981567373705302) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 8486430111093989425198) (lf 1564735) (lf 1564735)) (node (lf 51132995575837) (lf 126452159529044) (lf 51132995575837) (lf 51132995575837)) (node (lf 3506491) (lf 8117396136133673811988) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3441009) (lf 7674638252865355120666) (lf 565253)) (node (lf 12416524455) (lf 113254932578332) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 126452159529012) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 8117234002149041668108) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 819749699107340332) (lf 8117360116132747804708) (lf 1171471)) (node (lf 131403519221903) (lf 8322236444) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920481182758551566) (lf 927843783860142138) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 811091) (lf 6493929531958414721038) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 102263507877946) (lf 8117504245614475083838) (lf 5972893719)) (node (lf 3825655861) (lf 1080958476085837868) (lf 3825655861) (lf 3825655861)) (node (lf 12544200348022960848916) (lf 1035940072803582028) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211543) (lf 5682272796012252938260) (lf 3211543) (lf 3211543))) (node (node (lf 1288063580436119574) (lf 9060712538) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 69823216672815) (lf 95664223240238) (lf 69823216672815) (lf 69823216672815)) (node (lf 17047404750) (lf 123152013983834) (lf 17047404750) (lf 17047404750)) (node (lf 3293511) (lf 8560280123490093989908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598033) (lf 3473789) (lf 8117459189826991996954) (lf 598033)) (node (lf 11611234443) (lf 100063880069148) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 918834387863830582) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 6493974566855176880140) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 8117414160427787976742) (lf 3288473613)) (node (lf 7583703085) (lf 783720899202629676) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 102261293006906) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040507) (lf 7674539167076483022862) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 113256409186309) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 963865983540690990) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 113256409284686) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260709) (lf 7674539170375017906196) (lf 3260709) (lf 3260709))) (node (node (lf 123156108083344) (lf 131950321729636) (lf 123156108083344) (lf 123156108083344)) (node (lf 516129) (lf 100061195714612) (lf 516129) (lf 516129)) (node (lf 15101206689) (lf 1144037459110953056) (lf 15101206689) (lf 15101206689)) (node (lf 3375445) (lf 7305631311597431685142) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384601) (lf 100064484048924) (lf 7674638256163890004000) (lf 1384601)) (node (lf 103915460059277) (lf 1008918473160097820) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688525) (lf 963870382527004726) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735087) (lf 7231916387398939181068) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 8926216244) (lf 8117423173124600873008) (lf 1543675923)) (node (lf 3959857203) (lf 7896026213243641315372) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 1080966173472718906) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1024113) (lf 7674584203072756809742) (lf 1024113) (lf 1024113))) (node (node (lf 33537319477275) (lf 8926298196) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860061) (lf 837765193840148526) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 1080981565829988436) (lf 53332555817037) (lf 53332555817037)) (node (lf 3522863) (lf 6125057704176870785044) (lf 3522863) (lf 3522863))) (node (node (lf 94569275629700) (lf 1144046255204073479) (lf 94569275629700) (lf 94569275629700)) (node (lf 55530505150531) (lf 963882476215304244) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 882783598934523918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7010609507207108591638) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 7010483408616565243930) (lf 1597575)) (node (lf 2751782949) (lf 837765192095219740) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 117656066375732) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145161) (lf 8117206980551277395980) (lf 16175145161) (lf 16175145161))) (node (node (lf 24740957921293) (lf 131948911755269) (lf 8560145022098342395936) (lf 24740957921293)) (node (lf 34637770711055) (lf 8322187292) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9372026953419035902006) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507191877809) (lf 8117540246923703418892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838921751) (lf 1080963973643681797) (lf 8560172059089269456956) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 94564040474668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107603027) (lf 963882478765523020) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 7305766415188206534670) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 117656804884566) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341883) (lf 95663552102446) (lf 8523341883) (lf 8523341883)) (node (lf 15034196172) (lf 1008923970718351446) (lf 15034196172) (lf 15034196172)) (node (lf 3522881) (lf 7969840197942238478356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3424627) (lf 8117396139432208695322) (lf 1613957)) (node (lf 15637749925) (lf 6711312412) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 837769591886659638) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 8117243009348296425484) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723237347941498886) (lf 963864887183458348) (lf 7010609514903689986084) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 1080987063388209180) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448523) (lf 927843786141843514) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 7231799294908138962958) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 112159246417996) (lf 8117504248913009967172) (lf 3825475609)) (node (lf 101717040758936) (lf 1008900882853265452) (lf 101717040758936) (lf 101717040758936)) (node (lf 12618104419557713788998) (lf 963883575726997582) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3391773) (lf 7010438369321756573716) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 123154228609120) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 1144009971320176686) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321745) (lf 1144037459110920282) (lf 6510321745) (lf 6510321745)) (node (lf 3457357) (lf 6936669408524805292054) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 8560280126788628873242) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 102260219002908) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 927841584836886582) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 7231844329804901122060) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 1080959577006932014) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 132503030849709) (lf 9371729710346070769708) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 1144016568389943354) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389369917) (lf 6125039686479826386958) (lf 8389369917) (lf 8389369917))) (node (node (lf 3959660571) (lf 113258019799045) (lf 3959660571) (lf 3959660571)) (node (lf 103366643761306) (lf 1035923578652360750) (lf 103366643761306) (lf 103366643761306)) (node (lf 14564384969) (lf 1144027563506221134) (lf 14564384969) (lf 14564384969)) (node (lf 3227943) (lf 6051252713483388846100) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 139646903238756) (lf 11208532131) (lf 11208532131)) (node (lf 499761) (lf 1144014369366392884) (lf 499761) (lf 499761)) (node (lf 123709622460577) (lf 9372026976508780085344) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490133) (lf 6789140491931134230550) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 112159246352412) (lf 7010591498306157215776) (lf 1138699)) (node (lf 103915728511117) (lf 1144026463994478620) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 100062269751350) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 6936804511016068513804) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 131950321729588) (lf 8117540266714912718896) (lf 10403094675)) (node (lf 29140480991253) (lf 8486322023603420708908) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353743) (lf 7896134317226884448332) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162371) (lf 6789194530728616263694) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 8322187269) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094009373) (lf 837765194913890350) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605909) (lf 6711623764) (lf 68725718605909) (lf 68725718605909)) (node (lf 3473717) (lf 8560027921910960783380) (lf 3473717) (lf 3473717))) (node (node (lf 56628540203047) (lf 139647037456508) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 112158508154932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 846764697520144416) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7231979443291280621590) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 7969876227838769135638) (lf 548869)) (node (lf 88859811120685952352403462) (lf 927836086473162780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 1035941170838618164) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857387475110) (lf 855787289937690684) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10403029131) (lf 117656670355484) (lf 7010609512704666730528) (lf 10403029131)) (node (lf 130304812884109) (lf 113256409186332) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 1008906378800791606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718415) (lf 7969840193544191967244) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801187861) (lf 139646903238708) (lf 8560136028093227171896) (lf 46732801187861)) (node (lf 11363464596172608782372) (lf 837764095402262572) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 123709085556881) (lf 963882476215369804) (lf 123709085556881) (lf 123709085556881)) (node (lf 3514795) (lf 7969786151448175050766) (lf 3514795) (lf 3514795))) (node (node (lf 33537319477269) (lf 139647037456468) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 8855355985369596788782) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555767885) (lf 123152013983828) (lf 53332555767885) (lf 53332555767885)) (node (lf 3522871) (lf 7010555462912068419604) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8117288053041151606810) (lf 1597587)) (node (lf 3825541157) (lf 95663551791132) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 8322236468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 6789068428839538032652) (lf 893003) (lf 893003))) (node (node (lf 112711552835723) (lf 8321728519) (lf 8117504229121800667168) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 1080981565829988380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707800064226900869260) (lf 8265060181606887161914) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367919587536) (lf 6936642382528994508814) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963853893275631750) (lf 918836587491065914) (lf 8117540273311982485564) (lf 963853893275631750)) (node (lf 105015642742935) (lf 1144008871808499756) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133264076869) (lf 1080976068271882316) (lf 51133264076869) (lf 51133264076869)) (node (lf 3178773) (lf 7674728318260832927758) (lf 3178773) (lf 3178773))) (node (node (lf 2214780943) (lf 9060515930) (lf 2214780943) (lf 2214780943)) (node (lf 8523341871) (lf 1144009971320127534) (lf 8523341871) (lf 8523341871)) (node (lf 15101255887) (lf 1144031961552732246) (lf 15101255887) (lf 15101255887)) (node (lf 3260741) (lf 8117423157731438084116) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 3449251) (lf 8117414153830718210074) (lf 1171591)) (node (lf 3154485291) (lf 837769590141796380) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 837769594571014198) (lf 14027399367) (lf 14027399367)) (node (lf 130857723052202) (lf 6936669403027247153164) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 927837190347636870) (lf 94566321848325) (lf 6936768496512700645414) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 1080990361923141660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 1080966172667183162) (lf 14027448463) (lf 14027448463)) (node (lf 7986667575) (lf 5903651735997144842254) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1080976069681348684) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 1080958476891324460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 113258019848270) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408159) (lf 5903651739295679725588) (lf 3408159) (lf 3408159))) (node (node (lf 270353) (lf 1080987064931844192) (lf 270353) (lf 270353)) (node (lf 139650796044470) (lf 95665833934894) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510223393) (lf 1080990361923141722) (lf 6510223393) (lf 6510223393)) (node (lf 3457359) (lf 8117261029244364079126) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 3539327) (lf 8117306070738196004896) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1035930175722176540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 100061598613558) (lf 13893214411) (lf 13893214411)) (node (lf 8523751535) (lf 6493992581253686394892) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 1144009971319816199) (lf 7231970450385677025328) (lf 10805715085)) (node (lf 797232803100295312) (lf 963864884029063212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192781) (lf 9371954898024021098554) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114710206) (lf 7231844330904412749838) (lf 17114710206) (lf 17114710206))) (node (node (lf 10403070090) (lf 117656670355540) (lf 10403070090) (lf 10403070090)) (node (lf 4094124061) (lf 819750795733286958) (lf 4094124061) (lf 4094124061)) (node (lf 12765696388745191374922) (lf 1035941172315209806) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3391789) (lf 7010483405318030360596) (lf 3391789) (lf 3391789))) (node (node (lf 55528894341157) (lf 126452897906790) (lf 55528894341157) (lf 55528894341157)) (node (lf 401441) (lf 1008908577555300404) (lf 401441) (lf 401441)) (node (lf 811043) (lf 1080990362728530022) (lf 811043) (lf 811043)) (node (lf 3490135) (lf 7674638250666331865110) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 8560226081394077073430) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1008900880973791260) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630151028807) (lf 123151745450036) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282128667113555558440) (lf 972880880249536572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 9060433948) (lf 8117414157129253093408) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1144027563506122780) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1035927976699265078) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 8117423153333391573004) (lf 7584161873) (lf 7584161873))) (node (node (lf 83572884127876) (lf 927841587856785462) (lf 8117540271112959230008) (lf 83572884127876)) (node (lf 1499191) (lf 918828888023990316) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966728) (lf 1080976068271833164) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211529) (lf 8117396132835138928654) (lf 3211529) (lf 3211529))) (node (node (lf 51131384602653) (lf 117656670470230) (lf 51131384602653) (lf 51131384602653)) (node (lf 12685099180) (lf 7896134300734210031662) (lf 12685099180) (lf 12685099180)) (node (lf 53332555702301) (lf 1144037459110920276) (lf 53332555702301) (lf 53332555702301)) (node (lf 3391803) (lf 6936804515414115024916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3506539) (lf 8117315074638915878938) (lf 106501)) (node (lf 7046897705) (lf 95665833492508) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1144037459110920244) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7305577262904345001996) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 139647037456412) (lf 6789149506826970382372) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 6711623708) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 9371864826031473524794) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085497268139327664) (lf 8117234003248553295886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 102263507681338) (lf 8117450202418946539582) (lf 1677910037)) (node (lf 855785096552431766) (lf 963864886579478572) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429731908) (lf 9371954907919625748556) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293461) (lf 8117504219226196017166) (lf 3293461) (lf 3293461))) (node (node (lf 4228079639) (lf 131950455947354) (lf 4228079639) (lf 4228079639)) (node (lf 4228341807) (lf 8855401021365870575662) (lf 4228341807) (lf 4228341807)) (node (lf 15034138830) (lf 1080981566635507798) (lf 15034138830) (lf 15034138830)) (node (lf 3211591) (lf 8117504222524730900500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 3391869) (lf 8117423161029972967450) (lf 204807)) (node (lf 11745468587) (lf 1008906378532012060) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 918834385582129206) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 8117261023746805940236) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 819750798618968110) (lf 8117396146029278461990) (lf 3288473615)) (node (lf 3288719401) (lf 139646433460252) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 8855401027962940342330) (lf 13893197967) (lf 13893197967)) (node (lf 15638143161) (lf 7010456380421731205134) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563877013) (lf 1144026464598868044) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 918829986595897390) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348821) (lf 8855401038958056620110) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522847) (lf 6936669407425293664276) (lf 3522847) (lf 3522847))) (node (node (lf 123156108083344) (lf 1144037459715145824) (lf 123156108083344) (lf 123156108083344)) (node (lf 516153) (lf 9372026949020989390894) (lf 516153) (lf 516153)) (node (lf 15101304993) (lf 1144046255204073562) (lf 15101304993) (lf 15101304993)) (node (lf 3244369) (lf 6936696430122569564182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 95666437472284) (lf 6789194540624220913696) (lf 1253521)) (node (lf 103915728511147) (lf 927853678659469340) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893197963) (lf 1144014369366638646) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 6789149493632830849036) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 112159112134708) (lf 8117414165925346115632) (lf 14027071633)) (node (lf 1080961229026295952) (lf 6863008545114027376684) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901283135817486237712) (lf 8855473085556978401338) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040497) (lf 8117288046444081840142) (lf 1040497) (lf 1040497))) (node (node (lf 102264984453258) (lf 123154228576340) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 9371765740242601426990) (lf 68723570860085) (lf 68723570860085)) (node (lf 12765696388194831515674) (lf 117653784674388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408175) (lf 7969714097152671875092) (lf 3408175) (lf 3408175))) (node (node (lf 774711505958748292) (lf 131949717749767) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624713411) (lf 1144016568389681204) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 846753702403866636) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227993) (lf 7010591492808599076886) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 6493974574551758274586) (lf 1597573)) (node (lf 8486322024707362447494) (lf 94566321848348) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217785703672605851654) (lf 117653784674356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 5903597691702104670220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 126450682527749) (lf 7674701306558673305632) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 6711574556) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 8855473083357955145782) (lf 121510062301325) (lf 121510062301325)) (node (lf 111225344864161882050265136) (lf 8117459182130410602508) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1237015) (lf 1008906381015384118) (lf 7305793462074738245692) (lf 1237015)) (node (lf 34638307581975) (lf 927836087949836332) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906933904) (lf 8265105227498765598796) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3326217) (lf 8117414147233648443406) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569869) (lf 117656066375685) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341815) (lf 8855364992568851546158) (lf 4228341815) (lf 4228341815)) (node (lf 68725718556701) (lf 131949717749844) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522875) (lf 7010609506107596963860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3482023) (lf 8117360110635189665818) (lf 1155205)) (node (lf 15637749927) (lf 5637570588) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 131949717749812) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8559955859918876213260) (lf 614443) (lf 614443))) (node (node (lf 5301739535) (lf 837764097616855084) (lf 6936804524210208047140) (lf 5301739535)) (node (lf 105015105904807) (lf 139646433181724) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920481182758518798) (lf 8265069188806141919290) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 811059) (lf 6789077437138304417806) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 102263642095674) (lf 8117540274411494113342) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 94566322225196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12544200349672429617172) (lf 1080976069077368908) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 1288063580436119566) (lf 139646433181701) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8523341879) (lf 1035923578652672046) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1035951066443415642) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 5903651740395191353366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335897) (lf 3506557) (lf 8117504225823265783834) (lf 335897)) (node (lf 12550791339) (lf 1144014369366392860) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 9371864823832450269238) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 6789122472035066576908) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 1008901983103090734) (lf 8560136018197622521894) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 783720899873718316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040714383) (lf 1035930175722438714) (lf 16040714383) (lf 16040714383)) (node (lf 1007707) (lf 7969687072256372719630) (lf 1007707) (lf 1007707))) (node (node (lf 7969822190145161576596) (lf 113258623959118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466222637226) (lf 95663551840302) (lf 104466222637226) (lf 104466222637226)) (node (lf 12691792317210438467608) (lf 1035941170838716494) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3309861) (lf 7969687075554907602964) (lf 3309861) (lf 3309861))) (node (node (lf 123156108083344) (lf 8322318341) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094107681) (lf 100061598367796) (lf 4094107681) (lf 4094107681)) (node (lf 123709890961617) (lf 8855473106447699329120) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391829) (lf 7674566193072293806102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1646745) (lf 100064618266652) (lf 8117360113933724549152) (lf 1646745)) (node (lf 103915728511141) (lf 112156897542172) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 8855401025763917086774) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 7674638245168773726220) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 123154228576308) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 3959873587) (lf 819749696221659180) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573325) (lf 9372026955618059157562) (lf 123709085573325) (lf 123709085573325)) (node (lf 1024097) (lf 6789149494732342476814) (lf 1024097) (lf 1024097))) (node (node (lf 51129505521691) (lf 131948912214021) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094074925) (lf 7896044228741662457902) (lf 4094074925) (lf 4094074925)) (node (lf 68725987057755) (lf 117656066375764) (lf 68725987057755) (lf 68725987057755)) (node (lf 3309873) (lf 7010501419716539875348) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 1144046255808168048) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 112156226453556) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 846758100450377748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359067) (lf 7674692293861860409366) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 7231844337501482516506) (lf 1204363)) (node (lf 3288670247) (lf 918829986595848220) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 1144031961552699444) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145129) (lf 5682263784414951669772) (lf 16175145129) (lf 16175145129))) (node (node (lf 42333143965709) (lf 131950321729564) (lf 7969876233336327274528) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 139646433132572) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886822541) (lf 1144014369366966326) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 5534689832924518449166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84023517546404981246148614) (lf 1080963973643681799) (lf 8117459208518689669180) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 1008900880974118956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5704933443) (lf 9371909871923351961676) (lf 5704933443) (lf 5704933443)) (node (lf 3260685) (lf 7674701296663068655630) (lf 3260685) (lf 3260685))) (node (node (lf 85837127663781805736230924) (lf 1144031962022789206) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 1008901980485746734) (lf 4228309039) (lf 4228309039)) (node (lf 1835229) (lf 117654455795798) (lf 1835229) (lf 1835229)) (node (lf 3547567) (lf 8117414150532183326740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3473779) (lf 7010609509406131847194) (lf 122887)) (node (lf 12416589993) (lf 126450682724380) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 837769592289312822) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 5903651734897633214476) (lf 1941675) (lf 1941675))) (node (node (lf 783705509597364358) (lf 94566926204972) (lf 8117414159328276348964) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 123153624596508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 963872580610719802) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800663) (lf 7305586271203111387150) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 112159246467148) (lf 8117540277710028996676) (lf 5972959257)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 113255738146894) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3440925) (lf 7231799298206673846292) (lf 3440925) (lf 3440925))) (node (node (lf 2214830105) (lf 1035951068523839584) (lf 2214830105) (lf 2214830105)) (node (lf 140200551866543) (lf 1008901980754280494) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321697) (lf 126450683117658) (lf 6510321697) (lf 6510321697)) (node (lf 3490125) (lf 7010456384819777716246) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1106053) (lf 3408255) (lf 6789140497428692369440) (lf 1106053)) (node (lf 6862972516324592599178) (lf 963872580610506780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 927841585507975222) (lf 6107537483) (lf 6107537483)) (node (lf 16175177901) (lf 7305631306099873546252) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 1080959577141149742) (lf 7010591507102250238000) (lf 9731956877)) (node (lf 132503030849705) (lf 819749693805723692) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843434573) (lf 1008908577824047162) (lf 62127843434573) (lf 62127843434573)) (node (lf 14020088513050138345532) (lf 6493974567954688507918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107144219) (lf 113258624155726) (lf 6107144219) (lf 6107144219)) (node (lf 104466155389082) (lf 95665833541678) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384921) (lf 8855446074954330406990) (lf 14564384921) (lf 14564384921)) (node (lf 3260711) (lf 6125039689778361270292) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 139647037456484) (lf 11476983971) (lf 11476983971)) (node (lf 499745) (lf 918836583665713204) (lf 499745) (lf 499745)) (node (lf 1013430876934635680) (lf 1144037459111149664) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359063) (lf 6494001593950499291158) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 113254932381701) (lf 7231952427191074488352) (lf 1006739467)) (node (lf 130304812916909) (lf 113255335444508) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 1035927976699183158) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 8117396131735627300876) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 8321925125) (lf 8560280138883256778800) (lf 10403111059)) (node (lf 33538930286629) (lf 8855256905078282829868) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595473) (lf 927853679464792140) (lf 132505178595473) (lf 132505178595473)) (node (lf 3195139) (lf 6936768483318561112078) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 8926494804) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 8855274920576303972398) (lf 8389107757) (lf 8389107757)) (node (lf 51133398294557) (lf 126450683035732) (lf 51133398294557) (lf 51133398294557)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 94561490010140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 1144026463994478644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 846766896543399972) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7674701301061115166742) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 8117450180428713984022) (lf 90119)) (node (lf 127005338443943) (lf 94563637493788) (lf 127005338443943) (lf 127005338443943)) (node (lf 112163609419908) (lf 113258019799092) (lf 112163609419908) (lf 112163609419908)) (node (lf 1908841) (lf 882808887701962812) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 117656804573212) (lf 7231970441589584003104) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1035941170838618140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301387) (lf 8855446061760190873654) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 8117414146134136815628) (lf 17114718383) (lf 17114718383))) (node (node (lf 83417800140907063963435012) (lf 139647037456436) (lf 8117423177522647384120) (lf 83417800140907063963435012)) (node (lf 11363464596172608782356) (lf 8855274919476792344620) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 132505178579089) (lf 112156226519116) (lf 132505178579089) (lf 132505178579089)) (node (lf 3547567) (lf 8117360104038119899150) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521685) (lf 117653784674309) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570745373) (lf 918829989817319470) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725987057749) (lf 1035951066443415636) (lf 68725987057749) (lf 68725987057749)) (node (lf 3277113) (lf 7674638249566820237332) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3359083) (lf 6936714446720102334490) (lf 1597603)) (node (lf 7046766629) (lf 1008901980485435420) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 139646433181748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 6936642381429482881036) (lf 892971) (lf 892971))) (node (node (lf 112711552868493) (lf 9060712476) (lf 8560226086891635212320) (lf 112711552868493)) (node (lf 97318524510375) (lf 117656066375708) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 918836585276473402) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085498367919587504) (lf 7010429358823966933006) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963870386017198214) (lf 102263507550266) (lf 8560262131081817030716) (lf 963870386017198214)) (node (lf 104465954168998) (lf 963864884297777196) (lf 104465954168998) (lf 104465954168998)) (node (lf 51133264076821) (lf 112158508269644) (lf 51133264076821) (lf 51133264076821)) (node (lf 3195157) (lf 7969876223440722624526) (lf 3195157) (lf 3195157))) (node (node (lf 4228128791) (lf 126450683035653) (lf 4228128791) (lf 4228128791)) (node (lf 1040447) (lf 963865983809404974) (lf 1040447) (lf 1040447)) (node (lf 17114603735) (lf 8855446079352376918102) (lf 17114603735) (lf 17114603735)) (node (lf 3293509) (lf 8560145015501272629268) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 3187075) (lf 7305766421785276301338) (lf 1237127)) (node (lf 3959791659) (lf 927841584031383580) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 9371783759039157452854) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 7010456379322219577356) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 94566926483500) (lf 8117360117232259432486) (lf 1187857)) (node (lf 8781505959233624260750) (lf 126452159528988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 102262903570490) (lf 131405666967695) (lf 131405666967695)) (node (lf 1908953) (lf 6493947546356924235790) (lf 1908953) (lf 1908953))) (node (node (lf 14563877015) (lf 112158508154885) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 9372026947921477763116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14430036119) (lf 1144027563506171982) (lf 14430036119) (lf 14430036119)) (node (lf 3440927) (lf 6125012668180596998164) (lf 3440927) (lf 3440927))) (node (node (lf 794657) (lf 123154228805728) (lf 794657) (lf 794657)) (node (lf 139650796044462) (lf 1144009971320258606) (lf 139650796044462) (lf 139650796044462)) (node (lf 12986944727638820388896) (lf 126452159529050) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490127) (lf 6125039690877872898070) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253509) (lf 3244417) (lf 6789149504627947126816) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1080966172666970140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1008906378532257846) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 6936714439023520940044) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 100064484048948) (lf 7305757426680649449520) (lf 11879456909)) (node (lf 1080961229026328744) (lf 1080958476085526572) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192721) (lf 1035930175722520634) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523849841) (lf 7305631307199385174030) (lf 8523849841) (lf 8523849841))) (node (node (lf 12483518610) (lf 6040485893) (lf 12483518610) (lf 12483518610)) (node (lf 8389107771) (lf 819750796404375598) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191374874) (lf 1080977168588996686) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3440941) (lf 7231844334202947633172) (lf 3440941) (lf 3440941))) (node (node (lf 88253503491431971867082756) (lf 1144040758115811430) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806195463340117327904) (lf 102261292744756) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 57731139018789) (lf 9372026979807314968678) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539287) (lf 8117360108436166410262) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 8117540252421261557782) (lf 1138821)) (node (lf 6715398561535624495238) (lf 94564711235612) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834057990211) (lf 131948912214068) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282160193960348811304) (lf 990895278759051324) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624270987) (lf 123151744991237) (lf 8560136014899087638560) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 117653516222492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1080963973644058678) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161841) (lf 8560145011103226118156) (lf 7584161841) (lf 7584161841))) (node (node (lf 83572884127876) (lf 100064484294710) (lf 7231979464182001549372) (lf 83572884127876)) (node (lf 34638441930791) (lf 8265060173910305767468) (lf 34638441930791) (lf 34638441930791)) (node (lf 8265082710607389065360) (lf 112158508220492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227913) (lf 7010609502809062080526) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1035945571099918422) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685099180) (lf 927837186790375470) (lf 12685099180) (lf 12685099180)) (node (lf 68725987057693) (lf 8322318420) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440955) (lf 7231952420594004721684) (lf 3440955) (lf 3440955)))) (node (node (node (lf 172037) (lf 3539307) (lf 6936768489915630878746) (lf 172037)) (node (lf 11342766245) (lf 1144009971319816220) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 8322318388) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7674512144379207122956) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 783720902088310828) (lf 7010510435711887654948) (lf 918828891447050372)) (node (lf 105015240155279) (lf 126450683035676) (lf 105015240155279) (lf 105015240155279)) (node (lf 61028331806735) (lf 927843783457488954) (lf 61028331806735) (lf 61028331806735)) (node (lf 974931) (lf 5682272792713718054926) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 1080966174076698682) (lf 8117459209618201296958) (lf 2214797335)) (node (lf 104465886920854) (lf 1008900880974168108) (lf 104465886920854) (lf 104465886920854)) (node (lf 12544200349672429731860) (lf 1144026463994675276) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326229) (lf 8117540248023215046670) (lf 3326229) (lf 3326229))) (node (node (lf 4228079631) (lf 8322236421) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 963865986091106350) (lf 8523341883) (lf 8523341883)) (node (lf 17047486678) (lf 9372026971011221946454) (lf 17047486678) (lf 17047486678)) (node (lf 3227975) (lf 8560226080294565445652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204805) (lf 3416479) (lf 7969876230037792391194) (lf 204805)) (node (lf 11611234467) (lf 1035927976698888220) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 8265060179407863906358) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 6051252709085342334988) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 918829990421299246) (lf 8560118003799113007142) (lf 5435957263)) (node (lf 3288719377) (lf 6715398563727063498796) (lf 3288719377) (lf 3288719377)) (node (lf 16040714439) (lf 963872583160873018) (lf 16040714439) (lf 16040714439)) (node (lf 15571026104) (lf 7231817309306648477710) (lf 15571026104) (lf 15571026104))) (node (node (lf 12416458905) (lf 113258623828046) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 927837185984856110) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603545) (lf 963883578277150798) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178789) (lf 7010456383720266088468) (lf 3178789) (lf 3178789))) (node (node (lf 15033704600) (lf 126450683117573) (lf 15033704600) (lf 15033704600)) (node (lf 4228259873) (lf 1144009971320455214) (lf 4228259873) (lf 4228259873)) (node (lf 15101272273) (lf 139646433460314) (lf 15101272273) (lf 15101272273)) (node (lf 3260753) (lf 7010483406417541988374) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 8925904924) (lf 6936768493214165762080) (lf 1384593)) (node (lf 97318390292621) (lf 112155823800348) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 963870381855916086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927727) (lf 8117315066942334484492) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 113258623778868) (lf 8560136023695180660784) (lf 14027202705)) (node (lf 1080961228892078224) (lf 7527091331768779194412) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298487312) (lf 1035930177198932026) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1040481) (lf 6493992582353198022670) (lf 1040481) (lf 1040481))) (node (node (lf 18143888236565) (lf 123154362794068) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064438813) (lf 7527109347266800336942) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1008923970718318676) (lf 1810525) (lf 1810525)) (node (lf 3440943) (lf 8117288049742616723476) (lf 3440943) (lf 3440943))) (node (node (lf 92370051022980) (lf 131950456045680) (lf 92370051022980) (lf 92370051022980)) (node (lf 13624729795) (lf 927853678659469364) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 792711606386950158) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3277145) (lf 7969822184643240591382) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 6789122479731647971354) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1144008871808172060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 117654455762996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 7010402336126691033100) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 126452763508764) (lf 7969849211738563002400) (lf 1155085)) (node (lf 26941189316623) (lf 126450682986524) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1035927978175676470) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074449) (lf 8117504218126684389388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838675991) (lf 1008906381149601846) (lf 7969876248729490063420) (lf 5838675991)) (node (lf 93696104730989123407855654) (lf 8855364991469339918380) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8855446076609772716176) (lf 963882477154910284) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178765) (lf 8560136005003482988558) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 117656670666838) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 927837189072076846) (lf 4228341807) (lf 4228341807)) (node (lf 68725718491165) (lf 1144046255204073556) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 7231970434992514236436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3359091) (lf 8560081968405024210970) (lf 1220741)) (node (lf 11879653541) (lf 6040223772) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1144046255204073524) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 5903633720499123699724) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5301723147) (lf 918828890909671468) (lf 7305739405685070168100) (lf 5301723147)) (node (lf 105015105904783) (lf 123152013983772) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920480632667160590) (lf 8486430117691059191866) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 679987) (lf 6936651389728249266190) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 1144016568860000314) (lf 7674737355146901635140) (lf 3825410069)) (node (lf 12416639145) (lf 1008900881242652716) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 9372026965513663807564) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231))) (node (node (lf 1288063580436086798) (lf 139646903238746) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8523341871) (lf 1080959575597465646) (lf 8523341871) (lf 8523341871)) (node (lf 53332555800657) (lf 1080987063388209242) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375437) (lf 6493947550754970746902) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598041) (lf 3539325) (lf 8560226083593100328986) (lf 598041)) (node (lf 11745452171) (lf 918836583665713180) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 927841584434233398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 6936696424625011425292) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 95666437914670) (lf 7231979452087373643814) (lf 3288604689)) (node (lf 97318524526761) (lf 8855220876281263800364) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 1080966172667232314) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007675) (lf 8117261024846317568014) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 1080977169192976462) (lf 1269787) (lf 1269787)) (node (lf 104466222637210) (lf 1008901980485484590) (lf 104466222637210) (lf 104466222637210)) (node (lf 12691792317210304249880) (lf 1080977167783510094) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 8117261028144852451348) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 8926494820) (lf 2617548835) (lf 2617548835)) (node (lf 499769) (lf 100062269456436) (lf 499769) (lf 499769)) (node (lf 123709890961569) (lf 1035951067919859808) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424597) (lf 7969714098252183502870) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646761) (lf 102263507337244) (lf 8560081971703559094304) (lf 1646761)) (node (lf 97318390243469) (lf 1080976068271767580) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 963870384137617462) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 8117360102938608271372) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812127763) (lf 123154362794036) (lf 8117450194722365145136) (lf 1812127763)) (node (lf 3691405347) (lf 8264961094718503436332) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595533) (lf 1144016568390221882) (lf 132505178595533) (lf 132505178595533)) (node (lf 925793) (lf 7305658328797149446158) (lf 925793) (lf 925793))) (node (node (lf 15944730714125) (lf 131950321729620) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 837765194242801710) (lf 4094074909) (lf 4094074909)) (node (lf 53332555816989) (lf 1144031961552699476) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375413) (lf 7231862348601457147924) (lf 3375413) (lf 3375413))) (node (node (lf 25841275035683) (lf 139646433460229) (lf 25841275035683) (lf 25841275035683)) (node (lf 55531042086981) (lf 112156897542196) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 846759199962005526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 8117414151631694954518) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 7305631313796454940698) (lf 1335435)) (node (lf 3825541159) (lf 927837185984806940) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 123151745499188) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 5903624713299868942348) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42334217805837) (lf 131950455947292) (lf 8117450185926272122912) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 117653784674332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 7600977394952135344186) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856689) (lf 5682263785514463297550) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118207768879251) (lf 100063880069125) (lf 8560181066288524214332) (lf 118207768879251)) (node (lf 105015777091751) (lf 94564711563308) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 1008918473160212556) (lf 5704933395) (lf 5704933395)) (node (lf 3326221) (lf 7969849201842958352398) (lf 3326221) (lf 3326221))) (node (node (lf 2214813719) (lf 123154228576346) (lf 2214813719) (lf 2214813719)) (node (lf 516151) (lf 95664223191086) (lf 516151) (lf 516151)) (node (lf 15034196172) (lf 1035945568885227606) (lf 15034196172) (lf 15034196172)) (node (lf 3178821) (lf 8560136008302017871892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3506547) (lf 7305757414586021543962) (lf 188423)) (node (lf 15637815465) (lf 131948911951900) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 8264979114614571089974) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 6125012663782550487052) (lf 1958091) (lf 1958091))) (node (node (lf 927820697673220230) (lf 1008900883457245228) (lf 7231979450987862016036) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 1144037459110920220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 102260621869114) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 7674521152677973508110) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1008918475777507404) (lf 8117504250012521594950) (lf 5973155865)) (node (lf 34638576115755) (lf 1035922479141126188) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104419007622332438) (lf 1008919572671791182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490077) (lf 7674521155976508391444) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 1035951068658057312) (lf 2214830097) (lf 2214830097)) (node (lf 140200551833775) (lf 8855446057362144362542) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510288977) (lf 131948912345178) (lf 6510288977) (lf 6510288977)) (node (lf 3359055) (lf 7231817313704694988822) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187975) (lf 3441023) (lf 6936714450018637217824) (lf 1187975)) (node (lf 1417261) (lf 102260621656092) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 8855364996966898057270) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 95665833492485) (lf 7969822198936891752496) (lf 10805715087)) (node (lf 132503030849681) (lf 837764092583641132) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434569) (lf 8486511182484352008250) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089087) (lf 6789122473134578204686) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 113258758373454) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 1144009971319865390) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1008919574550937678) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 6493974571253223391252) (lf 3309863) (lf 3309863))) (node (node (lf 93469629776035) (lf 1080990363332509798) (lf 93469629776035) (lf 93469629776035)) (node (lf 3825606689) (lf 102260219002932) (lf 3825606689) (lf 3825606689)) (node (lf 827491) (lf 126452159529060) (lf 827491) (lf 827491)) (node (lf 3408215) (lf 8117315072439892623382) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1812045835) (lf 113258757996572) (lf 7969822190140798730272) (lf 1812045835)) (node (lf 130304007577741) (lf 963883575726948380) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1080963973643976758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 7010609501709550452748) (lf 17114718439) (lf 17114718439))) (node (node (lf 84672462880915) (lf 8926494772) (lf 7231970454783723536440) (lf 84672462880915)) (node (lf 33538930286613) (lf 819749698503360556) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085556937) (lf 8855365009061525962828) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326211) (lf 7010555459613533536270) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069837) (lf 9060712532) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 837765196524503086) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605901) (lf 131948912263252) (lf 68725718605901) (lf 68725718605901)) (node (lf 3408183) (lf 6936723450620822208532) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 819749693805658140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943860034904068) (lf 113255335444532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 846767996055027750) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 7969849206241004863510) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548871) (lf 3391845) (lf 8117459187627968741398) (lf 548871)) (node (lf 127005338427555) (lf 963864884028997660) (lf 127005338427555) (lf 127005338427555)) (node (lf 1630279) (lf 117653516222516) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 891816086956720188) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 6040027141) (lf 7674692299359418548256) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1080977167783411740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1008906380411404342) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040714415) (lf 8560136003903971360780) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 918834388467810358) (lf 7969876246530466807864) (lf 83418980732527781374738436)) (node (lf 11363446580124630417428) (lf 837764097012875308) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132506252353737) (lf 1008918473160163404) (lf 132506252353737) (lf 132506252353737)) (node (lf 3383707) (lf 6936804512115580141582) (lf 3383707) (lf 3383707))) (node (node (lf 33537319477261) (lf 117656670388310) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685099180) (lf 9371864819434403758126) (lf 12685099180) (lf 12685099180)) (node (lf 53332555767837) (lf 1080987063388209236) (lf 53332555767837) (lf 53332555767837)) (node (lf 3309881) (lf 8117360107336654782484) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 8117306067439661121562) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 1035923578652311580) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 1080987063388209204) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909411) (lf 7010429357724455305228) (lf 909411) (lf 909411))) (node (node (lf 774698310208405636) (lf 139646432673797) (lf 8117540257918819696672) (lf 774698310208405636)) (node (lf 105015240155307) (lf 1144031961552699420) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898083468) (lf 8855355991966666555450) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919390896) (lf 7231790287708884205582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963870385950048390) (lf 102263507599418) (lf 8560280145480326545468) (lf 963870385950048390)) (node (lf 104465954168982) (lf 963864884968865836) (lf 104465954168982) (lf 104465954168982)) (node (lf 48933972254741) (lf 1144026463994593356) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 8117450176030667472910) (lf 3227925) (lf 3227925))) (node (node (lf 4228128783) (lf 126452897726554) (lf 4228128783) (lf 4228128783)) (node (lf 34638576148527) (lf 8265105211006091182126) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603727) (lf 1008923972597448790) (lf 17114603727) (lf 17114603727)) (node (lf 3342661) (lf 8117450179329202356244) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3219847) (lf 7674701303260138422298) (lf 1368199)) (node (lf 3154468899) (lf 963870381587218460) (lf 3154468899) (lf 3154468899)) (node (lf 15638012103) (lf 7600977392753112088630) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 7674539165976971395084) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 1144008872278605868) (lf 7010591501604692099110) (lf 1140973581)) (node (lf 1450033) (lf 131949717749788) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 963872580879171642) (lf 13893198023) (lf 13893198023)) (node (lf 1908921) (lf 6789095451536813932558) (lf 1908921) (lf 1908921))) (node (node (lf 10805780629) (lf 112159112527948) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 1144008871808827436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 118761685827734) (lf 963883575995449422) (lf 118761685827734) (lf 118761685827734)) (node (lf 3473695) (lf 6493947549655459119124) (lf 3473695) (lf 3473695))) (node (node (lf 6509830173) (lf 123154363023456) (lf 6509830173) (lf 6509830173)) (node (lf 139650796011694) (lf 8855473078959908634670) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101305049) (lf 1144040757645852762) (lf 15101305049) (lf 15101305049)) (node (lf 3178833) (lf 6493974572352735019030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384581) (lf 9060712453) (lf 7010510433512864399392) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 102262903357468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1080963973643927606) (lf 13758980235) (lf 13758980235)) (node (lf 7584210991) (lf 7010501415318493364236) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 102263507337268) (lf 7674692308155511570480) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 94566321913900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461298487368) (lf 102262903701562) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1040509) (lf 7674566188674247294990) (lf 1040509) (lf 1040509))) (node (node (lf 12483518602) (lf 8926216276) (lf 12483518602) (lf 12483518602)) (node (lf 33539064504365) (lf 8855256906177794457646) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696388745191309338) (lf 9372026966613175435342) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3457325) (lf 7305631310497920057364) (lf 3457325) (lf 3457325))) (node (node (lf 88255274378863047984037892) (lf 131949717749765) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1080966172666970164) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 1144040757646032998) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3178841) (lf 8560081966206000955414) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 6051252716781923729434) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1035922479140667420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 8322187316) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 1044938474623098940) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476885643) (lf 123154228576284) (lf 7231979448788838760480) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 6040485916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 100063880446006) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 7305793435686459179020) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10000416900) (lf 963870384875814966) (lf 8117423179721670639676) (lf 10000416900)) (node (lf 34638441930775) (lf 9371864818334892130348) (lf 34638441930775) (lf 34638441930775)) (node (lf 8855378520966094717072) (lf 1144026463994544204) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3260681) (lf 7231970431693979353102) (lf 3260681) (lf 3260681))) (node (node (lf 51129237020685) (lf 1080981567239487574) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548460) (lf 8265069182209072152622) (lf 1548460) (lf 1548460)) (node (lf 68725718556749) (lf 139646433263700) (lf 68725718556749) (lf 68725718556749)) (node (lf 3473723) (lf 7969822183543728963604) (lf 3473723) (lf 3473723)))) (node (node (node (lf 303109) (lf 3285391) (lf 7010555466210603302938) (lf 303109)) (node (lf 11879653543) (lf 102258474123292) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 139646433263668) (lf 5436416071) (lf 5436416071)) (node (lf 811083) (lf 7969660049559096819724) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 94566925893676) (lf 6936768495413189017636) (lf 918828891648401540)) (node (lf 131404458762415) (lf 131948912263196) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920481182758551622) (lf 7896134307331279798330) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974899) (lf 5903633721598635327502) (lf 974899) (lf 974899))) (node (node (lf 3825410071) (lf 102262903357445) (lf 8560181067388035842110) (lf 3825410071)) (node (lf 1515577) (lf 94564711612460) (lf 1515577) (lf 1515577)) (node (lf 12544182333624451366932) (lf 8855473095452583051340) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162391) (lf 8560280120191559106574) (lf 3162391) (lf 3162391))) (node (node (lf 4228046863) (lf 8926494810) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 1008901980485795886) (lf 4228309039) (lf 4228309039)) (node (lf 17047486670) (lf 1144031961553010774) (lf 17047486670) (lf 17047486670)) (node (lf 3260743) (lf 8117540251321749930004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335889) (lf 3441021) (lf 8117450182627737239578) (lf 335889)) (node (lf 12550774955) (lf 1080963973643681820) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 918834386253217846) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 6125039685380314759180) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 95666437783598) (lf 7231970444888118886438) (lf 2214731789)) (node (lf 7583703087) (lf 783720898799976492) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1008908577555562554) (lf 13893165199) (lf 13893165199)) (node (lf 1024123) (lf 7305604285601620901902) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 113258758094926) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 95663149187118) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 1008919572671840334) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195173) (lf 7231817312605183361044) (lf 3195173) (lf 3195173))) (node (node (lf 15033704592) (lf 131948912345093) (lf 15033704592) (lf 15033704592)) (node (lf 516145) (lf 918834384642424884) (lf 516145) (lf 516145)) (node (lf 15101272225) (lf 123153624629344) (lf 15101272225) (lf 15101272225)) (node (lf 3342673) (lf 7231844335302459260950) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 9060122652) (lf 7010555469509138186272) (lf 1646737)) (node (lf 95119232770189) (lf 112156226453532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 6936768482219049484300) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 117656670355508) (lf 7969849220534656024624) (lf 1204243)) (node (lf 3691421747) (lf 7600878308063751618604) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 9371981919621785370682) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389533793) (lf 6936714440123032567822) (lf 8389533793) (lf 8389533793))) (node (node (lf 18143888236557) (lf 6711574533) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860077) (lf 7600896323561772761134) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555817045) (lf 1035945568885194836) (lf 53332555817045) (lf 53332555817045)) (node (lf 3457327) (lf 8560009907512451268628) (lf 3457327) (lf 3457327))) (node (node (lf 94569074278532) (lf 1144046255673950320) (lf 94569074278532) (lf 94569074278532)) (node (lf 1613893) (lf 112155823800372) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 846754801915494414) (lf 1892455) (lf 1892455)) (node (lf 3293529) (lf 8117396137233185439766) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204359) (lf 3506535) (lf 6936696432321592819738) (lf 1204359)) (node (lf 1384489) (lf 819750793317302300) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 1035945568885194804) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257833) (lf 7674485122781442850828) (lf 15638257833) (lf 15638257833))) (node (node (lf 42333143932939) (lf 126452897726492) (lf 8117423164328507850784) (lf 42333143932939)) (node (lf 34637904994319) (lf 131948912214044) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1080963974449463350) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192074417) (lf 8560226075896518934540) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838659603) (lf 100064484425782) (lf 8117450201319434911804) (lf 5838659603)) (node (lf 93696104730989123407855638) (lf 927836089560449068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 8486466156383682871372) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 7231979438893234110478) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280076) (lf 117656066375687) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 963865983540953134) (lf 516155) (lf 516155)) (node (lf 15034196172) (lf 139646433460308) (lf 15034196172) (lf 15034196172)) (node (lf 3375425) (lf 7305757411287486660628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1351813) (lf 3391859) (lf 6936804518712649908250) (lf 1351813)) (node (lf 12416524453) (lf 123151745187868) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 139646433460276) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 7010438364923710062604) (lf 1958125) (lf 1958125))) (node (node (lf 5301985295) (lf 94566926155820) (lf 8117396144929766834212) (lf 5301985295)) (node (lf 105015105872015) (lf 1035951066443415580) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 8855364999165921312826) (lf 114912858300615) (lf 114912858300615)) (node (lf 13651140118577370775602) (lf 7010438366023221690382) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5972893717) (lf 112155823800325) (lf 8117459212916736180292) (lf 5972893717)) (node (lf 12416639129) (lf 8855446056262632734764) (lf 12416639129) (lf 12416639129)) (node (lf 48934106488855) (lf 1144026463994871884) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 6936651393026784149524) (lf 3375389) (lf 3375389))) (node (node (lf 1288063580033433614) (lf 139647037456474) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 105015911309487) (lf 95665833852974) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321753) (lf 123153624596570) (lf 6510321753) (lf 6510321753)) (node (lf 3440973) (lf 6789095455934860443670) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598057) (lf 3359103) (lf 8117540254620284813338) (lf 598057)) (node (lf 12550758563) (lf 927843783054671900) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 7896134305132256542774) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 7010483400919983849484) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 1035923580867362862) (lf 8117423167627042734118) (lf 5436088337)) (node (lf 97318524526737) (lf 783720901484331052) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 102262903619642) (lf 1712209) (lf 1712209)) (node (lf 8389501021) (lf 6051252710184853962766) (lf 8389501021) (lf 8389501021))) (node (node (lf 1946378251) (lf 1080977169327194190) (lf 1946378251) (lf 1946378251)) (node (lf 855787295844155546) (lf 95664222928942) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272279) (lf 113258019897422) (lf 15101272279) (lf 15101272279)) (node (lf 3211559) (lf 8559982885914686996500) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 139646433263621) (lf 3422871587) (lf 3422871587)) (node (lf 4094042145) (lf 100063880069172) (lf 4094042145) (lf 4094042145)) (node (lf 123709890896033) (lf 1080987064193646688) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473749) (lf 8117288050842128351254) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7379454317793767374980) (lf 112159112134684) (lf 6936804522011184791584) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 112158508154908) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 1008906378532306998) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114734831) (lf 8560081960708442816524) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 126452763508788) (lf 8117504237917893689392) (lf 10134659219)) (node (lf 3691405331) (lf 819749696892747820) (lf 3691405331) (lf 3691405331)) (node (lf 114912858316945) (lf 927853679062138956) (lf 114912858316945) (lf 114912858316945)) (node (lf 1729451534465237088) (lf 8117315068041846112270) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 33537051025429) (lf 131950455947348) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107765) (lf 8264979110216524578862) (lf 8389107765) (lf 8389107765)) (node (lf 51133398294605) (lf 123151745499220) (lf 51133398294605) (lf 51133398294605)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 139646903238780) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926090784102505085681668) (lf 1035940071326974004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 846761398985261082) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440987) (lf 8560136009401529499670) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3260777) (lf 7674566195271317061658) (lf 1597579)) (node (lf 7046766631) (lf 95663149137948) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 126450683035700) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 6124985642184786214924) (lf 893027) (lf 893027))) (node (node (lf 81000833945388945089052676) (lf 8321728517) (lf 8117459193125526880288) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 1008923970718318620) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 918836584202731578) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 5903624714399380570126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 100064484622390) (lf 8117504244514963456060) (lf 118209782145171)) (node (lf 105015777091735) (lf 1080958476085788716) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 112156897656908) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 8117423154432903200782) (lf 3211535) (lf 3211535))) (node (node (lf 2214813711) (lf 123154362794074) (lf 2214813711) (lf 2214813711)) (node (lf 8523341879) (lf 1080959575597416494) (lf 8523341879) (lf 8523341879)) (node (lf 1810636) (lf 1080981565830021206) (lf 1810636) (lf 1810636)) (node (lf 3195205) (lf 7231979442191768993812) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3539315) (lf 7674692296060883664922) (lf 319495)) (node (lf 15637881001) (lf 8321925148) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 837769592960401462) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 6493947545257412608012) (lf 1958059) (lf 1958059))) (node (node (lf 7600842263877932630150) (lf 1035922481221517356) (lf 8117423166527531106340) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 8322318364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1008908577555513402) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 7969669057857863204878) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 112156897542149) (lf 8117540284307098763344) (lf 10268893333)) (node (lf 32439015923739) (lf 94566322307116) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384967) (lf 1035941170838667342) (lf 14564384967) (lf 14564384967)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 270365) (lf 1080987063388209157) (lf 270365) (lf 270365)) (node (lf 105015844192430) (lf 1008901982364893230) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332287299617) (lf 8322318426) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408207) (lf 7305604289999667413014) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253511) (lf 3473791) (lf 7010501426313609642016) (lf 1253511)) (node (lf 24741897609229) (lf 1008908577555300380) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521091) (lf 927841587118587958) (lf 6107521091) (lf 6107521091)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 95666438111278) (lf 8117396151526836600880) (lf 11879456911)) (node (lf 132503030833321) (lf 918828887084269612) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 8855446063959214129210) (lf 62128917192783) (lf 62128917192783)) (node (lf 14093884496544902529086) (lf 6936696425724523053070) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6107389979) (lf 1144027563976278094) (lf 6107389979) (lf 6107389979)) (node (lf 4094124085) (lf 6863008546213539004462) (lf 4094124085) (lf 4094124085)) (node (lf 15101272217) (lf 9371954909019137376334) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 6789122476433113088020) (lf 3326247) (lf 3326247))) (node (node (lf 1351717) (lf 126452159528965) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 963872580610506804) (lf 466993) (lf 466993)) (node (lf 843875) (lf 1144046255204073572) (lf 843875) (lf 843875)) (node (lf 3424599) (lf 6936768487716607623190) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1812062219) (lf 8926167068) (lf 8117396142730743578656) (lf 1812062219)) (node (lf 103915460010125) (lf 113255738097692) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 100063880364086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911055) (lf 7231970430594467725324) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 8321925127) (lf 7674692312553558081592) (lf 1220629)) (node (lf 31339638464533) (lf 9371765739143089799212) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 927853681746493516) (lf 132505178579145) (lf 132505178579145)) (node (lf 3416479) (lf 7305703364793423233038) (lf 3416479) (lf 3416479))) (node (node (lf 51131384569883) (lf 139646433132549) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661785629) (lf 9371783754641110941742) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 8322236500) (lf 51133398229021) (lf 51133398229021)) (node (lf 3424567) (lf 6789194534027151147028) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 837764092583575580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 963883575726948404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857454854342) (lf 846773493613166640) (lf 130857454854342) (lf 130857454854342)) (node (lf 3318163) (lf 8117423158830949711894) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p29627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc1444e33806a00cc01c8e330bca38a27bcc99511fa275402d801100ce083c33d86a50d46495c16c86e3118a27dc0f1897b0072275401b83a524be42f428083f5128d265633a85ff0d4612f44ca891f2102082c33a86a30bfe25ec4ea8063001a016c009806912b602fc2108f792002497c4fb5001a42214fc18e86cc9ef3082c46f80390a02155c4a386cd07ea0c7490889f7074602dc78b499580ca016c009806700d20c2c7bc89c5132a278433a85ff0d4613e421083390aae1b324cac30b12f600e44ea8065001e016c00980690bde49844fb86770b4e1694351812112b6108c4ca85010232103c4a383f520014986033806506161b0447e82ef12f627542ee86d10cd20ce41cf86cd0aae265428b88398d6e20e4421885d0dbd3de67bc89d4a19b00dc01c90ab219a179486450818cea18027bcc30b11fa0194033833106723de27bbc03700723dda7bcc5b300ca018c01b8039038a07447bbd05b2102179483d4f71806a00dc7bc8f770be23dc2409c81310861f0292fc6ed13894976419880aa44319a42f9470d90821c3402c44ef89de488402c525b9012210c4275259828601da92bc2ab041d4956237859ea4a71f9c397c8450e5d49462af8076a49f20543fc522d829a48b241bc84d106e1ada926d245020e492e3f48725908e1c92924c6e70de6272a923c6e71b15491621b8554a4871c5c385523f8ae648fa920cd770b1e347291fc57d0af2341a91ed23d247e34a42bb8d88a47f15bc2b88d0ca47b36dc69285831afd48ee0a28120a473157c91bc50900ed1dfe421877e95cf0dd41bc8ae6a46b210c41c86b68fd721043f55233902a1e3a918c6bf0a72472c2f947c98f921c5e4238716a45f053c916c0e900ed48ae075807697cb0ddc1b28be49347268c4d08076a4531554387c0590e1e1fb2913c05909e24886910870ca44b13c4911c7eb244321043e549db93b2276c03b416782a201da0b2c1670036059290fc24506de0d1290ec2d9243719ec1605219868a484c2b55217865a0c9407d81430245478634291e0a42b1b4c179815f22be1594909c7930f361ff2908c67d0dc50c6e361831a8fbf210c3ef47c590061f12907c0ed00ed48363cd8792a4171e0440ac8331029471e31a91c70f1d107e20f85fea413458c42451c58daa0e4c8e251738daa0e5c0af9205068618cc8b952078daa057c2b35205872e452a3dec8590f7947362ef91cca407037c05e431b82320c6a900c40f0be547fe7d18183212d47f605b81bf036547ee27a84d4a3f3118c24f51f7889a01da8fac6050d4547ce28f8562a3e31c3c02c47878ffe1e1a29dc51f0a751c1e3838760a3df19643514829905218d28f6c67b0579212e0df8119016e06d237fc6ff109547ae12986428fe721643f951e9883e073a8f3c0fb024d47962a5853a85d308f417142e585d201b4172446b8cf2190a234c46b08d2009a2fbc5df0bed478e23191d2a3c30eec37151df877a1b8a412c707104a18d28eec50108d91fee11782ab05c51c0e38187faa3b721343fa51d988ce119401345118a221fd28ebc02302c547568e8885c8f7320cc3dc51d38cba465a3b8c5190aee158a382c7050ee11db62fa876d23a3210c40951cf84920a72413c8270c69473620785f6a397205441987e0a36f1b7c8db829ca39318d43fc91c7906620a28e2c2f30681470e28b8538a38311fc3dac7f310b21ed28dfd06f1fc2067481751bd8a3e11742b551bb8fe6216442451b990661dba8dbc76f1066217a8dac0c30182006c0358122a36708343408210a363011c106868122fd1c3e417870ea35f0fa421151ad806e08b40ec81eca3570c7c19c51a981d2074a8d3c047045e0aac10640a7806609e405342558cf602bc0538659010e095432151a5806a04428d1c5d10d4d468601a814900ed463e2fd8447231d17f62fe8642a33f01241f6846308410936023824b049a083a8ced091086642628cdc4c707da10828a2d1452332109c21284bd07d2127a8ccc4410886127a8a2c4c72289465e1278642a31f011c8c75195863a0aac1df5193808e08c403b410b81f2042a8c8c0f90292042a8c7c211004a10928c6c14d0391462e22184bd0a254626024844700ed429634686912149461e13f9180a30b4604054865d050d460e07181c8a30300cc053474f908e1d3a8bfc22d008e0764108517d855645ee023822f04251ea642287a889fb13f403b478b8f1621343a151798d9e159c3f9870710921b6a8bbc6cf0f121e44383870310921fec2b386230db545d61d580b7036545ce35a856884cf078c1bf8266a2e31b4435e83b30dbd45be2288076a2db45ac36d88490e0e1e2441a83410c621ada8b5c61f0c4a1adc1a091699072210c3c6470181ee043a133c59107ea02742ee85ed10121c043b287b704ce18cc240516780d615828b2c7bb0c6a1c0c415516390b21e22288c6ff10b5142e285806f0a21099e32b8266a2a717743289152a2c31fcc28c83f50e0e1f4429547998e0a1e628afc15f0691457608c81b0a2b71bb46f2515990b6455e426878a84cf0274133515585e20d028a9c1e30bd945461fa9116904f2134413514f8da614642bc8562a29b0fa42208400a2971b4c0af834490af216442b514986f202740cb51478b0614aa0e7c6810416180a0e6c1cd00d6073a8a2c3ed0851450e035807105d9) (ReplayFast.packedGroup 6 0xefc92f48cb8492471245fc24922a922568088e4f02ea3d6a435c05b00ce0044014820d1256019419c899500c6003c006886b05c622fc33b86a50c0a02ec0b1889511aa232c40588ac917f26bc4ec486b80b6019c008820d00ca018c019800f001a00dc127828d117e497c1a6812101762254465886b0662254a44ac00f00ca016c09089090662244c44a8953837e3f2476e81a92029242601a8033006e21c40df86f312123932489c33103f24194814819f1de5242601a891310e2169c0df8909016e45a245fc05b00ce0044106892111c222a44f2833103f222fa495c611210122fe01a80331ef641940c08e6a84b709ac32140299eea265401488d504b622ce37389d88f2738cc0f982c70539096e1bb86cf24be0be41c8892b04920bc41a087930f361ff412d86f31371096e032806300ce01a42d285a71346262c4a9815f237900a64ca806300ce00a41718e331cfe0e1c373806300ce0b8c32685dd006e096c1c081e320ba0f8c857425b8022003412d86cf118e22cc45688bf0cee0d9412482f1072a19b4321834108ae471a73fc2f90dce26ba72cc67909f21a9a719c611137719d435249af80c6019c171803711c2231c1bb82c903c60e3c85742f98772497a014c99500520be4031800f001a016c01b83770176058c1c4902520ba067c77742f9806600dc127828d05f21b9c92f88e111520e8401a8033006e26ba17cc3b9069a1b9c01a8033006e403c4544029932a00a417c476f8a3e159217cc76f05f121de43b911085f3497c17c86110dce279217cc6e724be0be23e1c8330f851dbe92f876e90ef1794886476f80ce016c00885ef041e0c9437386c705f3238445483a1006a00cc17c85e51f4a3a340c0909885f300d401980391f3e423c0c08e888053016c0148391132a018c00686e70ede02ec1c48377006a00cc007800d006e00e4147828d0d42090432084a302c20be47a58f61033e3a8a17cc00f001a05841bb803305f221dc4dac95f1caa05d480b495f82da060472148778d9e21d443b83411112057c2be91768edf00cc01b824f07720a341a688a9037e1dbc01a8f4302b626d23b7c103130117f601a803300723d9472c8175203500a64ca8e870ede179485e82c707221b3c031806906ee257c2fe802892bf00cc01b824f07720a341a686e7115227947198f5721011dbe85e82c707221b3c031806906ee3ddc73f85fd84d61b9c37985fd0cee1a8c32184b9222626ec28685ff210240048cf45fd926a2794470824905e20d0433a85ff210217f43c786a3096e07cc419895f0ede19cc14e4e7f806a00cc01c90851cfe3e541f0818121fa0c7484088949eef00cc01b824f07720a341a686e713ca22a4840920b1eaf06fc18e82ff1eed3a1e4ca90c71eae26541bb83890053019401a8033005200dc01c8067051a423488c8f9d1d0e18fc1f0813303021bcc351910323563fdc07890cf224a173444750cf8a4e49327abc3b9219d38ce01a8e331ede05bc7ab50cf8dce00d44c088a9020606fc7b750c7932a1794863806700b600442f7820f132a0ddc1c490cea22712e4006801323b9433e2f7803300b6004c01b803900d20a34867863f0be21a8c88984bd0845431e2f283b9218d482e01a80391c663d940b78f4ea18f1b9c01a8039115226040df81031ec9202e0f1880a9ee7175c0e94e6783f20cc486349e1a41641ea4cacf75132926be7b9905f0302399a4cac9d5132a18144d78ed7118a49b44f0891f101623f2807c1bf1c9b39347ac8175201d202e32885dd06e60bbc19885e90606202c419877893c349b44d78ed70cf6265430889e113aa018c006805b24de0b1c353927504a60edc3219267058149d6462803712620d84363838720ba0f74859526fa4de2312939c3b724e30e3c1a9526f8ca218142ee86c70bd223f4402880906e62164421880f0eca098c3168245126247841db89f7064a1ae40f985f4a4db26bc76b88c513aa49ae0f188fca4cf12ec05e5265848a0d848e250618da219a436f4ed7806600dc16c824b051126be4d78ed724ce00dc01c90609daf018c006805b006e02ec9328ed6a0c34994830507b85de0cc418a49af935e499c83d52698c7e1a9a933c8df00722754019897b07ea251c933926b0945499e2319268935f26bc83d5261a3721e3a8b4cedd05fe3a7a4d7c9d511be4984033805b132a1844008820f13c218142ee86c712f623f41fa81e3128e23144d7891f03f20cc43b683e320c926be46f926100ce016c4ca86110022083c01c80330652044c8b484a3094e115c2b689af0da614642b187f5109a1d0c93281b4a2d3265401980370d420a24147824f071141ee83d9266a19345a435b507b80ce016c4ca86110022083c46f89e10d8e23f483d90c9065249a4032800f00b6048c0e285a3138949ae27a9269816e256a933c05b0072018c006926501763b8a3b6c66d0d8207e43b682a0a193019401c8067123e0ce40fc8331219141ee01a80391eca0bfc83d5265837e22823b4c8590ed1498e2ec81d2a487490c02c49959eea26527bcc67909f21a8a7bac06500c607227b8c06300ce0b8a4cacf79132a278447e897b0072275401a805b002600dc03488a10206498c7ba8f7107ea108c4a3867909ea1a8a931c8a1006a00e40df8f650bca3dba930c391074627dc92fc6770dc542f601980370d4a)) (q (ReplayFast.packedGroup 6 0x105a2fac5df0be91d8e42687628e73213439c47d3909a1f4a403c84d100d1c4e42c87129007216440747db90b21f6a3bdc8590ef51d0642c87408f4720bc3d1475b905e1d6a3a8c82f0ea11c6e417871a8f9b20bc40f47af905e1f323d6c82f0f5d1e8642087a08eb321043ac472790821c9a3cdc8410f591e0e3cd87828e971e6c3a5473f8f361cfa3f1c8030fc51f6640187d88f77200c3dd474990061d2239ec8030e79202641988288eef210c3bb47d590861f523d3c84310111e563ca87a690431e5441147f18f2a1fc23e7c7950f9d1ece3ca87b28fff1ffc41047738ffe1dca3aec7ff0eb91d4e3ff87528df7211c37d479f908e1e7a37cc8450df11d5642287548d6f20fc35b482d907a1ada415c83b0d6d1c4e41a86b68c6b20b431a4711905618d202cc71300b11c2e38880588e131c2c02c46fd8e120162005c6fd00151bee37d800aa0530fd43278481012a0a340ef85eca04b218c36f501b875a057c1a186b50da20d1431986af0c5a1b7c3fac85b109a1fd42b543418daa0d021a4c6d506910d0e36a8342868f1b541a346db8d9e1b6a36fc6d10dbd159e36985668ad71b4c2b545638da6158a2b2c6d30ac915a636985688bd317742f445eb8bba17aa2f6c5dd0bd9099e32b8266936b01244da44b7809212da4d1c043134513ee32d84faa01f011491d50018086480a383c6590e0d3fde125921c9fb308b48d84fcf808e46ca053c0e5014d3e9602491ae9ef701148f34f778092466a7bac03523213d6e119918e821700d4085420d808e0832107c047041d08460238210842b011c10a442580921092214c0490851108e02484228843012421044278092109a109c047042502b601980ac815300cc054410f806a043a05fc043017d030e02180c28e0300d43804123808a048a093c045024d049602281248183010c06040bb808602ea05ec043017902ae01980aa815f00cc057410d806a0432090c045024107ae01b81ea83e300dc0f84f57806e07b20f7c03703dd0ffe01c83fe880700e4201440180721002202c0390809272602189c8932b1b3c4ca498b8d9e262a76bc65b1dad3bce01c914c9ddf057c8bb914a8df31be40054ee381b23a8e21784ee9d2304645d54e8d8176022c04686429d0f3a1c744c2cf05a22b5a743cbc905922d0a73fce351e6605d47d94e6b826e00c48674e67a18643641888fde9c9f393c83b83df20d9393e1f083e321b13936011801b08d9202e198880b03c642d42f890aa93cb12e42e4850c9393038425d89a29373092c07080e7057e45fc14444b7896e26d61f68422935f12e42d849a3811a02f24cdc043008e0afa4cac6d30daa335a131c65103c6098a4c5c6d30da2373220fc6790c22107a4a9c66d0d721b7a49ac5dd0bbe3772490d0df07c241ca27dc2e109f5235619b88d4922f42742f29062922723b42ed49099d163e8c0c0909691ef053c0e948ed8aba4942435c86b14ee34342bd8d2491cf05b40c08e4a91cb156c2a348e1917a008407d820f0659235619a80769193395c7b1818f212d22f60228047065922e67618e1302ea3a7a459cee31f9e06a480d48b1a0463f5c0d48eea90db005400b816290d721ac2c8857f1afd21ae54c857715611e267d3904f02ea3a423b0c1bf038a2aea383c67909ea1a9a27dc67909f61a9a1e0c5df0cda1b040fc85f480b71c1c3c44011932a1b9c4ca80111dae0f0402d8760903326d40df8f608ec31b3c47388af12060d94122925f07221bcc47985a50b4e23bc47688f108ba057c28f92188783016c008899523c21b9c481405b932a004476b83c1070e0ddc032806710320ce437986e71dae003c02d8761024221ac43681e3122e26e419885a51fd204644c5486d80ca019c19c8063006e42cc1f081c920b921ae007806500b6048445888bd066216947f4811911711d8676b876113b1206676b867b23be22cc3b0c3770d9e19343738935118e1d8417881e3048a0f2c1e7830304c61de43b3c8330ecd1d8649a88c705e2078c12283410f1221643b0877504c60f7c18143c1932a0044032806707820ce440c801104a63b5c938481987763b5c45986e7001e019402d8121006e2484463833103c6202c7ec860502321bcc366899b0aae27221e0c01104a63b5c939416b8efe213a014c45d229d004e2e781d08023265401486e70026016c033801102d6083449588d500b6019c008820d006e00e449088e113b227941e089350736177433686c103f243548568365049217948e292330be9004e033806500c600cc006801300722064481867703a2468c2e585d10b4e0b8c253846d232d20660b589031192003c032805b0242019c008820d1256239447b81f910323f14379811911e616944774819837e21b20b5c90305f205ac33b805b002601a430886010bfe1a8c80084bd084105ae006806300b602ec464816b0de623ca0b5c8f711ce003c006805b002601a42d285a711e205ac21288ef11da057c05b840f1d9d00a64ca86e700b6019c0088029041a24ac01c806500c600cc006801310d6206433b925f03a2172c8d185d10b4e0b8c253846d232e0efa40cc06500ce0ce402d8011041a248447089d913ca0e6c17783310bba19b436081f9219a0c5430287830bea1e6c40c486b80b6019c0088029041a24ac032833910d6235449083c111c227941cd8e6691ab) (ReplayFast.packedGroup 6 0x36942b692e902b61b9c56452e98dce2b246ca81bf06fa14642b287fd0e7e06540818c349b4b166c36e85a51b4a0ee496a91df25cf484431f835b11ce23840388231064e4b9607d812291c32384107801d02c54b8e96e8de8a56f1b9c95b52e186620bbc18b52df8742090c944527b873a057c93d52dd8dce1bb46eb52db838a457296cc36525af092490252d587721b8a969c63f06b54b461df86e2a59f0e8493b527b86ca49ea842c67121094b360818ac8a55f078c2f4528b8c660d22941d28b0b464a0c957528b8ada4a2a954d2ad1b56168c6b2845d25514b2e1b5883ca3bf1a148ef52c98756092442352c78c4a1b6a962c24b05154b0e12582c0a583092c32152bf82be0d1a945d28b02be330c8a68cb6a57b078c18152bb82b64ace28c8564a53b4acc2b34da58a9a369494e52b987ea17b294ec56d253a365295bc6f31bb14a6e37f86daa52f101c2a3528d88ba19cc25a528b8aca159c28c845d1a813a460e281bf157136962a68da50b4a169c1ce856d0a9a4a0c94d87f70ffa1dfc3ef874b23c23a440ad8a2915462a1c94b81190d8614f405b867d080e06d430183e103e60c62748d28b14523a440df81b0a5174a2c08c81b1036e02dc0df8a86a5172a8c6a581bf251936962b6839d1b4a056c3798ab89b4b4a2c8f08da4a51715942b3851f08ba1bcc9454da58ffa1d2c3798ab9177a06fc94681b11ab604646d252b588b6481a959d27303611c1623486428d6f1e0c35b46358e0a18d293dc2f324f54a8e05b84b4a53b14643678ac902b615943fb870310a64a8c94e52b18c5e158a948c65525214abe2b6928f0ac91db605b876ca55b15b4953876ea5573594952845d10b6476c954c567254f056c563529d959230d41778383253a48d2952c66f22e14a8e35e8ac9186a0e0c36d864d1bbd4a8632986daa50b0bcc9425297a52e2a8c543929915854a7e32991dca53b187c36d529b8ac6159422e815b150d4a6608c840f0a794a5e36086c31b514a5609f8120a52707e414e529187021b6a947c15f02b62992863c673218d4a361d79276a517356c6d2c5a91b494a2605b8673053d4a1e179831aa3cb0464361851723c94a161778be6a507147c28c8d70a5030464361853aa4ff117405b8673096149f61798342a4f745dc1a15279828a049293bc45d016e159c93ac1b324e71d2c3fe5271a4e230cc1b48cf0a4e30e0c1b88be6a4df118c2d5526d8462084a933c06d00e2072a92bc6e30c7e0d4a928c6850dc52b96572838306fe2d0a572cc33070a2b92926c06f03a148ee37f8742a47318cc2b5523382b20d0a918c34d02c9479e0a08120a3230d341e1518f849e0d4a64cc35904a60f1a642c08b018531f6042918098cf214c39e81968a9b15348c78c850b4e32623cdc79b0f95317608183830a621b6c3ec885296cf0fa4210454d98ba153463e91910b62319c64b8c8d0c9a2d9a620c67d088a114c2ff4b67a42211748a785790ff21c0c42986db23ce2d9c8f083651881479e3e191b9072219f433980b7096a101c30181f307b20a828c8d1e7232148b6119820ca4430e0c36d521f87ee1e5402c521d902e216241cc6d1075a0bc441c520187ea480290cc0890175324e07d8c738286048248dc24f06b11536649919123ce31cc2a68c98923308ec19c454d8b4e31f462e8c971232246c2a68c66902f117428f8811102e476c3e287e30ad612d40d4853c8a9b103c335845d0a3e1b4c35f85df229e1fe43fb87c3102a1f7c91a84b5095e21642fb8539016e02cc21e821f03ae1534385875d03f5485e29c87df0fed479e2d28c99a3ce326290ac1490219482e1298352a4070224061510d8c9e4432900c577224a1dc28f9c85b23b61dc28f3c6e7192d47768dd86daa38f195436d514787ea152c28b91468e3f1bec38f51c5823646f639786fca36f01c42ad91b58c3a1b328d9c089200146c604480bca35f175436651ab8c0a152436648298ae2116c414519b8fb220328c8cc85231f1bcc64b518581c203028afc45d22be453a8b6c7c30ff145ae28f857d22d3116c2b1515f8ff21f0c2585155846a07c28a6c519228b11742b151258a5644663ea87f6a22703ec090511188b6159a886c3f50bcd440e32686daa1fb09241a450d58f821f7c29c50cf847a1872866c0df0181431e1218808a17b0fa421250b5822a045c856c6f90df91dc622d87709dc701047714ea380823a8a425c39d109542ae36a9218a10b1b448db50658d9e45b2746c0431d1926e616b89b893cb177c918495f8a0e48e24a9c3a92429239e45e921684ab00cc12a48bf80664612310c62122d51db62ef876c90b31afc900484d809245120f6c23703d9211e36a915e908b12144f248438da2254a420c18511cd20fe0c1895e907b1b5445f483b8bbe488241ac04724ad20ce11d922c8edf1b443b7482f8daa487a414c6d323e5208e0a191aa903f01148da47718da61dc2088c0330221203e11b8338868b1b541a245e78bba179a082c02d020917ce2ef85f283cf00bc0f341e9805e07a20f2c02f03c90fe601883f887ef00c41fb43fb80620fea050c02b0141027e015809e823700f408d4109805a042205cc03b017107f601f81fc83ff00fc0ff41fb807e07ea101c03f04050ff601883fc840300fc1004107805a041a209c0410825105602084148823010420844178082))) (q (q (ReplayFast.packedGroup 6 0x28b29bdc6f51451279620789e4a6f309141a0537783b208329bac4f323f10ece1d9915ca6e7053c9b8c0eb03a14dbe30385e6a2b7456c6e94b21a6de4dc458c857316414dc62b7858516654dbe58d8b2d0af22ce2999d33307fd4db604080db230202a498b80bb26d7118c34392c0a6d31a0415e536781ba0722996c14526594d960788108a6c7180c30e44a7894e18e4250449d893a1234321536184ae0d629a3c42d07ce041c9a383f6a6bf051c086535d89524c5a9adc5f103fa105c3d9875ea6b300ac06986fca6af18ec32084a4a6ab1a6c34a8642a6a703cc0b68106a66f113432c83fe8ee7149c1f383f685a71c2c3b982d28e9b4cdc3a6535181ce144a9a7d19d0a294a0e0389282a69b0bac11d823d0d994d2e2238426a69318dc31e84a4a583197496053478f2a1cb29a2c14d101d4d0e03a806d0a254d0607188f6a67f10cc386533581da144c03a82eaa63b1a041058600a63318e43208286a33b121c24a8642a31704dc07885370235106e215931d20de106c0769093086a423c21793292121106e98e906f0836423c21c842d086a426484890930d42462c20d908f086a424c98c85cd2129106e98e906f083600e48ce9093085e10f48489099047a46228cec039263a41bc20d842b233a08f403b842b264f0064200519da632425420d842b233a0fa499a9326a67b123c202533b8922039c00f80a8a673205441553378eaa07f298ed319212a106c215931d2132467421e84392126423c1f483ff266b14fc999c56109e61082998c0f1020d4cbe0108f56a65b150c091531da6324c7484a528fa51e041a993c3e908560ffa992c0f302ea041a991c4bd26431514210531f810602a220dc41b212a4c6621b908f086242441f49322883710ac2ad9319263e424c21784352122423c85e841b08014c7e98c815120f201ac2159325264e173498f849126414cae18881d503fd4c9e0a581451f9a4c640a8907900e210ac25e9091085a423c20284bd212210b4847846f1cae3d8c078805500a210ac24788c9080200942618ee100f64c9c04f532987d21002992c4bd23394c86847842d097a424298cc55b08564c848499319211e10e421690992122109c03586110b9a144a98cc55b2642424c0a8907900d610ac5b3919d264a4c642875325a64600942ad9321212605147e6814b1ec603c40a8907900e20154247849111924c94993c7190e4e041417f8f5720bd4c960a5855b2642424c24784911192395c991846f003e01ac028809f00f602f4770532388561002990c42b085e10d48488b67211d4c7e28a93198d424c6205cc07b01714c7636583df20f14c6e83c931987be41ba98bc08101b602f298ac08501ce02a2989c2ef06620c0a8fbc03923ed13be21d85bf01ae13ba6d9cdb31b0a15cc6bd4db38b0a15e46d953118a3e145c6bf44eda19220f2273c4e700a213b2987c31d056e0f1a986c525020d4c2e18f81248c1f1c2c3ff860ea613092414f50bd888242f2983c1d503c927fe1af837306ea27fa982c2ad01be0b8a56ec37b06ca0ddc56e5303875609248ba878b06894c060a591a4a49b053c9268560a5ff365469a8c351bbe099c5a252fd8d860e7408c81b5095614f297dc211057d4be62a581030a2e14b297bc0e3015d4bd60a08124a5e7037406052f18106058a3bac77b0ee910a60448162862f0c5c6e484290dce372a977c3b50ce21b7a976c1a91dc136f619882ef02060c12214c317155e0c5c97685cb0b4a169c6aa8d9f037e36f49088dc3081e4bbc2a6839d023242447e684290046049a977cd552556477c9018bb5074202dc7704dbd862e4bb42d285a71aaa37241be8d9f0ada0ee41dd854d176a212c3a186ff0db619346de43d3873a0f4a976c31725d737243798db4a5d319bc967c6bb0dbd4ae61c291c6a55b1a0c96a52ab87724b4c96a52a986ae18fc371529d8c9e4ae2947c71b0e514a16178835f06854a0e03582eaa4ef0edc129835a9b4b116c2404ceb8fe61cda1e9c1190d864b8218bc56d0b3633ac6d2928319e21fe43fb87fd23721dfc3a5920d062e37a480d835f18650c5e1cb815f0b4a169c6d58d6508ba0c5c2a691df179209248ba920507ae4a2218bc39702be0bcc08c86c306864a741e983169b4b33ac2cd856d1b4a37a49548ceb1b4a37a4942854d0b3615b4563870310c21ff43a58de9074a056c0df81b1022649dc2d18dab0d761b7c3388669251e2f2293bcde91aca19bc93b86df17921ae4947c3b71bc6082c196528599d6166c2b69285255a36ac2d192aaa50b1af41d287f70e061dfc3ef88610dbe4a9432f86691aca378c2d18dab0a3e046429e84070c0607cc83d8c329b4b33ac2cd856d0b4a169c6d58d650a3e11742b187f90fee1ff48dc877f0fbe1d2c6d2854d23be2b1c5e4927b82b649560df92ce9b4b0e7408c86c30a7a101c2078de30cfa180c8f081f317920c6405b8673036a0f741504ceb8b3615b46d292830ffa1c0c906885319d61b9c6798365258e4812675c59b1b4a4a0c3fe920d0e7e1fdc3ef877f0b9617242e385b30ada16942d38ceb0a9a477c2b6928f02ca49ec0df837d032e407c810901708760e2c12e928524aa034c27892d98f920282942c07900f6030c761527b94ca4b645144ceb873a49ec6658cb70a3e0464361853d080e103c675867d0c0607cc942831a9b4b) (ReplayFast.packedGroup 6 0xffa04cc099265e42bc7c080ef00461dcc36290e9026e041c39687f10d8e43649fb82ff21c6303c3799244a82312fc05e43f388de10ac1f994228ee751b47c040999f020264a08941d1cde05d481680fb1fbe51a43b980230a4e518620090e2a83b006c00b80e30152507487485270a4a438c24c90eaa83b114ca305411804641b40b68181030a40b473790eb01f63f7c3b9824d21d21b2c72748bf81ce124c98a88be849b149ca12849921c502667c0941d28e23f7c04c906d0302504473741e5818a035c98f849321cd02667c0941d28e23f7c04c940728d203ac87380c5025600f40169441087647c43f685bd0aa902667c0932f283a51c47ef824d1cde063c875812b007a42bc016944101de00840a7814d21d2436417f81090e521cac3a887870132079498380092186518c872945306160ccaa31c43128c50266a208023013247c49f0843b21c6439c147c48f07fd0a16142863b051d093609590af288203bc00d8017004249040719181029e053445f825d21d2436412582ff02121c8c394872f0ea24c1c861820d049a0c2c2fd918b21c951c600b80fb205a05b40ba906d1cde0504920541d80de10ac223845108a6113487290e721d2438c09b877328de3f7a3b9c45321d21134871844721ca0f9c22890e7085601bc00d85370ee61ea4a0e942f895212aca17546f805a510400d80fb205a05d4737936d01523bec23780cd243d51b601193f721c6149ca34546b819e0324a07d40f1cdd51a636290e8a893512477d5467829e03aca03546581a6439aa31c537007a510400d87230e521ea48f88411018a12a4059942ea89f3bec26180bc8ee704ac01e94410036114422690e721c64d643b98e6ea883513c86c8223288242baa30c14f2481517e137849d0151517639687f10aa14ea602b805327514e9e9d3854ea8b708447e785fea8b33d5c8575457839241b2a2ac1a91df5514e2fd8210a8a30834861544fa88242bc11286c721d9513624c8e6f289705d4a0f5449899e02f2a23c1751cde51160719443893202a2a20c217265d50fe0ce906ca87b050c19c543b802e003c224922aa8730fdc737943788de50d607180a8a8671ea420a8535024950c60719180a85f02f477d542d88de11d4a15c0a91cdd50a610890c2a84f068c0cf8fdf01f640b2a12c52728470ffc87143e987d211041ff542181a611d404f541f80fa027aa0ec42f0821506e11f8076a83316ac2d686830dc5505e1188338a82b12a42745413888a1082a08c1a3281f4db477d540d8102036c054540b892202a2a04c23923114cfe020933ea80f003c00b8076a80b003400a8076a80720dc40885f6a80312641ff521f80820f9c90f53ff8cfe18029a9c13326a54ff604280870c854fee2a093f4a7f3113c0a285410ac14fde2268400a74b08b49d253d9805a4f62050c07b08ea02829ddc65b27754fd60a292e4a5b3036c8c052418066038c03b44eb886a033423a807b25b213aa25dc4bb098a190a91fc79f0f5548f61af8395107929b6435923d248216142c48d0490d748fc91e44d190d6132426885930b1e29ba268c4c9151e165468244c98b0215e42be8a6c85631324268864285530aa41588642a68f03cc0bc8529268d1dce215806f0f3a1dcc23780a8a7e703cc17f8104a7e3172c0e553ef828a1504091524b81e605e409b8525020e492c2a753ed81f6403a9f5c4cf0841459e0379166a7d3007405d53e7843207540f453e5899e46c23d6c7ad23e2000c20853e38882133c5b3516f81da45ba9f0c031086e47c241fc83f1c3605c471253df850e0a349eec0e501514f6e4038810a7b347c43948106a7af036c9eac08101754f4e0a381d2a7a3124c05453cf855a0baa9e6c01500ba02a29e5c081017d4f260a081c8a78f051c8d253c581f2043a9e1c0c723e14f0600d80a88a5b446429653bf89864c5a9dec51f0ac94eee17086a6a7731ffc38549e18d820e6c1e081f913c14ede22483fe829305248d253b581ce14329d9c2d90d494ec60ad8cce9dc712ac77153af847e0ce21a1c7fd241a0d0a9d6c45d0acd4eae07685128e1f1c3c2a7479b8f3613a2160c6370c760b029d4c54f07f64e9e3d187eca74b07640f553a381ca46029d0c25706a54e7e301922d0bfd4e760a5810aa727039407684a28a0b196428280e309494e3634f86990c854e2e07488f6a6fb147c2b541f1846e07c2355c6ab142e28b294fc92b1c664874117938aa43b19d430886a28d571aac51085a52731287e8b5857d253d285e3738a2a8d5728ac9be86ab0cbe48749cc8a230a3e18ac515938d1452169c96a8a1d142e19ac08c8a270c2217fc203853d0fba476c8a78a1ea43b1aec3618a2d25aa285a355c6ab14464e64515938d14521b9c51686770b4e4b5450e8a170d86046490e8407081e4e4a90ec45d0a3e14f43f087dd0f86476c257916b09ae47bc50d46ab94464e64515938d145218143738a2d0cee4b543088a17144e1b0c90e46a98d5618dc354539b8cb2140435148598bbe21629ccca250de628aa9cbc1af1dbd4e560a08122a43b177c2d38a1d081e48729c9c5ff144d4e460a18124a71f200c424538d8de228aa9c5c0ed05c511c62388264a7131694516482b901220aa349c4750d254e1e92e87f8a70b179c23e87bb8f7620329c1c23903e14e062268404a6ff1f0c257537d8dce)) (q (ReplayFast.packedGroup 6 0x43b4872853707ce02643ce80070a4604767b990ea8133001407b8fdf01de00843d4872f082a046c1858454800f0084a2c83fa800b5104077801b002e003c7c0802d013243b4a31946721d210fc0f280fb205a4cbc08e8141000a439c075943b00ee438c221852721ca010490f93d908de05d4a15400583ca04740a0946721d23e04002852721c6001c020803b21ca3bec22080dd280d001e00d8f8103ca03ec816811d28ce43a4002852721c614948759447265e0264876843f28c600b4a2080230e121c5c003806f01c65094737846f283d001e7c0801b03ca03ec816811d28ce43a4002852721c61494875944728c60264876843f28824cbc01687090e2e008ca218e6f00fa027c2378402800b047499781e501f640b404c90ed28ce43a421f94631f0200b4a20801b00420014a38817502f201bc73790eb286a4db4a21846f1df6438c01d83fc800b079408e8141265e0264876946721d210fca318f81288203bc00d8017001e4f64083804100760014003872921ca3bec38d87a301ba01dc22090e3284250e208ed32f03ca03ec816809921da519c87494631f0203bc836816d023a439c2df828f1cd6438a147c0fb205a05b421f944101de0a3c9ec80410076439477d854527c50a3e2df802d2882006c147806f08824394a17868b1d450a3e29290eb0b7e03ec816816d087e00b4a208023284a09342378e6f00fa027c38c871d267e1f3c87284e909524c8208ecf8103ca03ec816906d02da4cbc04c90ed28ce43a421f9463005a51040778023092e39bc03e93230892047438493d90e2e0a3ca12411d802e003c01180410076439477d84bf01c2108408e8076a6474cbc0f2809921da519c874843f28c63e04a2080ef0046438c29393d9008243942219322892f3e040f280fb205a41b40b6932f013243b4a3390e9087e518ca2080ef0036039c24b90e30a4e4f64020803b21ca504477d449781ce125a997c0c503ca005c007932f00ee0504a35906ca65f4cbca0790e6a65f01cc00d932f1cde03149df8efb019241b4a00c5d103954cbe06280c7289d123e293852521c643ac22083e9049a123ca328e6e9f9f110c25f84208567151496041e5813243b4a3390e9087e518c7c0944101de008c7ef803d03ca0acc871852727b23f3c29a853721ca4b06a3b844321ce034c0668e6f1df6133c98b4fcf887e1222159c1e51fbe00f404c90ed28ce43a421f94631f0200b4a208fcf056641b4960947f28e94b0621f92c11f9e00f499752c19f9e00f401694410892439c06b92c0a65f1494875843f005a51040119425049a123c73790e7019e4b062df918ba3e21fb42a94fcf807a00b4a2080ef004614d429b90e508821084a3b84a9097a1c349ec90e70f96152ca12846f09d10ace15990e508821cc601184008e43123c8754489a8ba041a159c1e51fbe00f404c90ed28ce43a421f94631f025104077801b00460acc244918b0e621cbc39281070a4a43aca218e6f26b2439c224848f284915463d98058892f006ca054489861612241858099080e0084a2d44899cce500419c44558bde17c4a1442b3887e00b4a2080ef004601bc06280e301ba4cfc9ec8e6f1df61c64a12807b051f11bc04f41e59fbe00f404c90ed28ce43a421f94631f0200b4a2080ef004250b4872853703ca41b415990e3051e031407180dd01d64cfc37e8e6f1df6439c39087a90e5e12ac05c841702360a442f8830b28a10acea3390e90a6e0264876843f28c63e0429383e7265e42bc2f283fb0f3e1fa42a8428f9f02006c01182b321ce1124a058e6f031e0a3c87542b3813243b4a3390e928c63e0400d845500e60acc7379443258243aa159c09921da519c874814d21b201cc01e843f28c63e04016944101de008401180d3031e4d648f890eb0e5e1fb408d85510616500418794251f9e08348708489092e0acc3214455807a10fc0169441003651e429290eb288639bc06991f10fda072c2d9855283cb43b4874843f003606040c2947303ca39bc875845500de510aa16cfdf003650dc03784430882439c871942d281e519c8748f810a4e00f404c90ed087e518c016944100420ff6384879f28b20ff2a3cc03d005a51fca3c906ca8ff035ca3f5479807a00b4a07870f0b66072aa07c0d3019a503aa1bcfdf007a0264876946721d210fca318f81286e14d40f2947920d9079601694410036008c0b68181030a51cc8168e6f21d6439c0f2824d28ff16fc387547d8b660732a3cd4370a6a3f7c960947b21d54b0601e809921da519c874843f28c63e04016944101de006c00b80210a4a063c737936d2482038c77d9181015215443f387ed0e5e47c408d80cd061650048738fcf041a121c96054379fbe00f404c90ed28ce43a421f94631f0200b4a20801b0046108425494790e1a1f2c25e93eb21ce3beca13906d28f643ac0c785b51cde50dc274547b8b960732a3cc02328ef108425e93eb21ce033477d5475a8da439aa39c181030a39bc87593d181ce4f42a36c01b284e3beca34c4c301c202f2a2cc5e528b1519e9a386c91c9d4d1e2e781cca487010407d902d087a00b4a2093471cde05d403e80d3248650829a3c0fb205a053c00d80e3286e4d1c87585d50395518e7c08137026a508e87486c921b150762279466a80305040a68e66a48b149c29290e321d61134a0047738922) (ReplayFast.packedGroup 6 0x1c4036944101de04248728041023a4f64a35906d03a200147ef921f01ee3e04077811d020e1cb43f885b30aa904760028fdf01ee3e0407d902d000605b40bc906d21d6172c9334109a43e00147ef80f71f0203ec816800300e201b4a2080ef0212047477d803b27b205b4a2b411d8046000c03a80090a6a4faa084c023000a0acc7ef4009a43e00147ef80f71f02000c077800921ca001c08e90ed047208fc36290af21b243a417f83f328ba04221f9c003023a43b411990c3007e002487286c521d2001c90f80051fbe03dc7c0802d01f640b403a94410046123c92294250e1239bc23787172895047600490e5000e487c0028fdf01ee3e0401680fb205a000c03a944101de008c08e90e907e6438c1fe8417045a430c01f8489091e5094292870908de43ac38b944c882f0fcc87183fd023a43a400490e5000e487c0028fdf01ee3e0401680fb205a000c03a9441004642bc20b848f284a149423790eb093239bca2587190e4e1c349f9803f21b208c4861441787e6438c1fe811d21d200248728007243e00147ef80f71f0203bc24443fd800a3f7c07b8f8101f640b4001806d003605e40ba90eb288639ba1f9c00921ca00147ef8545023a43a40028fdf01ee3e042938023000601d400490e50842109433f811d21d21814003921f000a3f7c07b8f8101de12243008497046242bc60382ff21b10476302800921ca00147ef80f71f02000c03a80230d92150c86c8421084a19fc3008ef3045a438c85785e505fe3052003c0051fbe000c03880750046001c873811d21da10fc21c90e921c6150c999411d804600147ef800721ce014490f80f71f0203ec816800300da5104077801b046608e411f90c3215e436417f86c521d21c8408487290e361d4498393e704ba0fcca2584371cde438c082c49101550026004843108660ff2004d21f000a3f7c07b8f8101f640b4001806d00360024861822d046643b4082816d02f205d483690eb1cde511c45f90e321ce51bc293924321d104160028fdf01ee3e0401694410082487c0018009218608b4857823121b203ec81693f30e5247c4036801b28d641b4082942f0f46439a082c0051fbe03dc7c0802d2882010490f872923e251ac836872b0f0e1c8c3d480030012430c11890d9045a42bc17f807100da006c20883e721c64c841998efb061602f409285a303a10026020921f000a3f7c07b8f81005a000c038806d2882006c0048efb017a02ec25482910986439c08290af047243b42f884170f621ea43ae87ff0fce1bf4100830b0c1a049427285410aa643a2082c0091df6010425f800300da006c05e84c321ce047486c84a9243e00147ef80f71f02510407782ff020a1ca4a0787ac897f00147ef80f71f0203ec816817526da39ba24bc0051fbe03dc7c080fb205a05d425f8e6e823b002477d801b000601b405d8291017a12a4a208237047e42bc87681d526b50026001806d00360024a1790e70f46509c8364009800a3f7c020921f01ee3e04016800300e201b4a2080ef092e002420887ab0f521c9437e80c9019a41b4873811d020e1c8493190e8823b00147ef80f71f0203ec816800300e201b40bc811c892f010490f80051fbe03dc7c0802d01f640b4001806d2882006c9918417082217c41f390ed21c608e411f90af21b24c848f8870b0e521d4c9f9849702ea39ba990c00300da006c06680c726414c8e0028fdf01f640b403f8041243e03dc7c0802d000601b4a2080ef00361eac3d486fb0dfa0f9c06680c721c64c86873940b1cdd487e0028fdf01ee518a009c0bd017612a4148935a800b0014097813128450016001800521d2487c727807100da004a960c5cf1c9d487e0028e678d9243a222ac42127fe1092002c0050a6a00f400180752882008c29b90e508424b049f584a9097a3bec873843b1cce40b407c8f81005a1c3438c87cb01f23e04001807100da509c22a906c9ee711dc0c7809f80f6027a733c0050a6e4394011800300ea14d49f594548f47000c038806d28011c8600180750046149c29294250e42438a04fc0c7013d09be1378642897f000c036801b02f24604a2f90ea892f0bfc983825d230111569f890eb08aa39bc23b818f00f6027a22ac06d263e499c23785b309d10016002906d0006100e038806d0391001601e8113000601b4a2080ef0036008c096819d205a03e47c0802d28da439c06b800723e21bf439987a902360694a1390e11df6486415b80bd27ca430c73384a921ca08fc002841687fb43a436290ec851f467405440058be243b2001c00501f203dc8168fdf000650fa0f2c4a9084102669ae8412800f10ac21a9460800700140a38003280e03e481680f71fbe0374a2a400380de00140a381d30006173c874400380de001407b8fdf01f240b400d800321ca06a4a244003800a03dc7ef8131085601bc00390e701f240b4077801b004214dc14790e3089a43b404c800303ca1ea4397811b03520c2c77d8455017a12a420b41e581ee3f7c098842b03c90266002800721ce0a3c871844d21da03dc7ef8537026210ac037803d2882006c04c87e726b239bca2190eb0b6a154a147c0f71fbe14dc215806f00360f9c14787a9285e1042147c03101ee3f7c09881e5807a5104a0786fc800f00140a380f71fbe005c007941d01d650ec874807721c604c421584510886)))) (q (q (q (ReplayFast.packedGroup 6 0x533e22e815f072e42aaa66c4490809532e0ac9016a99306fc80b54c7831a38eaa62c77b0f2d530e0df9436a98305948115307849e4c1aa5fc56f229952f633e85fea977112c2025165a2ca17c2962c24506c20e5c96254b981ba3a32900c519240152de05b8eeaa96b11d474254b38cf60f1aa58c08109a91c9e39387caa95f090c1648264a0cb0bcc83254ad887e462aa55c24f071d52a631886b30681419628b9064a94f15e4959540f8af2503aa52c1bf22b9528e2bc85931565527ea4f9096a94305d4730549f869a422aa4ec3f50be1526e22c8808a93319cc40450658d8641928b9d1630fe60d942bc9172a92f011c024860283f707ec3adc75b0e65525612583bea92715e42c98aaea9230e8494447c98f9213a2a47c1bf02b60652a46c0310056120aa45c02d006214c2a28c15f28a11f8e35f85df08ba103c3f18710a8db177ca365489a4264a12a43c15d290b0e541248344a907149c8535481872649f23ddc7bb1b4920b629587d9105936962bb8da4a8ff18cc1a25479810605a2a3bc401094d51d687594411d0951ce0b69038a8e318bc91a546fa0724f147c8546d8d7e48d2a35c67d0c01442636a87f70ffa48d4906863106913e3e22583fe8ad315dc2b44817881e205c42c4f8d9f1e3e34884546782be11748555465806e00cc142546382b2057c55852c58a32057c2bb845b258a452aa30c01f00460582a2fc463094942061cb83a116f9081e1039080a8bb41cc78281a31fc9099604e865704c9516e038806b05c551667cd8e850302422aa2bd1db0ed5515632b8808a8a708ec171400581f60012883c18d031e422a1f5c3eb08d93e3e88485250a52441a7c6cf8d0a463e3aa28c51908ba15aaa27c25306ad3e862948fa0a89b3e1c81981751ce9126e245849b0c8515a628c8568a89340e483f816f1cf54376941941ea05349743dc90288ad3116c2b44f7fa1be43742928f7ea88f4ff4054428da7be020c14654438e262012a20c0e5015d507631b863d093d43be22584009e8f50747a3818521dd50fe789908b03463fd2a1dc3b72415475e00f91d6a8730fac1ff4c9999320d52a1bc57b02b6408aa17c0590f9e13a2a16c19d20e550ae0378073039143be7a38179202524268788f830a4a43ba464c909119206140c48e269e8f3d1c0b98f5ca83b41cc7c3816d20652b66a0e8ad9168950a67c8903902ea39ea084c3730211509e118820ea84b039c15954238c0e379aa10c1450245450e8a1941f81d207229b4c20b26d1507616882c91795442e0488083094944268858f910a4e4422a07c5190ad14b369668c3495b30b3c56c540b857a40041625403803e02f2a00d35b06b54ffe1ce83a116d117de335840f102e17da3f1c7e30a794fe640a85f6a7e743e47c3852721e902b604180aca7cf196c35353d9a3721e029e5c0f702454efe33982c9048618d29d3c60503be140a2f4c2c70d51140e32685e889fb140c27e463588ba18d49445379a6b64d829bbc3730592090c13147938f2624aa9b7c24b0cb6190a98ec1cf263a4d76223842087fb19c405b83fd0dbd4d6e00e802102c5399622d857d22f10dfe04e837f1cc948de283923686d30bc41b4923286cf0bc41b3937891c3238410950b5807a42d29a7c5df28054cfe073934e87ef10dc1fb4489826e1222277c13b09dd46de03991b6a66719f49cf50c38262430a38bc0450e2d4cc609a93f2814303340505329889a4ca295bc6f1256d07b601b81eca43f039490f532f89864612991c2391ead4c862e693f8a61708cca2948598cd6216205cc0c701714ae62c992b8a5b3050c985483b8d7220ea41ac22f106904460a3811094331aac50c408181024b62986c22d26ed2d9e0a3810a81b7036c9e544b788822d9a221c443096d3f660ec8fd89f4b11047d2530787720d4a962c7910e0615a2960c2d92589498e6c4864d1b0549163738d88a487144436f522b816e19cc1da86df10be46e43e182a30c6612d20b3c23b02cd487e11a827505d945be41b877d062943a618e91a6a1cb10ec06c86fca1c7039c05750d9888612f421350c38a6e03d408d50af80ea01bc171867b05d9079e0ea81e68d0f01d403786870cf20baa733c0e1098646c260ac68709a922fe079813702f24c323d6c0e505651eae06f92188f47039c249931e8f0f18dc31f82868e5700245548a8f0b0a2ac2082c0e702091c8e11e916e811f024404786428e4319e4231871d8cb2190a38dc65308b615f423e4717828248aa1fbd3a707ed1c36154864781be3a322f8c45908f9155622184228587051c0e442bb858618fc15d429f8cce0a7a272cc5f0b4e321a25fc3b30e96218c8b841d183a2127a250d32909410ff61fe81b2892f191c9b7448f80e6100220bc0dd23610ff63a4886087e7038c159c08323010026004856f0aea15cc54c424d955235dc2c98db683cb16542c98d0683a319748c084a6823b19d42ff410983c642ba004c009157615e454840098b0215ec6c4400782564cc2002c143063e0482001c009000a43a4001800700da23dc7274009800e001496090e8800f399c002c0090a6a487c0028fdf01ee3e0401680fb205a000c03a94410046001c0848721284a14942a590e708de43ac1268e6f01a6512c38c871d0e1a1f3c02084e903ca4392003c431000e4392084d21f000a3f7c07b8f810006) (ReplayFast.packedGroup 6 0x614836522185920b4446c51fb8e6e1fcc2b249298c32186c03b45338cf20124021846323f5147637989288a3719f4a4b41e18c2217fa0ccc0372811026e081922110a61cf40cc80970136065442787d510a2497432983f523fa4a7462e8533044a10fc0f0851b0a3a04ec8564cf3ab1a33ca9bac65d26e956363738cf0a71f4e3cac0558b85523a321fec3b507f9562605480af0cb64ff2ac3c31103fd4a5607b92948be3160c2f853d986364f64151558582864b92ac1d1171f36149c891405ba47a016c9bb547fa8fe45e2a48c57b06ea040ca4742a186320f740da429b854218b414d516f85de0cc48b743d7872e43f422e824902be533c2b583d729221fe214ec66d053954b635d952ca50f0ea4943516d88ba45148b684b48693147ca96928b0692216c31686deab031afc8e652b18d824ac2abfc5192469418635c9060aafb09249449261229555ee2bd92b2aaf3214492e92aeaaef0e5c1b448cb8bba193c22c8710874f180c30083ed26b90a761d388cb03f2498414e425784ae0d6aabad3fd014d3fa608c8fca98cf319c9484f0d9e1a420c0d18ff09e0f3c1c0d18fe8aae7147c2c085648d5b1fcc42b85670aca18ac35686dea39b19ac8e65571a78a0d62910c5950ca64882a9ad53514d20df467a51159f3214a488a556f9dd206bc7ea52c98daa4b229dfc3a1277d47be33b91eeaadb1634395556b8a3e057c2b55569aad215aa964c15f08ba55643c787f922eb4b2435a856aa1fb057c22e91750e86476c8ab856b0d6a43f2ab4c7fd0e9606daab3d49f2045337605b8cdd2299431e2ee90c6a583196c96054f98daa53e2ab2c4850d45558e13693a2aac31a8c35280ed0a19431e32890c686db0db457e555f83e6239aaaec67b05b218c2aadd0eb1e260a54868428b82ca4c7c127828a84bf18cc12f516587ea4592aacc2492931515e014857923b94fe69099450a1931b0c86450858d7642129dcc51907ea15dc298487790ee42e2404c45b0aee146432783f50da21774aab877124021fe43fb925d0f7220243ea910d090211f43348531044a10f406981370c191eee1fa87bb2539490e9fc853c902f1afc40b4cd399a61dc28fec58f221a496c36d4cef87ea4434345871a905f4ae40ac882e99db1a743214ce5a8ae00a266ec7f90f864a32669d16d24fd1dbe921876e99830e848fe4cb580e601c48da4a6399ca33b43798cdd0dce33bc2d38cb519a63304014870310a615e432686db06fa298a12fc25f090118369dc860caaaf1dc49c3929caaab03a4176541b88a2506aaa9c581228914b6a5f81030a3214b2152c6591951076e11781db054a0832aa8c7c30969553e1d28a68aa9b09cc9d2554b9ca6063c7af554988c613d424f51458a3e4512aa3c15d0aea4eb2888c57f222118c632c8630aa8b116c40441d584320752a57c379295d441e0c09106a803095ca0054d38cb2534a957c651255d004e10f8012aa27196435245f18c9e17c2958c2f32a26232a8a7c5190af24ac436d861f0c4648d43fb914eaa87140425284a7269211949fb939a8c63140435343478fee1ff491a920d0c620d1aaa0cda10af62a92a9fcacb0af63732a9ec5190a2e368a2f8c3f50be154ee05b8f1ea2cb11648b245f189b217c2919c2f3075248caa9cd09503463c72a9bc249068154d61b18365159554ce011810ca4fb0d8c93e553186c60d7c51f528ba2ae476c94553b38cb619ec9d9552f8cf21352a7dc6530c9a29ca382c6790e094a2e945856aa937194ca4d51f3a3e61b7a288c51129f50af6125867b05b20af2a96d20d10c61e44381851f0dbe18ac2b5474d8cf60afa0eac1d50e9a07a293ec15d24f9543e33c950eaa5739e483b816f206d54a612582be84d309a413b8642aa4f140435453398bbe4ce41e044198c2619d420c85fe905b17741fa882caa4b3d8c0c58f92aa4702dc9465521849e0b8a2f4c4630bd1510e88685172885547e1249208aa3b458c41e551b8b262ae2a8cc2f30691545e32d86a4a4130d0490486daa393177c33691c8aa2b07e4469551383f21e343bf8314aa2300840b052b1909e212491a87f32561543e27a91eea7f34fe43f0550da71e0f02a85d17f050d54262c9837120c953e612494f8aa0f1b54122945588b25152a82c233042543261d482f30daa14640af95030ad618be319862f2192211aa81c3a905e6057c8845435810650d22f4c67909ea52c4779849e890702741fa865124ba1ee43b3910d0906099430284d70bd1540604781608ac748d43fb8562a23344642b154ffa2c62012a38c15f0daa4b24884878d28e215aaa7ec7c30d4e135c93f54fb8cde1b7aa7cc67308b22092a7bc15f0af2452c3c8920d0e062154a79549988ba5262a7ac6e30d0616aaa79c6db0c46503aa78c63f051553be32d8288a9db196c14554eb82be45dc96b52bfa2c64afaa74c0dd0179539e8d682bea9cb06fc811482fa41220ba3c1c7830fc94a4e12182c9252552468dc9490a79704fc9e554e3a0de3f840d18efca9c353841bd837915754b7e16492dea9c32ce41be8a0aa9bf4e0420284490d4552c627a94b128bd53761be8a5e8a2314448a251eb8cf647aa9b7c67b26dd536e11782e2a9b31a148f554d780d64692981c159260552aea55835aa8bf196427a945ea8af515c94454d59e3e3ffc0d19096a9a713d4a68c4630945)) (q (ReplayFast.packedGroup 6 0x2554378895a806700cc007801111b2003c37888de8067019401988a10eca004426d84d913d223044e083810b4a263c50f89a8806702dc0318011001e019c03282e70ce6116403488ad08de143c00680bf0eca00d4019803700723c8c70b8ef11d5222dc78084b108f6098418087bf25362312032c67308b2018c0348011115a11bc287800d001e02fc3b28035006600dc01c806700ca02dc7918e171de23aa445b847b060212c43df86ff0db60bac78082cf13d1019605b889b0022136c4f486530eca1b3c339800d00c6003c45680bf0072019449682f106d6092496592090f1e11cc6f8949a9137136c00884d9138227a433988a1072202dc90889dd0b4a263c4d4840f0afa45b2032c00d00c6003c45680bf0022019c45d82eb00220034031800f115a02fc03280350066519444d834d039206fc45c48bb806600e478b84751c2922de01980391e4611e470b48b58c82128a450c8a113ee0044ac648ad9142004445695e913dd22be0d381af1f8d22b645685a7002227a437a89c4915b1bc42d380110de627023b2c01111f21bc447e401191421d9448188fd0022196432d88eb115e0dec37988f30b4a23bc50f88f0911f0ee419247659142003c44789f711be275492f80110cb6231402d937703c60dcc498876507721ddc989891e911f2284456898112922284033806500c601a44ed888f118e196c00848ad916a22b44b8837712a62682456c8b5001e004432d88b7119e223c45648b78022196c92f8377119a22dc4a988ba919b0ddc02d937703c6223c492876507721ddc989890c916b004432c925f001e22d4466894106ee016c9bb81e312461d941dc87772626241a4a4c94d1291241e4a6890693b30e4c958499d82be147c2b88122853b092414e45f18be21ed4a5f498789b6334a4bdc5a70b4a10824bac6b923e5228637586e7001e00cc01b88df13d200444ea86590cb6251c4628f710592228404e926b1cc525ae23b90f292cf5594ab04963801e018c019803700ce197412782eb0511078633a81e0916b196432d88b492a715e432991dd0ee1223e1fa858f111d253632c8010924f1464288491184a60edc9b4488fa522496c8a9400f801e1b9c37589e913aa3b5c0088659111e251c46288a104ce23f2447c97b001d22261558328910700f48e2487fa4ee47a410588e686ff078c1bf4875873a5292438cf6b1cbe05d481048698ca639922fed05b060241da12fc3652a61074e80c92ed1f99003e007825e82470d0c2b2400f83a6048c4b5806500c621fc0df81c90d0a00cc007800d0072259c0b1857510e216648ef91e10dc6243449283910dea49f44ba879129a61c0caa3894c8247019403181d310fe06fc0e48685006a00cc007800d0dc616941de816312c6048c48681191cfd074e0328063001e003444485fd03a621a40b1859b298521c601a8033115121a644485fd111e15bc28c91df23c221c443a8953048a21a437a8ed7113517f6342806500c6003c00686e30b4a0eec1de8163039217f44418875219221c22fec57b02b606fc01a85fd2046171caf548898d0a0194031800f001a22244ce86e30b4a0eec1de8123130e058c0e48927122204640df81591f652676444899d038e161c032806303a600d4019800f001a058c2cd88a99eda52848114483a13a520c7b6425f930227dc37889ef13b256ac008864d06f619644a4858f07ea1b6c428925d0f724a7412f84831151245e48b90a8abd740842938f42ab631954ad850c183c615dc1fa90c0abd31bc44fb55e787ea454a4bdc6e712f54b1e8b994f710924b1a3e4c0470086190431e82c4813f027c25587c8abcb08cc22385fb0c394f0e015803b2785578e1d2839716fd4ce61368c7c8e571cac52f86f314cd29a636093388e5728bc53383770e561b9c534472b94c2299c3268a590b4e2974a2b8a56849b1cac004824cabc309e41c755df97e615e45f755dd8ba207329f8c14727e1013e028804f0ffe182a208c3e70821576e21791f0ab77037cadd55d9847e47daaebcac5152a15e455655d5951a2a542078a7aaba710ec27492230a9d5506aa085930af22a72ae8c23f2341492e2da924aab9f1b9c55255cd86de1b6a298c5170a61572e344861cab931b9c6ab55c78b9e23daae2c14125c9570e3f88552ab8301140248546ab7f03dc9f744938926438a2c4cab10b1229ba2c5c58b0b1a3492adec0e303a54e163279384ab770ab490c55b981c64632adbc147283d56d60218047058931ae2c98c6aab67037416155b1848a4822108c23304215686039807506715656aca8a9b1596161455e5595ab2a362c2c98ddaab2b16342c38d96885303e42144d35ab4234d2a7fd5951b2d2dae1ce8b6aa9574adca5552afa55e53fc1b355afa80a4602ad6c37706ca2faa8fec64d23f956ae76b88c6ab530534a0f55a79eae0a22ad2c233041d508ea118de0ab471afc2fa536388a64d8a181c2f106d60c0aad0c6f11a6d567e037806d0c391f8e28f87e2ab3b17540e6559b8de22b2285dc2fd05fe42eaaccc44f0a254b369668d94ab2f565c2e185c1227d565e85385bd214556563788d94ab2730dc56581031b2d55b631d863f0d49514e07494528e5755b4004872b0b0e35faac8c6e70dda3622a55cddb0dea37a21aad4ab06a9563e01282090845563637889ee8a5b161c29654099f02) (ReplayFast.packedGroup 6 0x25a440687d912ee24da240c65309021edc3d3896912d625ba287c4490a1d14c6133853106fa221a298c2670a62221c2c989648a63221c1338965005600b429881bf033514c6018802d0e761f5429886e7130a16944d9452f8c9a258c8814307873e1442133c267060e279c30388c313a625e401780310ca217b48cd852e8c0f224c43386070e2623b416f85cd0d511c4e28482e10d51181e433855f0bd625644bc85571326145c2a486050c3600344c78947277619dc4fa45eb8cb613ec0068f78860f0c1c2f58958860f224c2ab89930d7e25e42a4840f0a5e1f443ed91c284cf224c183826712f117ae2d389a486134f6c41d426784ce168c4c942678a2e169c4fa86b90da2177c0178031005a1bac4f389d311f6099c30285eb100a203438987d905e214c4497856d0e3a26b4aab894484cf543c7bc89d3128a196c4618267113d0c1e4498959135226844db8993061224744e9860713ce25e446e8779060e23ea46ec6bf005e00c492e8815253a17b48e689450ca207e4a9388c305b223723ddd41f0d510c1e017802d06620bbc1834309912626844db8993135223ec35f8867005600bc4e9860713ce1b344bc832f066e0cd44a58309137625143dd89ac93774e6c8f7867b13ea4bbc46e4309805e00b418449b79352224c4ac866b005e00b42d286cd13ea0cbc35c88fb074a1b7c184c85d0eee0c241ba889e934325644d088929353224c4ac86051343274c4d0866b006200bc2d289f50d720e9436f885f24ba17aa4d2c6eb13e926864c988171359263e33489e493030cbc3664481805600c422d857d090114be018802d0a92155c2978517132525de2bc89709127224c4ef49718a32522a4b1d25b12d1224e449897712c625c24bbc64d139925c64b8885124ba25a44e64971a20627324b5c5790a32522c3eb87b9005600c43298da491270df44494969805e00c42f64963934a1604449495f86ee0d945ed495b8d7e103c335845d0a3e4354257495590d6162c6db494da27a11d47494929826204dc7a0400d801a24a2382c00d0e0913f600684fc9297003491b4717801a1c5a0b3c00d02cd1c8e00687229227003448948d5801a2352476c00d11d92526006922e906700344194947801a257a234c00d08d1250e00691d8928300348c9493d801a4622013c00d004d01de00680768ce319c43b74479927a11e487b847521e911e623c896a927b39d473984731ce124ee5018a0f102e282249cc05f039124c64d8899912ba205c4f1492d8cee52ca492c09108d9248eac091d525d1247e109926d04661b32486c5dd05de20da483c6850cfa083a481c00d089e483a47ec1310a6e12acae948f98706319a479c6cf229d1f8e33587e29087010442148f18da655fa323c647261900d6178803486931aec1a448ef875655f2475c3ab21f9237e327949c8edf1aec3b748db8da6556246cd4a32a7d22ee33c88ba8b0f161c97c48cf8caa57322c5c5750b150e9e31e83a6902f19ac40b47bb8c9e1eea466c0e128211046216841090ff0edc43f46358da618d2463c3ab28e1004e2198012918b023c0b148c18cb2550a45dc463296117a632c85e891731b4c9df48b78d9e526a456c6d3293122760ad8cc09137164c62e4453801a114c11e922e9087035caed447b86fa11ea374c3712465160e28f853d251a0ed63e187e083830ed43748843127625a42c181c1111521e682b8f2d03524032421c3b50dd2210c2b8856f1271210e00c86e900c20ffc1da81c100be01740218045039621b49e68879113622c4421905308ea392a0e0c05f00ba010c02281c1039621b44584843808601140ce86ef833e3b021dac6e90b5e1bbc0218049133e24f444e89c30cf213541da857d138d0ed6a4b89bd08b622b446983b51086216c8ed88b70acd22b6a4b89bd0d7219a43e4839123e625b244ec6e5138d1ba645685af0092010c23184d50cfe305429986ef0dd226ac46d915b12ee0ed4421885b23b64aec44e46e98dd2267c46989bd12da0ed428c884310b6476c2b288b782b62242456c8ad133e25b42bc89c6915b22b42b9856f12f922b64b4858513611bbe45685af0cf227cc4e586ef13f122b64e58043009216bc26a8463129626dc2b889cb00be01740218045039621b445581c1116122860d381af1fa5226e0218045213a3c9c0d19004906b11d484e48138ee24e1c8864765a6da135238ed50f0e0e08f432c867908c6517c07291e323d60b8a323d17f0c224ecc9d2461389a6132c32145f38a8249e2289d0cd09a6191a007c65903c224ac719921d001e076c8cf938c8a1b18544dd408b9392030405e85130a1a022c33d871c89ff0034a0d447b86ee0dec4fd43818056034c38542e7866a0c9214bd0e3015209f49fe42938be6204c2574109a25a3c7c255913080d30a5c14a90d680cf3c1477b82931e3d019606580d11c31018e1938835065100e6006804524b100de0ba9330806744c47458475225500462bc91dd281d003e32c867509fe184c351400d801e018c006803700ce00443b288ad017e00cc175806511be27a44ad894700720b3c4ea88c503c602dc7764065802200cc03286f112850196008803900ca1bc446040658de200e4007806300ce00441758765006e2744910838f021100e6007806300ce004417589630712519201ac36b2a3d00ce45680110066))) (q (q (ReplayFast.packedGroup 6 0x5b40c08e46967f2cfc7554e979cea06047c34e8f88f6284c1b98a3e98bb3174846402784b2009a73fd0a3223e061c74a4955830e39d2435c34d0715162643585891551162e14c90c483cb162c0f289548ecb118c0518ef30ec939de0bb90229ce705e480f4bdd86ca2f7251cc2ab05d5245e17d89171471274601e89d098834d6c7ab4af7923a3f0a483c1d9120d096e13d825a940f3104503497995ee428a41fc8411eaa05bc7184819907e20644bc94c71e8539c672081811e9139960c481731c85398e11e88dc9cbf1bc455d4e45830e392a714ce6102f6408a59ece3903023d02597cfd7212e06ac811406980d2019a517c25f165e0df41bb8a2e83a306040c28e92814b41cc59e8f5c8147028c05281d09c2f0d541c44df1a35a0c926d2c26d04fa190a660d17f2631319e23a9116982b3054633818303163ec2633d127030a3e7262ed06d0d1e421a60ad08d1ede064485448878c6e53c2271cc1509c6221c70e81931ed9305660a81870306062c7184c15a8b206140c48e24910f06448838e6089c739548838f6089bf1a2444384e309be29aa5edc445084d2e460ba8e5c968319742524b3f8302061470c408d811a030a59ec18f1ca12cd623484d48bcf057c434428187720c9a137c28104dd0bf62f3951d10090bee17e8f591ebe0bec7b0495b980a30c4611895b18312cbe5318ccd1972256c66b4b27808200fc01d8ef4963b00b4018802b1c512c4e0d281a31e35274602089d092ef3ccc7b181af1d3d0c4e18783132195074e4bb81d2960706ac80b4af7a0e61a3c8544ad39d9a068c7de49719d7a22847fd41d383a625c476181af1f652b3e7b48f5d0d1e3dba4b4c03d12d117962f2905e8bfb011c117807685fb17f417e82ff20b92a1678481a51d6529c601d8ec094d341c4818819d1fc52836506902f035e3ed2506c1ad03523f824eeca0d13b925a601d8eae817325a405c4a0f886a0fea46ec04311b92836506819f033a3a6a506cf3303523a7a503cf77297925de4b88977034e069475649ff8d163f9a4fdce770d1639ca06bc0d713fe27ea4fcc9f91dcd27fe06980cd1c2527ee72e80c71dcd035e06780d70192385a4fcc8a1212527de838868b20e9272e7c4868b1f0927164e589c51d350416224810493eb1bc437589f893df1bd437889c685a30b441678ad0820b039c08249e98d064b424f2c3d91c9d277e34486eb2955273e09989ce93bb3a747a181a31e61276e024844100ed275e76889d583463f024e9c2610541274601d8eba939f04dc0958fd4939b04b409d8f3e9397068c0d38f38820b501408249c5834a3a924e0c545024d26ee3488e96936f1a447d649b38cb255224d6ce5f02f640824d4c9a921be088485b49a98446089c85849a5a0d2087483f49a1845e083241fc819030e20fa4c7cedf202e06a47e5497f93fe28bc1b089fa92f305dc0bd8e1c92ef3eec80c81a31d9525c64b881ad034206ac757497183a6067c0ce8eb692df11dc23a8f26929b135c4b7894d226d25be23b84731d1d25ae2b892b492d30a441df42b183f2103c15849658a3e485c8a2496382be1fcc8b1923922951e061688ace89ff053407584fe863715e4a5391bb238d0ac605b867306364f643c086332aa109ae135827b0561258600d80ba92b303744a8d3eb099e500a244c53701e212222b0c14f0ac1251e1cb920702be5222449ca31150a28744498a44927724ec50349459d8a404c0d18fb486d30da48ac92ce927f42fc88282ff1f4524de28b86c3253124be7a690190302391248ec113116206740d18ed491e305d40b78f6291bb037c03b48c391864ec452f48c382b2057c55448a7914e38b406b8e1c914f034c0678f689133118c33f84d48467011c119807691270bbc5344569a2c215a2333c2452a31199633386650cc22e42271c4e309b22a1a443cab914e2136c540487f90fe1a44346905490ff40c4345903490f7103c8b648678c7618dcada480da7d2083218ac6bd0629179684c85e5211d1f6e33b86a680eb01d403885608fb32f841778c3a856b0ad44e486428fa323c43fb42a185422d043738b3e8f6f147c1eb42a1967e1bcc59a85a70b4a2c9c5978b130fa22b4c05b86730a3e11743db87f90fee1ff48dc87c30efe1d2c25a8407081e2cf433e860303e61f6457b83af02321b0c150829a8fb319f41eb92d516051ede3db8b128fa31f4458947b7a28a1edc50647d18d0a147c22e86e323c2477c1c88b0315ee057c17986c3221215aa1a0c2f106be0d023dbc57b16391e9e9bf87f88d5b15ec1d2949102b61ab439b477980d60ce239dc39d05de1b4c28f8119106e1df4970420b8d02094c1db820b24ee21fca05808905891c766dc87138de63732328c40703c10a3e9fe828e8c4f00f486184312379181e09884310a6e154a278c69101b213c22b1c62b0c4e158a2f6c02d0266035437e453188c64e4c06f8503a17a1352240c6d32a89099e133853111261bc424089cf113217b41be85810ca1120630385030c0a12049cd86770e2517b601780310c9a17b2303c6070e271b9c0178031114e275c1be85810c9a17b4328d25b2205181e0178031005a169c43d895106fa160432685ed291e1cf440645038dce1174281860712fe16944b046078af2146488c89708a0700bc42c881123b6201c014850312dd1206240893f0c9a) (ReplayFast.packedGroup 6 0x3012454c2390f0d22863b28d430af6355a3b2ca7b151215e453f451393ca144a398c5d526811a2e15a8e8c8b2f1464091458b88b60042289c5131c9d137e738816f02da388a17dc2fb1ea2391c80f42fb85f6391c0b78e2c85f72e447b44109a4c24c22061c109273a030a176d1e105c90bae78881a31fe50a0626f913111423caa084c0c302ca1b2408442778d161a4487641098d8a030c17585cd0b8e09dc17691e105d6169c08480c30b8e17342e793fb23ae504c34493170b16487ca5e86f10b2e0a0417d45978a921a244ad8a3f0d161cc22c5c8b113ed0bb61a691d70dc643bca0e42778d8a030c17585cd0b8e09dc084428187c20f6c7834277a63e1344072894482131b24061816501864fec14082eb0b9e17342d382770d0a480c33e8bdb0b8e4d24370833b09a20bb450c83a10de2042454442ed95a6232213bc2eb0b9e030c9fd85c70b9a169c34486e30d8a0bb4271816523ae47841a890ef2406129c2688925128a50fc32182e504ee0f6c48b42ed91ee1b8a175c2ed05d61a24061844f26a21a0c371933f06a20592176c68905d6459cacc8683089e158406181650dc60d342cd858a85d71b1417542b1875e0ac2175c59b22ce0bac17680c30b561a0c3b282b285db0734175859b22ce01d4937868916820bb445489f685d7459c03a80c30b2e1a244eb816523c20baa47bd231018522c61ed8e4e8b17138c4ea40c3a602030a134c1911d9a05e480b40c39c52157413485a701864c5c2e385cd0b9e1524458858b27de49e401192ab28261004a0e86e30d8a4b64191946b07121cac47b8a2f210e0f8487f48f787121a2c378825f1cca2a222c5ce290b9e17342e380c31162157c2ae85a7262e207c37788f70b1603942fe868b0de22ac454488170d8a51acaeb48b18d1222c448e868b10fe281e3628c1490ff09e4773473185ca1b1413c8c14818709a471485cd0b8e129c22580c30e624fba2c5d5411519030e71482690b9a171c9a486e3094e112c2d385cf1d5212dc344858b055a030c05e887f056e01b49b1458b84d238a42d385cf0b9a171c9a486e3094e112c754858b096e1a2440f86ef1e9a281c17282ab0c063972503ce290b9e171c37785cd103e09a42d384a7168211949fb8a071cbb575c378868b15622a2440b8aa48b1722c42c590011ded38a6714844f0d12459cacc84c3264215842cd824d0ddd390e32e82710c8538a603a868904d2459c7148e1b05da4dac2d54e298d12459c03a82eb1c37166c1268e289c2f166ca0e4841908220fc0b981891c3537c60c781911c852bde0ba817902ee3a124bfc97f14d3097c74b49d58dea397a40fcaf7103e067c4ea481f9da2067475e4589843a434a034c0691f823b440d7904680d316240348ebc8b1306b40d48ffa8a2b3bec81681a91fbd144e1ed83d520d509a628a84d10b8e1734534881f04d237c488f426994d214542d385c70b12134428986e1103e1a2475782ad0dde4fbc9e5927925b2008c72691df1f1e1b141728269122e1a2c79790589be30f6c85145138a2a171c2e68a69103e1a2437186370c7e1a1471482e50a261bbc9f7927900361b246f893de8b13207c53485150b9a171c2af8e1709a227eca0686ef27de16247574e17a34a22c22c4c01b27b914562cc868922ce145403a8a6929ea134470b8e290d120bac9e791df24f21622714c6c51289385e2d58683103e134434491670a2a29a44fd80a9015e006c98093fd284222c413e8f1494d3173c92649ff9fe63c440d4903e918f147c46342ad855a43320c9ce5d0326421a48ecf470d2222c6458891c93f73914714908a91531bc43b0487f93ee21fc0ce88a90d2227fa454c9f714d21a3445449bb93f61a344dd49cb8996562a4dbc9cb0d1a26da569c6f127fd275e53689459ec63cc2459c8b315a6067c0ce8eb891ef25147a68f231e5a275a458c8b11ce63da240fc8f70b8e173c2d3881f09a23cfc86682ad1c2d3abe34886c51e71207e47b85c70b9a173c2d384d11eb23abc93c91df103d3abe78486911d5e428a7acc8f709a2171c2e78f3f9eb21bba47bc68900ea459ca7a8f3f279e23dc17591df24f23dbe2cb8a6d0ddd3cfe2cc8f3e9ec71a4479c4f2f833e3cba79fd24d0d12459c28a8a6d1ec63cfa28ac44f0a293d8e78a8f59a4f24aac1c448a9915221fa458c8b112393d3634889449e7f428c1f190f69e731a2c87d4f31a1ee1a348a04f2d833e06743488ebc9e471a4457b4945928a3c8c0cf819d1d613c8e76d81a91f8d3c563488f099fca50b48194ef78dde27740c7818502f238ea773c2e523c20e2a57bcfd31dce06a480f48a9833a402a41fc83f115124768298fab02da428a458c18502e63d422c4c5890ddf2bdc48e86ef1161162e3488f4680d306ac78d406780d2019c2c590f09deb0d6c1c54ef187a20f8486d4edf9f563a540ba905293ef42944fb4ed7834a069c75a4b3d83ca232459e8eb69d9b06140c581731e953b2e1c78358967b23240f281a516793ade7eb81af1dd53abe829819d201125567578eb70316255275bce51032641ca757d0eb20da06247374ead810602aa45ac63b11693aa6253801f0801399678a84ab223939167228e651d0a05bc8214ea582fe064c71d4e4582e2062c7224e9786fa0de45834e218316062474040a5814a3a5c0c481851c413a6e01e90069c8f)) (q (ReplayFast.packedGroup 6 0x1b3c28c89bd0bbe492492f82f923c20e4448a88d305da23d20e0c3070ab2156c0b080a702d24e2c35281c10cee497c17c85a9069a0d2c15685410a7e246436281e122aa0e1c8be82d50dde2c842bc8db318ee36c44058c1c85ab2ce461441c182c205a42a481c11d3615240b0816903821b9c183816102d215240e083a50b5e19e420f8dd50d7219a48f98d290cb213d4231853f05031c3426a41c186ba36e46ed8569167614642bc8d5f238e213c3ea852b07de37441fa8d2b0b3626ca0b4c0a702c20a0496e87d71bb1029e0e08161060e156c2ac859b105a005400b889102d2029c086938b107d07060b083070ab61564140835d19be361c6da8dd702be270c2bc831b22ee2cdc96b82d51779058616e8161060e156c2cd824d0382497c2d4834d23520ab42a086ee8383166c0b082dd060e156c2ac85af0cf20e3c13d86a5232e12e40e043878b3219644b3864285db1b040fc916e85bb0584183855b0ab20a041ae82dd04f24c040e2859b049a4e2c2e282ed107e21b4a4f85a905aa433477581af0a823f5a176c6f3158d0b760b0830705da17120b0c16105ba497c183855b0a8215641c382d905c20efc2fe86c906510b76183828126024e2c1c581c504f2166c0b2824d204620fc73841618a5a0c1c2ad855927160e2c16f82d905c21a9446e9405280e0f14022816103a50b6e16d82dd00ed20b6352838a9003017417146a585be0b8403b452d850214b22e2c6ed295514b695b86ed1bd10c1e18386a50b8a1a9429683070faf0a046c38db51bae15e41ae91e1177a0e842cd81cd15723a44a4f94368d4b0c1c352852d060e0a0466f8d870b52356c6da835d0a32057c1eb9451177a1ff48ef920d29021532296c7d7060e14b42e2c67724be16a48f0834d0a821b14354951326e646147b7452d8502171418382810a9216a440086f31aca30cc2968ac690031bcc6e447d7860e0a043eb86a50b891f5e18387d70d4b19dc352865b070d1a9636286a48faf0d7414086f319e2372461983970ade1c7617885968b8b1bcc6c944d987422daa19fc6390c7a1a9a183ce6509b2564473284d9060e1bb474d43079cca136437683a5060e1b9c6ae841f0e0e3754694866912e90c1e732833f09b21bb412683a50dce14641838511190e1ae46ea891103c22efc2038cdc89b320b41ae871d0a92146426c8ddb0af215a46af87071cfd15a6a2b864d1ba113662a481c509b21bcc3eb44d99be252fc3f986f31002171426b84d91a6e39dc32c83ef1c2e1a9a19fc569067e5642368c6e71afd0cfe2b48e650dda3a6c368835d0a9239cc7508a6d067d39ce3738ce127f2406a2b4c569105b362c3798d968ad339941ae85490ad220b46ed8ce31b722d1e2bc8397258d20b638986f30a921f5e6b487071a6e48046f0456986ba15a46ed8ce31b72515c1cb862529ed15a67398df10e261464a5f87f310021bcc0e283d7299e17145e6824509ae19ec9f38b46860f1af41834485890a1a9a19fc6e71a5233846ae841f1baa177c33486b91b9e14641fa864f0ad220b4295833f09021f5a750c7070dce357274dc6e71b6d37c62c28df09d2f0e54a9b4e779cee373273fcd2b0ca61b6c42787d50a560fd46e84e778a324494a5f4e738de633d2738ca6502be2aba732c2811cbf4adc9714e5d85e60bc45e94e4f8c9a515a716c5932572440c1504e1b8c9a0a8259ec01d2a21268e2c2951a90ff4c9c006450b8ade3722233c5731af90aa64d182a888cb119425242819c5a0a0205fc467017d0a062cd850b2716386c34485410b5e21fc59e86e30d0a4d248668280967b09342cd82ad24621bba59ccc871b9e37544058b3888cb1194a3b42818b424c045368b3d05010a9e15382af0c85386e344850b089e38b49d54a0d941a386a723c3e31de1390e1f3842d082938867108ee51fa206a480e4e219c423b3c0d18fbe9c43067c0ce8eba8b2f057c2cb450b8b36142a6dec0fb25e1027e217809e8fc71b4c3f14a39845e28e22b4c5770ad117de35f85f68433086499549cd86ea36f24adc12b26c9241e071895a8ee704cc4e6452f88921dca0f3c21903cd08b61168906813714bc04d46358ce618d2149c66b0525027e069809e9c373bf475881ab1d8922bea7188af1d62069476d450ba602386c2ac86891c860e241c7824f0ab64dc43448e2d2686142c32e828918823882721ce2d26a138ee1d095e29c6b0e5caa74945928a2e6c5d08573173138b62d489de9c57010401d8f289c53010474d4e21907e275270ecfa920a205d47494e139c6a063c7994df18ade37325edce13031e3a7a186c30f061a3f724a2c9450ade16145db4945975e15e45df44699d423be417f8eec83bb19040ee846891432f6c4a247658eca22842c985811a752f6e4db818f1375210606480d51e0907460e88840913304cc08342d78b1a15d45db42d585ae0b5403b4269913209a45ed8f6d02e23d525edcecd02fe3d0a134c89904d2060c73b489991323d847668f9a913309a4845816d2085064e73f8e210325140e44c850297231eb42714835906a3982420ce2b03123ea241fc83f10822e4471d818f1e852e460be81791c3928be721942493ef3aac70c81751da927960bc8df08a07118c9a48503094d275e0ac815b19ad256e9e0935e922f03e497848f7a1520f8c87d450f8922143a458ccb906be) (ReplayFast.packedGroup 6 0x1a744624b0387de23240d381af1c2607021f7c3ef169e2f6a4f2c9e51be22c0c7e54251803a005400d82510e09396e32d8677288e039c9dd4e498036043a712cfb903463b226f8c1a503423ee24f2d0831fe2067481d43138626443a4bace7d214d05f64f28e2502fa3d2a4b6d11f0876448a0e8cdf103a23d9c0c78e5a90ff25d44b6887f20f91096212952e935b089c11090b2830f03e4a3c41719d0626b40c381711c913c56a698463217a0a02034ca0d0d2201a2788d19908453b4e2c0904284ef09dc890868d21cd05fe21d92251dcd05de0bb8ed302fe06447a44f079f2640ec0bc910e9e0b093c63e4efb87be43aa717c701021e4c048d280230d9a151c0398611084502fe16080be90e338bc4384ea582f23b0a286c50d04193a1631d92688a1b143410a4e7d82de3a622c4c22b0b1139e657389b29c8303947204e53936a151a720ced1288d387e2fd95a4891747fc88743eb89160faa189ce7d031e3e4a186c313061a3fba708cf8b1cf2063c8804b4f83120614708428f81ce0a3a3b9cb4f0ee6394a5a7c171030e39023b9c17b2029142e3b9850a912b387c44a4a2f9f36440485d8b4e92873a14517904282ef44047c881772071028e25389430145391689f8fab0a4e44e2711d4291c8a05f40bc8e229c8b39040c78f48817f092c05f8288959f2b3c631858118d12b3e2c9857b18fd27ee5b4858116c5273e4fd8e451d4a2b3a12bc2571b0e15ec6da450b939e142c0988f329c7b03c44414e2f9c7a38bc0b78f529c7b06040b68e489c3f38f470f816f1e8938f60c0816d1c7902fe9618fd9057501be7d280bf094601bc4da4975827625d2741d0891d06410205fd4d1017e128a77bc431086e44d2778c43b09d2488c773455b85922cc22acc55b0ab201da75ac03d00763ad2776d083207605b47c94ae788f62b9a741c16f1d053a06740903f02de421a766c3751d993ba621d870e9dcf10ec2a94b4f9366556c5a74ed3a20240dc0bc8f8a9da3039499c849c945f05d47cd4779890e28ba24cc06d0ef1123633b865904d22064246849927fa4f448f786a70c364e4c767cda505c53b361b1837d17d13b1e0ba8fae9ceb3ebc85381811d311f463e8914c9863487461848f9813a23e2728c16d1d551fd628f87f49c7f394473a818902e638fa73ad03302de39d2728d01320e605f47284ebfa8923afc0c481731c813afe75f90149d833b04763818502e63d22763d4731f213b0680a907f02f23d7a73dcec11f2241fc0c08e7a9d83552c0c281891c453afe0be8e529d7b1f549dc40a5814a0f3c75c42e985d21a8a75dc2d117693ae641f834d119112062ef866d09013ade01284249d5f1bac6994ead86fa440a1cdc39b0cda4a4a754c8df09ae4872252c5010cb21292750c6f11b953a6e1ba8c369d2b17748b24e918dd6364a73fcbcd0dd62f2230bc6eb192d081610286170c0139de14c928c9ce70fd433d865b05b24ecc353860509ae4e12276c6d505e213b2738c363290d399645b878e9cbf458c1ca94a929f139761c995089cab1bac6e44e2787da24921a3c3470ad52d7ea13832c93b3103c149434985e20d221a3c6d5068d0a764ec83df0539137e26f8b5e9c370e2440c4e17815e460426a849d09361964043849e9be3074484f4ddb84a654826ecc0cd285d3756851905302de3a526e8c70310a6440a497c67b05b24f9a338c3a30ce123c649788f11cae05b47134db38c9a357e1ca803496bf3d7c72981752029259631c863d0d4521de20789648b0b21dc870450b8ee6273c7b54307860e161428549d387420e5c1ce8b5e88cf00b40158e2483d708dc0f5430788ce364a0d5c1ab1e3e3ffc0d4904a83570c1c76a81ab1d8121de43b90b913a639f2597cb2f212a2cbc81081ad1dd134ae4e4869f0d321c3222ac94108a934a60d381ad20452226444832699bf1844ad24c45886210fc89748dd91ba55ba5b5c2a707892cfe466801f1f9d2ce60cf819d1d692cbe5979049033e3c72597c1a1034e3b4a4d9c9b32b051f6672e87d88383070475b94d496434e043664acf9caa05f480b45038942140a4e3c07125c926ce88a85230a4a3e524cfcfa12251259e076896692eb04c44ba44d581ce13548714975827a3f224b6c139025a3fb24b3c2971b4a135663e919c88d7135423549278322062c5674911a4e228f4563836b14c923d6073931e91bb06940d38ebe91a7039c756487f825e3f52416c6551c35202e7eb909f0a6e429a3ebc397188917fe2ff95968c2b0d94a6e460f8452183a2ffc5b90b7616dc85045c584be1caa2c6c0f92a0115d627a872128be18fc13693e68ad34a0c48c452d93be397a295c61910fd13562db85bb211111ae89185c12115107e32d846a850319e427a82810e0d0fbe59f8eea8763467435343879f46412c0ba8e8a84af16342ba8dc8804f03f412b802706b5022e070808a863719dc9f34307835a06bc7e142ed886610e489b42dd9f6e3b1c0d1901485ab19d430a85fe82d305a459741c1838206940d18f1e83833ffc0d38ec082d305a40d2819d209505a67e181a11ffd03460b4907301a239820b4c0d5019e39d20b0c3b10d72249a053c0a702c20c1c163855b0ab205a40e08d7712da498c3528b1b248a362c92f91e10b520e446c18b9b1a7a177412186348383058405381690382011c4e3899f1256))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66e373819a85b7168c0b8419b8b3e01bc54d856d0336168c54580290e06214c5208ac106ee440a0cdcd3502e319642d884630e4219e438382811da23bcc45a406f97520b740b2806f19ae275c0df8363033501be037859f05ba2ea40b2817123be0e24246837d13ca0564a64417180de0b745d485a702ca30c41be85a513a61a14371839102e230ec4178af30de224bc2a6417180de167c16e8ba90b4a05941be89d30d0a1b8c2d38c3108de16cc62b868923de18c430d86192aba38b4759930505b60e2c427884901ae04a440c81711d021f7c8b18741029205fc37487730a2e32c41f092fc98af315c3788d9e98af39744f2c6f119a9274e1df89d307122792618c37d197a34ec0df81592606405c5cc86f1071624bc6be4ba985ba01bc5d485a70b4a355c6d08d7f16c2478463f8bb710961d143bb89cd18452ea603789810b3e01bc16e85a50b4e15b48f08c31175231b45b181bf016e1bc418b865923de4874642934b18f6103c7724ba98ada169c8f08c310b4a2ea47b786590cee497c8f7921d0c620e4430282c718ae2e943b68d9c98af271c6dd8bb30c9a0df4425923b0db530c65c68c5906fa1bc46aa865923de48746a886051aa654348814ba99ad634ec6318ba923c22e625d4c39d0d86046442587450efe4b8460449c7926e472c42c473d8c0a47ba246c6590cee4874318848d0e0205247a8810e85bb01bc39e82dc93030ee4a0083b90b4a477c955921111ce2d3c4e3820e85bb15b40ad85a505ba26045b0d1df25aa4aac1dc867d26b6239ca138dd085bb169c0ad8d450ffa1d2c39f85a50b6630c48f0868502ca1b8c1c881bf16c22ea480f9021036606c425580b10226407425b88b31e9a149c0a4948f07aa0b72618c15b037e2ea444e8bad1d5e2da25d4cd4d1d5e13925b0cd731d5e31a239ec15b00de167c39e898182ca3b347ca473d8b4a478439e92d507724b9a39ec5a50b4e1cf45b08980971707cc348829a96c315b493d49818ada056c9d6870310a61ff43a591e10de20c5c92f839106fa06fc88181b1175204645b248a786fa515a39ed1e102b615b439e86f1062e19648f7921d0c0a229c6a48c571a720f0492792b2914f0e840ad93bd0ffa1c0c3a58853294a3ab462d473d82b62e2c7c78b608d5b298c5bd8ccb081e548a251c40f19b901be64c86ad00de335c1b189d7037e05940cdc389202d01be39e86eb0b3e1cf464c86ad1caa168c6ab898110c21d2442d8739037e0e946bf853508de16cc2b683170946308c1ba81030336065404a815524ee2edc05b81b5022601bc0a482fb114e21c24c0c3a520c21bac6e28c81062d1ab664c873d1caa167c2b686ad0a6a11bc2d9815b0b4605946a287fd0e960e940ad86eb037e06c40d99021203e04c4066817e8d5b15b42cf8c9902b61cf472a85a31a8a1c0c4308981074a41843568629190236424c0c6eb074a0c5c830865918610c561e081f90c0a260418a4dd1ab4a1b326a2d3ad2566350a64cc6e70e79128e2518f53071e3262251c659243a475c6a295a10802128a6c7c0fb0a8d351632c921d0d9a18649fb84a38846151c07d84a28acb056c2b2473d8e7a365c6e68e550ada168c6b4914d0ffa1cfc66cd491186d320632c921c97730f9c20a473d8b3e39542b68d450de20df40df85a31ab2360429a846f0b66372c6e09103109e2124429877722c61d0439e8c252aee040c4e68cd9032a066c6408155012a49dc1aa8bb9072202dc0da811300de05247b48f6b114f229c285817e80df196490e8e2f0a8e01bc74f4d459caa168c2b6815b1a8a4acc3fe87030e7e214c1be9103292230ba6a2c15b1a8a363c1be8dd12759128e04892f1094539562cf85b11caa19643838679243a3b4478a4e558ada3e4c0b28ea11f2239547668f9c9d431b9c750953502ca3e760ad8f95871253227c9c56d1ede0c5c3758f919b9a36bc61b95932622056c1ba91fb291d35d60ad8d749f1f06fc9de8f89a4e63aba6bad4a7277a35d2331c6630cd2378a7c2c63300213dc63bf83d29ea724bc7a94f6f8de20c5a7b3c3d3147d3d8e35a8f329ebf069c7f54f59804a00742364eedaaa221424f2ceed279627926eecd91221a37727a9c3c706a93d4601080629e9b277429388b29e9331648ef8b8c9e8b04647d94f4397a607e460f4f3fa3c21aaa79cd0cd0553037c1544eaf873a4572748c27b054d34d677b959b1595268613e94408e771b1c28946298dce3a42286ceaf1a690fae4d0850c810f021c1f542058d02081204dc595013514c6361873a89ef13dc29845638c52158a313c1310c4d3cce35f924291fb033447e4b91972209a2798c57929e51226218848886d30eb41b4416781da113c0b34f2f86de56c2796ca3f0de628da4e1c9ed0de6270a757c6e71d5d029e2ab80a69e531514092429388b20a4a791c3c7231d3c766bf8d431b22205c6b94ef78dd61b9c5634ec7802e017c0864eb381ca3b44ac44c858cee1964386808d990a0232741c33f2a5d1c36265867909861c343534ced8d2e33b2242c659090a190a73ec659266e4edc3544e6d88763bda2c6c63f0c761632709c16f1cd937c674c8ec720ad0ec633b83b097b73d5c142408d8c86184c04647738ee654aa5afc6790c8612e435342dd85ba2d7c76e81a91f912d7e0cf819d1d652d3e5af8326812302440b148c58d2e) (ReplayFast.packedGroup 6 0x127c35186a50f7a0b7c47686cd029a24623ded0af0802007ca1846a58a0225943cb8659093e018603093268abb463436640198a0225943cb8659093e176c2ae801921dd1576a9385010f2e176c2af855d0d4a25942528659093e100400f93a28f2f171c366879700be05343b947978b8e549c280879705c21ef40e495c10ee51ef6a87850123de16c23cdc6e711551e5ea9386590d4619ec3cb86cd00de08ec4004797a8a646ba3bdc15f08ba45d23b4c5570185188625e85548823390476889a08737473c93092ca872b10bc23a879b082109962e58a7e82130e540848e9683bf362450c92451b16497c1328b1b248a362c3108b9b07360b1c1678d870cee545c0ef8cbf248a362c310839b17360b3c6c38c0b0772319430289e10c2236121cdcc0b1b1249146c581df197e1bc46c383b918ca0e441bb833107361e5c1f281bf15210e6e9228d8b03be32fc1dc8c65072218845cd87690ef61ef41e98d6d0b5235dc69e80b72a460a6c20381f9115909966c48a191522360c6c4837b04ca2144126910284cb077c65f92451b16497c17c8c65072218845cd82c904861d9c8dc826525120e6c6838d3d1b0a13d464048ad83c23612310cd8903be32fc37391e11b15077e0ef8c0a87631afc31041df83be361c3788d8883bf0d7c17892631b121b9c6c58d830bba077c8ef8b9b12c63a5c1248d3d0f1e22b46bb41df9b121b9c6c58d8324be0d7c178833b18ca0cc450d878d0eee4c4c95e81df16360efc32d82d904964ecc4978963051218641d893b4943736243738d8b24be0e44942815f1aed258e923839706ca16a46b68d7712c62124931824d0db528663788d868f6b45343da88de942f3464290c6e71a3614842d38cf91a2234543268bf106ee515c68148378ee6176a290cd190de6344a0dbc45d0ce602dc96b82490756057c47788eb0f1e1e4485580d523721f0c3a485210546548c93f81b7043610bc09688829057296450b8a928c43103c2ef86d50a3e117441b934f10561efc73b8620942f28cc9578a04907b20f49cc46ab907a289435583bf24be4dea41eca2b142e20f24b1c51f12c5285e50b8a2d143228ac1b28b4d144219dc5118a1f143614049cd86050b4e28746408817144d2d3650b938895bb391c56e83cb079e41aa56ece4726352ab61ef8ec0954339fc37386f117952a561b8815d1da52a363738b7c91271b2419343938726224a53fc5c70ee529063738a4094fb299c32d802912be2f948fa88128053254c01486250c9a3bbc6524a6795ba20b401446a786ee2f72153c2a70d4d00a64a986db0052212252ec65b232d24de1df892f12fd1e0e63f8d7f1b42308c6ab8dc507a61e0c49b468b877e0d7456e865b05b24dbc3458cc12a51295e1bb8bce8efb0ddc1ce83d311261df465086ff2541243650f886902be32ea251c90d11e62fb45f88b4b09462fda479c2ef06ee23ca486c6c30d82345a18cc7df0efe0ddc18c8bff182e2d441ec81f9016e0a6a18cc6c30232243449b8b4d03f20f5418c490d96b2300c05b83db036923fe1df892f15b905ae0b5907a91f7307c6ce8dbb0d86145c1e986bd921a1df235bc5dd0a61158e35e91f30ac618b447f88fb101230b2288c5190d7a144467f856318090e7e35b83d2862b0bbc1cf86bd10be217440a877f20f60c540f9892b1b8928ee329864d1a3d28d6497936f13923fda514c6e71b0127964a9837706f62ba2014c7f3005245cc64e429f816e46e43e1927f0d220a7a4ecc15f05e20dac36d8011109218cc95f49cd902637822adc4d719a50b46168855b1d75158e1cf82ef0a32158c8f94781859e1e02358c3d70d624b223bac9cd0eea0f4a4ebc5df0cda1c424e9c1bf06c6532a49dc15506b10a2e03682350515224e1b29064907b1bc4514482fa3ae24923b9c5c900dd0c26184910c8e831afc4ec473d8c224eca374cddb27190ae68c282b905691ab653e8a7b148a419452b448d81f6444c63991b6878303848d8419b82b64eb2037c56d0b3e01bc0cd8ab1151e0f042d385a514fe2a742468a5d06ca0e5c8328a4923be288c33980b70de22abc33b8631058e4c243b59157107a28d2246c5a5153a169c53f8981149212343788aae891b19648f7921d0c0a271c55643c18dce2aca0cdc06f0ada066c1e08a990b4e2a248a687f70ffa1dfc906848d14ce057c1cb9285147d12362d28aa513023d9c52843c1833601bc2cf856d0b4e16941e0848d0dd200a438188530ff21f0c28c873d23be1ab464086f10e822992356c6f10d5a47bc3028773102e296c1eb8a208ee7298c1eb8a268d5b1ab43a0c3d714511cf63a0800f0de21cf23a0c6f10e7a497c3a083be8e7b1cf45514741a3de24bc302897f238e24ea39eca652192293a374ca570dd20d940af91df22ee521450e448d94f62a3452c845d0a3e0d940af94cf0c4a45e21e0c5a516c215b42d385a51e7e12343a080290ce6337405b87f90fee101c8af91b9102a1dfc1e0867d2422003c301839117160c5a1e0c773148e2a8437883c10e7a0c5a3b9c40f149a0f4c51d47418ada169c2d28f3f091a14648f086d30de20c5c32c91ef243a1814449448d891a1bc40078a968dd3295c53e90c91489123653d8a950cd629ec54695d5016e45b20cdc06f0b3e066c5658ef715321464565856d0cb2487416d8ac515121ae416ec3a50a21)) (q (ReplayFast.packedGroup 6 0x23c6ed8e2708da0d6c00e90e884b300342ab85470d9a08ec031801900ca05c4221808e82e3155c00c813f8b3e176a047c5090dd1019637389351a4a34c46868bf91952146435c86691071018e00685570d9a56a400685d10d51003600680190b4a018c69386e71a49018e031800d0c22006426885a300ca34c46868cff0d72146416e40658dce018e00c85a5001a34b469b864d1a1e29e42d188a71a01003609f80630c22186430d85a50aae00642cf85a3001a0e2403285db011e1a7434b80e91bb6507c32181411ca5023e1ae86190c361844742808f01c6134430c84050b3e096423c86110c0a0f3c0b8425988b61dc42b3815b15361b9c54c41718ff21c0c92e885310c24a846ee817120c227320b8cd9720c23642047c07702820e3c2a3865b0846007c01280a92b4d019600c83890b46186c28486a10d361a54a23838f049e465c1448f591ead003600c859f0aae168c2688619080a018c30882670b4a14d42d9808f02ca003414985db29d2019434e941f0282151c4da8b6b03550196742806501c653b44bf8093a22e52d488f40659d0a186430d8077231a02a4094814108f253b4032938312fe26a475a912312da462a006c01b003a059400c859f0c32101430d86050b4a155c00685090d421a6c34a85d1288e273c7ab810f050a38d4415897f136500362ab85a30c22186400f842300c6176c0b886190c360034920941f01ba0cfc7428092811f00642cf84d10c321014031861b0aae4de404785db0552006c12c935f0d8e05048f3800d2482507ca1d8f5701ba11e466f83d9145d0aa62ab85a30c32184417182a884b3155c2d186190c22007c2118546811f1a6c34a82fb04b2023c1ac42fb8aae00642cf85a30c32184417182a905271a8414942a98aae186c2ed82a901d2376c1ac42e3a3ae058c2118d8e85533a141ac42938ba21cea12ac37906e611ec51f413f8032186420286110c0a169404385a3027e172c4c582551b9a37045598d8106fa47f212ac6d105260954ae442938dce371212ac2550dce36fa12ac64f0d72177c33784590c0a44341fa8805270a215c401882520c220ec2fa8241072212ac0f98f2725e647b434e82a8827f018c2ab88370b46021c30c86110c0a16942ab84d7131604fc2a38407136a4d5412082550526371c6e68dc11ab219ac3298e9485270a4c6a883091aa50a4e22c866f095e1f043e291d1119620ec6dd42559af6360469d86b9052504fe2e480630c36252c2ab86190d42021c00c84050b4a04fc12a82db945235fa12ac48302c30f8c9f9408780321342031c5572b81018632c84630cf21c1c9fe8da527450066031936d010e01bc0308501003220dc00a805d10da46044978045078e074a00cc16100c6006430c85011902196407185cb0b46095424f89b502e2072212acfa50a5605c60a088e482c301bc28081710cb21404640884d02c215d445d416180de16c206bc6971b49021e362801880df140400c861b00c619dc31880e501ae01bc02f80610c32181464095af10da3acc497826d0bb6126c9808255010d035e92f86770c62018c07282c7072219649fe85a70b4a018400c86190c0a140464081b90b96173c08880d710664604aba892f04da36941df849b08ae0d640aa816105c631545c48d3f13c22ff20b0c16105b60bec3c186cf07362e643b68d7a8737271c47d42fb9f124df216dc2db05c726cc1ea8f8c85b72e5c3b68d6e82c30b8c0b08a4718c20b6c63a416182c24df2171cc7f18c6292416dc37d136505863fc8703102a214c42c8c95149a322c5678eac81af039449c406380c2140464088c10ada0e6c03182db0b96140441b85331d8e035c4408873112e222c43e88ab02c220f206bc5010086035c022850b0a6611bc34485b30b6221b429a82e285b701842808c810032018ca82839b1182186430282670cb211bc34485b30cee16942d3808d0b96109c06b8b27106e011402f8ec710da142c9d7808710e20bec44a84df0876087491340878d5621cc44b89e110dd018e1cd8019118215b403086050a023204aae806324be16948f085a70722172c0b2897f071620dc7638931103220b4356888128ae222a031c67b0c620e6c00c88c10a0211bc34485b305b6172c41b80450086005c763850b01ae2314043887105f605fc29a85b080c3018403185010b8a0e6c41b45c58b96018c460455d80be01740e4439b8b8e2302171c87102fe0bea031c06300c30064363806084ab140432c941d04d255d431840638032140403186c5106d01be48988ed00dd018e00c86190c36140464080e304aa018c31887070cee0b8c03b88d502820ca4ad2958f11ca16c2171c5cb0032017c12a80630c62038c280852b28390956071955d04a9021e3cd88a480c7006434b82c701c606e430c861b0c0a140464086c50d8e5784088806100ee0b8c75981411b4a15d4193832900c626d4043839103e64de49ad88e50736129676685c4873726cc78e839b0aba2a542528b988abb298c65d8cbd102e32b2252ca95260634ea1cdc83d0e5628cc53d867307350186022804706510066280865912ca1e5c24f80610a0225943cb84a52a4e006435295e101ca1964351867b0c7e47bc2ae82e307e6536c173835907891576a93850112ca1e5c25280e500320b7c476855c8d4b0064a93850112ca1e5c25280e50cb2) (ReplayFast.packedGroup 6 0x128e4d3840f129d09460978250893f26443788998890326ac37889b088f70ee445e44798f92219ca6c446d921e23440fc898c8887090c2404427881e278a211c42311490dee33d837a8847108c3cd40498092010c0228e208847017c02e8049002e005402180450a36225c21185a5110a07242d3887d02c6103c71044238de6224220ec8290da6116c12191c888330b2450843eb859e20f21dac36506fa290a1d8c4630cba190a1cfc90106ca23a21cdc24907610dee32d892f27664dbc16c8e331372114442243198a320f5a18ac7010a8d0c264fc8b1312e10c060af896b2426199a17dd21312d50b8e8378efd033e40ba16ac363037e0564919878b1d5d0afe68e809d16590aa62078f328527194c2c5425981f6479a12ac0f72429094610e83111105081626684b683e329bc0af8a5483b7111c70f85fb1d6d022e261808a83871144119410788ee063c2748727020d05c60c7928f1ee505ae9fb80252645019632d825080c708fc49e40358b1e4a82014c00d003200d42bc806300ca00a45fd8c1b185e116c8b589e512a61fe432d835d2b5a093c81440298a3215e400c867724be169c17c83910052257c8b487f90f7205ac26b871b07ea2f920b5c57914f9047628493ba80cb018c01a800d0032019433b925f0b4e05c40b58509126e4eec08e837b15bd05c64a98bed1c9e2fd20b5c6770af205ac1dd811d17da2d2c52b8cdd0ca2128a0b5c57914ce23fc1df873d0d15047628c857922d21ff43a587f70fbe1fe43dc83910cee0eec08e837b07b605ac571411d86ba196c8cb811d004a24949b0416b85422b6c57092fd11bd047628c857922d21ff43a587f923721fdc22d835d0cb6093c1f5902912560c645ea40658af22fec60d8bd922d60e741c9811912a61ff45f5835d06f60f6c3a58ae90362093c49d4063806a0194031811c82d31dc43fb87d52aae0c049dc411da4be0e442d38579001a0064290837700520be408e9457188e04fe36188f2823b187c3268531189d02ae377834d287d019601a800d003201941bb85791a5a440c42487f31aea29e2032c03500c70ddc4a94035801a0064032925f0b4e0e44055813f00c6285c6098d47198e194c22c82f1006a366c7978ba51ce62c92031c06317c230045f983650726194c9508bd31092477c72f8b5280c7145c1c886cf06ee018c3ec83bf023a0e4c0b492a1189505a6427884928da458c1b38c7b0e7a2bca08ec77d1875018e18591df02d24a84428884f10921ee43e1916300c632c45ba84590ce602dc66884b523fa101c2078605023a298a031c6530a2e1b3c178803506ce51b47a48ad11766196c754806282d332845c08a3b006904fe367858f2bbe0ddc2908cfb1942145c1788d1f0bba04ec62591df1702016c33980b709da2c2c08486bf0cb60b1c7198d2082771b0c1cf40ab8d9e003400c82f90156163caef85211896145c36183d30d7a347a055c2f924be0eec1c885a7001a006405581e1080e04ec28b813f16a630045e98bf308b219cc05b86c3023212d41da853c827f28ec1bb86db10a2213c3e1877f07a6312c5b183d318b2116433992a28277285c6098d47174a366c1bb84590ce602dc7769102815702ac50b8d9d18262e94636865306ee1b040fc816b0db502ae28b80ab16a63d0c6008c1f17a619cc20781191e6502ae1bb80ab1ee2213c95091031a3d02ae6258c5918f62d8c9508459081e19ac05b8eec80cb003400c953d1a4e194c6128dc107ea226c559406396ae2e745d889d916f100362ab800d0d9a018c2e8814d0f75018e2ab95c1106e018c3738557001a1b34ae085070a12235403185a3003a01946df8d7f18fe355c61192a510be0c5492e8bb72bce4ecc59940658aae003436695c10a0e142446a8063003a1a241d280651b1a04fc64740658a12168c00680190aae1b3400e806309ae53342e495c10a0e235405593b3018216941e383a50a6a1a242d9816900ca0104203811d0a8e099c0a1943d1926203c10b8b2f0bca311409d81c3231505a66a18c5f027f15dc2b140ab83e204fc1d2806501564a5a09fc13f162d02ae0a187010242324c00d80ab107e13445288511153104fe60290c11a85019622d866f095e1efc3e191db10be1dc49528c6880c7155cae0806500c6142441b40658aae0064283813e80c7168c00e8557001a570436685a511aa1dcc2ed84d700c637346cb8de11ad215dc3da406380c63604608837710d2056c54d40638b1e018c6ac8dc1184a237c3dc885106ee4a82031c9e512a64ecc1ae8f232b5900762d28019003a34b46878d3717f619342d18d011a4e0ddca2b401d8aae0034ae086cd0b4a006403185a3003a1aa4ab685070a12533446a877300ca151c0b483a5078e030445781c10dce0f8c68690950a46423a0b4c8d52ada1aa433d93b302e246840ed892b040a0f0498784d102d1081690d82050dde2774459852904631b9c6864205a322234c27184d114020954a1f41db8c42007c01280bd25f505c61188205057e188400f88cc80cb050ca1e8f290242324ca0b82d50036019405e835b011f0f1c49682be803b018c2ab800d2b821b3400c823b003a050c4a5813e803b00342ab854700c6168cae086cd003209644958419083a00748ca81710a1234ac46a81db271a389c0e9401d801a155c2a385a30d9a006409f823b0a12))) (q (q (ReplayFast.packedGroup 6 0x1be0378ab1130e20f479f91df01724324528447f9582480454d406f8de22a22022c47d15462a94ae78aa714b60d940228a9f00de2a742f38a1688fb1bc455244718bae137a174c4f50cf21964174870688c30b6412594ee88bf0df474d4421a6f23d5a1f8d301278e005217bc6f119e90bd661a86f1186d0bbe22f84610df10a96abc9290851b516ca0f428b849e0a349bc828b1ead0a0615783c6840f056c8884169840e169c0b4420799e2081c05c8280840f33c41038281995200640b4cce102d2335a103c343197233c467385dd0cee193c1038ccd19ae22e42108b070cb633142ad86a2840f1694288416999e21b4c2d98ce724be0e4433b8281038a32e42d5845d040e0d0c0b480b7198a52fc2b787f90ffa33743e190c70e96101c93f8b07036a135c9dd82df0226128c2a3420799e20a0465c8ce70bba497c05c91df054a310c1038a630d822fa41778cc50ade1f42103c611040e24ac8d38e32850316a467882f519520a04a8742f58b52333467388290fee1f548a38cc482d30d0c2d984a9198a1444a5f82a529fa1fe205cd1df017216942d386dd08de13fc17a82f70b1e00a40b48c3b0efa2f820b4c95317ca1dc43fc87b924ba254c0b48cef17cd0bde67385dd09610bd60468cc50d4e243205cc0b903be3384667861512a502e605c82f50b521bcc28842f58de6333205cc0b919b6477c61e8ccf0d6e2f8a05cd1df0a3a12a42388c3923be1a14371852101721bcc66b40b98c9e177408c86c307221b4c22d851f105215c43fc87f70ffa1ee43ef92350e964a0429e82f705ea16f42e08041291a11fc23e81b507e201ec38f80b88a4333440e288290ffa1d2c530815b1d5d11c62a5847123ca1f748ed87d30ee2451c668451d8a6a16aa28bc6f50de633c2288ccb919ae338467385f1198913fe6578bdf199a32ec6648cc702d2194ca2b44b198862fa42988cd688e330ec61c9201187d0fb63fe874b10e90dae0ad957286870d0c5468b7e86870dac5b785a906d62dbc1f68b7b0b4e0d0a140c6110d06196423182810e0e3c54759884c87db2de41b58b6f16ea169c5bb8b730d062dc42a5920116da1964231828109ea1c1ca879329190213dc11e8ecf29a50dae5ba836b16ee0fb40378b7916da2dc43b885770e062df44298b4902d24a82210c6050c22205c53143ed96f61bc45be436b96ea2dc4a5f87fd0e7e2dc45ba8b49292220f21a1c6f516ed09c6138919c85b716b42d785452a5d007668686f1003908c61dd925e803b342c6868d090bba08c468782db003a169c0468d0319ee11745f7925f07220d0c64f82f90a6231221a1c15f05e20dac1a1937c85b7077c3798d0c8593078430886750cb629747bc921d07da141c210408d811a0b6c1c4408d9afe144427f808d163228a42588c630caa0b6c65e824506ca1b548ef85a7173234ec1648673016e4b7c084876b00321acc37f8763104e341423888ce89630b6c65e82450daa49943c7878d0efe003400c8d6b1a0a35e42ee86e71b02169c69d928728aa07cc3358516811b023427f865b0a220b6c3738d810b4e497c33b83bf25820b6412593171c66542ca94408d89fe196c28882db197a0d9436a86e71b02169c00c867723be34ec68294df1af228ec0468b990ce6116472f85dd016e092438888490db63c3c3e284730961145e4958d7a8a231bcc0ef437f8cee29720f7c1ef06fd0b6e16d851103be1bcc6bf4511951e14442d28d6a8a23145c63185a71a761444604451ba3721d1a288c5111732212c1e9877f0e89145e17c85a51afa030c5b045118da247846c044ff8de235f227ec63f0c760384746447b828a11ea00ac015106d099600a826489bf00543b944cd802a29fa0b3c01502cd12be00a84fe8957005459a44a3802a1562051c0150145009e00a802683bb00540ee449f802a5762240c0150bd511ee00a890288a700542294479802a5742236c0150e09109e00a84fc884700544a5439f802a49020e5c0150e45043600a91f680ef0054489405f802a235202ec0151291012600a8076808f3c149ab40458de62a92021c4f30b61005600a8047095d005600a8047008600544fa404389be27ca00bc83f09c60d3458140158a3616942d3855d002a108c00b816300921334021804500ba172437785810a41017600a801702c6010c022851b103e0054211801702c6012402380430902127c0ad81bf084e3b0c37884ab12ad011e02e893910da017c00b8423021a0114021804713ba072c48281031305072e373852a808f14ac211805f00ba11b40e5886d008e11ec288851d07120e7ca65404788da144402f805d0396146c29584a308f2011a288c1bf0845128e236805f084601740e5852b24be0eec288851d0716274a23cc6f3137a545448a446d88da0054211801702c6017c02e81c900de02a40868e1a88db169c2d2851b08f611e402e842300be072400a801702c6011402481bf008e11b4251851702b63d144854517802a108c00b81630092010c251840f02b6235c05b8ec2808f011c02180450a2d14ce1c489d28a57017c02e81c910da108c02180451d8e25f44ee81031201148621389988a2f3f1476c81a92021144612582d90cf6266a276d1db26f9109e213895c89bf1bac37389ec88f30eec23c439f873e137c1af893289bf0ddc1cf44cd89462622257c9ef1385) (ReplayFast.packedGroup 6 0x383c6fe843f007e004c2f68def00fe1be202ec449009e37fc031804b0bc617840a0871704b203ac10b8df725ea479c94a8535003603bc6f9802d00a6380424f89411c1e37f421f803f002637bc065807f2159004e2f188cd0026381a029cdf30036177c2ee80531c1e08e40e18dfb1bfa0bfc0ea8291052a02ec6f740539be637dc22480f3103a1c9445f933d1c19013e0318053089204cc700805d1bf2050438b81cb042e08d47078dfb009e382c079881d0e9e04e4082404f80c6013c93c405d80a604cc02e8e00809f051423d81cb042e08d4707804f1bf504ce11d822a821b012c2a9405d8372017204cc18102da06146f58df70f463832029c0991c02014c02ec3e11bf1014e04c8e0100c60434705844b08a601740998e0f0b1208d46fd9279009f00bc2ef85dd00a604b402787b0821b03a40a080991c02382402585e30bbe10ec08685fd009237f410b823d046a00fc7078dfb01e600bc40d88210ffe01643aa8381019a07f46f58def05224f52086c43b0282018c2f085df089a11047078e0701e650cc40d4105a52a37ca06dc0630be502660a1891900c704d46fe816b02860c7c70180db1c0a018c10b821f0436383c6ff810d01d2037c6fc81a71bdd018e3808df3005a036c702816b028604d46fe803f00c6382c185804b0bc617842ef81ff0ebe1d543ae87b3020a08dc0f38dff0456382421d93590e1637ac06280cd13b637bc04c8e0684571124076803883cf05ac08282370616178c2ef81351bfa07fc3aa87011be600b406d8e05063e380c01f80631c16012c8728e0908921c5c1e68df8820b0c2c2f185df026a37f40ff87570e9e036c702816b0286018c70585dd1bf6079c12e822b087610fc7048e0f039608fc6ff810504c237aa115c30b0bc6177c09a8dfd03fe17740b587010ebe20843ae8df3005a036c7028143007e012c38580c5093e182c70740db81b61c046f940db80c6382c21b816b063e380c0a181351bfa0c2c02585e30bc2177c29380c90f4a1e743ca875d0f521cb40ff8203043e086c14882991c1e37fc6f78e6301be111c90c8e071bee104c99284a901b637aa0b5c1351bfa018c705830b0bc6177c700821d03fe1d5c3cf87011be605ac70281e9886e03220b5c30b1c0204d46fe821d0bc6177c0ff875700c6382c3af882101e6383c3808df30e9e04e40b58dfa8273178c2ee82ff03d103ce2ef85dd045610fc30540c98bc2177429383fa80c703240798dfd0642018c70040f38192087410f8e010d96383a064c7011be600b4185804b0bc6177c09a8dfd007e07fc3aa81391bf203cc6f780c90dfa4c847048435085e10f47028e072652383a079c5410616178c2ef81351bfa07fc3ab803f0e0237cc01685e127ea37dc07986fb01ef01f407b41398a820c2c2f185df026a37f40ff8757007e1c046f9802d0bc257146fb80f309fd04d619083231c020f2c7014133845e0172096c5431c0e0104025805308661542031c21d044637f48d68dfa80a717842ef85350a86381c2198414809b086c10f8dff08a6383a025c04b1bf204b46fa81331be604e412a8e008097018c02582591bea04ac5b38df28097012c700813d026a04bc7058df32b7e37d2025cdf7009a012c2f185e10a2237cc09b80f31c16014c40d805588aa1be2029c6cb1c1e015402985df0bba182a288c51102621b24705406380c6382c09b81311be614463808df489ff1bec22ac07f00fa11166f780f7a6da37aa031c0631bea04ac9808df280c70c2c026804b00a6178c2f085df00c637bc22280ef01f603dc6fb8df300fe04d437d8e010eae0c840ff8dfc888b0c2c02a80530bc617842ef9395265a14d470384150f621d740ff844480c7015402985e10bbe03740319395265a14d470384150f621d7427f84459bfa0c847008701026a37ca031c05500a604a42f185e10bbe008c00d811f12c203dc05e82911be612a409a8e01064237f40fe875f0f66104c703844500c6115227fc5e30bbe07f40ff8291061602ec00d900e896354940c2819121050afe111905f044e0874837954d20cd08c625882310b5209340e68677052200442cd84ff02b6353c05b81bf1dd64f5c8669185190a39849f382be89ff166c258824d0a22073492f8391002213fc0df837d2acd14462cd8165118600440e694e489630044258815b1b6e1bc46da44b1896213fe6db8231002216a412692551ab912c63788231002236d412b92550b52356a118c1cd002206fc118824d0b36478446194c0846308c400885a9175e2e3c0ad8581275a1c0c429801106fa440c5dd423184622efc0088dd7039a497c1dd81650a663382118c6f1177e1bc411891e119c108c600881cd0676059429940118022275455c40118a2220f41188aa9157612c455e925f26de0eec55a84570c2a230c326801103bd08c627f823114bd13fea708a0b15522aec1cb824529ee077a118c511107a08c427f451189fe2aa42888a5f05f2292c51b8ab515760ddc32686b7153e16a4540945703bd144627f85110a6a2aec1b2833b0522223492f85a9077e2aa4540830b036d144654f824907422ad451b85110682016c35f878f14162adc8dc865b03c21e4c90e8673097a2a02288ca3705e2231c55444ff957a12c63738aba80df01bc251c6891a690ac61588119081e3d8a037c6f11532275403785a51549)) (q (ReplayFast.packedGroup 6 0x38140058e0b16ce37cc0a7844b1c1217842ef85cf0ac256f429f8deb1c0e034c0c78477085e027c20a8def0f52105c3e394148017004c6fa80371bf2002c07880f500ba37ca005c0371bf20154704843b002637d401e85e30bc200bc02b8df7001637bc06685bd021a1f9c3f686f90f5e02d403d84e91bd611bca1a400b806e37e4a3e8e09006e37e401780571bee012c0318df326da37ac20b84a900f238340698055002637d401e85e30bc200fc0058ef1012e172c008403f8876001c70280131bea1f3c3d984e9007e01fe23783e91c0d01e6069843b0b6a1494083405780c637cc02a843b00ae492c70640578876001c70280131bea00f402585e30bc216f42a987e70df201e403e805680c7004c6fa80631c1a2d9c6fb81a91bde03749f8406380aa004c6fa804b0b6a2d9c6fb81a91bde018c3f38ee680c7004c6fa803d0bc6178407b86f880ab004c6fa802d005637cc6f5936d1bde06a402e402f806e37e470480071c0a004c6fa85350a6e01547038def088212dc1028f77035212a46fb947b1c1a018c016802f1be5018e2da80cd0876004c6fa803d00962d9c6f9852502e237aca1a83f32b7211bc1378da5285e26b46ff402f806e37e40158deb01c600bc6fd81470a92001c70280131bea14dc70389db033208dc366405d96ce37da02bd4451bd500de704843b0b7e015c6f980131bea00b401b81a31bde015402595c280af004c6fa819d034637dc2148dee80ab001c70280131bea14d429b93e31c0d00fe2f085df0a6e1052003c0131bea17842ee8007007e382c21b81e907f237cc23780551c1211d46f5940d120e37bc0d18df880ab001c01f8e0b03d237cc02a81470bba178421b83fb0a4638341fc846f09be166202ac03f1c1617742f08007086e0fec2918e0d00aa01346fc40558bae4dc201fc0070bc217749808df300aa382402b8df90bb200fc1fc83fb08de14a42d08e0c807f0154704844f00ae37e40a780eb0092085c9808df3087210b401f8e0f1c0e1d5c25781990e9e380409c8dfa809b004c0268df480af01547048031002637d401e804b0bba0f8470081671bfe1b2c06a8e0f0d1a10e430740558bc21774003843507f211d46f593011be6283c2948e0d00aa1cc46fc40558bc21774003843507f211d46f5846f002637d4a06801a809b06740d18df71cce37ba003c031002637d43d2879d0eba001c6fc804d0856015c21b8435087210b47058e091c1e381c02a8df3009e038400d4055802637d401e85e30bc203c437c81a300f223346f7404f802637d42f185df029611e41198e012b0e37f2026c0071bf21e540188037802637d401e804b033a068c0d28df71bde380cadd8dff01aa0164113821b045208847008dfd1c1e37ec0ec831d056e48b200dc1a31bdd001e3d2875d006200fc00380371c16149c6f981470216006c6fb40378f4a1d7401f87a10e321e5401880131bea00f402580371c12571c06280e901ba038c02c8dff1bde37ac0268221014237f46fd825d274900de0a787a50eba00fc3ce87a90ffe004c6fa85df0bba03ac22785d90092158410b85350c16390c7078e07095e08cc01b403f802637d42ef8437086a10e42168e0b1c12383c703814f01d6070c2578037833237f470082191bf5001e3ca872d0f3a1ea401880131bea00f42f185e10bbe00dc6f980f1000e1be401f8df7009e37ac03d8def082e0374254841327ca381a027c0370f2a1cb40098df51be6001c2f080310f3a00f42f180f10df2256c01f8df700964db41f98def2306053470082ff1bf609d46ff82270196016201fcdf302ea01fc22240378f3a00c40098df5007a178c2f0935f01de03e437c84551bed006e3ce80131bea00f42f185e101ea0152009c01b0282004c70280630bbe3ca494a92f50be6381c6f985351c1610c45dc923f0191006e6fc8063007e006c03192951be6004c702804b086e149c064879f0f2a1fa4396854f26a614d47bd8df68037018c94a8df3002638142ef801b1c12026406d8e0b086e149c064879d0f2a1ea43969353113237dc0778f7b138214d45dc8e068037018c027401380c6004c704801b006e37e4027c5bf007f17cc7054037803616cc01f8df700c64a546f9804f1bfe05048f3802100ba383c36380bb1c021d4499187291bf600dcade8dea80bb018c97a85350282013c6ff80131c1217842ef85dd045210f4347860910361ea420a8f291c0d006e0319295002638240278dff0bbe177402e91e700361f343a880bb1c1e08a421e868f0c1102ee0108df30d8e38041138139264637ea00dc06300ba479c00d8021007e37dc94a8df30e5202ec70786c71c024c8c6fd9331006e05e46f594451c1902ee3f6806300ba4bd429a92951be600b40278dff0026382406c804b045204b47738e0a80bb013c6ff83e31bf100fe03192951be600b40278dff0026382406c804b04b2324c9f68f7b1bf2380470585350b7e089c21d810d0fde1fb43a987ff108647c409c80f31c0e00fc6fd8e0f1bfa076498540138026382c02e8df90bb21124933871680bb013c029c3e31bfd004e224804f1bfe01746fc80130176050c02940bb9bf2018c024911301c237dc0cf8dee80a70f747004013842e01c4036805d1bf211240278dff00c6178c2f091130242049494a8df7003603bc29a8df300a600b4700849f1282) (ReplayFast.packedGroup 6 0x28fa06fc0df1462169c79640df946628fc25480df0dba00a42d540df8b4a3cb206dc6f30021036684a8fcd0a6e424206aca7700de2b1a069d27526f903464ca80d11a4a36846ab8bb719ae37146df8459016e103c3398249096a1f1446540d181a2350c00e8cc51742363432786b081a324d433b86890a32034406986050d46191432d80d50ee21fe4381816908b6036412488db13ae358a06cd2c515ad035667f8b8507ae32a2069c813142e034c69840d181a2339a069c81719fd03465e183d71ac1033e301935d0c01032632d8e59063616c2060c83d07d6106205ed381299a1aa205dcdc92926023202ec0c10cf23a3202bc14d00b9015602a8056816b0ea418040a18c5253fa04fc4b10915027675c84e280fb134c03e409b800227da017c0e5005d006e076801a813309942cd40978ba611c2045c2850b0901fe231850280fb037c4e5407b8706026a03cc0790b7616e48434079a116170c88f40639b9233c44758d6480bb053c65a4057948629441b789fc80ab01541b8836c80ab2bac1c28c4280a70c3402b405198d6326a026cc7d1c2d012653492f7007f05f44a1401f8002410c0d68f1280034db401f95b3007e392401f810f000200fc011801f209e123c8d2401f800251a4829902300ba415c2df803f1c96033c3808fc3003e535c05e401f8952133c82885370729000601f8149007e000400f804d0002012402e803f0e02151c26785af0bfe08c2026c001009201744ba803f0e02013400f91a500e601ac028853712a201e2028c5ff02b6366200fc08b00e64692000c0491d7e00fc02880630092014c1568e3f044e034401f8701009a04bc07a80e1230a02f414882b7003e015418885cd12ea000403c8b3f0aaa14d42f7811b0eb60802000c627218600040fd40518b46133c0248ebf007e1c04026812f098637542d384a9007a16cc03c842f00f614dc4ba807d07c23afc4e78e610056034c41a942f00a2269203ec14b089654cc200407b885e012401f8701009a04bc07a89cf033a056c7308da3130a034c128805500a21bac7514079a13e05bc7494063a602176a02ed301007d016626282b509fa12ea028c223044e0144aa68e3e80af435c1868fff06224412029c053007e3a2c0b795b3212d0156709906880a7012401f83cb02923afa028d06302de39a2026ce3902de3f5a024d5b3007f00fc41f8049009e03740e4942b029e37c40268055107d013641f80dd231a388c026803f02b601441988c1280a320fc0e680dd231a388c026803f0092013c18783870b460f7c156944c809f3d040ba8e38809b00fc41f80dd279207240e6814f0b6637c402881751c72013474990c324a6181a026c83f01ba01341c3803f00a22bdc8c68e230806013a028c83f01ba07240a78df1025250ac9e4803f1e8203d4028811b218614d40294051807e38c40bd8943107e0374026838727923d048c68e230392053c6f881cd0b66100c39a87f10c0e3874027c04b260a09ac156404d907e01340a683cb1c4501369b3883e807f20fc06e81c9107e0734094883f02823f0c7aa8e4b007e03c402b811b0e6a1fc40a78df1029a388c02780510099015e41f814f1be205047e1807300ab14d429b805392b23872028c21d044640ac8d69026809f16cc0288552809b04a441f81411f863d54725803f01e2046c399803d029e37c4015888327c210c43c48ef31c39012e1ef944c809303749e4403f812a03fc02489f7018e00fa024c0ff012a05d441f80dd0616100c0e4918d0282388c7e18311061e40ac1c382b7101900fe07f8095107e012c01f85cf1be100fe07f809502ea0c2c02585b313ee00ec41f8049009a013c7e185d11dbe00fc01b944c809f03fc04a883f080650ac09b8175005a050400981210e2e507c71180231dbe513411394ad1dd2416429393f70f1101361ce83868097073441f40498a6a0c2c08c92f51f8500fe07f809513ee00ec069818d128620fc0ba802d01d2507c8c681cd025205040a78e230b663f0c0d58df1087601248c58119007d012610e82232056409c155827329b500fe01d802d278648a43c28103066500de04a80ff02ea27dc08981ab0876034c01b902b009200fc18e83df1c4500fe0ba80372056025407f8691058e20fc0e685b301a6135c078812b005a153401f86a91dc6220c70e85351eb5012604a80ff02ea20fc0e685b3025600b401e830b0232462c01fc83f044e08847119345204d00de04a80ff018e20fc09583df1c460a5410d802d007a07348c685b301d6173c76f8df10d2210ec02c82d30f9e0274278402f89aa0a5c136919c80371a64ac4848712cd004e411806d2319002e99d852e800f001c005804d039a37e2005c007009a17446fc40078036002c0038df9002637d40d28e032b76014a00dc0071bf2004c00d8df48017001c6fc80131bea06746fb4007800e38140058e0b089638240098df5007a012c2f185e1029e00bc6fb80f5006e37ac01580d300fa1bec37c8715009e37bc06e8049042e00fc3848df3085e01fca25404f802606a46fa403f8bc2178c0098df5005e37dc07a80371bd600ac01e807d0df61d5c70480d3000e38140058e0b0896012c03682170e12013c21e8e0e806f002c70587311c1a173c126402f800e38140058e0b089600bc29a85cf0ac100be0058e0b2b3a382470685b9000e)))) (q (q (q (ReplayFast.packedGroup 6 0x6960df81c5002106660cc81a18dd61bc46e641999b961b9c6e4418f8dd60bda0c6c6bf10ed0606544817d8de22a1a0bdc16b0a9905e61d6815f069105d6901800082e316040ad91dd277905be1d5840f016e3c620b6c7e10a7905ae36186cf0289059e0b3878f0ff21dea0b3c249053d0586179839d0a3e057c94587431d5d052e24185230a523daa05cc0b90685051617983a90a3e18bcab5851f2a0504f66c8808d1a8635cc22e840f0f4e4df209cd2e500e2238209ac1a703423b12099ca8503463d7a060c2e503820304457412f8e0203ec978809c825b467447a410d82b6160481140c1821a0302094c0b7196d03de537806f155d03ae0168e3c81bb323c068c0d10de6320a068c0d118e203740068c8c81a3323c3798c83191e037464680d1192214d400c85a7189e316c63c916b0ff246e43e180e1187e47845b292df2a460a8420782c9191503861b285e681bb1bc464740d18dce323a067c5810335032e7a081a31d5503164e480e123d6017205fc5ad09f216c2027c37506fa30a2009c14d0025012e01886cc807b14940ef4037839250ac201839f039a004ca0f8037234a173c0e6803d0b4e03aca1586cd04ca00e4acf867d017e169402785fb273e012c5b08164817f00949ad8401094e04b2027c1cd0d9a169c075942b04ca00e4acf867d019e180c1d391d7094204b201ed1e104ca05940274037a34a00f40e480dd2856100c1cf81cd0026507c01b8265017e0f0c1e380c504a60a1444394e6817f02fc573918f1d9902fe70883cb062501fe07b90ea806f507c009942b080607241cf803d268e51ec0e6838f01d6032c1c480dd285600dc03f80bf246204b203fc1cd080650ac03f8b210142143402485911c3225bc795407f878e168c03f84d1280208340338aa0819703ac27d8038818b2b9c05ece111df60f7c07b403da34a073413281cd0b9e03440e480eb01ba0734a158013283e1b348eb803d067e00343088425007100f6009941f01a2100c9ad8f57039250ac1cf80cb039a13444d4816516422c7407586cd02aa037406285b3007a04a41429231064e0c9497295e50a6a38ac05e403d89a206e401e40bd9cda462c09e813728dd00f61c7803d15ce50ec05e878121d5032e07581cd2856032a068c1c901d650ac201839f039a004ca0f82650097013c711942b01a2012c9ab8b411d9504b60258e2281a3388c31c8465009713440254049954202dc0454013839a099401981c901d60374a158403073e507c8d280130092013e1c48ecd007d0126132935706b20e3c01bc65d08c9004e0e685cf04ca13446f88edf289a0f3c1c38013013600dc0d4804e806f392c7aa80371f8500cea0f81cd0806072407580d101ba50ac1cf804902ca0d3c1a691d726b6099420084a7071e13447ab82890c6e0b04371850d00662a82094c4a7227e3a6489d84750a19043e03f83fe8117022c6b286eb1ad1022e37886e71acd017e6a686f11a9500ce1d080328093059402f941f080650ac1cf81c901ba03ac045831d16ce0734068943b07720124573810e823b2d143738b42821f2a84132955b01ee0436743858105a10126024828481ef39bc0c78f808197475c2008265094d022e5b381cd01a250ac36381652742463c1a981eb0c7e1b8c07b840501962b9c04583a525fd03de45a91d70801034601886cb0d51032e4db89bb031a09da05ecae51366364c6068b1f01ee23e400e405f88060ce2024c403084100f697b942b071e2b9c01f89b323ae0ffa01cc5cb001a006404380310d9a18143088b2107e200e4024803d071e39e2024c01d011a3c7410386530e06214c1be86da807b006401886cd001a16c472d892f0cb600e42e5925f009219dc36e83f1164218449a580870d1216cc01480d10dee465c4328e4d0fd602446f88e1d0f12181c2938f408073172c01886cd001a16c492f80490dba0fc400c8b210c224d2c04380390cb624bc0648e5b1e7200f4014810f154900f601e801c80930e4433b80310d9a0fc4308860500320034ae292f527922d8408e810d07120124415403d807a57544a6403da27e3914804913d09123eaa018c031007a142407486c70d5100f68c680318d8e00c201cc38f1d1e3e6c8918ff5223626cc2444031806208ec01c80150a12006427c8165105e1ba201cc0150a12141c26f8031047600e401e80870ddd00f600a869f09f23ce2018c0150a12141c02f84df029200340188e672722021c00080190b6600f406590a71fae03c473580bd2139032e04383e31e1100f67b683e31f0d00c60a480150a12141c02f84df0062032c01e4031810e0064016803104ce3e9c1f481e081970054284850700be00349c8403d89be021c47b84df010e00f41148225043e42c432390c4807b021c26f803d0a16005400c800d0b661a240658841017a04a486c85ef0c1a10fc21c913a807b00f4538412989be210428585b31c520bb40948161245104a61f190f88197142c853896920e63bac21f80cb231648a440583e909050486820903d1f7223f4764410f907a2a245628a77157e02dc20783f51e41043600c800d0dba477c2d3802901a1041e08385230209041e7fc8f170346423a082d5391ff903fe70a8e370346395a07bc5950b26007207acab308fe29e2030c06128bd03be0778a3e81e71bb400840ef9482037e06f8a3d0de2) (ReplayFast.packedGroup 6 0x4c5c8c29349018213240ba40678dc6197c2d385a52422015c92f854d0446099410c80f700ce07fc09e816b0db20f64878416b843215340b58da9053a332a0b5c51f02d604645318cb703f20aa209ec34302d62eaa033c5a70b4a484402b925f0a9a088c132821901ee500406082150b02019c5c98bab02b60fb4aa940f781ee497c86e40f7a4be015c2d390cd027a074c02b80f702c906b61d08397068504f607b81650b4a4f2c13280f7058e169c488838904d22a1c41e8aaf11de299207bd2110b4a169c92f826528024a0c09e854d01ee030209ed2110b4a4aac9728b4e81ef4a0c185821922f604942b480530b02088a060ca8715862a8c0dc883c80af169434480c304ca015c86e85db00d303b49a640578b4a030c344806916c21b8c31f82650b4e00b402b8add035a030403485a501861a245b086e30c7e4844a00805715ba169c13285db09ae18dc332849903da05241ad82890de22b4c0aa850f023604f202bc5a501861a240348b610dc618fc31b921100ae03dc14493452856100c8da40f780d20e3c92b40578d12038c9088057039101be11682e71ead01a634482650dc61694061921100d2176c03786cd044e114410f838911521872037c5a50d12099406180690bb605942d3802d04520cdc19a8389234a109c134883d00de11f40c080f7074207c40de4229a722074a113c6cd08a2433a034c5a70b4a030c01690dd043e1b8ca15840300d20e24443878701c60e7c116918d02820ca2034c5d102ca169497a806882731694ac292110272223a016c02d25e6137a10fc5a50186169c132802d044e1bc410f822919722e5458b83ab06c20e34870422984520d0c56b9081048a0d845db851f28cd08a605b90811df9087e02f821f1b41089e3788e86844b2abc563857d14e906b6649835a826b0b8c09a901305c604d40d68eda8447367c5da8d550372370a0dec0b70a3e11742b582650379087e5d68dab059e02dc1728b2b1bda192c45c421d98be2da463f8055016e192c1218ded0c6908666d5854d179235940dc8de2842f195c20e41eb8cf6196c125892f051e11820f1ca5315362b2c37883931592021caca4199833232ac3738ca8837307e433682b0833306e450b8ca90332329c652864d0de6328c2d38087193a32848a2870310a61b6c1be8a54837332a42d286f3194506663788ca8832b03a49a6418583c60ddc122836706060f2413140bf801a02fc00a41438002050c41f417f8e2636e46e6808d005206620b9c2191b5d00ee01d8dd882871c043774137ab2e004208dc11b026e44ac2928f9e826f149c2918fa28237267c8994101831e33ca067c087014102ce9d08b3c810b3a140429562815702ac0e04095971a16045ca404986ba246c57340419dd61bbc76a87011ca100d602081851d49002e006800b012a16942d1826501160664550804902b6155c06783a1037900b68c292f30bb5002e04a85a50b460994016800d0016050c2c081988017003401685cf0ba2025400585a50b46099429a85b3006a022c0cc815b019e160482b8ed51f86414c38180a107e224a42568ee710c23d543f3810302021cbc17a9171023500d6006802d0b9e174404a85a50b4609942d981550372022c0cc80cf0b0202843fe873f006a0d74a2b81950c921b9c9664035819e1c0c42987fd0e7e02842c0853506fa1bc4a478f13223e448c01a8137016605fa0a1c417000100b600680950016169413281990aae16040b98015005a050c37741d180021bba0dec7f90ffa1f0c3a5927f0366135c0dc85da812b003404a41bb876e0c9a04ac00b0b4a168c13281990aae05cc0ad80a12af61c0c43087fd0e7e022c04a8cd90cde45c430b414384ca168c0dd93c523ae002c00a81c10722050c04e86370c7a1a0447a8f110a8d06ee73384170bb50256050857b04ca06ec1db83270026025400a41bb8af6022c93d8aa082e706640ad816507123b34821857b0141050e9188351278a04b42714095805a0702005c7010015010674f81731d3900b673380008017002c2d2800d0331002e00581d10081002e13285a300824c5c2a281431c5636f404a85410a6a16cc00a84d702b6408c82b90511eaa06ec0de8431005a002c827852707ce1c3c1fb93a908b6444432791c0828701040a181d18282460a0a1c57b0b0215042d2801509a2365c280862880830994110883f02ca02740f58265044220fc8eb8165013a168c2a0801507820fbc2a281d10082169429a8143043e39d42188223163a0f4410e8e61090604dc06382168447112420042178b661c3c10b84230141087e2c0857b043d08860a08036843f0e946cb421d862a3db202ac055043e2bd410e808715f5015602a8aff0dce2bf202ac9fd00aa2b34579815b043e2bd42d382650b4a2bbc0ba8af1016e19cc76a916d26b6101c207933315f101568f0805515d6087c57a8afd0de22bec00c8af30bce2bb210fc6f315f908763788afc843729ac0378a868433046464d420d8cb219e438384f705d102e641487f90cae298c22180b8840f0d84122920480b3016415c4201882220620ffc39d0a9907f61ce83a50fad07ee98a828e83d70f2c73d41e9838a0582099c1331f923b740d7907883cf1b4c0a241d986f20dcc07741d58cf60a9a0e1c6050385072e1d291f28387171c025414b8296120c84d85251ec9)) (q (ReplayFast.packedGroup 6 0xe5c1d0839d00f628d40688cf50166326a068c01f0a5a0e8403d8a35073a0e5c3798ce3191202ce1c7943a80f72f043798bcc803f497c928801f0de61bc41d08bbc803f0e840b5400780ae0e741d083a5072e0f440038aa1020201ec00f927680f715343788c9a803f015c1cb83d1079e001c08083a115420e9400f805711b2028200fc057003e377c3788de0803f015c69a800b11ce07cc105801f0a1a04d4045807b0de2440c6f2938f1b5901ee6f48de71b5e508c40b817e803f055402b82f5003e37a46f394230cc201ec059800b1b5d02ce29a955f2b4501ee330864f1022474440387391062125c3498196803f1bc44f8807b0141001e1d083a5072e015c0438019003e055400380b3179a20f44718b87178a2d7403d8ba2816728d4056838f287602cc022819916122fac0f78ce8800f0e741d284d914a6326c6298a35000e452439f88552206034200fc3a500ae007c0fe84d9289e094c51a8ef4803f015c00f83551c75007e02b8397074a0e841ce8175010e28d493b838b000e01145f58ce9054a070c00f417599ea2f3493b8c9a817b325c05e816fa4ee33c20b6c6f5190d05ae03986f5177d01f603e8f38817702ec2bd85811b2502f66f483a3179101ce5e486f3177901860a380bd00c200fc00c944080c302f416384f900e6475c0308401028e053c4d980cf003a447c6339474817b051c0a6870725ee02f20b3c273123505862d38038827313d40b04135a8764dac1c7411d931e2ce4712410d99c236dc18c8bbe800f04343738007142904360868139023a1bcc091c12301aa077c580839702be53dc4168f84823b048c06a86f303be20b48f0895328ae2c3458886590b524a7c106410d800e015c1c8812301aa01145028f3f0b4e280c05b94570ce6457c31286450c92135c6728a11058e1f6a003c0d5037e0474091815b02ce1bc40b5810d0b4a05b409a8b29000e019c2d385cf15aa06f458a41358b4e04d20b6c11d0246059c132816a821b015c2668581021a48c4845416b8b0206fc06a81cd0b36422c84b886b0219059e08e81230b0206fc06a839100ae07342cd838f2115047637386f301aa2cec0bf8b2302b60a4c58786f1003204720b0d25f0cb249bc0ea413b8de608c209cc6f30271001e091838b000e05943788a95160904e63788b3682471b7437986f1165a2cc4014808c81eb1bcc3738c2a81ab0df41bb80ee808b058406a80191a6a001c06a8019158e1cac02b85a70b4a0e44544804501ea29448ef883d02ce2ac207ac6c30daa051455840d5800e03d456585a70246035207ac0070dd603d4563400782460e2439583650de6004437880ef027234d42d28045000e147c5574007800e0bc436a813b149e477c41e83d7155d04e609c817d0de600442d38d3482c300444ea86f302462b1a09ec1cd034a422a091c72b01ea004437981cd0ec20e2412f8122827303d406d412382ca518c80b40f5801a011400c80870e561b5407a812314ee2afc077838904be0bc409a85a715961aec09c85d52976454454c41398bba006453b80310d9a1814a218a98826b17442e780388247003402280190e560d940918a73143e2aaa091c0ef010e1cac1b291031092458c3f9884f0eee21443b3925d02460064a7d800d008a357c0c2883d027a04e48a28a088247169c043872b06ca1b9c560910310a2213c42487670eee458c0918a15030a03ba091c4f90b4e03d400680450e561204497814d02820f1419381e281eb0064043872b0246169c27c80150a92157c2e3848112fe0e2c0b2904301ea1b9ca314123801a011400c80870e56048c5398a7714d619341b286db10921fcc8a28a6e8247003402280870e5604d45448abf0bba05ac41e816d1596015c8ef83911562294428f815f05e605841ed812282db1164337839925d2217ca838a13125e4ecc26b86050c221d04562416b8f6e2ac209ec72b06ca2a0c8818851109249748b18139140649943738a4523be2a2a09cc1eb274e4eca09ac4cd010e1cac1b2838921160f8488086c90061030617d884680cf0eec02bd251242216942d3805700ce497c0608d651b562f246f18dc9016e1afc20785f70b0607cc089832c81ef55ac67840c1818203dc0339211280204e45a740f782ca0306060806724be0994371865f0c6e03dc02b92110b4a169c95581350ba205ac0b6813d02be06b4825416d8b4e1694908805700ce1b8c92f826501824aac07b86370cbe04d42e8816b0dae16045328581107a16043588a8682d718dc66a8bb51aaa05ac1d580b7040a213478f8f1b1e2e11cc6914135826a05b466a8bb51aaa0eaca9d416d827a057c8258d291da904f61a18a63025232dc43d8cca826b1b6436b813d109a05ac09a834314c604a465b8ccb03a6103c35f81130b0504d60e9815f022604d45e38b931756103c22e86bf0a3e1f8c822833d068d04d60af813507560f8c80c416b99aa367c5da8d5502de370a09ec1d3022604f435a86b30d5e05ac66a8d9f176a35546e18d230492103c45b816c82d715f45c181990d6233f209ec13d19aa2ed46aa8dc31a4609241d595370bbe399209ec57d1706066467e8d2f0736285a060d25f04ca1b8c02b92110b4a169c98b918524064bcc01693490a924c0441f8aaf15862a8c10d82250319019e02b92110b4a169c92f854d04321b8c132822300ce) (ReplayFast.packedGroup 6 0x843b485a7014a00540348fc7037e0602052c26500421da42d381950eca3f92024c0210dea0084167804900c60a4403780a505ca07340d294e1071e41b2052c3b9190e0e441278359185208c40d2835d0662369c1f294c507a501be37880208093018c1a683b9004227540e686f1034a1bd46438231009e3dec7f48da6804302ec01080a500de035437981df0b4a037c06980f7009205ea069c0bb00de008437981df0b4a037c05289810a9a034c08bc15b10ea49cc1b5403980720052075c12b01d504560b0801482270354458410195ce3a3a019c14d006503de0378cc281bf01bc6b840d380de2a5a068d177068a1894a3f40bd8cb23c52024c06f009236544b980a50616477c2d38b9f1a821edc0db40bb809201bc6ca40a5811a01be01086f300dd01d69e2835a80df01bc02480ba80df02f40528d9f017a01bc02b802101a2011403a83bd01a501d603780d1008a02f42d38bb51aaa01d466a40d38a9a397466a40d1817a2abc03780bd130215343ba8c20817b00842bc806f014a02c405e80d11996019c2d38bab24f6352a068c1bf02b6008406a805707220dac0b887fd0c461d2c06988750a9a169c4c091df02520d0a05ec0df014a01bc01080bd008a2a8c4c0813f0a9902f606a815b29221cdc39f87f310aa3cc205dc0a5004236b46e58c351a6a5244675836a816303545a340a580920294037800b159102962d2806f802201bc2cd81cd037e309c0818f6d278a1c040e8406f93460082024c6e7004100ee9ad883e80430124296806f23c20084563804904ae37245e4927b007501be5638cf11b9205740248dd7038e095c0e681650b36408a024c02100162b1a01dc5a91ac900860108165007500866e480490042325c03792ad1bd101be56380bb074a00ec0aa8021192e36ac338876f1792082c33140499b5635940378de90d76012401d81550042325c56381bf074a0ff49748bc910c2218c10583b728761d243cc8de306ba06cc0d889230162044c0f9832b05760cbc16383e480df01240108c970772018a024ccf11aca00ec0108c971b562b1ca30807517924c740378de31bd219ac1b48c328077008464b803b1bd201246eb898100ae33c41de85a7179235945638075837e0d8c98140499b9200ec6f48021192e477c9558bc919e2057c6c9830725661ff49068e71158d00ee3768dc901ee03440248dab0d76008464b92a7026a00ec20381cf02022f240f992ef00ea1fd201dd2a701ee03446d58049017a216c8ed937d08b601d40f9803b020101d622d8d3308ae18cc024867f1b560294953952d0dba04541e2807523a63a1a08ac021192e49dc678820726d62d0a05ecdab0d76008464b92ef179249dc05e403b83e603dc6d5851f0d7614e429e8115022e044c2f780a5254e54b46eb80490952008464b89e713d634cc279815709ce1f2c3e38759007605149be870310c24bbc36f8bc9040618b493b81d7108e33c20a2c9e713d618cc17781f503ae2f24423816e807710ec35d803b09de0514069874b0c5640920abc0490042325c267881f0652004c5634145807613bc0d941359b9236ac0528de320c2216c8ed851f0289040633f860281ef02946d586bb0042325c3ee87df23b6217497786df179218ac93b80f681a336ac35d80d102264f2c29d8549020202f605e8cf0820302940108c9724ee0d6c12782e51d0e0c5c4848d9281a302940108c9701a233c493b835b0c7618fc12782e51d0e46fca5c8a0c81a336ac05ec179186501260248d64814b1b740108399017901266d5866f0d760e9436f885b23b601246789157014a55ac6e440a58c660d0461940498cde36ac35d83a50dbe218c3cc88610e9221743ea885f2372008464b89e724ee2f2405b92df1686093c5638359186606fc02481b3036a055c0898d930206161c6eb80d103e60ca4197814900260f944ee82c727ae099405240d1816e19bc35d83a50dbe217c8dc922b05460a6c204840d048e0b3416590b480df00848ef8c9680430c2c09a8de9020216ac18581351bd204046eb8dab01a247840e28bc9075e046436183171b9201bc01081750a9214ec3f2874b254e4b6a0bacdd7039a3f5c2db8fd4804317cc09392f5004217fc25e933280df04d46f4830b1b5604046eb80d11b9247840ba83170d0607145e481191bc607e4037817d25b217cc65a812482fb375c0be8fdd23c615c4699406f80de247a0bec2e51d0e3f1c7ed9267042505d690886e30d0608620a2cdc9158e02ec2b24135958e36ac0df8dc902b60ecc25f87430c5613b2080c5a71aca36ac2a68dc900ae0e4408c851f08ba04041dd8bc9158e02dc0ad956882031b4c361814519e103466d5854d19e20b54563407b954a04645284075979242146d54073939e4f145c8406f80ea084a031c06300ae53d2031c07b00de018c92f851680c7034403785350dc61a0c928925f2422015c975807302021bcc0e280628203375c6e98d5b137e035414e81b681a31bd403d40b38de22efa03dc057046101be37186830c7e18dc928925f00ae01ec2a080b306a64aac0e6838f0b3608c4a008dbd00de17fc99a8288816701ec371863f24be4844246835a80f71b8c341925100ae01ec0e680b325a61b8a059c35d00ae480c126859b015501ee371868324a2015c9549203049a166c0e681c0803f001c1d2801f0a5a))) (q (q (ReplayFast.packedGroup 6 0x31d42728c5118fe00c4414812b00ca1fe4155876716d252bc52840638b52003c2d38062806316a40078135095231d42728c5118fe325401880b9042e0eec5b44065824a05d425e806e80c703543798c4d18de287c63b4049826a034c02481b1049e5252024c0b313d2169c09a800f00ca04fc05481f3097204fc04a8ddb01a606e403281cd14da167402493df06ba0d3405581430be604da024c0951882059a007c5a90b4e003c0b8812908c604e40f880d7017900c602480310d86079a018c5a70b52018c19d83bf027201241c884a900ce00c42728c5105e20d7c4ce406782be018c1c8806710d203442b98c4c80cf0cec1da40498b4e16a4031833b077e04e41c88a1701c231d41798da7016a03040248b2a8063169c018404984820372018cc2903d22f5a014c029130200e2014c031005200e2018c5cf0ba20452014c06704ca169c04385a5006200a4024403180621b2c0a885cd123201ba024d07f020e3c2c9018049207206747f74107833e068c81c8f7b1fdd0416082810702d61494802904f03523c9a0b5d0031e4a06a482641079d4e3cec0d48f4e820b21e42938f411d5606a47aa40d98c7201f406c40ff805a128a06cc9c90349031e46e810480db27144bb402b83a62c0c7ba813310fe070407f806d0056062425e84b71dc2106c4b49095057e041c063922880db04cc43f89d1038203fc0158189057e3b8420d909501b2031c8c5405d869a034c127936d02d601743d5806d188207820b5c1d7235a05aa0acc15928b905fe8fc85b082f3060c755417782fe16042bf8d368023013c00840c581a6017406281be82b350240c581911eb90516127803882831bc43758c3681eb03d461441219e1a010676b80408073059401c40cb831606444bb4041a72e3f2a001cc150006249c4bc81830195000e0018c5d0d1e0baa01ac035008100e61c480990072129402289cf04d21c049b6811c80c306940a240398712073401c80570dc21294022800b04ca17442e785b3002650ac01b806b0282051c01f817726da00a41de806103de07ea030c9ff007e0214026817901a611bc24d86431366467c046815b024100e60e684a5008a07f401b814704ca17442e78159037e018401c4159831e02840ac9043208214947a541fd839a12940228265078a00dc71d81471e0d07ee28a869113fd07e62d7800b0b6107de134883f04e20a0c0fd41f5836216ba06ec0d3016606c2014c5a500ae16cc01480dd0de207d206ec02d07221bc40fb80dd1b1a303c6b986b718d107de6668ce717d21adc62140dd81ba0cc48648c1881bb057c2728bd729125142014c6dd003207dc06e8029003a035450f8c070662318206ec1f70b66021c00c832f03f20cc463484e501ba31448a695570fee0bfc75e41f9985a2fe460792012356204a0fbc6dd011a00a40facc23066231fa010c74d004100b6344802c80d31a24034406180c2008208ac115004104e609c8020817f02fc01041eb83d600820f9c37f004107c61068020810b021401041ef8d124372043c0870041022e344808a811f023c01040318062008201cc0390041012e0258020818b0314010405d80ba0082064c0c90041006e00d802083db1a248a141e385b600820f0d4ef0041075e230802083ab297401041cf86f6008206bc0d70041006600c8020801b00340104029805200820e4ce830041071e3448aa0838728d401041bf925e0082050c689014106f673e802083731c34010406580ca00820dbcced004106ce2428020817b02f401041b196be00820d6ce85004101360268020834b0cfc010419b883e00820ccd5170041065e9f38020832b0c6c010418d8d1228e20c2c6892aa906063238020801f003c010417d925a00820bdc68915b105e6ac4802082eb07840104171aa1e00820b7c46d004105ae15e802082c317a4010415da8be00820abc7210041055617c8020828b1414010413f89f6008209ad25f004104c67198020825724ac01041298e0e0082093d1a300410496308802082331a7401041178d2e008207bc67b004103b633c802081bf19dc01040d38cb6008205dc2e1004102ce16c8020814b140401040a389f2008204ac2df004101ee351802080df1aa4010402da3c201ec016806f0b4e028a037c06f005a2edc051802d172a20f44c08b69037e066c0ad87fd0e963abc2d28bac80f702541dd807a812b02542d3802d01470084378816a812b00b405180670b4a260479f89fb012a008405286f1176d02962c0815b08ba2eb41f6937c814700b48f0807b077220f416b89fb04622efc5d38117175d01ee01686e300421bd434280570165017e100826880930494093806b12c100b601082cf052201243b480690de2169c031802d0b4a0ee402f80b701463b6c1f081bf1df201ec96c8eb0814701242d3829100c600843b4802d00be02dc16780691e061bc42d283b9072250ac97a85d11d623c0426d807b014a046429b8c511dfe09944bd84b7043a008c01280a2814b01242d3829100c600843b4802d00be02dc16780691e0616942d983b9072206fc3788c75132e264c76d92f51d6204c42e88f0109c213748c581f71b420a6c28d889c80d306549a680ed0029017e02485a70b4a017c01082cf0092169c03183b90522029403481190de2317a052c5a70b4a049497a9391250609943b2892080d3) (ReplayFast.packedGroup 6 0x2b40b081f8807700cc01580390006040400d81cd103209a49558359092602044ef864103c60472019c003071d00ae38093c500360734126859b03a1006e00d802b16ce000c1c7801b26b60994001802b07e6100c0b2898128760a349a380130442040403f8329041e00cc023817480670ca42fd8ef3009626cc3c0402b84ca006c001802b011202040b180f9071e138a015c01b0076001400d805900360594001802b002e1eb41c780328077006c01593fb002900ae021801b8006002c132801b0ba200ec93b838f02024cbc0158268808f3a24372817a8077000c1c5897f139e09a4040802ba796047200dc01b04ca00542af8003234a0e3c134401b84ca000c1c78039006e04040358147007e0d6402380ae800700ec00d81650056000c8c7401b80aa013c02a8039049e00acab881cd0132277c271806508d601e4364801b0a25019601c824f005655c40e6809900aa03d40ef81031ec23e6c2c98760809f013c376845e80ab00ec015930702c900ee015891b007100d600081aa805700e4015803b28320ee42d6402b8056173c00993c7044200e4193834d01fa00ec3668055065200dc03589810ba20994a15840303f212a401a95cb041217e425591e309a2000201ac013007217442e7825d0032021c06280c916420414af08789011a026c76f84eb02b6392a015c039007600d41aa802b002a4fd44494035807209944c0803b069a0edc032883f04f23d1c01a8087155a4b640e84035907e4db401a81c7123a02dc0fb84c10115019638081d1019e021c02bc57b034100ee0058039008a003401c8155039a034c01c824f06ba166c12681f90336184c0558701023e05bc01d940104fe0c8c0ee4045805a277a020c1b715b900be02080cb0381003e0d9859c8013015c0228abf00ae2ac4017800f003229dc0048acb010e0034552851f22d21c0c43086bb113e228c36f862d10122a62022c05700120e94565400f80ae0194004c00f071e015c50981d9005e2ac4014859b001204f2007c04500ae2ac40178067159600a40f9800f01b21d840e68f3f157e03bc35b8aa50b5200242cd94b71511019e02b8ab1049e00bc033819b02ae131c0ba8ac50d7219a402b8a7703962a62033c02f00ae2ac40338a8901e6003455286bb0a3e0b72033c087001101960798aca80b700841db81c280af1b9c06d80d5005e00a400c8a791566254c54d40438b9a17440218029017d010e002802f81fe0112002c02b246205942e8802b000a55c41a8858c8057399c2e685d104ca00ac0218057013e138c47a8491005e0292021c5d11cce00ac38081211eea0f54099402b8016399c2e685d104ca16cc02187011eea04cc02d83cb0055016e47a8779030e18fc03a404380ae002c02d804311e9016e1ae85d104ca007c464402f8142052c4d9818b034e05e2002c5cd04ca001491884e3005e006c1578068800b48c473385cd04ca138c47a801900b63054366868d000a056202dc26509c650940a288f5092a0a1c2e683910472109c3638153025e0592019c26500c600cc032806e80b34e742ed4033806609942ed93fb02b21a34503403384ca4db473389550d22064a001c039003a00b4132834d07224d6c019800300ce56ec02d8059009205dc04e8701287d019e01c8265069a0e441428bdb00e208dc11c810b013a4d1c366400384ca23d4a1a8917263e4db40418dbd01ca058c00180658d8a176a019c039003a00b40fc826506a20d348eb935b07621974279937509a64d2488589171b7a058c0198687080100ce3c3932300064d1c01986cc80b700e400e802d08be0166375801d80720d441a6802903f2055c00e805b15cd007601c835102ae03b4051826500160d348eb8059019202b40328b67268e049c0de89b309a2024c00e406580720d440ab800b0146016406480ad04ca0e4404e8063a73a005202cc26500720d3402480590176025403b40598f5a02640394049809200e4905918f05190126a0f814f039a03a4161840328564f248c6803906a2099402c8063005a063402481410946028400589b302063bcc7cd8f991e6e3df47cb85930a6e31d41888f8a80c700e400c805b81a60a2a02cc6cd04ca174407482c32b7606141f987fb001a021c0db84671eee440488f8f131fea3e6c89190d1223610ec06680f10a6e094202ac3290376076a024c1ef2b522222010c0d3049607ac05981bf038601640c08020801f00c40078029026a012402a805b190e05a463f8c5f07762da4634856f24f6294202dc00f005216ac014813a80ab0cec01c4049801e00a42d58535026a0e4406f91df02aa0154024805b1aba04340ef405b838a016c031806702260192033c1c508ba23ac4a38b5a80cb350c38e8c0480b7355c5db8c231b7e02dc33982f106be48f402d81090f1e1e343c88b33058e0f7c16582cd0f861ddc3a480d3032e04c418281b509ae3714075840b0965018e4a2856f11d6350a024c0d50052037c37981df009202c44a286d71a9e30746d88673016e0bc491e805b02121e3409182c707be1ddc0cc83050c0a14a417e4055805205a406a86f319b6333c0ef8e4f1965003e007803102aa00e2024c04900aa0bc42cb8baf1b6636da02acb55185253ac60e40499776373ca758db0806300b401c400f801e1bc400785a702d9003e2548135001e16a4024805500c6)) (q (ReplayFast.packedGroup 5 0x4f14000400584ca0004006800500c5003600080150006002c00c8087001a3dec0078017038202b400dc021078d003e000801526da138c02e838e80170594000c015001e00a400f80030072000401883c706b5000600a800f005a00e4005801b0052000400192f500b60f1c013401b805a00940118015001e00a4069801f02de07e2007c1cd0062000c007801b0002005406f805f005a000413c859b107d003e00a800f005a034c00f81f480370f1c00d4031802a00b4000800301ee073c0fb81be801f00b400f8001002a037c0ca800f03ed00b61c780150072007c1ab802d006200041348003099a05f424e859c8063005400180e302fa0132016c001103204040e68265007d007e00080150c7e00c4019801f005a206200fc0330c7e0054016803100020d74019838b0696007c4784033802a190431f80328063190431f8015006200ce0ea8038806318fc31d80150072094c1468127039900b626a808480370d5401c40018132006c088800080370054001801b252a021c0e8401b80064a540164001802a00040ae8003252a006c01681472b6e4f4c9b88060805b09340e8401b802a00a40fc4001800207940008003252a07340e8400180064a5400a808703a256dc00580150052000c0e880350002174403781ad03f207247ad808e802b006c132800b005a000c0189295006600dc00a81d1018600ea01bc043006100ce5b38058806300c40508033003609940d0815b0af63d540818140806700cc0b2801b0016000c132802d006e011407287ad04fa09e4136931f02fe126c140918e808b00dc00d800b00063dec132804509c6005c8d984cb09a6096c1c74045806e028400d8265001600b42e7942b03da1bac023835d069a09ec03e91d7008a043c0fc404788be012201bc0a10036002c0018f7b04ca00b401b834d0dd6050422f81031f021a4402340378142006c00580031ef60994016803726da020c02780e30dd6463478283530282461c08180470d223e0c79a81af08d1013e4578691061100de00d8265005a2284362802d00360994050800b00063dec00a86eb006e05340a08103008e1a447c18f351efe3e1c1878050808f000c79e8fab0b2605ca022c0070235010e0a38036805b006c2e8801b012e001401c802d0086011441f81f709a9010e01c802d0086039c782804509aa0a3c1419570808b13040fc40438036025c0018005139e00e4016800b071e052475f8355078e010c1ef8e3e808726bc748403b80ae0282019c02d02c900ae015809909c609349b68dbd287d00ae2cd8268803700c44ef4003803600e4022802b006600e40aa803b00360734001809909c6) (q (ReplayFast.packedGroup 3 0x565c362807a800700540008003003a0732001c1cd001a03a400980430006000412c800b002a021c00c941f080650ac0a78ddb00960d4c0db8117023204941ae94390b3e5004108807d058a014c146800704e6046c49f8bd0801b000400a81cd003250d4aee8403035a002c1a9838f01a60a24a008f56800b002c00a8003001a006c00093c5001a0404000834d000a00aa006c099000a0004001800d001e005c889806b003e138c8c782b2803f00140018001001a003c00b93ed19261b3407d8091002a0d3c02040178002005400b835d071e029c02e80c7015601b42db803c802f138c04f936d005d003e00285ac801b) (ReplayFast.packedGroup 1 0x4801500060014014824d0b3600049e2800b01be04d41c8834d06a202749b6812d1b7a50fc080801101a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29627 : (runProg 6 (evenMask 217) (s29627,get4 s29627 0) p29627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h106 h109 h111 h122 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29627 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z7265,(R u1 Z6 1)⟩,⟨Z942,(R Z4756 u78 78),Z942,Z942⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5365 u90 90) u109 109),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R (R Z2661 u113 113) u123 123),Z6493,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4012 u78 78) u106 106),Z7442,(R u65 Z202 65)⟩,⟨Z1121,(R Z4852 u78 78),Z1121,Z1121⟩,⟨Z1949,(R Z5487 u109 109),Z1949,Z1949⟩,⟨(R u117 Z2845 117),Z6842,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z447,(R (R Z4308 u90 90) u126 126),Z7693,Z447⟩,⟨Z1305,Z5108,Z1305,Z1305⟩,⟨Z2070,Z5662,Z2070,Z2070⟩,⟨Z3333,Z6976,Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4586 u106 106),Z663,Z663⟩,⟨Z1518,(R Z5250 u109 109),Z1518,Z1518⟩,⟨Z2358,(R (R Z5767 u106 106) u109 109),Z2358,Z2358⟩,⟨Z3577,Z7108,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7302,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4775 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,(R (R Z5393 u90 90) u109 109),Z1813,Z1813⟩,⟨(R u53 Z2723 53),Z6736,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z251,(R (R Z4042 u78 78) u126 126),Z7474,Z251⟩,⟨Z1154,(R Z4871 u78 78),Z1154,Z1154⟩,⟨Z1972,(R Z5524 u109 109),Z1972,Z1972⟩,⟨Z2904,Z6889,Z2904,Z2904⟩⟩,⟨⟨(R Z540 u79 79),Z4366,Z7757,(R Z540 u79 79)⟩,⟨Z1375,(R (R Z5155 u106 106) u126 126),Z1375,Z1375⟩,⟨(R u57 Z2102 57),(R Z5682 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4626 u109 109) u114 114),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z5275 u106 106) u126 126),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R Z5794 u109 109) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3635,Z7140,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3854,Z7357,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R (R Z4798 u78 78) u90 90),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5427,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6768,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z332 u79 79),Z4174,Z7542,(R Z332 u79 79)⟩,⟨Z1179,(R (R Z4893 u78 78) u114 114),Z1179,Z1179⟩,⟨(R u111 Z2011 111),(R Z5546 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z3014 57),Z6913,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4490 u114 114),Z7838,(R u68 Z577 68)⟩,⟨Z1469,(R Z5182 u114 114),Z1469,Z1469⟩,⟨(R u111 Z2222 111),(R Z5713 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3460,Z7049,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z4658,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1601 u96 96),Z5297,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2473 64),(R (R Z5827 u109 109) u114 114),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3683,Z7182,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,Z7403,(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4820 u78 78) u114 114),Z1088,Z1088⟩,⟨(R u53 Z1891 53),(R Z5464 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2807 53),Z6789,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4250,Z7643,(R u68 Z367 68)⟩,⟨Z1224,(R Z5077 u90 90),Z1224,Z1224⟩,⟨Z2040,(R Z5570 u126 126),Z2040,Z2040⟩,⟨(R u111 Z3257 111),Z6937,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4553 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1502 32),Z5211,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2290 u106 106),(R (R Z5741 u114 114) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3527,Z7072,Z3527,Z3527⟩⟩,⟨⟨Z873,(R Z4702 u126 126),Z873,Z873⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5332 u90 90) u109 109),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5862 u114 114) u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3721,Z7229,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,Z7279,(R u1 Z17 1)⟩,⟨Z958,(R (R Z4760 u78 78) u109 109),Z958,Z958⟩,⟨Z1770,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1770,Z1770⟩,⟨Z2689,Z6545,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4018 u78 78) u109 109),Z7448,(R u65 Z212 65)⟩,⟨Z1125,(R (R Z4857 u78 78) u126 126),Z1125,Z1125⟩,⟨Z1955,Z5493,Z1955,Z1955⟩,⟨Z2859,Z6848,Z2859,Z2859⟩⟩,⟨⟨Z464,Z4326,Z7708,Z464⟩,⟨(R Z1314 u58 58),Z5114,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2076,(R (R Z5666 u106 106) u114 114),Z2076,Z2076⟩,⟨Z3351,Z6983,Z3351,Z3351⟩⟩,⟨⟨Z667,(R Z4592 u109 109),Z667,Z667⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z5258 u106 106),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨Z2362,(R (R Z5772 u106 106) u126 126),Z2362,Z2362⟩,⟨Z3589,Z7116,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7321,Z35⟩,⟨(R u4 Z989 4),(R Z4780 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,(R (R Z5401 u90 90) u126 126),Z1817,Z1817⟩,⟨(R u53 Z2727 53),Z6740,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4046 u78 78),Z7484,(R Z276 u78 78)⟩,⟨Z1158,(R (R Z4876 u78 78) u109 109),Z1158,Z1158⟩,⟨Z1977,(R Z5530 u126 126),Z1977,Z1977⟩,⟨(R Z2910 u128 128),Z6895,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,Z4396,Z7771,Z546⟩,⟨(R (R Z1391 u89 89) u123 123),Z5161,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2154,(R Z5691 u126 126),Z2154,Z2154⟩,⟨Z3417,Z7018,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z716 15),(R Z4634 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1565 15),(R Z5279 u114 114),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u111 Z2444 111),Z5807,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3642,Z7154,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,Z7365,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4805 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),(R Z5444 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),Z6774,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4190 u90 90),Z7580,(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z4900 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,(R Z5553 u114 114),Z2016,Z2016⟩,⟨(R u124 (R u122 Z3094 122) 124),Z6922,(R u124 (R u122 Z3094 122) 124),(R u124 (R u122 Z3094 122) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4510,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R Z5194 u90 90),Z1473,Z1473⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨Z3465,Z7057,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4670,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1611 32),(R Z5308 u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2482 111),(R (R Z5833 u109 109) u126 126),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3690,Z7191,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3978 u78 78),Z7419,(R u68 Z167 68)⟩,⟨Z1103,(R Z4825 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1909 117),(R (R Z5471 u106 106) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z6802,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4260 u90 90),Z7647,(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R Z5087 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2052,(R Z5576 u114 114),Z2052,Z2052⟩,⟨(R u64 Z3272 64),Z6941,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4560 u106 106) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1506,(R Z5220 u126 126),Z1506,Z1506⟩,⟨Z2320,(R Z5752 u126 126),Z2320,Z2320⟩,⟨Z3536,Z7076,Z3536,Z3536⟩⟩,⟨⟨Z888,(R Z4714 u126 126),Z888,Z888⟩,⟨(R u65 Z1689 65),(R (R Z5338 u90 90) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u58 58),(R Z5871 u126 126),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3726,Z7238,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,Z7294,(R u65 Z22 65)⟩,⟨Z967,(R Z4764 u78 78),Z967,Z967⟩,⟨Z1787,(R (R Z5381 u90 90) u106 106),Z1787,Z1787⟩,⟨(R u124 Z2697 124),Z6713,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4024 u78 78),Z7454,(R u65 Z219 65)⟩,⟨Z1129,(R (R Z4861 u78 78) u106 106),Z1129,Z1129⟩,⟨Z1963,(R Z5498 u114 114),Z1963,Z1963⟩,⟨(R u64 Z2879 64),Z6859,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4338 u109 109),Z7739,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1349,Z5141,Z1349,Z1349⟩,⟨Z2080,(R Z5672 u109 109),Z2080,Z2080⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨Z671,Z4608,Z671,Z671⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨Z2366,(R (R Z5781 u106 106) u126 126),Z2366,Z2366⟩,⟨Z3595,Z7124,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,Z7337,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4788 u78 78) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R (R Z5410 u90 90) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z6744,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z4130,Z7508,Z281⟩,⟨Z1165,(R (R (R Z4881 u78 78) u109 109) u126 126),Z1165,Z1165⟩,⟨(R Z2001 u47 47),(R Z5534 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2926 57),Z6905,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4414 u126 126),Z7783,(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R Z5168 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2161 u58 58),(R Z5700 u126 126),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4644 u109 109) u126 126),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1571,(R (R Z5286 u109 109) u114 114),Z1571,Z1571⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R (R Z5817 u109 109) u114 114),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3649,Z7168,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,Z7379,(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z4811 u78 78) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5452 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6781,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,Z7593,(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),(R Z5065 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,(R (R Z5560 u109 109) u114 114),Z2022,Z2022⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6926,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4529 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,(R Z5199 u90 90),Z1487,Z1487⟩,⟨(R Z2266 u60 60),(R (R Z5726 u109 109) u114 114),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3493,Z7062,Z3493,Z3493⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4678 u114 114),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R Z5317 u90 90) u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2489 111),(R Z5842 u114 114),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3707,Z7195,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3990 u78 78),Z7428,(R u68 Z171 68)⟩,⟨Z1110,(R Z4842 u78 78),Z1110,Z1110⟩,⟨Z1933,(R Z5475 u114 114),Z1933,Z1933⟩,⟨(R u53 Z2821 53),Z6821,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4282 u90 90) u109 109),Z7656,(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5093,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R Z5582 u126 126),Z2056,Z2056⟩,⟨(R u64 (R u32 Z3279 32) 64),Z6953,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z655,(R (R Z4566 u106 106) u114 114),Z655,Z655⟩,⟨Z1510,(R Z5225 u106 106),Z1510,Z1510⟩,⟨Z2350,(R Z5757 u106 106),Z2350,Z2350⟩,⟨Z3543,Z7082,Z3543,Z3543⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4719,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1718,(R Z5354 u90 90),Z1718,Z1718⟩,⟨Z2623,Z6069,Z2623,Z2623⟩,⟨Z3732,Z7248,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,Z7298,(R u65 Z27 65)⟩,⟨(R u4 Z973 4),(R Z4770 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R (R Z5388 u90 90) u126 126),Z1799,Z1799⟩,⟨(R u124 Z2709 124),Z6727,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z242,(R Z4033 u78 78),Z7459,Z242⟩,⟨Z1146,(R (R (R Z4866 u78 78) u106 106) u126 126),Z1146,Z1146⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨Z2895,Z6874,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z512 15),Z4353,Z7746,(R u15 Z512 15)⟩,⟨Z1366,(R (R Z5149 u106 106) u109 109),Z1366,Z1366⟩,⟨(R u57 Z2089 57),(R Z5678 u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7002,Z3375,Z3375⟩⟩,⟨⟨Z677,(R Z4616 u126 126),Z677,Z677⟩,⟨(R u32 Z1557 32),(R (R Z5269 u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5789 u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3619,Z7132,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,Z7349,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4793 u78 78) u90 90) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5421 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z6760,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z304,Z4154,Z7522,Z304⟩,⟨Z1175,(R Z4885 u78 78),Z1175,Z1175⟩,⟨(R u111 Z2005 111),(R Z5540 u126 126),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z3010 57),Z6909,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4476 u106 106),Z7804,(R u4 Z563 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5176 u126 126),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2210 u47 47),(R Z5708 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3452,Z7044,Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4650 u114 114),Z758,Z758⟩,⟨Z1592,(R Z5291 u109 109),Z1592,Z1592⟩,⟨(R u64 Z2468 64),(R Z5822 u109 109),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3675,Z7178,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,Z7393,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5456 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),Z6785,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4238,Z7633,(R u4 Z353 4)⟩,⟨Z1212,Z5072,Z1212,Z1212⟩,⟨Z2032,(R Z5565 u109 109),Z2032,Z2032⟩,⟨(R u64 Z3174 64),Z6933,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4545 u126 126),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5203 u90 90),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u124 Z2276 124),(R Z5731 u109 109),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3501,Z7068,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R Z4690 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5326 u90 90),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2498,Z5849,Z2498,Z2498⟩,⟨Z3713,Z7204,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z175,(R Z4004 u78 78),Z7435,Z175⟩,⟨Z1116,(R Z4848 u78 78),Z1116,Z1116⟩,⟨Z1942,(R (R Z5482 u109 109) u114 114),Z1942,Z1942⟩,⟨(R u117 Z2835 117),Z6829,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4298 u90 90),Z7678,(R u65 Z418 65)⟩,⟨Z1296,Z5097,Z1296,Z1296⟩,⟨Z2064,Z5654,Z2064,Z2064⟩,⟨Z3317,Z6971,Z3317,Z3317⟩⟩,⟨⟨Z659,(R (R Z4581 u106 106) u126 126),Z659,Z659⟩,⟨(R u32 Z1514 32),(R Z5229 u114 114),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2354,(R (R (R Z5762 u106 106) u109 109) u114 114),Z2354,Z2354⟩,⟨Z3568,Z7093,Z3568,Z3568⟩⟩,⟨⟨Z935,(R Z4732 u126 126),Z935,Z935⟩,⟨Z1735,(R (R Z5361 u90 90) u126 126),Z1735,Z1735⟩,⟨Z2646,Z6309,Z2646,Z2646⟩,⟨Z3738,Z7257,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7267,(R u1 Z7 1)⟩,⟨Z943,(R Z4757 u78 78),Z943,Z943⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5368 u90 90),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R (R Z2665 u113 113) u123 123),Z6533,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4014 u78 78),Z7444,(R u65 Z206 65)⟩,⟨Z1122,(R (R Z4853 u78 78) u114 114),Z1122,Z1122⟩,⟨Z1950,(R Z5488 u114 114),Z1950,Z1950⟩,⟨(R u117 Z2846 117),Z6843,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z459,(R Z4310 u90 90),Z7695,Z459⟩,⟨(R Z1310 u58 58),(R Z5109 u114 114),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2071,(R Z5663 u106 106),Z2071,Z2071⟩,⟨Z3337,Z6977,Z3337,Z3337⟩⟩,⟨⟨Z664,(R Z4588 u106 106),Z664,Z664⟩,⟨Z1519,Z5254,Z1519,Z1519⟩,⟨Z2359,(R (R Z5768 u106 106) u114 114),Z2359,Z2359⟩,⟨Z3579,Z7109,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7303,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z4776 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R (R (R Z5395 u90 90) u109 109) u126 126),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6737,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z264,(R (R Z4043 u78 78) u126 126),Z7475,Z264⟩,⟨Z1155,(R Z4872 u78 78),Z1155,Z1155⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨(R Z2906 u128 128),Z6891,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4374,Z7759,(R Z541 u79 79)⟩,⟨Z1384,(R Z5156 u106 106),Z1384,Z1384⟩,⟨Z2147,(R Z5683 u109 109),Z2147,Z2147⟩,⟨Z3412,Z7010,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4628 u109 109) u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1562 32),(R Z5276 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2432 111),(R Z5795 u109 109),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3637,Z7141,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,Z7358,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4799 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5429 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6769,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4181 u126 126),Z7568,(R Z333 u79 79)⟩,⟨Z1180,(R Z4894 u78 78),Z1180,Z1180⟩,⟨(R u111 Z2012 111),(R Z5547 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3015 57),Z6917,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4498,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R Z5188 u126 126),Z1470,Z1470⟩,⟨Z2224,(R (R Z5715 u106 106) u126 126),Z2224,Z2224⟩,⟨Z3462,Z7053,Z3462,Z3462⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4660,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5301 u114 114) u126 126),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2474 64),(R Z5828 u109 109),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3684,Z7184,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,Z7407,(R u68 Z164 68)⟩,⟨Z1098,(R Z4821 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1900 117),(R (R Z5465 u106 106) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2808 53),Z6794,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4251,Z7644,(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z5079 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6938,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4554 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1503 32),(R Z5214 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2316 u47 47),(R Z5745 u126 126),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3528,Z7073,Z3528,Z3528⟩⟩,⟨⟨Z882,(R Z4704 u126 126),Z882,Z882⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5333 u90 90),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5864 u126 126),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3722,Z7232,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7281,(R u1 Z18 1)⟩,⟨Z961,(R Z4761 u78 78),Z961,Z961⟩,⟨Z1771,(R (R Z5375 u90 90) u106 106),Z1771,Z1771⟩,⟨(R Z2690 u60 60),Z6549,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4020 u78 78) u109 109),Z7449,(R u65 Z213 65)⟩,⟨Z1126,(R Z4858 u78 78),Z1126,Z1126⟩,⟨Z1957,(R Z5494 u114 114),Z1957,Z1957⟩,⟨(R u64 Z2876 64),Z6852,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4328,Z7723,(R (R Z487 u78 78) u90 90)⟩,⟨Z1341,(R Z5130 u109 109),Z1341,Z1341⟩,⟨Z2077,(R Z5668 u106 106),Z2077,Z2077⟩,⟨Z3352,Z6988,Z3352,Z3352⟩⟩,⟨⟨Z668,(R Z4598 u114 114),Z668,Z668⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z5259,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2363,(R Z5773 u106 106),Z2363,Z2363⟩,⟨Z3591,Z7118,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,Z7328,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4782 u78 78) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5402 u90 90),Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6741,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,(R Z4048 u78 78),Z7490,Z277⟩,⟨Z1160,(R (R (R Z4877 u78 78) u109 109) u114 114),Z1160,Z1160⟩,⟨Z1984,Z5531,Z1984,Z1984⟩,⟨(R Z2911 u128 128),Z6897,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4398 u114 114),Z7772,(R u4 Z548 4)⟩,⟨(R Z1392 u123 123),(R Z5163 u126 126),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2157 u58 58),Z5692,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3418,Z7023,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z717 15),(R Z4636 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1567 15),Z5281,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z5812 u126 126),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3644,Z7159,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,Z7366,(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4806 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R Z5446 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6775,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4194,Z7584,(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),(R (R Z4903 u78 78) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2018 111),Z5555,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u124 Z3098 124),Z6923,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4512,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1475,(R Z5196 u90 90),Z1475,Z1475⟩,⟨Z2243,Z5721,Z2243,Z2243⟩,⟨Z3467,Z7058,Z3467,Z3467⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4672,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5309,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2484 111),(R Z5834 u109 109),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3691,Z7192,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3982 u78 78),Z7423,(R u68 Z168 68)⟩,⟨Z1104,(R Z4838 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1913 117),(R Z5472 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2818 53),Z6807,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4266 u90 90),Z7648,(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),Z5088,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2053,Z5577,Z2053,Z2053⟩,⟨(R u64 (R u32 Z3273 32) 64),Z6942,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4562 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R Z2321 u47 47),(R (R Z5753 u106 106) u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3538,Z7077,Z3538,Z3538⟩⟩,⟨⟨(R Z911 u90 90),(R Z4715 u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1692 65),(R Z5339 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z5989,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3727,Z7239,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7295,(R u65 Z23 65)⟩,⟨Z968,(R (R Z4766 u78 78) u126 126),Z968,Z968⟩,⟨Z1788,(R (R Z5382 u90 90) u109 109),Z1788,Z1788⟩,⟨Z2698,Z6716,Z2698,Z2698⟩⟩,⟨⟨Z225,(R Z4029 u78 78),Z7455,Z225⟩,⟨Z1134,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1134,Z1134⟩,⟨Z1965,Z5499,Z1965,Z1965⟩,⟨Z2882,Z6865,Z2882,Z2882⟩⟩,⟨⟨Z493,Z4342,Z7741,Z493⟩,⟨Z1358,(R Z5142 u114 114),Z1358,Z1358⟩,⟨Z2081,Z5673,Z2081,Z2081⟩,⟨Z3359,Z6997,Z3359,Z3359⟩⟩,⟨⟨Z672,(R Z4613 u126 126),Z672,Z672⟩,⟨(R u32 Z1554 32),Z5264,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2367,(R (R Z5784 u106 106) u126 126),Z2367,Z2367⟩,⟨Z3596,Z7128,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7339,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z4789 u78 78) u90 90) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),(R (R Z5413 u90 90) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z6746,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4134,Z7512,(R u15 Z290 15)⟩,⟨Z1166,(R (R Z4882 u78 78) u109 109),Z1166,Z1166⟩,⟨(R Z2002 u47 47),Z5535,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2927 57),Z6906,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4416 u126 126),Z7787,(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),(R (R Z5170 u109 109) u126 126),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2162 u58 58),(R Z5703 u126 126),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4645 u109 109),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u15 Z1572 15),(R Z5287 u109 109),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2454,(R Z5818 u109 109),Z2454,Z2454⟩,⟨Z3651,Z7173,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3878,Z7384,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R Z4812 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5453,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),Z6782,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4228,Z7595,(R u4 Z347 4)⟩,⟨Z1205,(R Z5067 u114 114),Z1205,Z1205⟩,⟨(R u111 Z2023 111),(R Z5561 u109 109),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6927,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z595,(R Z4530 u114 114),Z595,Z595⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5200 u90 90) u109 109),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2267 u60 60),(R Z5727 u109 109),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3495,Z7063,Z3495,Z3495⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4685 u114 114) u126 126),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1618 32),(R (R Z5319 u90 90) u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2491,Z5843,Z2491,Z2491⟩,⟨Z3708,Z7196,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3992 u78 78),Z7430,(R u68 Z172 68)⟩,⟨Z1113,(R (R Z4843 u78 78) u114 114),Z1113,Z1113⟩,⟨Z1935,Z5477,Z1935,Z1935⟩,⟨(R u53 Z2822 53),Z6823,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4286 u90 90),Z7661,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5094 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2058,Z5583,Z2058,Z2058⟩,⟨(R u64 (R u32 Z3280 32) 64),Z6960,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨Z656,(R Z4573 u106 106),Z656,Z656⟩,⟨(R u32 Z1511 32),Z5226,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2351,(R (R Z5759 u106 106) u126 126),Z2351,Z2351⟩,⟨Z3550,Z7086,Z3550,Z3550⟩⟩,⟨⟨Z917,Z4720,Z917,Z917⟩,⟨Z1724,(R (R Z5355 u90 90) u109 109),Z1724,Z1724⟩,⟨Z2634,Z6129,Z2634,Z2634⟩,⟨Z3733,Z7251,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7299,(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4772 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5389 u90 90),Z1803,Z1803⟩,⟨(R u124 Z2710 124),Z6732,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z243,(R Z4034 u78 78),Z7463,Z243⟩,⟨Z1150,(R (R Z4867 u78 78) u106 106),Z1150,Z1150⟩,⟨Z1969,(R Z5508 u126 126),Z1969,Z1969⟩,⟨Z2897,Z6884,Z2897,Z2897⟩⟩,⟨⟨Z517,Z4355,Z7750,Z517⟩,⟨Z1367,(R Z5150 u106 106),Z1367,Z1367⟩,⟨(R u57 Z2091 57),Z5679,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3376,Z7003,Z3376,Z3376⟩⟩,⟨⟨Z678,Z4618,Z678,Z678⟩,⟨(R u32 Z1558 32),(R Z5270 u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R Z5790 u109 109) u114 114),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126)⟩,⟨Z3620,Z7133,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,Z7353,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4794 u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z5423 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z6764,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4158 u109 109),Z7527,(R Z328 u79 79)⟩,⟨Z1176,(R (R Z4887 u78 78) u126 126),Z1176,Z1176⟩,⟨Z2007,(R Z5542 u106 106),Z2007,Z2007⟩,⟨(R u57 Z3011 57),Z6910,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4484 u109 109),Z7808,(R u4 Z564 4)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R Z2212 u47 47),(R (R Z5709 u106 106) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3454,Z7045,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z759 15),Z4654,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1594,(R Z5292 u114 114),Z1594,Z1594⟩,⟨(R u64 Z2470 64),(R (R Z5823 u109 109) u114 114),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3677,Z7179,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3882,Z7400,(R u68 Z159 68)⟩,⟨Z1070,(R Z4817 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1879 53),(R Z5458 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2783 117),Z6786,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4240,Z7634,(R u68 Z361 68)⟩,⟨Z1215,(R Z5073 u90 90),Z1215,Z1215⟩,⟨Z2033,(R Z5566 u114 114),Z2033,Z2033⟩,⟨(R Z3183 u58 58),Z6934,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4546 u126 126),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5206 u90 90) u126 126),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u124 Z2278 124),Z5734,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3503,Z7069,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4692 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5328 u90 90),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R Z2506 u128 128),(R Z5852 u126 126),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3716,Z7215,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4005 u78 78),Z7436,(R u1 Z176 1)⟩,⟨Z1117,(R (R Z4849 u78 78) u106 106),Z1117,Z1117⟩,⟨Z1943,(R Z5483 u109 109),Z1943,Z1943⟩,⟨(R u117 Z2836 117),Z6835,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4305 u90 90) u126 126),Z7683,(R u65 Z424 65)⟩,⟨Z1299,Z5098,Z1299,Z1299⟩,⟨Z2066,(R Z5655 u109 109),Z2066,Z2066⟩,⟨Z3319,Z6972,Z3319,Z3319⟩⟩,⟨⟨Z660,(R (R Z4582 u106 106) u126 126),Z660,Z660⟩,⟨(R u32 Z1515 32),Z5231,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2355,(R (R Z5763 u106 106) u109 109),Z2355,Z2355⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩,⟨⟨Z938,(R (R Z4752 u78 78) u90 90),Z938,Z938⟩,⟨Z1736,(R Z5362 u90 90),Z1736,Z1736⟩,⟨Z2649,Z6361,Z2649,Z2649⟩,⟨Z3739,Z7259,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,Z7268,(R u1 Z8 1)⟩,⟨Z950,(R (R Z4758 u78 78) u106 106),Z950,Z950⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5371 u90 90) u126 126),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2666,Z6537,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),(R Z4016 u78 78),Z7445,(R u65 Z207 65)⟩,⟨Z1123,(R Z4854 u78 78),Z1123,Z1123⟩,⟨Z1952,Z5490,Z1952,Z1952⟩,⟨(R u117 Z2847 117),Z6844,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z461,(R Z4312 u90 90),Z7701,Z461⟩,⟨(R Z1311 u58 58),Z5111,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2072,(R (R Z5664 u106 106) u109 109),Z2072,Z2072⟩,⟨Z3339,Z6978,Z3339,Z3339⟩⟩,⟨⟨Z665,(R Z4589 u109 109),Z665,Z665⟩,⟨Z1520,(R Z5256 u126 126),Z1520,Z1520⟩,⟨Z2360,(R Z5769 u106 106),Z2360,Z2360⟩,⟨Z3585,Z7112,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z7310,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4777 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,(R (R Z5396 u90 90) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2725 53),Z6738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z270,(R (R Z4044 u78 78) u126 126),Z7477,Z270⟩,⟨Z1156,(R (R Z4874 u78 78) u126 126),Z1156,Z1156⟩,⟨Z1974,(R Z5526 u114 114),Z1974,Z1974⟩,⟨(R Z2907 u128 128),Z6892,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4382 u106 106),Z7761,(R Z544 u79 79)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5157 u109 109),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2149,(R (R Z5685 u109 109) u126 126),Z2149,Z2149⟩,⟨Z3413,Z7011,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z711 15),(R Z4629 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5277 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u111 Z2433 111),Z5798,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3639,Z7143,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,Z7363,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4802 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5430,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6770,Z2753,Z2753⟩⟩,⟨⟨Z334,(R Z4182 u126 126),Z7574,Z334⟩,⟨Z1181,(R (R Z4896 u78 78) u126 126),Z1181,Z1181⟩,⟨Z2013,(R (R Z5549 u106 106) u126 126),Z2013,Z2013⟩,⟨(R u124 (R u122 Z3092 122) 124),Z6920,(R u124 (R u122 Z3092 122) 124),(R u124 (R u122 Z3092 122) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4505 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨(R u111 Z2233 111),(R Z5716 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3463,Z7055,Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4666 u126 126),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5302 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2476 u47 47),(R (R Z5830 u109 109) u126 126),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3686,Z7189,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3889,Z7412,(R u68 Z165 68)⟩,⟨Z1100,(R Z4822 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R Z5466 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z6796,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4254 u90 90),Z7645,(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R Z5084 u90 90),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2050,(R Z5572 u114 114),Z2050,Z2050⟩,⟨(R u64 Z3266 64),Z6939,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4557 u106 106) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1504 32),(R Z5216 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2318 u47 47),(R Z5748 u126 126),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3530,Z7074,Z3530,Z3530⟩⟩,⟨⟨Z885,Z4706,Z885,Z885⟩,⟨(R u32 Z1627 32),(R (R Z5334 u90 90) u114 114),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2576,Z5865,Z2576,Z2576⟩,⟨Z3724,Z7234,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,Z7283,(R u65 Z20 65)⟩,⟨Z964,(R (R Z4762 u78 78) u114 114),Z964,Z964⟩,⟨Z1776,(R (R Z5378 u90 90) u106 106),Z1776,Z1776⟩,⟨(R Z2691 u60 60),Z6553,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4021 u78 78),Z7451,(R u65 Z214 65)⟩,⟨Z1127,(R (R Z4859 u78 78) u106 106),Z1127,Z1127⟩,⟨Z1959,(R Z5495 u114 114),Z1959,Z1959⟩,⟨(R u64 Z2877 64),Z6854,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4330 u106 106),Z7733,(R (R Z490 u90 90) u106 106)⟩,⟨Z1346,Z5131,Z1346,Z1346⟩,⟨Z2078,(R (R Z5670 u106 106) u126 126),Z2078,Z2078⟩,⟨Z3353,Z6992,Z3353,Z3353⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5260 u109 109),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2364,(R (R (R Z5777 u106 106) u114 114) u126 126),Z2364,Z2364⟩,⟨Z3593,Z7120,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,Z7333,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4783 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5406 u90 90) u114 114) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6742,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4122,Z7492,(R Z279 u78 78)⟩,⟨Z1163,(R (R Z4878 u78 78) u109 109),Z1163,Z1163⟩,⟨Z1987,(R Z5532 u106 106),Z1987,Z1987⟩,⟨(R u57 Z2921 57),Z6901,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4406,Z7778,(R u4 Z551 4)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5165 u109 109),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R Z2159 u58 58),(R Z5697 u114 114),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3420,Z7027,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4641 u109 109) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1569 15),(R Z5283 u126 126),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z5813,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3645,Z7161,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3875,Z7372,(R u4 Z149 4)⟩,⟨(R u117 Z1056 117),(R Z4808 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5447,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6779,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4206,Z7586,(R u4 Z341 4)⟩,⟨(R u32 Z1190 32),Z5058,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2020 111),(R Z5557 u126 126),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z6924,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4514 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5197 u90 90),Z1476,Z1476⟩,⟨Z2246,(R Z5723 u126 126),Z2246,Z2246⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4673 u114 114),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1614 32),(R Z5312 u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2485 111),(R (R Z5837 u109 109) u126 126),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3692,Z7193,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3986 u78 78) u90 90),Z7424,(R u68 Z169 68)⟩,⟨Z1105,(R (R Z4839 u78 78) u106 106),Z1105,Z1105⟩,⟨(R Z1919 u109 109),(R Z5473 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2819 53),Z6814,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4270 u90 90),Z7650,(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),Z5090,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2054,(R Z5579 u126 126),Z2054,Z2054⟩,⟨(R u64 (R u32 Z3274 32) 64),Z6947,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨Z653,(R Z4564 u106 106),Z653,Z653⟩,⟨Z1508,Z5223,Z1508,Z1508⟩,⟨Z2348,(R Z5754 u106 106),Z2348,Z2348⟩,⟨Z3539,Z7078,Z3539,Z3539⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4716 u126 126),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u65 Z1698 65),(R Z5352 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z6053,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3729,Z7243,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,Z7296,(R u65 Z24 65)⟩,⟨Z969,(R Z4767 u78 78),Z969,Z969⟩,⟨Z1789,(R (R Z5384 u90 90) u114 114),Z1789,Z1789⟩,⟨Z2699,Z6722,Z2699,Z2699⟩⟩,⟨⟨Z228,(R Z4030 u78 78),Z7456,Z228⟩,⟨Z1135,(R (R Z4863 u78 78) u106 106),Z1135,Z1135⟩,⟨Z1966,(R Z5501 u126 126),Z1966,Z1966⟩,⟨Z2891,Z6870,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z500 15),Z4344,Z7743,(R u15 Z500 15)⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2082,(R Z5674 u114 114),Z2082,Z2082⟩,⟨Z3372,Z6999,Z3372,Z3372⟩⟩,⟨⟨Z675,(R Z4614 u126 126),Z675,Z675⟩,⟨(R u32 Z1555 32),(R Z5266 u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2368,(R Z5785 u106 106),Z2368,Z2368⟩,⟨Z3613,Z7129,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,Z7341,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5414 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),Z6749,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4142,Z7515,(R u15 Z296 15)⟩,⟨Z1169,(R (R Z4883 u78 78) u114 114),Z1169,Z1169⟩,⟨(R Z2003 u47 47),Z5537,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2928 57),Z6907,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4418,Z7797,(R u4 Z560 4)⟩,⟨(R u124 Z1429 124),(R Z5172 u114 114),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨Z3430,Z7041,Z3430,Z3430⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4646 u109 109),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1573 15),(R Z5288 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2465,(R Z5819 u109 109),Z2465,Z2465⟩,⟨Z3671,Z7176,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3879,Z7386,(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R Z4814 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,(R Z5454 u106 106),Z1865,Z1865⟩,⟨(R u53 Z2762 53),Z6783,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4230 u114 114),Z7597,(R u4 Z351 4)⟩,⟨Z1209,Z5069,Z1209,Z1209⟩,⟨Z2026,(R Z5562 u109 109),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6928,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,Z4538,Z599,Z599⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5201 u90 90),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2268 u60 60),(R Z5728 u109 109),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3498,Z7064,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4686 u114 114) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5321 u90 90) u114 114),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2493,(R Z5845 u126 126),Z2493,Z2493⟩,⟨Z3710,Z7197,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3994 u78 78),Z7432,(R u68 Z173 68)⟩,⟨Z1114,(R Z4845 u78 78),Z1114,Z1114⟩,⟨Z1937,(R Z5479 u126 126),Z1937,Z1937⟩,⟨(R u117 Z2833 117),Z6825,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4288 u90 90),Z7663,(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),Z5095,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2059,(R Z5586 u126 126),Z2059,Z2059⟩,⟨(R u64 (R u32 Z3284 32) 64),Z6964,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨Z657,(R Z4574 u106 106),Z657,Z657⟩,⟨(R u32 Z1512 32),(R Z5227 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2352,(R Z5760 u106 106),Z2352,Z2352⟩,⟨Z3563,Z7087,Z3563,Z3563⟩⟩,⟨⟨Z918,(R Z4729 u126 126),Z918,Z918⟩,⟨Z1729,(R (R Z5357 u90 90) u114 114),Z1729,Z1729⟩,⟨Z2635,Z6193,Z2635,Z2635⟩,⟨Z3735,Z7253,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,Z7300,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R Z4773 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R (R Z5390 u90 90) u109 109),Z1805,Z1805⟩,⟨(R Z2715 u114 114),Z6733,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z248,(R Z4036 u78 78),Z7464,Z248⟩,⟨Z1151,(R (R Z4868 u78 78) u109 109),Z1151,Z1151⟩,⟨Z1970,Z5521,Z1970,Z1970⟩,⟨Z2898,Z6885,Z2898,Z2898⟩⟩,⟨⟨Z523,(R Z4361 u126 126),Z7752,Z523⟩,⟨Z1372,(R (R Z5151 u106 106) u114 114),Z1372,Z1372⟩,⟨(R u57 Z2093 57),(R Z5680 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3380,Z7004,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z706 15),(R Z4622 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5271 u106 106) u114 114),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),(R Z5791 u109 109),(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,⟨Z3632,Z7135,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3840,Z7355,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4795 u78 78) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z5424,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6766,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4162,Z7531,(R Z329 u79 79)⟩,⟨Z1177,(R Z4888 u78 78),Z1177,Z1177⟩,⟨(R u111 Z2008 111),(R (R Z5543 u106 106) u109 109),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3012 57),Z6911,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4488,Z7819,(R u4 Z566 4)⟩,⟨Z1458,(R Z5178 u114 114),Z1458,Z1458⟩,⟨(R Z2215 u47 47),(R Z5710 u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3456,Z7047,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z4656,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1597,Z5294,Z1597,Z1597⟩,⟨(R u64 Z2471 64),(R (R Z5824 u109 109) u114 114),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3680,Z7180,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,Z7401,(R u68 Z160 68)⟩,⟨Z1076,(R (R Z4818 u78 78) u109 109),Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z5460,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z6787,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4245 u126 126),Z7638,(R u68 Z365 68)⟩,⟨Z1218,(R Z5074 u90 90),Z1218,Z1218⟩,⟨Z2036,Z5567,Z2036,Z2036⟩,⟨Z3211,Z6935,Z3211,Z3211⟩⟩,⟨⟨Z609,(R Z4548 u126 126),Z609,Z609⟩,⟨Z1500,(R Z5207 u90 90),Z1500,Z1500⟩,⟨(R u124 Z2285 124),(R Z5736 u126 126),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4694,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u32 Z1623 32),(R (R Z5330 u90 90) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5855 u114 114) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3718,Z7223,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4008 u78 78),Z7439,(R u1 Z180 1)⟩,⟨Z1118,(R Z4850 u78 78),Z1118,Z1118⟩,⟨Z1945,(R Z5484 u109 109),Z1945,Z1945⟩,⟨(R u117 Z2843 117),Z6839,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4306 u90 90) u126 126),Z7689,(R (R Z436 u89 89) u105 105)⟩,⟨Z1300,(R Z5100 u126 126),Z1300,Z1300⟩,⟨Z2067,Z5659,Z2067,Z2067⟩,⟨Z3327,Z6973,Z3327,Z3327⟩⟩,⟨⟨Z661,(R (R Z4584 u106 106) u126 126),Z661,Z661⟩,⟨(R u32 Z1516 32),(R Z5233 u126 126),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2356,(R (R Z5764 u106 106) u109 109),Z2356,Z2356⟩,⟨Z3574,Z7097,Z3574,Z3574⟩⟩,⟨⟨Z940,(R Z4753 u78 78),Z940,Z940⟩,⟨Z1738,(R (R Z5363 u90 90) u106 106),Z1738,Z1738⟩,⟨Z2658,Z6409,Z2658,Z2658⟩,⟨Z3741,Z7260,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3776,Z7274,(R u1 Z11 1)⟩,⟨Z956,(R Z4759 u78 78),Z956,Z956⟩,⟨Z1765,(R (R Z5373 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2667,Z6541,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4017 u78 78) u109 109),Z7447,(R u65 Z208 65)⟩,⟨Z1124,(R Z4855 u78 78),Z1124,Z1124⟩,⟨Z1954,(R Z5492 u126 126),Z1954,Z1954⟩,⟨(R u117 Z2848 117),Z6846,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z462,Z4322,Z7707,Z462⟩,⟨(R Z1312 u58 58),(R Z5113 u126 126),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2073,(R Z5665 u106 106),Z2073,Z2073⟩,⟨Z3341,Z6982,Z3341,Z3341⟩⟩,⟨⟨Z666,(R Z4590 u109 109),Z666,Z666⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z5257,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2361,(R Z5770 u106 106),Z2361,Z2361⟩,⟨Z3586,Z7114,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7316,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R Z4779 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,(R Z5399 u90 90),Z1816,Z1816⟩,⟨(R u53 Z2726 53),Z6739,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4045 u78 78),Z7479,(R Z275 u78 78)⟩,⟨Z1157,(R Z4875 u78 78),Z1157,Z1157⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨(R Z2909 u128 128),Z6893,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4390 u109 109),Z7764,(R Z545 u79 79)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5159 u114 114),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2151,(R Z5686 u109 109),Z2151,Z2151⟩,⟨Z3415,Z7012,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z713 15),(R Z4632 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1564,Z5278,Z1564,Z1564⟩,⟨(R u111 Z2435 111),(R Z5800 u126 126),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3641,Z7148,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,Z7364,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4804 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1854 68),Z5443,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z6773,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4186,Z7579,(R u4 Z335 4)⟩,⟨Z1182,(R (R Z4899 u78 78) u126 126),Z1182,Z1182⟩,⟨(R u111 Z2014 111),(R Z5551 u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u124 (R u122 Z3093 122) 124),Z6921,(R u124 (R u122 Z3093 122) 124),(R u124 (R u122 Z3093 122) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4506 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,(R Z5192 u126 126),Z1472,Z1472⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z5717 u109 109),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3464,Z7056,Z3464,Z3464⟩⟩,⟨⟨(R u32 Z774 32),(R Z4668 u126 126),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5303,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u111 Z2481 111),(R Z5831 u109 109),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3689,Z7190,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3966 u126 126),Z7414,(R u68 Z166 68)⟩,⟨Z1101,(R (R Z4824 u78 78) u126 126),Z1101,Z1101⟩,⟨(R u117 Z1907 117),(R Z5469 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2810 53),Z6797,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4258 u90 90),Z7646,(R u68 Z373 68)⟩,⟨Z1231,(R (R Z5086 u90 90) u126 126),Z1231,Z1231⟩,⟨Z2051,(R (R Z5575 u114 114) u126 126),Z2051,Z2051⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6940,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4558 u106 106) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1505,Z5218,Z1505,Z1505⟩,⟨(R Z2319 u47 47),Z5749,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3531,Z7075,Z3531,Z3531⟩⟩,⟨⟨Z887,(R Z4713 u126 126),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5336 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2581 u58 58),(R Z5868 u126 126),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3725,Z7236,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,Z7293,(R u65 Z21 65)⟩,⟨Z966,(R Z4763 u78 78),Z966,Z966⟩,⟨Z1782,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z6561,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4022 u78 78),Z7453,(R u65 Z218 65)⟩,⟨Z1128,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1128,Z1128⟩,⟨Z1961,(R (R Z5497 u114 114) u126 126),Z1961,Z1961⟩,⟨Z2878,Z6856,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4336,Z7737,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1347,Z5137,Z1347,Z1347⟩,⟨Z2079,(R Z5671 u106 106),Z2079,Z2079⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩,⟨⟨Z670,Z4606,Z670,Z670⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z5261,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨Z2365,(R (R Z5778 u106 106) u114 114),Z2365,Z2365⟩,⟨Z3594,Z7123,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,Z7334,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4785 u78 78) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R (R Z5407 u90 90) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2731 53),Z6743,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4126 u90 90),Z7502,(R Z280 u78 78)⟩,⟨Z1164,(R (R Z4879 u78 78) u109 109),Z1164,Z1164⟩,⟨(R Z1998 u47 47),Z5533,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2922 57),Z6902,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4413 u126 126),Z7780,(R u4 Z554 4)⟩,⟨Z1394,(R (R Z5166 u109 109) u114 114),Z1394,Z1394⟩,⟨(R Z2160 u58 58),Z5698,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3422,Z7032,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4642 u109 109) u126 126),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1570 15),(R Z5285 u109 109),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R Z5816 u126 126),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3647,Z7163,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,Z7373,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z4809 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5448 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z6780,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4214 u106 106),Z7589,(R u4 Z345 4)⟩,⟨(R u32 Z1191 32),(R Z5063 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2021 111),(R Z5559 u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6925,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4524 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,(R (R Z5198 u90 90) u106 106),Z1481,Z1481⟩,⟨Z2264,(R Z5725 u109 109),Z2264,Z2264⟩,⟨Z3489,Z7060,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4677 u114 114),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5315 u90 90),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2487 111),(R (R Z5841 u114 114) u126 126),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3696,Z7194,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3988 u78 78) u90 90),Z7425,(R u68 Z170 68)⟩,⟨Z1108,(R (R Z4841 u78 78) u109 109),Z1108,Z1108⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6819,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R Z4278 u90 90),Z7655,Z387⟩,⟨(R u57 Z1239 57),Z5091,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z5580,Z2055,Z2055⟩,⟨(R u64 Z3278 64),Z6949,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z654,(R (R Z4565 u106 106) u114 114),Z654,Z654⟩,⟨Z1509,Z5224,Z1509,Z1509⟩,⟨Z2349,(R Z5756 u106 106),Z2349,Z2349⟩,⟨Z3540,Z7080,Z3540,Z3540⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4718,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1712,(R (R Z5353 u90 90) u106 106),Z1712,Z1712⟩,⟨Z2613,Z6061,Z2613,Z2613⟩,⟨Z3730,Z7244,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3791,Z7297,(R u65 Z25 65)⟩,⟨Z970,(R Z4769 u78 78),Z970,Z970⟩,⟨Z1790,(R Z5385 u90 90),Z1790,Z1790⟩,⟨(R u124 Z2701 124),Z6725,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z237,(R Z4032 u78 78),Z7457,Z237⟩,⟨Z1137,(R (R Z4864 u78 78) u106 106),Z1137,Z1137⟩,⟨Z1967,(R Z5504 u126 126),Z1967,Z1967⟩,⟨Z2892,Z6872,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z506 15),(R Z4346 u114 114),Z7744,(R u15 Z506 15)⟩,⟨Z1364,(R Z5146 u126 126),Z1364,Z1364⟩,⟨(R u57 Z2086 57),Z5675,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7001,Z3373,Z3373⟩⟩,⟨⟨Z676,(R Z4615 u126 126),Z676,Z676⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5268 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R Z5788 u106 106) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126),(R (R (R Z2395 u106 106) u109 109) u126 126)⟩,⟨Z3614,Z7130,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,Z7343,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4792 u78 78) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R (R Z5417 u90 90) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),Z6755,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4150 u106 106),Z7518,(R u15 Z301 15)⟩,⟨Z1172,(R Z4884 u78 78),Z1172,Z1172⟩,⟨Z2004,Z5538,Z2004,Z2004⟩,⟨(R (R u57 Z2929 57) u58 58),Z6908,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4473 u106 106),Z7799,(R u4 Z561 4)⟩,⟨(R u124 Z1430 124),Z5174,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2198,(R Z5707 u126 126),Z2198,Z2198⟩,⟨Z3451,Z7043,Z3451,Z3451⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4648 u109 109),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1590,(R (R Z5290 u109 109) u126 126),Z1590,Z1590⟩,⟨(R u64 Z2466 64),(R (R Z5821 u109 109) u126 126),(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3674,Z7177,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3880,Z7388,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z4815 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z5455,Z1871,Z1871⟩,⟨(R u53 Z2763 53),Z6784,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4236,Z7601,(R u4 Z352 4)⟩,⟨Z1211,(R Z5071 u126 126),Z1211,Z1211⟩,⟨Z2030,(R (R Z5564 u109 109) u126 126),Z2030,Z2030⟩,⟨(R u64 Z3172 64),Z6932,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u15 Z601 15),Z4540,(R u15 Z601 15),(R u15 Z601 15)⟩,⟨(R Z1497 u125 125),(R (R Z5202 u90 90) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2274 124),(R (R Z5730 u109 109) u126 126),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3500,Z7066,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),(R Z4689 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1620 32),(R (R Z5325 u90 90) u126 126),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2495,(R Z5848 u126 126),Z2495,Z2495⟩,⟨Z3712,Z7198,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4002 u78 78),Z7434,(R u68 Z174 68)⟩,⟨Z1115,(R (R Z4847 u78 78) u126 126),Z1115,Z1115⟩,⟨Z1939,(R Z5481 u109 109),Z1939,Z1939⟩,⟨(R u117 Z2834 117),Z6827,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4294 u90 90),Z7674,(R u65 Z415 65)⟩,⟨(R u57 Z1251 57),(R Z5096 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2060,(R Z5653 u106 106),Z2060,Z2060⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6967,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨Z658,(R Z4576 u106 106),Z658,Z658⟩,⟨(R u32 Z1513 32),Z5228,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2353,(R (R Z5761 u106 106) u109 109),Z2353,Z2353⟩,⟨Z3566,Z7088,Z3566,Z3566⟩⟩,⟨⟨Z922,(R Z4730 u126 126),Z922,Z922⟩,⟨Z1734,(R Z5358 u90 90),Z1734,Z1734⟩,⟨Z2639,Z6253,Z2639,Z2639⟩,⟨Z3737,Z7255,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3797,Z7301,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4774 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R (R Z5392 u90 90) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2722 53),Z6735,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z250,(R (R Z4041 u78 78) u126 126),Z7470,Z250⟩,⟨Z1153,(R Z4869 u78 78),Z1153,Z1153⟩,⟨Z1971,(R Z5522 u106 106),Z1971,Z1971⟩,⟨Z2901,Z6886,Z2901,Z2901⟩⟩,⟨⟨Z535,(R Z4362 u126 126),Z7755,Z535⟩,⟨Z1373,(R Z5153 u106 106),Z1373,Z1373⟩,⟨(R u57 Z2095 57),(R (R Z5681 u109 109) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨(R u15 Z707 15),(R Z4624 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1560 32),(R Z5273 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R Z5792 u109 109),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126)⟩,⟨Z3633,Z7137,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3841,Z7356,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4797 u78 78) u90 90) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5425 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6767,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z330,Z4170,Z7535,Z330⟩,⟨Z1178,(R (R (R Z4892 u78 78) u114 114) u126 126),Z1178,Z1178⟩,⟨Z2010,(R Z5544 u106 106),Z2010,Z2010⟩,⟨(R u57 Z3013 57),Z6912,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4489 u114 114),Z7833,(R u68 Z574 68)⟩,⟨Z1464,(R (R Z5181 u114 114) u126 126),Z1464,Z1464⟩,⟨(R u111 Z2220 111),(R Z5712 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3458,Z7048,Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4657,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5296 u126 126),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2472,(R (R (R Z5826 u109 109) u114 114) u126 126),Z2472,Z2472⟩,⟨Z3682,Z7181,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,Z7402,(R u68 Z161 68)⟩,⟨Z1082,(R Z4819 u78 78),Z1082,Z1082⟩,⟨(R u53 Z1888 53),(R Z5462 u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2806,Z6788,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R Z4246 u126 126),Z7639,(R u68 Z366 68)⟩,⟨Z1221,(R Z5076 u90 90),Z1221,Z1221⟩,⟨Z2038,Z5568,Z2038,Z2038⟩,⟨(R Z3237 u47 47),Z6936,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 Z615 15),Z4550,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1501 32),Z5208,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u124 Z2287 124),Z5737,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3506,Z7071,Z3506,Z3506⟩⟩,⟨⟨Z864,(R Z4701 u126 126),Z864,Z864⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5331 u90 90),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5859 u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3719,Z7228,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4010 u78 78) u106 106),Z7440,(R u1 Z186 1)⟩,⟨Z1119,(R (R Z4851 u78 78) u109 109),Z1119,Z1119⟩,⟨Z1948,(R (R Z5486 u109 109) u126 126),Z1948,Z1948⟩,⟨(R u117 Z2844 117),Z6840,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R (R Z4307 u90 90) u126 126),Z7691,Z440⟩,⟨Z1302,Z5101,Z1302,Z1302⟩,⟨Z2068,(R Z5661 u126 126),Z2068,Z2068⟩,⟨Z3331,Z6975,Z3331,Z3331⟩⟩,⟨⟨Z662,(R Z4585 u106 106),Z662,Z662⟩,⟨Z1517,Z5234,Z1517,Z1517⟩,⟨Z2357,(R (R (R Z5766 u106 106) u109 109) u126 126),Z2357,Z2357⟩,⟨Z3575,Z7107,Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z4754 u78 78),Z941,Z941⟩,⟨(R Z1760 u106 106),(R Z5364 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2660 u113 113) u123 123),Z6453,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,⟨Z3756,Z7261,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29627 ok29627)
