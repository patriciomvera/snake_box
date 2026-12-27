import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s38512 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523817079) (lf 6493920524759159963662) (lf 90117)) (node (lf 88859811084653856798556166) (lf 918828890909671468) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 9371756731943835041836) (lf 17114325167) (lf 17114325167)) (node (lf 6107603021) (lf 1135032458745413732) (lf 6107603021) (lf 6107603021))) (node (node (lf 1384601) (lf 3211529) (lf 8560262109091584475156) (lf 1384601)) (node (lf 103915728511117) (lf 1135019265209892940) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 9372080992216517935150) (lf 7047028805) (lf 7047028805)) (node (lf 123709622460577) (lf 1022401787874983958) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14027202705) (lf 3547567) (lf 6936804522011184791584) (lf 14027202705)) (node (lf 1080961229026295952) (lf 98967589650476) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 131406606508239) (lf 8043708269816829296716) (lf 131406606508239) (lf 131406606508239)) (node (lf 1080992019110461608) (lf 1022413883576811558) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 119859250946194) (lf 3424633) (lf 8191201146618365050936) (lf 119859250946194)) (node (lf 8120639541) (lf 117661569302606) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 1026943867054456916) (lf 1761367) (lf 1761367)) (node (lf 16040714415) (lf 1022435875957178438) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1597575) (lf 13872496543863466164280) (lf 7969840194643703595022) (lf 1597575)) (node (lf 3288670245) (lf 837765197128482862) (lf 3288670245) (lf 3288670245)) (node (lf 1597507) (lf 9371909854331165917228) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 1022407284762116108) (lf 1826911) (lf 1826911))) (node (node (lf 13624369291) (lf 3326229) (lf 7969840199041750106134) (lf 13624369291)) (node (lf 34637904994343) (lf 125353386082388) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 963869282075836468) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280612) (lf 1044959918186889238) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 8191237162221244547104) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 112161863598126) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 8412697194487219961932) (lf 62127843434569) (lf 62127843434569)) (node (lf 1958091) (lf 855780692867924016) (lf 1958091) (lf 1958091))) (node (node (lf 4093911053) (lf 3441023) (lf 7969930296323065118788) (lf 4093911053)) (node (lf 105016045559987) (lf 16912449620) (lf 105016045559987) (lf 105016045559987)) (node (lf 122609976631447) (lf 138546787582036) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057856689) (lf 5682263784414951669772) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1105927) (lf 1139548161054703804) (lf 6789122476433113088020) (lf 1105927)) (node (lf 1400875) (lf 981883683739484212) (lf 1400875) (lf 1400875)) (node (lf 125907840311491) (lf 8264952088618760306734) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025162959) (lf 1022405085873045518) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 43433863553039) (lf 3260711) (lf 8191093043734633545754) (lf 43433863553039)) (node (lf 105015105904807) (lf 1135024762768031830) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436448837) (lf 9371954894725486215220) (lf 5436448837) (lf 5436448837)) (node (lf 1892455) (lf 1022407286104293408) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879251) (lf 3490145) (lf 7674728330355460833316) (lf 118207768879251)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595473) (lf 9372026965513663807564) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389500973) (lf 936849884207251512) (lf 8389500973) (lf 8389500973))) (node (node (lf 123156108083344) (lf 13691314252) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107771) (lf 139652607492186) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769429) (lf 9372026971011221946454) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023669) (lf 7969687071156861091852) (lf 2023669) (lf 2023669)))) (node (node (node (lf 335897) (lf 17114833121) (lf 7969786154746709934100) (lf 335897)) (node (lf 26941055082509) (lf 102263507845178) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211393151171) (lf 95665565368366) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510338081) (lf 1022407285298987028) (lf 6510338081) (lf 6510338081))) (node (node (lf 5435957263) (lf 3473717) (lf 8560226083593100328986) (lf 5435957263)) (node (lf 7583703087) (lf 125353252028516) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027648652) (lf 8412634134196832010298) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1908841) (lf 1130525562998865952) (lf 1908841) (lf 1908841))) (node (node (lf 10805780631) (lf 3457387) (lf 8191201142220318539824) (lf 10805780631)) (node (lf 16577405095) (lf 126456320278586) (lf 16577405095) (lf 16577405095)) (node (lf 6107603027) (lf 9298194954321929224270) (lf 6107603027) (lf 6107603027)) (node (lf 7584210991) (lf 999902478013808700) (lf 7584210991) (lf 7584210991))) (node (node (lf 88255274414894044227608580) (lf 15301927012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 16107110512) (lf 139100906021045) (lf 139100906021045)) (node (lf 6376087579) (lf 1144034160576233562) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 155659) (lf 8523800663) (lf 8559982882616152113166) (lf 155659)) (node (lf 11342766243) (lf 1008900883457245228) (lf 11342766243) (lf 11342766243)) (node (lf 4228358177) (lf 9371864818334892130348) (lf 4228358177) (lf 4228358177)) (node (lf 745549) (lf 9372026979807314968678) (lf 745549) (lf 745549))) (node (node (lf 1138699) (lf 3326217) (lf 6789122477532624715798) (lf 1138699)) (node (lf 130304812884133) (lf 963883579015348302) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 1859683) (lf 1022413882503069718) (lf 1859683) (lf 1859683))) (node (node (lf 1812127763) (lf 3260741) (lf 7969822190140798730272) (lf 1812127763)) (node (lf 3959840803) (lf 11543412780) (lf 3959840803) (lf 3959840803)) (node (lf 131406606491847) (lf 963882476215369804) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080992018976014504) (lf 1130506871703568422) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214813717) (lf 3187075) (lf 8560262128882793775160) (lf 2214813717)) (node (lf 8120639513) (lf 126457662455886) (lf 8120639513) (lf 8120639513)) (node (lf 52232641372183) (lf 1144037459110920276) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 1130522267685158992) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335443) (lf 1024123) (lf 6936651393026784149524) (lf 1335443)) (node (lf 7046832169) (lf 1008901982968873006) (lf 7046832169) (lf 7046832169)) (node (lf 14161584323) (lf 9371927868729675431980) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 846753702403866636) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 5167489035) (lf 3277079) (lf 8560172038198548529174) (lf 5167489035)) (node (lf 91277957943850287122169894) (lf 8926462036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 1144013269855010868) (lf 14698520779) (lf 14698520779)) (node (lf 130307766132933) (lf 1022413882771505178) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 99516071190675) (lf 3424599) (lf 7969930276531855818784) (lf 99516071190675)) (node (lf 33538661720085) (lf 119858445107246) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298487368) (lf 8412724216084984234060) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 172045) (lf 1105925) (lf 8560226107782356140102) (lf 172045)) (node (lf 103916399648923) (lf 125358687682646) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068439) (lf 8855419057754612645974) (lf 135804653068439) (lf 135804653068439)) (node (lf 16175145137) (lf 6936642381429482881036) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 581639) (lf 14093884496544902529086) (lf 7674566191972782178324) (lf 581639)) (node (lf 3959775243) (lf 1035926879268028468) (lf 3959775243) (lf 3959775243)) (node (lf 1026930679425286276) (lf 8264979110216524578862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140202699612375) (lf 1022418280012775438) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9961593105863934074886) (lf 3391789) (lf 7010555466210603302938) (lf 9961593105863934074886)) (node (lf 131403384938639) (lf 119855828107354) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 9371972909123995729972) (lf 7315496973) (lf 7315496973)) (node (lf 108202919607636519910162470) (lf 828750299010629664) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1253401) (lf 3457381) (lf 8191237165519779430438) (lf 1253401)) (node (lf 6936804533563976614036) (lf 126455917625396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556881) (lf 981897974504915022) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177933) (lf 1044959920468590648) (lf 16175177933) (lf 16175177933))) (node (node (lf 11208532131) (lf 688133) (lf 11208532131) (lf 11208532131)) (node (lf 4094124077) (lf 15033368672) (lf 4094124077) (lf 4094124077)) (node (lf 103972048106303450790821912) (lf 9298167939321234718810) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007219) (lf 6936696424625011425292) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1106053) (lf 17047716064) (lf 7674674278363839266836) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 112159112200268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7896134315035445444742) (lf 9371927869829187059758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510288977) (lf 1022418280415428628) (lf 6510288977) (lf 6510288977))) (node (node (lf 3288604689) (lf 3326265) (lf 6789140497428692369440) (lf 3288604689)) (node (lf 7583703057) (lf 1080990363332509798) (lf 7583703057) (lf 7583703057)) (node (lf 44535523106831) (lf 1080966172667183162) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528037642343) (lf 1022418281489170468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12416393365) (lf 3441009) (lf 8560145030894435418160) (lf 12416393365)) (node (lf 12013854871) (lf 139650460008506) (lf 12013854871) (lf 12013854871)) (node (lf 14430134419) (lf 1026938369496236116) (lf 14430134419) (lf 14430134419)) (node (lf 8523735119) (lf 936853182742134846) (lf 8523735119) (lf 8523735119))) (node (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429913260) (lf 17046683768) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245066907) (lf 9298185957018279116896) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131061) (lf 7010609501709550452748) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 548883) (lf 2089207) (lf 8191075022739054264334) (lf 548883)) (node (lf 15503515811) (lf 1035922479140667399) (lf 15503515811) (lf 15503515811)) (node (lf 4094107697) (lf 981879282807242796) (lf 4094107697) (lf 4094107697)) (node (lf 794709) (lf 1144046255204139120) (lf 794709) (lf 794709))) (node (node (lf 9597722763) (lf 3211535) (lf 8191093041535610290198) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1080977169192976462) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 8412634130898297126964) (lf 14027399365) (lf 14027399365)) (node (lf 811043) (lf 1022424877619511318) (lf 811043) (lf 811043))) (node (node (lf 10403094675) (lf 3211591) (lf 7674692299359418548256) (lf 10403094675)) (node (lf 12148170915) (lf 125355869110316) (lf 12148170915) (lf 12148170915)) (node (lf 8191291231262545068174) (lf 1035940071327039564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909355) (lf 1022435873809694758) (lf 909355) (lf 909355))) (node (node (lf 1812111373) (lf 3416479) (lf 8191246184813662093372) (lf 1812111373)) (node (lf 101716906541208) (lf 139651802185806) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110882003) (lf 1135032458745249876) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488242360368) (lf 1022439175700070488) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 106501) (lf 2072827) (lf 6789095454835348815892) (lf 106501)) (node (lf 12416524455) (lf 95666438078510) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 9371972904725949218860) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 1022425976460066828) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552835723) (lf 3195173) (lf 6493974574551758274586) (lf 112711552835723)) (node (lf 105015240155307) (lf 1026938371845161046) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197963) (lf 963869284357554228) (lf 13893197963) (lf 13893197963)) (node (lf 128108474179749) (lf 1022421579353014298) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 98966046916740) (lf 3391835) (lf 8560262115688654241824) (lf 98966046916740)) (node (lf 101716973740197) (lf 131953073193006) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298454544) (lf 8855464088253328293964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194661) (lf 1022439173015715888) (lf 7584194661) (lf 7584194661))) (node (node (lf 270353) (lf 11543830572) (lf 8560289168072744091736) (lf 270353)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 8486529212276024311894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 7674512144379207122956) (lf 974965) (lf 974965)))) (node (node (node (lf 1630343) (lf 17114783983) (lf 6789140490831622602772) (lf 1630343)) (node (lf 11611234443) (lf 1144013270325116980) (lf 11611234443) (lf 11611234443)) (node (lf 56630151012419) (lf 9371864819434403758126) (lf 56630151012419) (lf 56630151012419)) (node (lf 1008928926708973774) (lf 936826794463068174) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 927820697673220230) (lf 3359023) (lf 7010609509406131847194) (lf 927820697673220230)) (node (lf 8781505959783715651726) (lf 123154228772960) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 9371981916323250487348) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805324288199) (lf 1022420480244023328) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5972893719) (lf 3424615) (lf 7969822198936891752496) (lf 5972893719)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609906966728) (lf 8855401038958056620110) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 15906676909) (lf 891816086956720188) (lf 15906676909) (lf 15906676909))) (node (node (lf 8338730055520019054755) (lf 14362001413) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 499765) (lf 131956697071716) (lf 499765) (lf 499765)) (node (lf 123709622509721) (lf 9298185953719744233562) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1646727) (lf 3195139) (lf 7231970434992514236436) (lf 1646727)) (node (lf 103915728511147) (lf 1026932871938015239) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 1026916380605972526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 12986944728738332016672) (lf 1022424877485293588) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10805715087) (lf 3473723) (lf 6789194540624220913696) (lf 10805715087)) (node (lf 132503030849709) (lf 1135033558861054054) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 963872582892437562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807456308923179341512744) (lf 1022424878559035428) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14564139161) (lf 3359091) (lf 7969930285327948841008) (lf 14564139161)) (node (lf 855785096216887446) (lf 119860458373196) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48933972369477) (lf 1144031961552699476) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 1022425980218163268) (lf 17114734831) (lf 17114734831))) (node (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 8043564137036567134252) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 9371981940512506298464) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 7852564565) (lf 8191201122429109239820) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1335429) (lf 66528440295513) (lf 7010555459613533536270) (lf 1335429)) (node (lf 2751782949) (lf 1135001673023848492) (lf 2751782949) (lf 2751782949)) (node (lf 1441185969646010416) (lf 1144008871808499756) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8389304397) (lf 1022398488668962828) (lf 8389304397) (lf 8389304397))) (node (node (lf 10403045515) (lf 3326223) (lf 6936804516513626652694) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 117656804573268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 8265069185507607035956) (lf 15638077641) (lf 15638077641)) (node (lf 1859747) (lf 1130517865746268182) (lf 1859747) (lf 1859747))) (node (node (lf 12013723795) (lf 3440975) (lf 7674701306558673305632) (lf 12013723795)) (node (lf 1466515) (lf 138550008840236) (lf 1466515) (lf 1466515)) (node (lf 8781650092016033906830) (lf 1144026463994544204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941731) (lf 1022418282294476848) (lf 1941731) (lf 1941731))) (node (node (lf 499739) (lf 3539325) (lf 8191327249606954909756) (lf 499739)) (node (lf 94905178124558541550665770) (lf 15301640276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881943) (lf 1144040757645852756) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194321) (lf 5460875833932270125068) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1155205) (lf 2072701) (lf 8191048004439824875540) (lf 1155205)) (node (lf 15637749925) (lf 918833288956182580) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 9298239971626505338924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913288357932669026382) (lf 1044959917515800588) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 7527046280383705464964) (lf 3326245) (lf 7674566195271317061658) (lf 7527046280383705464964)) (node (lf 131403519221927) (lf 117655797940229) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 9371927873127721943092) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229092) (lf 1022435873004388378) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10256777027746147745798) (lf 3539291) (lf 8560081973902582349860) (lf 10256777027746147745798)) (node (lf 103916265447589) (lf 102266661453876) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573321) (lf 8855473095452583051340) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805772432) (lf 12080701492) (lf 10805772432) (lf 10805772432)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 8855473100950141190230) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 5903651734897633214476) (lf 974899) (lf 974899)))) (node (node (node (lf 204805) (lf 17114718399) (lf 6936768486617095995412) (lf 204805)) (node (lf 12550758563) (lf 1008908580038639674) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 981880382318870574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144036915530088654) (lf 1044959917650018318) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1187857) (lf 3309873) (lf 8560145018799807512602) (lf 1187857)) (node (lf 3288719405) (lf 1035953267681312868) (lf 3288719405) (lf 3288719405)) (node (lf 936861435992506508) (lf 1135006070466347060) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9076870068535266394310) (lf 1022431475360464928) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3825475609) (lf 3309929) (lf 7231970450385677025328) (lf 3825475609)) (node (lf 12819308711) (lf 117660227125306) (lf 12819308711) (lf 12819308711)) (node (lf 8855446076609906933904) (lf 8486529207877977800782) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1957999) (lf 1130517868296405052) (lf 1957999) (lf 1957999))) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (node (lf 1024061) (lf 131956831289446) (lf 1024061) (lf 1024061)) (node (lf 119311374549144) (lf 9371981937213971415130) (lf 119311374549144) (lf 119311374549144)) (node (lf 1859795) (lf 7674584201973245181964) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1646725) (lf 3514795) (lf 8560136008302017871892) (lf 1646725)) (node (lf 103915460059277) (lf 1080976069681348684) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 9371981913024715604014) (lf 5973286983) (lf 5973286983)) (node (lf 15101321425) (lf 1130517865612050452) (lf 15101321425) (lf 15101321425))) (node (node (lf 11879456909) (lf 3408193) (lf 7674638256163890004000) (lf 11879456909)) (node (lf 797232803100295312) (lf 1144046255808168048) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300559) (lf 1026922977675739194) (lf 114912858300559) (lf 114912858300559)) (node (lf 128108608659625) (lf 1022435873675477028) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 120409073868947) (lf 3539315) (lf 7010609525898806263864) (lf 120409073868947)) (node (lf 1107989974287171734) (lf 13691191372) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973385237) (lf 1080983764853276756) (lf 5973385237) (lf 5973385237)) (node (lf 16040911055) (lf 1022439174357893188) (lf 16040911055) (lf 16040911055))) (node (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 6862999537914772619308) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510305365) (lf 9298194966416557129828) (lf 6510305365) (lf 6510305365)) (node (lf 16980549813) (lf 7969930265536739541004) (lf 16980549813) (lf 16980549813)))))) (node (node (node (node (node (lf 155653) (lf 8121147495) (lf 5903633721598635327502) (lf 155653)) (node (lf 10847144904496058220550) (lf 918828887084204039) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 139650796044462) (lf 9371783753541599313964) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389353557) (lf 1144039658134372452) (lf 8389353557) (lf 8389353557))) (node (node (lf 1646745) (lf 3227913) (lf 8560289130689348747284) (lf 1646745)) (node (lf 130304812916909) (lf 1144026463994478597) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 837768492375031860) (lf 5973352521) (lf 5973352521)) (node (lf 15101272225) (lf 1022405086409916438) (lf 15101272225) (lf 15101272225))) (node (node (lf 1204243) (lf 3178821) (lf 7010591498306157215776) (lf 1204243)) (node (lf 1080961228892078224) (lf 102266124582956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609573945487) (lf 927853681478058060) (lf 122609573945487) (lf 122609573945487)) (node (lf 8855486620552901755048) (lf 1130500274633703462) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119859250946186) (lf 3449251) (lf 7969849224932702535736) (lf 119859250946186)) (node (lf 66524279119913) (lf 119860592590926) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232775721031) (lf 1035951066443415636) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372026984762097385646) (lf 1022439174492110918) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1204363) (lf 13872496543863466033208) (lf 8560226076996030562318) (lf 1204363)) (node (lf 3825541157) (lf 918829990421299246) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 8486484153190006341676) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 1022408384273760268) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7453250302387237781643) (lf 3162391) (lf 8191201127926667378710) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 126452763508820) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 1026919677798547508) (lf 6107553867) (lf 6107553867)) (node (lf 107598678058756990325784612) (lf 1022405086678351898) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1220629) (lf 3293521) (lf 7674737335355692335136) (lf 1220629)) (node (lf 33538930286629) (lf 113261375242286) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192783) (lf 981896877006602316) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 1022421580829409328) (lf 1958059) (lf 1958059))) (node (node (lf 270349) (lf 3473791) (lf 8191291225207982391364) (lf 270349)) (node (lf 105016045559979) (lf 17046683732) (lf 105016045559979) (lf 105016045559979)) (node (lf 118211661586583) (lf 139646433427540) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175177937) (lf 5903624713299868942348) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 122887) (lf 2089087) (lf 6936696429023057936404) (lf 122887)) (node (lf 3154485291) (lf 1008905281503756340) (lf 3154485291) (lf 3154485291)) (node (lf 125907840344261) (lf 8412526041208705155118) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202833862871) (lf 1022407284896333838) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 9961448974183116652550) (lf 3309863) (lf 8191102050933888303130) (lf 9961448974183116652550)) (node (lf 96218744414351) (lf 1035947770123173978) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 8486529193584326639668) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14429659287) (lf 3375461) (lf 6936768496512700645414) (lf 14429659287)) (node (lf 134702591025301) (lf 119858847760436) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 1144026463994839116) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005))) (node (node (lf 123156108083344) (lf 13825064965) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064504365) (lf 125359358771296) (lf 33539064504365) (lf 33539064504365)) (node (lf 66526426865737) (lf 1144031961552978006) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056437) (lf 8191048000041778364428) (lf 2056437) (lf 2056437)))) (node (node (node (lf 598041) (lf 17114734817) (lf 6936804515414115024916) (lf 598041)) (node (lf 33538393350157) (lf 102262634921991) (lf 33538393350157) (lf 33538393350157)) (node (lf 127007486173379) (lf 9371909855430677545006) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690018385) (lf 1022408384810631188) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731789) (lf 3522869) (lf 8191327230915257237530) (lf 2214731789)) (node (lf 7583703085) (lf 125353386246244) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 62129454243941) (lf 1044959918857977888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12416393367) (lf 3285391) (lf 8560136023695180660784) (lf 12416393367)) (node (lf 16577405079) (lf 131953878499386) (lf 16577405079) (lf 16577405079)) (node (lf 6107619411) (lf 9371981930616901648462) (lf 6107619411) (lf 6107619411)) (node (lf 8523735143) (lf 1044938474623098940) (lf 8523735143) (lf 8523735143))) (node (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100906021037) (lf 138554572243056) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107586587) (lf 9372081016405773746266) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 8560081960708442816524) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 286731) (lf 7986798679) (lf 6493974567954688507918) (lf 286731)) (node (lf 11745435815) (lf 1026915281966759980) (lf 11745435815) (lf 11745435815)) (node (lf 4228325425) (lf 927836086876094508) (lf 4228325425) (lf 4228325425)) (node (lf 1024091) (lf 1135033558257041510) (lf 1024091) (lf 1024091))) (node (node (lf 1006739467) (lf 3195149) (lf 6936696430122569564182) (lf 1006739467)) (node (lf 130303739076749) (lf 1008919575154917454) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 7600977391653600460852) (lf 14027399367) (lf 14027399367)) (node (lf 827491) (lf 846759199962005526) (lf 827491) (lf 827491))) (node (node (lf 3422740499) (lf 3293509) (lf 8191183119025716002848) (lf 3422740499)) (node (lf 3959840787) (lf 117659287601196) (lf 3959840787) (lf 3959840787)) (node (lf 122609439662223) (lf 981896874993287244) (lf 122609439662223) (lf 122609439662223)) (node (lf 893003) (lf 1022421580158320678) (lf 893003) (lf 893003))) (node (node (lf 2214813709) (lf 3219847) (lf 7969849227131725791292) (lf 2214813709)) (node (lf 11511308765289616048152) (lf 131955220676686) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103367511432038939215151174) (lf 1035953265466703956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 1022439175163199568) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597587) (lf 1040507) (lf 7969669061156398088212) (lf 1597587)) (node (lf 7046897705) (lf 1026916381478387758) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 69825498701911) (lf 1022420478901846028) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 5167521805) (lf 3293463) (lf 8191246163922941165590) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 9060679764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 8043744285419708792884) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132901) (lf 1022418280818081818) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 810731505810817156) (lf 3178841) (lf 8191291205416773091360) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553310987325458780586000) (lf 8486511192379956658252) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1663147) (lf 1022431476434206768) (lf 1663147) (lf 1663147))) (node (node (lf 499733) (lf 126452763508743) (lf 8191327255104513048646) (lf 499733)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 9298140915524447191126) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 7010429357724455305228) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1171591) (lf 14093884496544902398014) (lf 7969714097152671875092) (lf 1171591)) (node (lf 11745468587) (lf 1080962875541815348) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 8855274920576303972398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140202699612367) (lf 846754801915494414) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 113811198713999) (lf 3440941) (lf 8191147086930162090010) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 1135026961791287386) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 8855473082258443518004) (lf 114912724082829) (lf 114912724082829)) (node (lf 108203214782563297027211302) (lf 1022418281220735008) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1677910037) (lf 3539301) (lf 6936804530807277813808) (lf 1677910037)) (node (lf 9002857885867424759972) (lf 131953475846196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579089) (lf 1144027563506171982) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177901) (lf 855787289937690684) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476967587) (lf 1089620) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048137830297584074776) (lf 9371954915616207143002) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056439) (lf 7010483400919983849484) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1187975) (lf 17047617760) (lf 7969822183543728963604) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 963882479369502796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486430125394151096454) (lf 9371954891426951331886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288929) (lf 846758100450377748) (lf 6510288929) (lf 6510288929))) (node (node (lf 5436088337) (lf 3359035) (lf 6936714450018637217824) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 1080990363466727526) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784527) (lf 8265105217603160948794) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454243881) (lf 846766896543399972) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14563877013) (lf 3457393) (lf 7674728336952530599984) (lf 14563877013)) (node (lf 12819161239) (lf 113263388508236) (lf 12819161239) (lf 12819161239)) (node (lf 14698569923) (lf 1035945568885194836) (lf 14698569923) (lf 14698569923)) (node (lf 8523735087) (lf 1022431477373730878) (lf 8523735087) (lf 8523735087))) (node (node (lf 99517413531813) (lf 16107233392) (lf 99517413531813) (lf 99517413531813)) (node (lf 138551150198964) (lf 139654889193596) (lf 138551150198964) (lf 138551150198964)) (node (lf 122610245001371) (lf 9371972933313251541088) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389566565) (lf 7231970430594467725324) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781975) (lf 7674593210272011567118) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1080958477495304236) (lf 15503581351) (lf 15503581351)) (node (lf 4094107681) (lf 1035922479140995116) (lf 4094107681) (lf 4094107681)) (node (lf 8389402701) (lf 124805308178464) (lf 8389402701) (lf 8389402701))) (node (node (lf 10403029131) (lf 3244303) (lf 8191102048734865047574) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 113258624122958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 8486421107193269551156) (lf 14564270277) (lf 14564270277)) (node (lf 1876195) (lf 1130511268676403222) (lf 1876195) (lf 1876195))) (node (node (lf 12013707411) (lf 3260743) (lf 7969840204539308245024) (lf 12013707411)) (node (lf 12148170899) (lf 126455380754476) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 1080976068271833164) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811051) (lf 1130522264866586662) (lf 811051) (lf 811051))) (node (node (lf 221205) (lf 3441021) (lf 7969930291925018607676) (lf 221205)) (node (lf 1531963) (lf 14362001492) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 1144039658134208596) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312604388730732592) (lf 1044959922616074328) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 172037) (lf 2089211) (lf 6936669407425293664276) (lf 172037)) (node (lf 15637749927) (lf 1135002772535476270) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 8855473077860397006892) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 1022431474018287628) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 112711552868493) (lf 3227941) (lf 6789122479731647971354) (lf 112711552868493)) (node (lf 97318524510351) (lf 1035945570965700694) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504387) (lf 9371909858729212428340) (lf 14698504387) (lf 14698504387)) (node (lf 134706081079461) (lf 1022424877887946778) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 98966248267908) (lf 3440987) (lf 7969741127546529169444) (lf 98966248267908)) (node (lf 103915996995749) (lf 11677925422) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553901350691461164236816) (lf 1026932873280389196) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389533805) (lf 1044959919931719728) (lf 8389533805) (lf 8389533805))) (node (node (lf 6509830161) (lf 11678031918) (lf 6509830161) (lf 6509830161)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076770979996205891734) (lf 1026938370838528086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958563) (lf 8191020978444014092300) (lf 958563) (lf 958563)))) (node (node (node (lf 139271) (lf 17114783967) (lf 7010501419716539875348) (lf 139271)) (node (lf 11745452195) (lf 918836587491065914) (lf 11745452195) (lf 11745452195)) (node (lf 56630687948871) (lf 927837186387722286) (lf 56630687948871) (lf 56630687948871)) (node (lf 1144037465621479638) (lf 1022431474152505358) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 7600842263877932630150) (lf 3408175) (lf 7969840201240773361690) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1144037459580928096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 1080962874669400116) (lf 130306155323533) (lf 130306155323533)) (node (lf 135805324288167) (lf 1022421579755667488) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214797333) (lf 3457383) (lf 8191183127821809025072) (lf 2214797333)) (node (lf 9002857885867424645268) (lf 112162668904506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8265082710607389065360) (lf 8855419053356566134862) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980484301) (lf 1022425979681292348) (lf 16980484301) (lf 16980484301))) (node (node (lf 1351717) (lf 14362386518) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 15301804132) (lf 8389107765) (lf 8389107765)) (node (lf 123159866687688) (lf 9371972930014716657754) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056419) (lf 8191075021639542636556) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1187973) (lf 3293443) (lf 7674692292762348781588) (lf 1187973)) (node (lf 97318390292621) (lf 1026932874287022156) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 9371972905825460846638) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 1022425976996937748) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879456911) (lf 3522875) (lf 6936768493214165762080) (lf 11879456911)) (node (lf 132503030849681) (lf 1135033558995271782) (lf 132503030849681) (lf 132503030849681)) (node (lf 100949364581849158054887438) (lf 8412724206189379584058) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 108807751456828358694338600) (lf 1022425978070679588) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1269787) (lf 3391859) (lf 8191327243009885143088) (lf 1269787)) (node (lf 1107989974287270054) (lf 123158993305676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 48933972369429) (lf 1008926169741606996) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194319) (lf 1022431477776384068) (lf 16175194319) (lf 16175194319))) (node (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 8264925065921484406828) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331803290) (lf 1144037459111116896) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 7852564533) (lf 8560136003903971360780) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597573) (lf 66528306077785) (lf 7969786151448175050766) (lf 1597573)) (node (lf 3288670247) (lf 1144008872278605868) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969646010400) (lf 8043744281021662281772) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 696397) (lf 1022399588180606988) (lf 696397) (lf 696397))) (node (node (lf 11476787339) (lf 3178773) (lf 7969822184643240591382) (lf 11476787339)) (node (lf 1433647) (lf 123154228576340) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 8412643138097551884340) (lf 15638143177) (lf 15638143177)) (node (lf 1876069) (lf 1022435872735952918) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3457359) (lf 7969849211738563002400) (lf 14161207443)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 8486466156383682871372) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 846773493613166640) (lf 1941707) (lf 1941707))) (node (node (lf 2214764557) (lf 3359103) (lf 7969930293024530235454) (lf 2214764557)) (node (lf 94905178124558541550665754) (lf 15435874388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415303) (lf 131949449314388) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194289) (lf 5903597691702104670220) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1220741) (lf 14020088513050675347516) (lf 8559982885914686996500) (lf 1220741)) (node (lf 12416589993) (lf 927840488210939956) (lf 12416589993) (lf 12416589993)) (node (lf 97926681115941660810297348) (lf 9372026947921477763116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025195735) (lf 1022398488803180558) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 918828891447050372) (lf 3162407) (lf 7969714100451206758426) (lf 918828891447050372)) (node (lf 105015240155279) (lf 117656670634070) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436448843) (lf 8412724202890844700724) (lf 5436448843) (lf 5436448843)) (node (lf 8707908163813707907236) (lf 1022439171539320858) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1252047977019793414) (lf 3277151) (lf 6936804524210208047140) (lf 1252047977019793414)) (node (lf 103916265447573) (lf 112162266251316) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178595529) (lf 1035940072535146572) (lf 132505178595529) (lf 132505178595529)) (node (lf 7315693645) (lf 1022421581366280248) (lf 7315693645) (lf 7315693645))) (node (node (lf 123156108083344) (lf 12483338298) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094124085) (lf 131956025983066) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348821) (lf 1035945570093285462) (lf 53332287348821) (lf 53332287348821)) (node (lf 811059) (lf 6493947545257412608012) (lf 811059) (lf 811059)))) (node (node (node (lf 204817) (lf 17114587327) (lf 7010555462912068419604) (lf 204817)) (node (lf 12550758539) (lf 1026922978548154426) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768226848774) (lf 1026916379263664174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1843297) (lf 1022399588717477908) (lf 1843297) (lf 1843297))) (node (node (lf 1140973581) (lf 3375413) (lf 8191237158922709663770) (lf 1140973581)) (node (lf 62125695688749) (lf 1080989263820882020) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 1144013269855305780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870068535266394278) (lf 1130517866417356832) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972959257) (lf 3342697) (lf 7305757426680649449520) (lf 5972959257)) (node (lf 12819308695) (lf 119859250413626) (lf 12819308695) (lf 12819308695)) (node (lf 8855446076609772716176) (lf 8855464089352839921742) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584211047) (lf 972880880249536572) (lf 7584211047) (lf 7584211047))) (node (node (lf 88253503491431971867082756) (lf 15033475168) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 15436021862) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627905540248) (lf 1080983765390327898) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1859763) (lf 6789194529629104635916) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1253521) (lf 3547567) (lf 8560145015501272629268) (lf 1253521)) (node (lf 103915728511141) (lf 1080976068271767559) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 9298239972726016966702) (lf 7047028807) (lf 7047028807)) (node (lf 123710025113761) (lf 1022435872601735188) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14026940557) (lf 3440961) (lf 7969786161343779700768) (lf 14026940557)) (node (lf 1080961229026328744) (lf 138547391594616) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609573945543) (lf 1035930176930496570) (lf 122609573945543) (lf 122609573945543)) (node (lf 132506789404841) (lf 1130522264732368932) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 120409073868939) (lf 3252619) (lf 7231970454783723536440) (lf 120409073868939)) (node (lf 1107989973884518550) (lf 138552156323916) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 48933972254741) (lf 119854821228628) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 1130525565414785092) (lf 16040911023) (lf 16040911023))) (node (node (lf 8412526040113757855876) (lf 783720902088310828) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 8043591158634331406380) (lf 12819325103) (lf 12819325103)) (node (lf 6510305357) (lf 9371981942711529554020) (lf 6510305357) (lf 6510305357)) (node (lf 16443547829) (lf 8191291194421656813580) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 548869) (lf 8121147479) (lf 8191029986742780477454) (lf 548869)) (node (lf 10847144907794660253702) (lf 94566926155820) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228358201) (lf 8265060173910305767468) (lf 4228358201) (lf 4228358201)) (node (lf 745557) (lf 9372081021903331885156) (lf 745557) (lf 745557))) (node (node (lf 1646761) (lf 3260681) (lf 8191048005539336503318) (lf 1646761)) (node (lf 130304007577741) (lf 1144026463994478599) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 7896044232040197341236) (lf 7047094345) (lf 7047094345)) (node (lf 15101206689) (lf 1022407285433204758) (lf 15101206689) (lf 15101206689))) (node (node (lf 1543675923) (lf 3195205) (lf 7305739403486046912544) (lf 1543675923)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 122609439695047) (lf 9298086866831360507980) (lf 122609439695047) (lf 122609439695047)) (node (lf 1049465172316979368) (lf 846767996055027750) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 981886983751221386) (lf 3473785) (lf 7969876246530466807864) (lf 981886983751221386)) (node (lf 66524279119897) (lf 123159127523406) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775720983) (lf 1080987063388209236) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335435) (lf 113643491687329514818043960) (lf 8191327224318187470862) (lf 1335435)) (node (lf 7046766629) (lf 927837189676056622) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 8855419034664868462636) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034767) (lf 1022413881831981068) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1155085) (lf 3211543) (lf 8191210135125922136086) (lf 1155085)) (node (lf 34637904994319) (lf 126452897726548) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214411) (lf 98964100251700) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076771388835266596) (lf 1022407285701640218) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5704687637) (lf 3342673) (lf 7969885240535582031904) (lf 5704687637)) (node (lf 33538930286613) (lf 11677630510) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434513) (lf 9298140910026889052236) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859787) (lf 855780694478536752) (lf 1859787) (lf 1859787))) (node (node (lf 499745) (lf 3506559) (lf 8560226106682844512324) (lf 499745)) (node (lf 105016045559963) (lf 119861129461846) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653068487) (lf 1144052852273938516) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507057660081) (lf 6493920523659648335884) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 188423) (lf 69826438225983) (lf 7010483405318030360596) (lf 188423)) (node (lf 3959791659) (lf 1008905281637974068) (lf 3959791659) (lf 3959791659)) (node (lf 918844288368394372) (lf 9371756733043346669614) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140202833862863) (lf 1022408384407977998) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 9961593089371192508422) (lf 3326247) (lf 6789194537325686030362) (lf 9961593089371192508422)) (node (lf 105015105904783) (lf 1080983766396960858) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448781) (lf 8855464075059188760628) (lf 5436448781) (lf 5436448781)) (node (lf 108203214782563847118798918) (lf 1130494776672829472) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14429642899) (lf 3391845) (lf 7231952430489609371686) (lf 14429642899)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 9372081008709192351820) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177957) (lf 1022435875017654328) (lf 16175177957) (lf 16175177957))) (node (node (lf 1335331) (lf 13825515598) (lf 1335331) (lf 1335331)) (node (lf 4094124085) (lf 126458870415456) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 8412724223781565628506) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598057) (lf 16980517089) (lf 7010591491709087449108) (lf 598057)) (node (lf 33538124849165) (lf 1135009369605242938) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023044291) (lf 8855419035764380090414) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018337) (lf 792714904921833492) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473613) (lf 3178809) (lf 8560262112390119358490) (lf 3288473613)) (node (lf 62125695672337) (lf 1135032459349426276) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523139599) (lf 8265069188806141919290) (lf 44535523139599) (lf 44535523139599)) (node (lf 66527500755045) (lf 1022408385884373028) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14563877015) (lf 3375473) (lf 7969849220534656024624) (lf 14563877015)) (node (lf 12819259559) (lf 12483231802) (lf 12819259559) (lf 12819259559)) (node (lf 14698602707) (lf 1144027563506466894) (lf 14698602707) (lf 14698602707)) (node (lf 7449927759) (lf 1044959920737026108) (lf 7449927759) (lf 7449927759))) (node (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 139654083887216) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825607806998102042) (lf 8486529217773582450784) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121131109) (lf 7010591487311040937996) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 548875) (lf 17114783975) (lf 6789122473134578204686) (lf 548875)) (node (lf 15503532199) (lf 1026915279751708679) (lf 15503532199) (lf 15503532199)) (node (lf 4228325409) (lf 8265069181109560524844) (lf 4228325409) (lf 4228325409)) (node (lf 6510256205) (lf 1144040757646000230) (lf 6510256205) (lf 6510256205))) (node (node (lf 1812045835) (lf 3244301) (lf 7969714098252183502870) (lf 1812045835)) (node (lf 130304812884109) (lf 1026933973664432206) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 918833285667848244) (lf 14564270279) (lf 14564270279)) (node (lf 843875) (lf 1022420479572934678) (lf 843875) (lf 843875))) (node (node (lf 5570224147) (lf 3342661) (lf 8560118000500578123808) (lf 5570224147)) (node (lf 1482931) (lf 119858310889516) (lf 1482931) (lf 1482931)) (node (lf 131405532684431) (lf 1008918473160163404) (lf 131405532684431) (lf 131405532684431)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971))) (node (node (lf 4093911067) (lf 3375485) (lf 7969876248729490063420) (lf 4093911067)) (node (lf 12416622761) (lf 13825409102) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 1080989262411497556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 1130525566220091472) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1597603) (lf 1007707) (lf 5903651739295679725588) (lf 1597603)) (node (lf 11342766245) (lf 1035923580733145134) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 9371954890327439704108) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701903) (lf 1022421578413490188) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 5167751181) (lf 3326231) (lf 8191291199919214952470) (lf 5167751181)) (node (lf 91277957943849737030778894) (lf 138547391594580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198019) (lf 8265105214304626065460) (lf 13893198019) (lf 13893198019)) (node (lf 134705812644037) (lf 846761398985261082) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 83572884127876) (lf 3277145) (lf 8560226086891635212320) (lf 83572884127876)) (node (lf 93091568025198314593337364) (lf 125356003328046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553901283135817486237712) (lf 9298167931624653324364) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224444023323630321834) (lf 1022435874480783408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 499725) (lf 139646903238663) (lf 8191327260602071187536) (lf 499725)) (node (lf 105015911211163) (lf 131955757547606) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 9371927891819419615318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16174948529) (lf 7231790286609372577804) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1237127) (lf 14093884496544365527102) (lf 8191075026037589147668) (lf 1237127)) (node (lf 11611234467) (lf 98964972961844) (lf 11611234467) (lf 11611234467)) (node (lf 1026932878649892996) (lf 918829987132964910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140202699579599) (lf 1022424877082640398) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 113811198697611) (lf 3457325) (lf 7010591495007622332442) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 1026943869403299936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1035926878395613236) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 828750300621242400) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214797335) (lf 3359079) (lf 7010591507102250238000) (lf 2214797335)) (node (lf 9002857885867424759956) (lf 12080578612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 8412679181188222074958) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980484325) (lf 882808887701962812) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013838499) (lf 688135) (lf 12013838499) (lf 12013838499)) (node (lf 8389107771) (lf 139653010145376) (lf 8389107771) (lf 8389107771)) (node (lf 103972048137830297449857048) (lf 8486529214475047567450) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023651) (lf 7305631306099873546252) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1253511) (lf 16913400032) (lf 8560117993903508357140) (lf 1253511)) (node (lf 90673421238059478307602444) (lf 963882479503720524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 8486529190285791756334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510223393) (lf 1022420479438716948) (lf 6510223393) (lf 6510223393))) (node (node (lf 5436219409) (lf 3391803) (lf 7231862355198526914592) (lf 5436219409)) (node (lf 97318524526761) (lf 126452763656294) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232104534031) (lf 8412679170193105797178) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528037642341) (lf 1022420480512458788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12416458905) (lf 3482023) (lf 7969885249331675054128) (lf 12416458905)) (node (lf 16577454247) (lf 13690896460) (lf 16577454247) (lf 16577454247)) (node (lf 14698569875) (lf 117655797940308) (lf 14698569875) (lf 14698569875)) (node (lf 7449731119) (lf 1022435875420307518) (lf 7449731119) (lf 7449731119))) (node (node (lf 125905692598437) (lf 1089656) (lf 125905692598437) (lf 125905692598437)) (node (lf 138551150198956) (lf 6641611587432091074604) (lf 138551150198956) (lf 138551150198956)) (node (lf 120410684874907) (lf 8855473106447699329120) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389566549) (lf 7674692288364302270476) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138821) (lf 2023655) (lf 6789194530728616263694) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1080958476085460999) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094042145) (lf 1080958476085788716) (lf 4094042145) (lf 4094042145)) (node (lf 794701) (lf 138001326563388) (lf 794701) (lf 794701))) (node (node (lf 11476770955) (lf 3260687) (lf 6936768487716607623190) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 1135020364721520718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 8855355988668131672116) (lf 15638012101) (lf 15638012101)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579))) (node (node (lf 14161191059) (lf 3293511) (lf 8191201133424225517600) (lf 14161191059)) (node (lf 1532083) (lf 131952938975276) (lf 1532083) (lf 1532083)) (node (lf 8781650092566125297806) (lf 112158239785036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 109412288176133264657432618) (lf 1022439172344627238) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 4093861901) (lf 3473789) (lf 8191291220809935880252) (lf 4093861901)) (node (lf 34638710399003) (lf 14630469716) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610110881991) (lf 1080990361923141716) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 1130531064315183192) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 303109) (lf 2056411) (lf 7010456383720266088468) (lf 303109)) (node (lf 11879653541) (lf 1144009971790233646) (lf 11879653541) (lf 11879653541)) (node (lf 55531042086981) (lf 1035922480349102124) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364418639) (lf 1022435872064864268) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 774698310208405636) (lf 3260709) (lf 6936696432321592819738) (lf 774698310208405636)) (node (lf 105015240155303) (lf 1035945571099918422) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504331) (lf 8412697181293080428596) (lf 14698504331) (lf 14698504331)) (node (lf 134705543946405) (lf 1022425977399590938) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1237015) (lf 3473755) (lf 6936768495413189017636) (lf 1237015)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573325) (lf 9298185946023162839116) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584194637) (lf 1044931878828441648) (lf 7584194637) (lf 7584194637))) (node (node (lf 794657) (lf 11678048302) (lf 794657) (lf 794657)) (node (lf 9224218816401005428890) (lf 123159932829786) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061472918) (lf 9298185951520720978006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958515) (lf 8559955859918876213260) (lf 958515) (lf 958515)))) (node (node (node (lf 204807) (lf 17114783935) (lf 7674584206371291693076) (lf 204807)) (node (lf 12550791339) (lf 927843786745823290) (lf 12550791339) (lf 12550791339)) (node (lf 98530627489893313900199942) (lf 9298086850338686091310) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144037465621479630) (lf 1022435872199081998) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 927837190414786694) (lf 3457327) (lf 8191201130125690634266) (lf 927837190414786694)) (node (lf 8781505959233624260750) (lf 1144037459715145824) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 9298239976024551850036) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608413863) (lf 1022424878290599968) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410069) (lf 3211625) (lf 8560118009296671146032) (lf 3825410069)) (node (lf 12819308723) (lf 113262180548666) (lf 12819308723) (lf 12819308723)) (node (lf 8855378520966094717072) (lf 9298140911126400680014) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980484269) (lf 936852083230507068) (lf 16980484269) (lf 16980484269))) (node (node (lf 55528357404707) (lf 14362402902) (lf 55528357404707) (lf 55528357404707)) (node (lf 499757) (lf 138553766936676) (lf 499757) (lf 499757)) (node (lf 1008925627905540248) (lf 1035947769116541018) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056403) (lf 8560009903114404757516) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1253509) (lf 3326211) (lf 7969840197942238478356) (lf 1253509)) (node (lf 103915460059301) (lf 1035940073407561804) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 8855473078959908634670) (lf 4899528773) (lf 4899528773)) (node (lf 15101321433) (lf 936830092997951508) (lf 15101321433) (lf 15101321433))) (node (node (lf 14026940559) (lf 3350935) (lf 7010555469509138186272) (lf 14026940559)) (node (lf 132503030833321) (lf 1135039056419192944) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644899552838074382) (lf 8486511182484352008250) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404901) (lf 936838889090973732) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6107389979) (lf 3424627) (lf 8560262124484747264048) (lf 6107389979)) (node (lf 1107989974287270038) (lf 126457528238156) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 46734814781461) (lf 1026940568519524436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 1022435875822960708) (lf 16175194287) (lf 16175194287))) (node (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 9297942734051098345516) (lf 8523341883) (lf 8523341883)) (node (lf 1126020317460381850) (lf 8855473108646722584676) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7852433461) (lf 7969849200743446724620) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1138823) (lf 66527500640313) (lf 8191147080333092323342) (lf 1138823)) (node (lf 3825541159) (lf 1144008871808172039) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969645944864) (lf 8265105209906579554348) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1024085) (lf 1022401787203895308) (lf 1024085) (lf 1024085))) (node (node (lf 13624270987) (lf 3195157) (lf 8191183113528157863958) (lf 13624270987)) (node (lf 26941189349415) (lf 123154362794068) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663051) (lf 8855364995867386429492) (lf 1663051) (lf 1663051)) (node (lf 57731139018789) (lf 1022439171270885398) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3178833) (lf 8191210140623480274976) (lf 12013756563)) (node (lf 12550824083) (lf 98967723868206) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412365) (lf 9371909871923351961676) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941675) (lf 1022420481317765168) (lf 1941675) (lf 1941675))) (node (node (lf 4093911061) (lf 3383707) (lf 8560262132181328658494) (lf 4093911061)) (node (lf 94905178124558541550600218) (lf 16107044948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 1135039055815114836) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 6493893502061884063756) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 1351813) (lf 16980549821) (lf 6051252713483388846100) (lf 1351813)) (node (lf 15637815465) (lf 98964972666932) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115943860034904068) (lf 1144008871808794668) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123710025195727) (lf 1022399588314824718) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918828891648401540) (lf 3211559) (lf 8191075029336124031002) (lf 918828891648401540)) (node (lf 131404458762415) (lf 117656804851798) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388921869) (lf 8486511179185817124916) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003056068993060733092) (lf 1130525562596212762) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1252047976952643590) (lf 3318163) (lf 7674674287159932289060) (lf 1252047976952643590)) (node (lf 134702859493557) (lf 113261777895476) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353743) (lf 9371981929517390020684) (lf 132506252353743) (lf 132506252353743)) (node (lf 7315693613) (lf 1022424879901212728) (lf 7315693613) (lf 7315693613))) (node (node (lf 15033704600) (lf 12483354682) (lf 15033704600) (lf 15033704600)) (node (lf 4094124077) (lf 14630715482) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882133) (lf 9298194958719975735382) (lf 66526426882133) (lf 66526426882133)) (node (lf 679987) (lf 6789095450437302304780) (lf 679987) (lf 679987)))) (node (node (node (lf 335889) (lf 9408965512754617893054) (lf 7231916391796985692180) (lf 335889)) (node (lf 6862972516324592599178) (lf 1080966174076698682) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821735768159698950) (lf 1035923578652622894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338137) (lf 1022401787740766228) (lf 6510338137) (lf 6510338137))) (node (node (lf 2214731791) (lf 3391797) (lf 8560181047596826542106) (lf 2214731791)) (node (lf 3288719401) (lf 1080989262411497479) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027697804) (lf 9372080995515052818484) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9076843046387410583718) (lf 1022435873407041568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5973155865) (lf 3359083) (lf 7674692308155511570480) (lf 5973155865)) (node (lf 16577454265) (lf 123157785346106) (lf 16577454265) (lf 16577454265)) (node (lf 1728595) (lf 9371972923417646891086) (lf 1728595) (lf 1728595)) (node (lf 8523751535) (lf 1022435875286089788) (lf 8523751535) (lf 8523751535))) (node (node (lf 88255274378863047984037892) (lf 15033491552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107757) (lf 138553901154406) (lf 8389107757) (lf 8389107757)) (node (lf 123159866572952) (lf 9298239996915272777818) (lf 123159866572952) (lf 123159866572952)) (node (lf 1728691) (lf 6936768482219049484300) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384593) (lf 3383707) (lf 7674728321559367811092) (lf 1384593)) (node (lf 97318390243469) (lf 112159112495180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 9372026949020989390894) (lf 5436416069) (lf 5436416069)) (node (lf 15101321377) (lf 1022439171136667668) (lf 15101321377) (lf 15101321377))) (node (node (lf 11879587985) (lf 3473729) (lf 8191147090228696973344) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 139646903238776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405666967751) (lf 1080966173204283450) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789388489) (lf 1022439172210409508) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 102264984453258) (lf 3375481) (lf 7674692312553558081592) (lf 102264984453258)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 5704818709) (lf 1135026961187029076) (lf 5704818709) (lf 5704818709)) (node (lf 17114718415) (lf 1044959921273897028) (lf 17114718415) (lf 17114718415))) (node (node (lf 1368103) (lf 810742499852582956) (lf 1368103) (lf 1368103)) (node (lf 17114325179) (lf 8264952087519248678956) (lf 17114325179) (lf 17114325179)) (node (lf 8389402715) (lf 9298240002412830916708) (lf 8389402715) (lf 8389402715)) (node (lf 138554908639412) (lf 8560262104693537964044) (lf 138554908639412) (lf 138554908639412)))))) (node (node (node (node (node (lf 90119) (lf 8523800679) (lf 8191048001141289992206) (lf 90119)) (node (lf 10847144907794593103878) (lf 981879285692973100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228358193) (lf 9298077842039919706156) (lf 4228358193) (lf 4228358193)) (node (lf 8389353549) (lf 9298240003512342544486) (lf 8389353549) (lf 8389353549))) (node (node (lf 7379454317793767374980) (lf 3293449) (lf 6493974572352735019030) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 113258623828046) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 8264979113515059462196) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976446263456) (lf 1022408384944848918) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1812111379) (lf 3227973) (lf 7674674284960909033504) (lf 1812111379)) (node (lf 3959857203) (lf 113261241024556) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 9371873843126332932172) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080992019110232232) (lf 1022420480646676518) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 981886983751221386) (lf 3539321) (lf 7969930289725995352120) (lf 981886983751221386)) (node (lf 8120639529) (lf 125358150811726) (lf 8120639529) (lf 8120639529)) (node (lf 48934106488855) (lf 1135030259721961556) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 1022435876628267088) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1597579) (lf 13872496542763149099064) (lf 5903633724897170210836) (lf 1597579)) (node (lf 3825606697) (lf 95666437783598) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 9298140892434703007788) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701915) (lf 1022418279878557708) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1140957195) (lf 3227927) (lf 8191237156723686408214) (lf 1140957195)) (node (lf 34637770711055) (lf 131950321729620) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980291) (lf 1135006070466052148) (lf 13758980291) (lf 13758980291)) (node (lf 134706081112293) (lf 1022408385213284378) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 8191246169420499304480) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 9371927886321861476428) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859755) (lf 1022424879364341808) (lf 1859755) (lf 1859755))) (node (node (lf 4093812749) (lf 3539327) (lf 8560262135479863541828) (lf 4093812749)) (node (lf 103916399648939) (lf 123159664394326) (lf 103916399648939) (lf 103916399648939)) (node (lf 122609976533143) (lf 8265123247394833252438) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175145169) (lf 6789068428839538032652) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 319495) (lf 14093884496544902529118) (lf 7305631310497920057364) (lf 319495)) (node (lf 3959808043) (lf 1026919680013271092) (lf 3959808043) (lf 3959808043)) (node (lf 8412634141899923931268) (lf 7527109347266800336942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099727) (lf 1022413881966198798) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81605370723237347941498886) (lf 3375405) (lf 6936768489915630878746) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 119855693889626) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167947789) (lf 1026919679140855860) (lf 5167947789) (lf 5167947789)) (node (lf 108203214782563847118798886) (lf 1022413883174158368) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 963853893275631750) (lf 3424613) (lf 7969840207837843128358) (lf 963853893275631750)) (node (lf 134702322458773) (lf 125356405981236) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 963883575726997582) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980517101) (lf 1022439173552586808) (lf 16980517101) (lf 16980517101))) (node (node (lf 2617548835) (lf 13825531982) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860085) (lf 131956428636256) (lf 68723570860085) (lf 68723570860085)) (node (lf 103971162662587912732344344) (lf 8855446081551400173658) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251)))) (node (node (node (lf 79791760605869320014184452) (lf 17047716080) (lf 7231952420594004721684) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 927853682484691020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023109831) (lf 9298140893534214635566) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332689952801) (lf 1022413882368851988) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957261) (lf 3277113) (lf 8560289133987883630618) (lf 5435957261)) (node (lf 7583703081) (lf 1135032459483644004) (lf 7583703081) (lf 7583703081)) (node (lf 52232238784583) (lf 927843785873408058) (lf 52232238784583) (lf 52232238784583)) (node (lf 57731273498665) (lf 1022413883442593828) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805780629) (lf 3408241) (lf 8191210149419573297200) (lf 10805780629)) (node (lf 12819259543) (lf 138550948364346) (lf 12819259543) (lf 12819259543)) (node (lf 14430134467) (lf 981902372551442516) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 1022424880303865918) (lf 7449927727) (lf 7449927727))) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916332548268) (lf 16912449656) (lf 103916332548268) (lf 103916332548268)) (node (lf 122610245066955) (lf 8855464099248444571744) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121131093) (lf 7674674273965792755724) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 286739) (lf 17114783959) (lf 7674566188674247294990) (lf 286739)) (node (lf 11745419427) (lf 1035922481221517356) (lf 11745419427) (lf 11745419427)) (node (lf 4228259873) (lf 9371873825534146887724) (lf 4228259873) (lf 4228259873)) (node (lf 8389402709) (lf 1135039055815180400) (lf 8389402709) (lf 8389402709))) (node (node (lf 1812062219) (lf 3162383) (lf 8191075027137100775446) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1035941172919189582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 8265060178308352278580) (lf 15638012103) (lf 15638012103)) (node (lf 811075) (lf 1130506870629826582) (lf 811075) (lf 811075))) (node (node (lf 10134659219) (lf 3162439) (lf 7010609512704666730528) (lf 10134659219)) (node (lf 12550840499) (lf 123156845821996) (lf 12550840499) (lf 12550840499)) (node (lf 8781650092566125297862) (lf 1026932871938080844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909411) (lf 936839988602601510) (lf 909411) (lf 909411))) (node (node (lf 270363) (lf 3391869) (lf 7969885255928744820796) (lf 270363)) (node (lf 12416622745) (lf 138552290541646) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 125352379449428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510795824) (lf 1044959922079203408) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 7158066364012550996100) (lf 1007675) (lf 6493947549655459119124) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1080959577006932014) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 52232909938767) (lf 1022424876948422668) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 8560289131788860375062) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 139646903238740) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698537163) (lf 8486466143189543338036) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644005) (lf 1022420479841370138) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 810731505810817156) (lf 3342681) (lf 8191327234213792120864) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 126455514972206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 101553901350691461298487312) (lf 8486529206778466173004) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941613) (lf 1130522265537675312) (lf 1941613) (lf 1941613))) (node (node (lf 1318945) (lf 11543814188) (lf 8560262142076933308496) (lf 1318945)) (node (lf 9224227824150620029098) (lf 14362280022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191327264458147414166) (lf 8412724221582542372950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8892402629997261095088) (lf 7305577262904345001996) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1368199) (lf 115457101795695841518534718) (lf 8560009907512451268628) (lf 1368199)) (node (lf 12550774955) (lf 1135006071070359604) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 8412634127599762243630) (lf 1630279) (lf 1630279)) (node (lf 9371954918371161194702) (lf 1022425976594284558) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 783705509597364358) (lf 3522861) (lf 7674674281662374150170) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 1035951068658057312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 9298194940028278063156) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407277777063) (lf 846764697520144416) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3825410071) (lf 3408231) (lf 7674674293757002055728) (lf 3825410071)) (node (lf 9002839869819446395028) (lf 138550545711156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353681) (lf 8486466157483194499150) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676941) (lf 1022424880169648188) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476983971) (lf 1106004) (lf 11476983971) (lf 11476983971)) (node (lf 4094074925) (lf 126459138850916) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 1026940569861783642) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023635) (lf 7674566187574735667212) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1384583) (lf 3162371) (lf 7010609506107596963860) (lf 1384583)) (node (lf 97318390292645) (lf 1026932874152804428) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489772093574) (lf 8855464071760653877294) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332287299617) (lf 1130506870495608852) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9731956877) (lf 3440955) (lf 8191093047033168429088) (lf 9731956877)) (node (lf 97318524526737) (lf 126452897874022) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104501263) (lf 8486466146488078221370) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454227529) (lf 1022421580024102948) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14563942553) (lf 3539313) (lf 8560181059691454447664) (lf 14563942553)) (node (lf 16577257623) (lf 117661435084876) (lf 16577257623) (lf 16577257623)) (node (lf 981902380672499858) (lf 1135024762163740756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194343) (lf 1044959920871243838) (lf 16175194343) (lf 16175194343))) (node (node (lf 125906229469349) (lf 1106040) (lf 125906229469349) (lf 125906229469349)) (node (lf 138551150149804) (lf 783720898799976492) (lf 138551150149804) (lf 138551150149804)) (node (lf 1126021967331868874) (lf 9298194964217533874272) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389566517) (lf 7969840193544191967244) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204357) (lf 2023639) (lf 6936768483318561112078) (lf 1204357)) (node (lf 1384489) (lf 94566926450732) (lf 1384489) (lf 1384489)) (node (lf 3825606689) (lf 94566053740588) (lf 3825606689) (lf 3825606689)) (node (lf 1024097) (lf 1022395190134030348) (lf 1024097) (lf 1024097))) (node (node (lf 13624254603) (lf 3293455) (lf 8191147084731138834454) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 117656670355540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 9371864822732938641460) (lf 14564335817) (lf 14564335817)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779))) (node (node (lf 10403111059) (lf 3342663) (lf 8560136014899087638560) (lf 10403111059)) (node (lf 1466531) (lf 11543707692) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 1135019264605585484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958125) (lf 1044959919260631078) (lf 1958125) (lf 1958125))) (node (node (lf 221197) (lf 3506557) (lf 8560226102284798001212) (lf 221197)) (node (lf 34638576115739) (lf 15033172052) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653084887) (lf 126451891093588) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 1044959923018727518) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 565253) (lf 2056379) (lf 7674539170375017906196) (lf 565253)) (node (lf 12416524453) (lf 837768495663366196) (lf 12416524453) (lf 12416524453)) (node (lf 97926090784102505085681668) (lf 9371981911925203976236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756520526) (lf 1022439170599796748) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 918813498284261508) (lf 3309861) (lf 7010483408616565243930) (lf 918813498284261508)) (node (lf 97318524477583) (lf 1080981567373705302) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043708269824413548682) (lf 9298140896832749518900) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074085041039229124) (lf 1022431474957811738) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1252013892092182534) (lf 3490139) (lf 7010555471708161441828) (lf 1252013892092182534)) (node (lf 99517816152213) (lf 139649654702126) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595533) (lf 9371972922318135263308) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194605) (lf 846777891659677752) (lf 7584194605) (lf 7584194605))) (node (node (lf 6509830161) (lf 12080685108) (lf 6509830161) (lf 6509830161)) (node (lf 9224227823600260169882) (lf 125358956118106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798001593970114710) (lf 9371972927815693402198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974947) (lf 8191029985643268849676) (lf 974947) (lf 974947)))) (node (node (node (lf 335879) (lf 17114718431) (lf 6789194534027151147028) (lf 335879)) (node (lf 11745452171) (lf 102263507550266) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 963865983540953134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144037465621446862) (lf 1022439170734014478) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 927837190347636870) (lf 3211569) (lf 7969849208440028119066) (lf 927837190347636870)) (node (lf 1450033) (lf 1035953267547095140) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 9372026952319524274228) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407143297191) (lf 1022425977802244128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893717) (lf 3260777) (lf 7010609521500759752752) (lf 5972893717)) (node (lf 12416606359) (lf 12482936890) (lf 12416606359) (lf 12416606359)) (node (lf 8855446076609906966672) (lf 9371927887421373104206) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906480301) (lf 1022431477239513148) (lf 15906480301) (lf 15906480301))) (node (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (node (lf 8389107757) (lf 139653278580836) (lf 8389107757) (lf 8389107757)) (node (lf 123159866687640) (lf 9298194960918998990938) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056371) (lf 6789140486433576091660) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1384581) (lf 3416479) (lf 8191201126827155750932) (lf 1384581)) (node (lf 95119232770189) (lf 1035940073541779532) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1035923579860729902) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179297) (lf 1022431474555158548) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10805715085) (lf 3375425) (lf 7231916398394055458848) (lf 10805715085)) (node (lf 132503030833297) (lf 1144046255673950320) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858300615) (lf 9371954898024021098554) (lf 114912858300615) (lf 114912858300615)) (node (lf 128108608659657) (lf 1022431475628900388) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 50031738707979) (lf 3473779) (lf 8560289146082511536176) (lf 50031738707979)) (node (lf 1107986675349635222) (lf 131955086458956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5973385285) (lf 1035947767908483156) (lf 5973385285) (lf 5973385285)) (node (lf 17114718439) (lf 1130522266879852612) (lf 17114718439) (lf 17114718439))) (node (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956382669815962) (lf 1035953266674679908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549861) (lf 8191237151226128269324) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1204359) (lf 13872496543863466164312) (lf 8560081961807954444302) (lf 1204359)) (node (lf 7046766631) (lf 1144008872412823596) (lf 7046766631) (lf 7046766631)) (node (lf 1441184869865881632) (lf 9298122878036193493036) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1024077) (lf 1022405085738827788) (lf 1024077) (lf 1024077))) (node (node (lf 11476885643) (lf 3277077) (lf 7305757412386998288406) (lf 11476885643)) (node (lf 26941189349391) (lf 125353251864660) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 9371873829932193398836) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280644) (lf 1130525562327777302) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161240211) (lf 3211601) (lf 8560145022098342395936) (lf 14161240211)) (node (lf 1482805) (lf 102266258800686) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 8265123241897275113548) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 1130506872374657072) (lf 1958115) (lf 1958115))) (node (node (lf 270357) (lf 3408255) (lf 8560181070686570725444) (lf 270357)) (node (lf 94905178115550791936065562) (lf 983124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976631495) (lf 1144046255204073556) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057856721) (lf 7674485122781442850828) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1613957) (lf 16980484285) (lf 6493974571253223391252) (lf 1613957)) (node (lf 15637881001) (lf 963869285229969460) (lf 15637881001) (lf 15637881001)) (node (lf 125907571876035) (lf 9372080991117006307372) (lf 125907571876035) (lf 125907571876035)) (node (lf 140202833862875) (lf 1022401787338113038) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1171471) (lf 3227943) (lf 8560009910810986151962) (lf 1171471)) (node (lf 131403519221903) (lf 1135024762163740677) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996941) (lf 8855446060660679245876) (lf 5167996941) (lf 5167996941)) (node (lf 9003074083391570215076) (lf 1044959918455324698) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10268893331) (lf 3342687) (lf 7674692301558441803812) (lf 10268893331)) (node (lf 101716973625493) (lf 12080283700) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573265) (lf 1080976068808933452) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389501005) (lf 1022425979412856888) (lf 8389501005) (lf 8389501005))) (node (node (lf 15033704592) (lf 13691297868) (lf 15033704592) (lf 15033704592)) (node (lf 499771) (lf 138553095848026) (lf 499771) (lf 499771)) (node (lf 66526963769431) (lf 9371981935014948159574) (lf 66526963769431) (lf 66526963769431)) (node (lf 111830139851395718072385586) (lf 6936669403027247153164) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 598033) (lf 17114833137) (lf 7674638249566820237332) (lf 598033)) (node (lf 1417261) (lf 102262634921989) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 1080959575597416494) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338129) (lf 1022405086275698708) (lf 6510338129) (lf 6510338129))) (node (node (lf 3288473615) (lf 3424565) (lf 8191291202118238208026) (lf 3288473615)) (node (lf 3288719377) (lf 1080989263955099748) (lf 3288719377) (lf 3288719377)) (node (lf 1062962225558880396) (lf 918836584202731578) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9076870067985174806694) (lf 1022439171941974048) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10268893333) (lf 3391851) (lf 7969840213335401267248) (lf 10268893333)) (node (lf 12416508055) (lf 125356808634426) (lf 12416508055) (lf 12416508055)) (node (lf 5839167571) (lf 8855473096552094679118) (lf 5839167571) (lf 5839167571)) (node (lf 7584211023) (lf 1130522266342981692) (lf 7584211023) (lf 7584211023))) (node (node (lf 88255274414891845003001860) (lf 15301910628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103916399665325) (lf 139653412798566) (lf 103916399665325) (lf 103916399665325)) (node (lf 1794139) (lf 9372026973210245202010) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 7231916387398939181068) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1646737) (lf 3178761) (lf 8191237155624174780436) (lf 1646737)) (node (lf 130304007577765) (lf 112159246712908) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 1144009971320422446) (lf 5973286981) (lf 5973286981)) (node (lf 15101272273) (lf 1044959918052671508) (lf 15101272273) (lf 15101272273))) (node (node (lf 14027071633) (lf 3522881) (lf 8560081971703559094304) (lf 14027071633)) (node (lf 1080961229026328720) (lf 95669054717996) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912858267791) (lf 9372080998813587701818) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080992019110461640) (lf 1044959919126413348) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 119857170497674) (lf 3408249) (lf 7969840217733447778360) (lf 119857170497674)) (node (lf 3825639449) (lf 13825114190) (lf 3825639449) (lf 3825639449)) (node (lf 102762974708232082422267924) (lf 1144034160575987796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718383) (lf 1022431477910601798) (lf 17114718383) (lf 17114718383))) (node (node (lf 10846892702916925472774) (lf 837764097616855084) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 140200551866543) (lf 8486313016404165951532) (lf 140200551866543) (lf 140200551866543)) (node (lf 794715) (lf 9372026978707803340900) (lf 794715) (lf 794715)) (node (lf 2023543) (lf 5903624714399380570126) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p38512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x254616c8950a6432354478531f87d60a5a8f7d1ef0f7d23464ce88d0a63b086478b531b8eea09541fd82d4a63301cc03b82f8a62f1dbc36d5315a3ce23da4a8c243055124664a8898312314c4e18a8372a62325b44a4488f8086262444780c4a61f20cc41b82bb08054c363b186c4910725ec44180668a6314c4976d2ed00cd4c2e0b18086a6130ad410a53079256228e4c488a292e726444b987bea60b13a4544c587151122764c5889ca60717f49814d1f9ae6186468f53038c0e180c6865301820a04e297fd2ff0bf717ec69686011b0d17ee2fc85fb1a2d4bfe6e48d250c1a35f297ec46d0a314bee2a78086a5f30134027837a92eb260c4ba87be91bb264446e52f79312223a97ac91f1117262c44552f382de03f404352f1809a013c1bb52ef81fe021a442c067110a24b2976c88312f62482975c83707d922ce4bd88b2a5d303d404352e7a3821062972c171010d060e41a88370303060c0118180a5c709141e5839ca5c30bc496fc77505a14b762b2842d08d14b6e1bd8373022e058c0a352d9906a1df4257885d0f9e17ba967c8350be617c439092cea5af4b1c2fa872d0ada15ac128824d005d4b5607f81c101061562494c98312514b4e080808691e72404479495392da254a4cdc99b11d6212641588490f720e62968d1e713194b3e3e7885ca59b021418152678e6e499a92ac68d24a94b2e4038763108d4b2607980d0a58f1c943ec85f4a58b114c36252c38dc61e32960c18f206b067c81a52bf8e024af611d8390a577169c1bd52b98a6e144a95bc2d908394ad625284d6a517125404351bb906e46e41da91bb06360c7494552b3910a019a8dcc8370e56096412d91b8a5631b54382487d90fa231a4b0c75d108d1c564b08714a55f1d2c956c4af25354a1e41b87dd06360c7494385f6931f20dc2f887dd076d21de43b898ea557147c3c752a9831e1072953c2550e594a96942872ca54720dc12a83ff0efe21743e883b6a54320dc12a83ff0efe0ebc3e8885c909b20ac426529f80fe020c0dd51cb88ce06fa4a0c773243921e643c89408baf20dc8e545d38ba6020c2eb42ffa492234217dc2ff00fa0bea94ec83707fa46ca2dac81706f516be2da87cf0b5d4a6e3b9872ca53312c4256802ea52f497c94ac82b100e1d8c4245293847a1c12365c68d0d954a4634a877908ce204c36f528f846608b435c528d8d2a1a6410a495d90fa257438a493790f224da498c99112614a2e25a9286a51302840bc9287896600ba942c4ab094e00ba2abc55712614a0e015817ea5030284217811f005d49fe1f18755052149f615a8300a4f70b8c3c65279a4b6268293bc6970d3200ba93ac8090c6a211a939c51b0a2949c64c7899112cd49be8df8964a4db1d5c90e526b8eba49a64158848a4cf0b8c3c752658d261fdc3a686b8a4c7095416852618d261d4490e525fa492266a92ec3e32449496e4c18950a4b3091c154525784860b6c154495f92be1c5292ac4530d95494e07c8300a4a3213c92382a8a49f157c2c5524d8e3e1c5c92648479056211a926c7f70d71492e0b88390a49326744c648d592da2352923c8d512da268a922c0d701aa008c03d8146910b258c442524386321f7c08d8374a4831094235523f809e1b3c15c821486a700f411681c903ed0d261a487c906a502d601c8281016948f62b285f0a477045408987dea4730c3c1d75237902e051a892c775017a02d43a4809704ae1cb22cbc30d06e904ae01d830d063204aa0dfc815037d16462c885970fbd448e891912508ee44a291ad23521e208ac87f5235844e08a4886512388f2120c8915233807605a404346d78d2a1b5c3965231839207d40f987fb069948be0e481f4a45b0d341a487fb04721c12915c051085612942345229809e092c1268214a44f1a4c34b8446a44b08bc1168290a4473b5c23b8ed8a44314142158468a36b46d490f846f08da13ec21284d6a43f122424584d6a36b14148da521d906e093c396521b8ef24866252872ca42f00e414584d3017148560278231010d484e088812aa42317ac396520f822205a4095520d84961d5c2d2c4a90e59167e2d2859f0fbd482e0b681b8a413122c27d8558a40f01442478086a40b0a0418152038d2a20cc40687dea4030a1c8fc51ff82220cfc09551fda3f202dc3ab8290a3f703dc0dc51f9807202d2458c98b116147de0b681c0a3eb0034003800100ce115443f890f9312243a8f9c543010d47c624c8086a3df25d44c188eea3db043c09851d7906a18f48eb51eb80f617528f4c7810a31479e4ce88ea8aaf21dc4cf45518aa201fc2ab51b7a36e17da8dec2d923791a9634587f30e7a1a928f2c30f06a11ade34986b6a3c7229c4bd8892a3c3205c3ef51df906a12a42fa51dd90621d4c25488410f8e17d247fc9a7083a21ee43d88fea3b70c543ef51d9906a159432391d7895e17ba8eac8350aca191c25785f6a3a71fbc3a083db1075474641b8315075d473e4cf88ed932223b28e6c3070731472e18a8255075d1a960ec86a4a3931254383495f9322257a8e3c5bf100a47163f483811045470e16c876b07ee106442491c191ee46fe4ce899aa37b06d41ea841ca37717d43ee83b4a37317d48dbc56b0ada00ba0dfc6950ef6084c36f41bd837a01ec0df51b5885611c28d9c81110b91c0603d808106051bfe37f80850e01) (ReplayFast.packedGroup 6 0x4f163a78448a7870f8442053c1877a09141ce53bf8f021cb29dec09f02f94eee12783aea7730c3c3ef52eda5da14b29dbc24f24714ed604a91f8a767079414853b1895217ba9d7c4670a1d4eb62148444a7571d041eb883aa7534c4434f53a78dc2113c36c53a58dc24e8e2dc881ea4bf497c41d53a1839a07ca9cfc42508d14e763bb880d091a126c36c539b8eee20349ccc6df0db24e5e1198708a72b045c91b5393886e4e464868066a71f16f42c5538d8fca1a7a9c5cc7b0a254e264c89387903e25364a6897ca70b1d3c22186b6a7070df41a553818132033a9bfc87712fd4df60b885dca6f71f943728820a6f308fc38353779046251c499537582d204ba9b9c255075d4dc6183839aa6df026406b536d8dca4b8e39d92e2a6d707c41a55369920a10da448c87111214d9e09c88a310e94d7604c80d0a69714d4252850ea68f03d406a530d81fe06ea984c44f0d894c0611e8702a5fb1f9c2e0881ea5c710d434f52db8b7e207a96bc23d0e0d4b1607980d48a231c84288525d884a11b292bc6e5103d49462de881e8a6301242985245906a4b5a918c82b24a131ee0258c7aa40b1a4c9a551ff803a4bf28fec319268d473697c92daa24b00e489251b7906a46da8e1c03d246146d601c91fc933b20ac8e1499190164b124c5c05123692626346935c930720bc8e64981808a4c024bdc68d261925e6027930892ef20bc97149718ec2495a4b6c04d248925ae3aa925c826700e4099496382d247fa4abc0f924091b2634686c8873b20bc1ce469f8d161a7a362c68d0d89077601a81dc83bf00d40ef41db806a076a21cc037087110de01b8436887700dc21d40af806202ba09cc045027104f6022813c8277011409d4137808a04da093c033024d030e02180c2818f010c06340c580860312064c0430191080602382008407011c10141ff808e07fa103c047040d10f601b843c83c300d40f04205808e081222bc04908ad1166024845888ab012422a445d8092117222dc04908b5212e415884a8d8f1a3436348c993222322493c991124d25164c88944910f2674443494d933a2532484c963121123064b188c0916b258c45a491392c6255a44ac9631129241e4b18912920325ec48348bf92f622fa453c97b114d238e48088e2919f2404467471592da1c524adc96d12d5251e4c1898091bf260c46f493f9306251a47ac8f5127d243647a890c92b323d44ad492f91ea24ba492c8f51249245e47a8916927b24f44ac48d9927a2362461c93d118522de49e88b690e3262c438490593162412437c98910dd22ee4c488ba8f7f25e43df488992ee1efa443c9710f7d019e44480669103221c033487f9102019a43ac87f00cd004e43a801290e721cc009487190e2004a1ccc82f07310e6e417839a873f20bc1cf484f9056213a2f2c82d0bc91a8634586a08d471a2c351535b80a24d6a9acc04b26b14b2602592c8a62f1a5498b53498a6e4d2299ac74926694b7602892dca5c3092c97052d98c964b6291bc04d246d48fe117923e816b03e405a528f8d264a3a920c051248149fe127927ea4eb1da493a523d906a48f291cc837247148860289220a45f08b4917520f8076483a909c03b2425485e07d9216842b013c10a446d80a211b2238c05108e111ae028846a88d30144234446f80a211ba42ec83310b946ce41991b283eb00f40fa45f3906a17ca2f8c8350be10ede41b83b68bef20d42fb45ef906a17ba2fac8350be902ee01c80ba816f00e405b41d18d320742218c697086104c601d8130825b00ec09640d38096034a06bc04b01ad1b7e34a86dea3db00ec8f64147809a051a06ac04b01a9033e02580ce81a3012c06840b9807202e205ec039017904be01d812ea6cb00ec09946b98d261ae235ec6930d791b7634a86dc8db71a5436d46d98d2a1b620f9c03d03e507ee01e81fa83ef00f40fb41f9807a07e2223c03f088d111601f8444889700fc2254449807e1122226c03f08990ebe41b83ae876320dc1d843b3906e0eca1dac8370769474e41491d28d771a4c35d46bf8d261afa420c831108113e602584f8a64b1d2c99252c7906a4b1a946c04f2519489e01f922690df21bc009453181da11dc2984c7b819e026c61cc09d0e592fd661c82e105c62fd261ccc7b05b230e2216c46d0d2e10b43ef53638e4e096c12c87df26c3159c2b4802ea6bf10bc25b80230add4d763b186c689f303d427c9358a6b710ac2355359813a03429abc2b1055e0dca9aac25507f60b429a9c04b009e0b3a9a8cb8f0c6a2ec29a7c73d03b209a29a6c0510b5d4d2e34c872703ee0a4a99fc68b0d1a37e297ec02709624bf2692c16f0385345e99f8d170c0a34929a4c773094a14529a3d2f90052045c10a837aa68b067c0d18fb2a6873f2c0d49044a683007400f817ea67f186c3048d7ca67b06d45e5499ba37e250a466c96d119a09a2475c829133521f643e88eaa6771fac39c883b905220ea99cc4f70dad4cde4b688cca66b00e401f854709c14cce0c88ea2a66319dc0e0532fa16240fc0c88fc4a493470420d51cd848e4732138c2710e59266e41d92491335246e4b6891aa65b0fdc1fa8a20a65718c4423529790524a5c41d532383b24c8a994c32b129325244b688e0a64f0fb41a85325807200f4178824b05254c8e3f9868b0e7a0b6412183cf0d4209a44a389831195)) (q (ReplayFast.packedGroup 6 0x47e491981f111720a1c2108caf1ad633bc0928e6e9d2714dc3b9874906b61294297850f00a21454749944b0e5a026ca2a835d09ba135c077925d28a651b2a32c92712fd33be67783c11b79515e4a38820a8ab1dcc29b84a50a5e14543a48e930e5a0b1404d850f0fae1ebc24784630dea51a407780cea8a709348fc544f8fe21fcc3f28ca4a723158c2af8d7c99b70f4466d4667a332464c3339112a61f20b44158de09f2b221c4be49238f720e623ebc7730a6e129429785150e923a4c491452f9d261d2429b87730a5e1ebc49185370ee6129428985370ee61d2429787af1d261f5c1ae8359262d1f5e11d885b094a519443488310e5a0ac47ca94550fad3e5603f848905f209cc26d47d7894a262c26b8461089114be25287490a6e1dcc11f87d70a26123ca3d8537094a1dcc3eb8513091e118c37a852e9f1b042409b4f8982d20cec1c84f7b811e03127bbc8a7026d14be29b8749094a515a294c52900be14ba3ebc7730a161f5c1ac8efb902a1b7a3ebc04b047e0d6c42d8e930a6e1d24252944b0ee61f5a749c4a50e9214dc34a86931d2614dc3a487731df61eba788c4831f1d3bee77d87c504761a542528f110a2a519442d88690fb63ddc02887cd0fa6514c2164f77894a487a797c1c704053c4e349869709b612242244f118f9a1f4c34a84a50a1603cca374efb894a3bec28949258a6e1d2425287730d82513c28989250d263a4c3d78efb81e60aec067809109b93a667c08f110d863e4a749c23f0e0a125426b49258a6e12943b9944f0a26143c42d804b0d821d24a2589230f5e08fc1ad87d7924a20dc39487d50fae20d420183590196033426b849524661c14358844103a200bc0c08120924b1cb404d82c528f1248e07982bb261e31ea210c58124ba08fc247870506b611b434d869308421cb441988690cb6248c24185291242240421c8f7b0b0a3a4a491cf8d0b0a3a6245cc7490a6e129492e84db28fa512c25c877311720b5c3d7823f091e0d64903870508da052434d869308421cb47c48f771e2603b401b847d0872011c10d93909173097c3a48537094a497426d84b90ee6138c3c288b90e5a20cc7c48f771e5e21a423e87a906b209f432d8f951e263bec294821f0d3a071c0ee88b7124522e63a48537094a497426d947d09721dcc27187850d2e1a643498f871eea3cb4236847d0f5208ec1ac945f010651c47c983911e223be4434831f043e071c0ed865b1172249429454818576033aa3fcdf30dca37aaa3ec4a50e9214dc3b9807f00fa03bc07c85150f5e51eea2a8704a8bb01f403d8390a89f1b0425287490a6e1dcca2787af047e123c382869328aa1454a2e88330e5a026c16284a528f3033c07784dca8ef01ec067545d8a6e1dcc3a4944f28ba1ebaa3ad47519b61fd46d154758fce1fa4654545d8d8208fc247870506b60d7425294550a2a1a4ca3a872d058a5172a3ac6c10faa16c492e84d6a8bb517420148f591ea22b2a36d3610b61517604d872906aa0d74028944b019e01ec077839109b61fec9b1925ca8b7201c94a927912f5515634984a510b6519443487f710620d542cf9454a89f1b0429b8749094a512c3b987a9289e01fc07980f906ba145426d835510b6519492e842510d25164418945b0891513e3d486c1094a1d2429b877328e25174a32851528da4c3c1ae944ea8db0aec36084a528d951ce12382aaa8e31294419885b10aa1454a37c2bb289e51b692e84db28d70244067525d89124972a27c23b00a21294a25846108be021c0b185b10f8e1f743ec945b289e51a622484daa8cf251c4d054658c82262aa2ec23b00a214dc3a484a5289651741c7921f010d518e1788402a8c3071c0ed545f84fa07d2a2ec35510d21b0411d85370e9212943b9839101065154230945928a5513e2cf872d0a2a09cca27545b80a21a4c35c859f0e5a1f7c0e5851501364d82a29c4611062129426e84d710820a04a27851528a6167aa2cc7f728af112426b5455a4ba135aa29c6930891514635b938524b9513e15d80f305f151361eb83c107a62fe2a25c03f0072136aa24c3d10835511e41b831523c151160b59364a8871f241da5427862a509aa20c31d076950fe07b80bca87b1de410886dea8771de43965439812605faa1bc09902fd50d607780bca8671dac4275431824a0cb2a17c31506e950b618a83fd076150ae18383bb073550a603d8300a84f0feca12c255076d506e959941aa8474c1c2e454219002212aa0fc11f283b15bc013817ea83724b42e4541984260dea97ad2f5015d505e1ba9415822e051aa09d1fd042a00940bf541180f604b2918c76b2461503e0e986a0a81b1de440984670db1502e24d8708a81307643f986a0a80f200c4ba5405862e0852a01c70d073d50061258294a7ff092c16853fd8ff61f7a9fdc24b0e594fe639c8741185d4fde3bf83ff10b932760f88350992b325428e8c9ca7eb1a6c21c53f387521f7a9f8d2990e594dae3fd936aa7df204c3ef53ed8a6a12949d7c779275d4fae3a793e98ff61ada9f3c091005d4f960f886b8a7c70c3c1d853e18dc21b6a9efc88311254f7604293db810217729ecc0f709b54f5e47187bea7ab129432853d380fa02040dd53d18dc21ae29e7c3df05294f3603d855aa7970c3c1a653c98d0a19fc897428985121cb29c7c55f271d4f1e0f887510d7d) (q (ReplayFast.packedGroup 6 0x4a544cf88ed285605cc0ba85f51b8956ee0c7819f1d72483c73d55a3831e568aadcc171010e08ecadbc237052556d607d8552ab6708541bb55b1974e18d45c255af846e07daad6c9a1252956ae7658ec1064e397aad4cf831f22161c74e55a7ab3e47daad2c22f0429568e75f819f034639fc71c95a18222024c93b559f80fa03f407b9204ab3b05d4a15559b83023afaaccc7f71081565e98a841cab2b1d744009268a7cb1fec9f252b1891e4ac2a11d4230271221644285c6ab271c5c38e82d0ab2311e4211857b08b21724483892cab1f1d4435b558d82ca167424685d8a56308cc958558b884a1122ac4c9091259561e25785148b57168c2d587dea8f348dca3c5585839207caac1c0f923f15606117823d0db955fe18a957d902a0dd2abdc31b04b20ebaabccead1c5206440c58e6b1d9e059c09755778d7e08e435b55758e9e110435f55738eae0a5aab8c16b2425540e3f29502aadf03e408084daa7b303fc9ec556d81ee1372ab5c0f1270155a62e9912eaacf12a42f952878fba4a1aab2c72b04b2096c8db556381fa3492ab0c771253953e6a7c897caabf08dc0fd555da4be211a4c8c68d1321556e0b08146aab31f742f491b9076d555e9d5927124f54c26984850eaaab20448ed55538c922172aa8d27723b5553ea92878aaa9b43e488c840b220d4e263af868d0dd24e22aa5d37f104555263be91b2a50f17dc25a9286aa8f15942d6554588ce204c2d6532b90124caaaa1c5e923755506376881eaa7f0844017521b8d2a486aa9ec4330d3d476e41b91daaa77251c40f5539a37e4b2aa9bc8f3134e49a2a9ac63b247954ce257850eaa0f1cf41c081d92a0d54c6371875b24f554be31d93b091af0c3440b837485d70bac44588d6aa5b0c4c91d8350aa5749a438883988ae7237c4a38975065a15cc4115529a4f6549e4109525928e25a2a91c2e304d149ee39b927a91131c544445521a8ce49a2a8fc495089954763ae83f51cdd546e98a8418aa3320cc408948caa2f09141cc5515902a1f7aa79c75d10021bb4a799268aa2714d495a551187b24cea9c1c9a313424c444a386a11042074c9c147d18fa20d2aa7dd4fb1345543e31d85acaa1b0c3c8f2834b02d204b2a85c94512cd515ea2b89a0aa131bb4a83c6a12a0b540441055038dda1a7aa80c94512fd4ea69d48984a81f4c44a0754ff82de4c32a7ec6e30d3d53ee4ad878ca9f346fc42354f78fde0f1c41d54f5a4de211a9f2c75127c953ce937878aa9e300a4011814128d953be19381daa9db11b4234922b287553ae08d81190fbd53a604880ef23f202dc74980cf297312943c094b89133245c44c54e78ef60b32a72c0f10371538ea6b8874a90b0594a4254e18af61386082812689b3138438d84d8a9bf0c6c12c83b4a9bb059c09654db8d860802a6cc7510d71116e361820108b6245c4625219889211143a79218a9af22ec0ff829b019d535601880e710e9166e368859b08d9534e38e872b09b91e5e24c855b0f3e1e5c39654d1867e04baa67c49b0e0a533c35f41d783ae10eaa67c7070e8a1c12a66c7fb0d7d532e032806109d2115409d94c9922e22b2a63c57b084610da28bc123064e15ec1a78ca28a23144428b50ab8092011485554c58eee217246cc88111b20baaa61c585175d5306080855aa97f03ec2ac5429810250a2a5ec137001e07faa5dc7170e421372a5cc75727f552de0b785daa96b479ca59c8f7083552c62b28b28a95f021403e8558911f023c44754ad821e04b2a55c47b110552a60808559010a0c02a53c7330fde0f4c41d54a5902a1dec10986daa947107c3c694a192b623f2a4fc71b0e560a42a4ec75529371fe442043798996134c396437186f21f441b85499847e502aa4bc157020a161c09c54958cfe156aa49c4ff01a5524601380b6a91f04743ef548d861a1f7a0e6c1cd03ed0d1e11c802924760d1ca45c6af03ed52262cd85d8a90f1ac438454858b3a051aa41c67f0bb951f6088812ca8f70d8c1ab87dea8f30da43ef54718d62112249dc895127551be23586f50ab151a604980b6a8ab027c0bf545383be4bb6101928b917622ba7bbc8a302713d7e3a8872d04ee1ae27acc319005d3c267bb88929e072cac591862d166d3b6e35684489d8b230c1024e93812203bc0684849a37e479c4244e8f91f223dc47691bf109139e63ed87cd06ed39be41787b70e2a23c44d188488f6f1edc3dd8cefa4d232be8e78398924b08d40fb48b9a53250ea3ebc23703e914be0a68f7b0212224c45381388a5300fc9454011a566019c45489170272004422a44218d6211320e2c7730f0a14dc3a484a5124a14bc28785150fae1ebc2478e93106220dc41988690842118c37a81c50a52112426d87cb812247e2294c0cb0805071611f83590e52123c02884a5289607141c788b9240e03bc14a41c5906e20cc32d872910620d6c25c84e307220fac0b4816d05221f2c0fb81c50806138c14d852919de39e2294c529195e248478188bf040d33be0ce8eda995f14a449088bf040e105476248b9847e0e3c19c920701de0a4a3e5c729052a3a3c7af8f591e123c7c077804502a2120c076821b24664bb40198e6e884314dc3b987490fae1ebc7498831047e0d6c29787cb0faa16c439488370f861294287848f00a2145449284b909c61e14382925d08da136c35f802701de) (ReplayFast.packedGroup 6 0x1c9434986950eaa0a8446d8cbb037a3b8c56687050936126424a8edd1db23b5426b84c10aee3432566c8db19760f9456681bd1dc61f343ed80810466574446d83e51a460a845668cbb037a3b8caf88ec104663b0c0e38047047a3b1c7658223006a1a5434986ff1946097c72f95ab02aa53bc45788b1081622ec3d3885f03fe3b6466082df28b611dc43f4cbb959a236c1508d2307ca1a4c34c86970eaa32ec76595e12b3e34940e18f45010602040b381f71cd211242bc95c31b0132ee349869519461b941c08cba99470e0465e4acd91b60a8469183e307ca1a4c34a875506fa569c5228ee3159a33d46f28cbd0fca1bb46518deca44f1244af54ca3860e0ee434a885f1be20fd420d88fb11f2237c47695bc959b236c3aa83e52b4e348c5228ee305420f8c3498ca2948b1a4c34a823f0e0a020c1c848db8542348c1f183e50772291446d8acc9b8b1a4c34c95ae959b348c5228acd07ca06bcab881a31c6a20747134a45959a4f6c1508d2307ca1d5471c8dc5244e3d241c08a451486568a913c23b1f12379e0cd8e7e9b8b1c9c3498699052656bcae54acda7b606bc1508d2307c60f943aa8039050e0a0456695cf0772236a679ccf31bca1bb46f64cf38dca1ba46f348db8d26236c651c6e50dd233cc6f3885f28fe0fd46e248db86fa1a4c34a8cf51bca32f43f286ed1bda217c6f883f5060e067c0c7832d2856479c46d4acd8e3e1a54ae58acd0dca1bb465e8ded0702328c3d795c30106489a566c69319762b341c0819f031e39a4ad08eaaa7b70f94349869527b61c1404183910d2a1a4c37f87a919454f6e11e823f01020f94651d5c72b82063c9098eaa9927008c05b42a18d261a5464982a1092e328c9ed8704ac1713fc23556098d3a3b52af1c14d0271481648488a899470f94349869919260a8424b85dd010207dc0b894450d2e1124af187552bfe328c902819f1cd157fe771819f1cfd481634b869308921c9490284df050257fc65156038092011474a55ff833e105c7334ca38d263b5472f8ec12b561a746515205a40a1c9c2ad87ad052602dc04981b52bfb397cafdc1931d450a86af18c931a460f9434986990542020c042849909220e440fb9365244657f440e95faa44f13449134d6b804604ba150d5e31a460a842e095fe85431a5c34984492bc61d541f28c93240a348c38f87271ad601dc04096030b7e5824afe881d1ad257d40da8ed51d96485411d823706b63b0c7638ec11da60b3434e82a118b5582664996078d261a54b025603abc6580c76e56058f4e1bfab01c3e501024d94b00c19f1cf535ae6b595ff836a3b726b5c5bf0d2a1a4c38295fd103a57ec6b4839102c657d26b4c6930d2a35ac3728d68abfb19ac77155fb8cd63b2aaf1c75507ca324c9028d230d261a5434c86972b4e34940e18083010205840b381f70e0a1124afa92230b7e17046b58ca11ad21b94af15223a4463e4aafac7cd0fb21a5434b85b30b6213ec23552238d263dd477c8f451cf61a741938ca38afa328a649cd2307ca1a4c34a86990eaa324cad395e12b3e34940e180830102059c0fb87050e4a1a4c34b844909ae488cafa8f751df23e1c73d84c10d3a15f468755f5903a19a47a152239f1e19a47c94c93abd2348c1f28755036a1a4c34a825f1db2197c76f95f52bbe488c76b804919261bfc3d495f10e0a3b1c7608081042e08fc11980ed006a176c7658ec30b32071c741814f11020e0445b81da992757d434986971dc657ec76584491db21c9426b8ed509820e0464955fb8f9a1c7c3ed81710722176c118823b0b320decafcc7af2bef216c4354c938d261a5464986e5192157d676c87250d261a6404180850936124c1c881f71dc6135c76a8ecb1d821a742608381192157a6af995e91db957ce336866b1f0d57c63498699047207daaf7ced50af63b72af6c5031d2557ae349869708914816039807d01f6040490255df8d2a1a5c2ca846cabbb08cc1b94d2397920f943aa95dd037a577c30a85ff1a4602040da95e52426397c0d48e1f050e56ac5a655e58e4a1f642fa8bbc9a470bd403e80770e3e1c943ec87270d2608fc11b95cf0f5e0a4c0da8ec12bca17d46e78d230d3a134476a55e5812602dc26895e4abbf1a4c34c81f7037a1a5434b95df0722020c03a87052b9e11240da95e58d263b04af28ed4abbf06f4aef52f18f9a1f6c97855e98cd23b62ad0c03b2b41577eaef86111949577e349869903ee1c943ec95df026204442fa95e78c2217fc6bd55dd8eaa2f241f286930d325774ad395e12b3e070c040816703ee184434a86930dfe366c6c78ca51b2e1b8caf155e58c221a746c755e39dfe39fc1938f48abc301cc03a81c2abbb577403b803d007601d452683912bbf06d4ad555dd8d265774aef8be10dc62f4aaefc69517b5577634a86930dfe573aaedc491089157660b49364abaf019c486843cabab0fd45ab55d3933e23b41cd55d1825e043c1bb55cf9dc6063c0cf95a31d7e39fc0369212ab9b067c0d18e18ab8f067cae355cb9e92105c79955c98d261a5cae255c7ab8239a2ae2c493089157060c7819f082e5702ae1cee90d3a3cf2ae0ce6724263aa2ab8d5c11c3e063c0cf8e1d2ae23862ae0c1a3032e06a475195711cbd56fe0d18e38ab4f569c0b68073038556f6a1581930659371639287d90d261a546798cbb1bca)))) (q (q (ReplayFast.packedGroup 6 0x4e4ab27c23f0e0959363bc86daa6eb0cec9ba520f8676483a04ac095012e1cb2b25c49702ca16642ea564989d60312a38c49528e156161169584ac8f13a4062564580fa021405c80270889590e21186c308ad590604584c3015d58fe0b29414ac7b03bc8fc52f5807203dc043452d88fa0384261808b25ea14b2a4ac497292958ee23a842308aa10dc4828910ac731df442e563787760fcc4c156358fc620ea424c3f5048a2122a4ec3e529394bfe214844a9a3f58d497f8d1f0c1e184c6855635a6064bfa68bcd170c3a58ce305861f1a150afe283850d0e590ace15982bf0e5958c6239807f1206531c25c80b6ac5f0984057426d8102020c36a870684cf099c386826ca90f1254a43562d8d5e0d4a0edc1c7008e21fc44088b11186076c16c81feac57230c101562980fe01f4224802d03ed589e2d0811b028d58960b5812cac47142c23451eb80fe47aab10c219038e077ab0fc23f046e1ae2b0ec50b26b9586e48392b3000a1152b0cc5590aa6585e3a484deac2b1224285939ea3e304048f853f58932155438184b927e9584e01b847f2565584604780c2ac1f0d0caec560d8ff21fdc0fb55ff85220a5c07c80b6abe3161c75055e5813249da297c0dd0a5d577e39395de9cdb39b47748f39065239a2af0c0dd1ca5577e14b95b9052957463c48ed8ab9f52b4741531d8dd2362a69fc14b020a04da666c695263a333421a8d3f1a771b8c69d531d8dda1b9469c84351b293d0e7a1931d1dfd571e3d486feab87056c0a98e7aa8d703bca3555c1903a2f4aadec03d00720a5aacfc7270fb61a4c34c87c5052a0a44ad0959eab7756ec79c84151e3156ee20984171e3956e63498699124956b60b585dcab4f04b41a6559f869a07daacdc81d1dc552b60af94aca9e703f4a77c1670385513e0b08e789cdb513c73683231cc1513e19283271dd94f6e0b3930f81ee070a983c08103d64d928f7cecb1da2104476342a18eaa1f1415088409e8b3d5c3378f5c9e87089410f8ee49e7f00dc01a8ef09d0305a4a3e4ded8d261a5c2254de581c603ac7194ddb804604b26b6c57b1ad335a46b648db91b638ac0cd8e6c91b7067446d4dd59cbe069c70f4dcf86b24ffa6dcc01d00d602da6c7c33f1b89357e74993fe9a8f02440694d239d260b3a663ced11c3e065475148db8342386246cc8d91e66086c78b48d98452087c7804531891a577a150c71f0e4a1c9c34986950d2e1d541f282a10cb6236c66388d902e2219433a867f148a343ca2e839100de01dc10b823b046256e4aec853108d61454224809109ae02da298cd230e4a1c7c2878d5f1b1e573c6a3847b1b723b643c485309b73012401981531b7203a495981050b1236ee45481389a8f067c763453189ce00cc34a8d471d863c040a985309b1f363c76b4d5f8d2a39fc73b8e671cc61e247398d4789ce1b0c6af4d239dbe067c6cb920f1cf9345676a81891d6533f673985871cb50e7e38a88f1073d236666388db05420f8c1f287cd0e4a1f6434a869711b2343c236846b0c8216c42f78cfc9a1f020c042839091b30f9446d8cc7054221941f187cd0fb2348c33c88d90b6618ec67ec13523da06046dc95fc91b329146878dc50d261a5c12f88d91d823b8c76b822519fa3b0c36181c71a2a080c2c388bd1d0622c40b181dd07221a7404284491da933f65228ee306be08c47418f890b0e397c2bc8cfc91b3363c5228d0f1b72161c02288d9241e351a46ccd0f08f2056c6e2825f2b9a00e414095cf1a2a1b0c0cf86950d3239dc7338e611cc603ac1148789006a08c410a829b11b1363e6c7819f241e39ca6dccdb9241e573401c80931b76013408b92769b77067c72d4db9833e063c72e91ed1d01348e1f288db198e343c1f187cd0e4a1f642f785ad0302351c6914d97831e3aea6c7c18f1d69351e0cf818f2bb23972691c7d90e4a17bc76b8edf1d46160c2f08ba49a2b1a4c34a8db11b761bb46dc4d118e6253ca687d5bb1db9331e46d83e50eaa05b466381b899fb35a46664acd89ce160c6a348db8542236c3418acc998f01ccacf4acd959a236c15083e307ca1c943ec886510c219f42f78cd3198e39ec0c981811d71331e34a86930dfe0ee46638cd31cfe064cacd4cd382ce4d92663c6890d2a20746668cc7289e334c3028dd499a74c3c3718ddb19a633f47088561060e0fd440389752b59331e98786890d261a5467c8df7198e373c701830702ea1fd42b083f5100e47bc1cd4ccd8d261a546cd8cc19b1e1b8c6cb4acd91b60a8439286930d2a1d54432867d0d0a1a0c37f8f431e8a3d245668cc11e7a135c2bb8ccb9a2a34443728d0e99833d0c7a28f470f9a1c7c39287d90d261a5c2258449243e137479f850f0b5a0a0427385831e321e246a84ca382724c1c2e34acd8d261a5c25c84c108963cf246dc8db1d960f940d1819f031e389c7348acd1d55236e46d8ca3082e5734140819f1ccd236e65188db05420f9434986951cbe21940d48e1f050e0a04ad58ec71982333466386e319a533063498695103a3b7433f8ed90f1233143728cca9947236c15083e307ca328c4328cbb1982207467dd4451db9330675186930d2a57940ba8cfb19f21b8c67e4ca387ca063c20b81a31946387465dc1110261328e1408ea9159b484c03695a091b7236c1f295ff0076573a46dc2a10d261a5443286fe8543) (ReplayFast.packedGroup 6 0x1a9e015947087072054382413f805200acb489497114a22740a586a729c21a6c18f81f68253052c02281190046126424a915d22b25354b188fdc8233046484a813f229608ac8b18129091e456c24d915f0b0e12548ac84230932457403f806500c2040c01181391152532c483901708aa138c0684129827e452c1159163044644d410e914302324254032806100ba085c081802900563c7478f8383022204541a390c70f821b4ca8a829b102e1c14236869b0d561ac48ad9159084604dc45288a9120a225421c96110972405c16196671fba0a5426181f322ba04a407a965a870704fc8a5822b22c6088c89a821d2286085c014802b1e3a3c7c82c947122b25a340fb948b0d360e0c10a8319240a56443ef88172cbd564614d813f229608748a18119212a018402e81031e3a3c7c3e7811f2486431c16390171e125842902c13f229600a418c822b22c6046484a80650046007c00b802b1e3a3c7c8af86a722b61acc9b088170b3e16c2353c57b0846525c902843a870700ac09f914b044644d4115916328e2456482c821d2286046484a80610d821b548ad969922be1a9c2c383832b215a66015813f2296088c89a822b22c651c48ac821d22861b548ad84230052085cb4686d30d82522c82c8f1d1e3e5a642ec816f21e65a743ef811f2d355a7608e969b8312431ab4cc119212a019403081030b025a5e22c8917115a04e2b49c16f25e95a36015813f2296088c89a822b22c651c48ac9059043a450c08c909500ca0184081831f062648b436086d522b6108c353915f2cbe160422c8911113a15f4093565f8bb205bcac4c19f21e55456014821506325452367c6cf042a1dd438353398d621c12353c42300ca018435394e10af61a6c44f890908751a9e2c3806500c253842bd889b113e22844878909125e4ce42e34505804647e20ebd5890b8d04fe011801f002e00a40158f1d1e3e04fc89a8219044a450c8b1836103ae1b543599361256259e428281712cbd141678f8f1d027e44d410c914306c20c640118029002e007c015822522c6075c36a86b326c21f7c95886ad0d4e1fdc08c848f08d616c4323864109f6141426b8d1e83af456c09f91350432450c1b0822522c60c6408c909500ca018410b81030046007c00b802900563c7478f81d702e2126cb44858126c204e43ef88a91db6241c8ac842308b21b0438296792cbd075e8ad81d722bd4ce603282170846115422c84370d821474382849922b9075e0818119212a01842c38139114a241444e813f226a08648a18361044a458c18c96932d1a4564211933900ca0184a70857b03ad5a360158f1d1e3e125422486ad24765a343ef569583223f72b49c13f226a08648a18361044a458c08c909500c200ac78e8f1f063e54b43fd834320b253848ac968f892a112209fc119212a0184081802b027e20541b088172286087c8b1968922be1acc8ad85870272229444e89052d1e0c7c19f905929c25a46a389158ad1f019410b802903ee1a6c3589159084610ec2bd9339abb24162359c48f08d904fe18c8119212a018410b810300523c7478f968f06621f7c0fb960d0d361ad48ac813f0b0204e492588ad125e2294482858102320194030915f0b6215dc21e85c70972196c68f864910d104fe78f8f1d063204fcb4787df0052085c19881f70d6a456434d9163043e450c08c909500ca0184081924b22be5a448ad81370052085c0fb86b522b21a6c35981f300ca00ac78f88a5120a15dc21e84c1098e45747ee848b04ee11b499c8468ad23108c2c38139114a241421d857b2c1e4162b47c1152d1b047c82c968b8326431ab42c1f32b1e07da09fd685027d5a260b89686ad0b3c7478f834720b200ac18f8331071e15a4a3891592d0a457cb43c49b0bb15a1608c909500c2040cb40d4e1113659ee4518136827f3c7478f834720b20c6410b802903ee1abc3ef811f218e04fc0b6818921e504fe10b83908233085c78e8f1f0232452c1af83632286087c10c91632cf644d208cc1191e3a3c7c10e82230456450c89a916306de04fab3fc01f002e124497754c7897214b607b80b6827f58b4a754119842e043ca638349005204641a687fb03ea097c015968122c651c48ac914b043a450c18f9059027e0dac8ab852d081a43ca296c21d22864ac48ad82172cfe007c00b80870e124bd407880ff0f0a3f7480b915d09d214b2a63d68122c6531c10b8f1d1e3e0d7c40a91432cf6086489a54c7a98e458cb40c21f0456450c1af914aa98f0c7c087905900ca018410b810300463c7478f968129d61feca638704ad07034480b5681821e04643e08363069959fe03280610206008ca63c07f091e126424d849522b645748af91590af6049c44f8909298e59f625c84c3016e3f72b3dc11b005253ac198948aacf30c349fe493b884a1224222463981c213ac32f85e1018a24ec31c5677901e1934b1c567588ee1152b39c23f010d59c607881c0acdf022c06d80c4acdb53ac0a3566b891a11a2b34d4e9202d599e04880ef016d599621196638b1211521aec10f028d0d561ae83550fbd598611c920693f327e44fb8086acbf08fc1c8565d812646d2b12c1112c4952ae02494aaacb7005c00f8086acb3005400e8086acaf48ec096433186820cc43ef565580f601fc2ee5653892e03fc2a95651884e111a9c9c0490846)) (q (ReplayFast.packedGroup 6 0x49c82c8113022a078436681391152228c95994d5006a3f748fc9307226909de13b872c8d4f139cb3a412780660114002811900561a9c45a86cd024e4acc8ac848522c608cc11c823f228644d48a581c7064e077c34d968e8d4f22a408181388b37063c8638111033e416227ec1c703fd13de1bc80b6824f00dc23e92b2800b049c08890c7000a063c879443d891a021a0f8c08f2c8d0786239848508ee458c8ad8f1d1e3e11f4241915903e2457a002c127003e059c00292f503c23f720f8cedb0b361f7a0f0c111032e431a002c07f024e059c0e180050d06457a002c47303e24574093810f212a011408c810300560544002915b0912456401b81e10b0216148b081b11139078601b810f212a05440228119020604e445486cd25650016093810f212a05440f8915d0206161c0f080051eee043c84a815108e610f20f0c12703e2457427e9159092a458c08790950b0e0544239807f008a0464081802309ee24ac45794d51fba47e412f8cd30cd20c7c2e5881d22960cfc89a96970dca078227ec10f212a161c239807f0046108c353890f09fa1152353c037021e42540a8843d808a046478e8f1f113507c60938167021e42540228119003e005c0f880ff2cfe457c043915902a211cc245803722b6161c21184f7120621d42bb843c89ef049c087909502063dda21ec023086e12e405b80ab1fb9049e14c8126868319ec0dd41b18d4e122c8ae80e701c23f7480b850b1d25049e84a8045024e458c27b915f090e06c482c80330232040c1a0915b0b0e067c879843d01b24d9a2e4c4d1016d10f60dc80830b910d0684a8023068201fc245848922ba4564b3e86cd09ee457c82c857b008a049c8b18487036200cc08c8029256621fc44f890529c210f418f869b0d3a07dc89a46cd9e3a3c7c07386cc868341640cf90f30682160484a85c9824e458c27b915f090e06c482c8103003e15e40d48fdd25ea05b48a5881d28450d0684a834100560114093916309ee457c24381b120b200cc08c801f002e22a445692b3125e036404386a722c216140cf90f302da452c40e85790b911a9e23484fb2c4645740709016868342540d8834089ef4164ac484f722c219dc0de44f789ee456c14c9095008a049c8b181f122ba12140b781b120b200cc08c8f1d1e3e162427386a7092645642118455121e226e43a94d50d9b0384b348fdc8d4f139c2c480450232007c00b92f5010e3f7406c80f129aa47d480b92f72c8d13de14c9095008a049c8b181f122ba12140b781b10232007c00b848d25ea021c7ee80d901e2535480b92f7011613dcb24916089ef12340b785950cee175214cc4f720b106c682c814b212a045c86381b12d2907c624b81f0836341640a5909502aa452c0ab915f02a643cc0318149024e458c011801f01ee4bd42468493092e456c8ac915d084613f4a6381b1122224142be84368363590c1af9142827f1e7c384412989fe0342093d059024e562414c801f025215e48af412989365a4a093d0592b12416409481b1212a04fc093829983523f72147c28f0e3a0a62093c14b226a04640818023003e4bd407b91f902de05b48da825f22be452c19381271136227c45188b528c2450c91486d5292e456a0d8c01f022e431c0c4819121e63f740b092f4825301fc239848f0932126c24a915b22ba457c8ac8157025206c484a41298936457c24a9159091e456c211849922ba11cc03f80230b0e04a4487967509fb138c2749682836300cc08c80231e3a3c7c08b90c703223f74a7480b7202e12e40d8413fa0b204fc84a84f7822e5a2a0d8c0e1272504fe82c8119004600ac0a5813f22b6123c3539159036211fc23e915f22ba07c48798909068222ac46184f7202e13fc23580d30d821b5414d8205228513de0a5847f22be00ac23e915d091e07c48798909068222a444a859b00be008c0148f1d1e3e066c7ee92170d9a138c27b84fd1ef61cb48638277023e04740f993fd03e91b3600b9207091e00a4015846908d61744366946f0aa607d413b8378921311f48ae80fb03363f720f8c16f01fe596a0d8c13f22b641640a58045006604640f88909029601140198119002e481c0b790f3068222a40d892b28683040c09b41f1827e456c353915920b200a48af834103e207cc90286ab0d3615ec247814b008a00cc08c8103004600ac78e8f1f245a10f44818905114621fc9fa8277016e53b42c08138a7eb3f7414a80e701b6092c8ae9493202d48b601184b9016e131c7ee52058296011401981191213040c06c889dacf621d20f8c3410d5e1a6c82c813f22b61a9c8ac857b0296011401981190046005c18f831303e253841a6889f12124acc21e80d90972481c05c816d1fba038c87943418d4e456482c814b020600a40fb831f2d0104fe09f84750d4e456209fd059029601140198119027e457c24d86a722b2108c44e858922c24814033890d06821a6c2be843a868300a41a081f6a40b008c00f801701b2021c0b790f301d603748ae90170a06034244ec4230936011408c8103003e005c09c9697114a22a43608905120e4acc22a80d909c6021c0b790f301d645743d393f486830c4c82c813f22be1a9c8ac84230936052c0818f1d1e3e0d0491686c12d2e16042c485d30cea4582369d4c908b10d06189849b0046007c00b80292d120d04382936127dd) (q (ReplayFast.packedGroup 6 0x1a4c41b87fb2cf204f4a0e56f3905a15844b956f1a51e5bbe35c91c90d7d5bb63a8827b0d721afc24a92d6abbb1ae435f849523924de4aee56ebaa4a207ab74c0f306053c7e3f38f1eadcf549493d56e58d7e55dc0f956e3862a509c2b2817b0ad64734107802eadc31d243b984a52692143cb1e958b09b55b7e2528749269258f426e56dd812602eab6dd27b12ba2592a07c6ed0fca1cc4a7d959505ae268ca0782908faf0c3c3eb55a78ff255ec18793b707621f5ead3811123ca1f5c1a655a7861e54340fa8081046e569ab6cc23f091e1c223e8c7c10fa14ece12693b2adaf084cb52837b06e600acb6ac163028d5b4e1098815294a0dcc370837d10415b46370878cad9f095491c56cd85c253eab65c6ed28dd5b26129820f03a15b1ea5281bf091e4b7491085f4ad8b1ce43f586a0ad871cf416c826b2d83062c20e546f8ec251bab5fc21103a15af62b584b30bdd49b6254926c954b1a545529276ad771f6439651f38a9247cab5cd4fb10021044b5956b78ee618f428a56b5849e0a42a6fd59f29bd5ace37696b1a8ae56521cfc82f073d5abe68796ad847e1c22a7dc75d0e62565437694faad570f3c16c8243269d5aa612791d0ad4f092c3a5872cad4b06fca5296a3891e11a2961c2e1258525063a584af128154be2b2952eaae70c541da49258eae55cc4928294ab3f0094014817e91ff1dac17088ff1099549ea93878cab33519caca43db87b6090c16d91d3269e233c4cc55178db21b741a99598a4bf497c93452fb8a9a4bea1e1c3070786545a98ec6ed263954de1df953691731a5445c4003808a000a0ebc47f03ad4e4e23a9392aa0f1c64acf47f38fe6541aa2cc75328b13d7e3498f5ea6c720dc9b1442d80a210b2a8dc3bb2a35524e3999492a8df1ccca374849877a212231cc08f0c713c264008f08a9e301d4a7854cf847e533aa28c74f28a11ede38787b69e271d4c78951c3845a470ab0dc1512c354bbe02692ee83e303840f8562f81ca58bab21c4812c8559e634996788d9f08cc367564181c25902b50c67d037940962599024a9b7087ca6d5489893652229e4c67927914dee401937aad1703e4b45533984724ce29a3c503268d598e2479662ac9b08e4b26530787c24c1aa45c23929150d760af835cac9719ccb2554878472521ab29c6812ca5518610c9460aa071cc4a8155df8e32577aa68c16929a126463b28990a87b2054a1e545f846a517a9fcc73327f1262640389889303052c4c0497b900e25ea4bcc22f12f125ae127896a8267059c09949638076258a4abc23b12ad36ee0778dbaac7b0244b1e569f82ce51f2ac5c4892b15351e0778d46a98b2034a6253c78ff64f1a9cfc489273d49062449240a45f00f4917569d87760b84a8d569b87fa4742188c3130621546e1f9951b2c6d5a661789400ad2b204409e5691869e52b41bb553787ea05d4a9b839cad1b126c2ee52bb837e084c95d52e584764b92b45c23504fa0c0ab07c1692c1d10de3348436ad0711140f08448ad03120c0768874acff03ec05e567d8ea6210299cc4952671583eb079656ac37161c08481389b77024474980118f02033a001c0112c36000c6dd567b810a01fc1805675808a054444153e983e64fa40fa5669810a01fc17c8775060530e60e381dc8593095c1648c38aa7f013ca9f56638daa11aab2fc0f50a064d72210c4950841593635881f6ac931d2c3d741eb825a4d94011965b03d647e2b23c0f91eed58c6391872b0a31426620b9098ab331c5c3918290ab23109c222558989a224ea14cc0fb053147c611e91f0aa2b028404f872c8b9303ec2e44311862200baa7ec773094a53863a4872ca99746dca63c179005d4bbe0b092ee886f11f42bb84c103af075c21b53b9906e4ee2159c749094a4d24159949781e631eaa49c2e32756523e938878ea8df0b843c654238d2e1a543ec87cd0b5a4ff6245846aa4572ecc5c8862f17810b4e915844485970b4c39182caa7eb1d8415553c58f8e21029c4c74d2b314c1e91c87f9245b1c74420522ba9a64862914c5f30bea159432b44d3906a134c04992c70129361e6c384d6a42f079c0e85205a78a13728fac73129f946ae078935ca2b7159432485eea287059c863c12d28fa04542fa5025804e00ac2b5817d0be9405e07b8f77812647e245ac5ff116937266b9861d1b913c7e40585bd27113c263f1955c9db7187c30e8d0c9d8b40948d684e92355361e3ab91f909b124260ec9134916b182c3028d86913f11f421184e72cc5227691b96270fbd226e95986cd925a172a2cdc51124ba24ec91587790a29116e2bc905886871d1435c429989a202e2002c005212a043c14c41279d8a245208cc0d1019e138c14d845a800b00140408085024e160408c8151068504660938005010a16040408119068717648af41b188d25934236413d823e523a08cc1270b02011400280850232040c01585870b0a456c8b08469036213ec8ae8483027a431c08890590066227209ec1270b0a45842c3915b00560014042858108d2588c80b84e30362040c7848f7a824f049c2cd90f30d0a4f4c0024127a2ba049c0a59059029e452c2cd90f30686040c09e4343800a08fc8b18237226a08c48a18085005622ac45b834322b21a74b10831f19a50d0e669844508920d0c0f0c74f0d71049e022800500fa046408180230056) (ReplayFast.packedGroup 6 0x15dc171905c9bbf5bf48d84dad87e220dcb8e8255284e377c6d6959b29ce55dc73486ff0dd20e0420596e522e9566e380922381fa06e2734d47529ce55dc37f97050dd250743c08f4903fa5be26d6c3f10d0e36b438081010606082ca0a837099730c54a3a83f1106e19f433c972104aa509c37b8cbb03f232e440b837506e64aec2d08143028a51e437f817f0d2e5c4422592232b3639a42bd8f3cab371034acd4cb9a84e095418a83f1106e19646ef87811b5a1c04a0a83752afe0dc43ff87cd03fa5c5c3968381094a32e43008c96ae430fc417d971d17ca406c40b837506e647b42d08143028a51e4b73857905c6399aa73c21329cd5c36380970d0bb15c16b8288032aed56360df958d2afd5c7e0fe97169bbf18146ef4dada03616f46d6571dae2a16f4b8c83812e37181465c571985f64544b738c7d85c60b6463e5419902a5062704ccd7187637fc70486e50fe55c5ea0e8cd1186e37ec37687f2a037406c205840d21f55c566e08db71966308463193238dda4c8ab5dd6bb0bdd5c4e3748dfaae23028404984dcae1f04f40bf570d80fe4b32b85c61b0c0a349a80dd151081e4422136c26d20355c2614a966727fd5c1ea568596a8cb519440f5705ae0655dca3a93591b5b18146d657038c0a3782b80c10106055bfe217856e931f263c39585f2adfb064cb7382e320ad46c62bc9030a107420c2bc91b0adcf181461456e58b7a32ca5fbc2e117ed55de3028dd8a6b31d6c37485bd1e3e207cb738c0e84db09b49c45261859a4b2416a46f78636567c1db426d87c60f843a687f707e220dc18a826d04aa509c93096e52d7a1bdc3e7881523ae17bc9d887212aee01fc04296f726b20c0c10782ceadcb1d343fb86932b3e4d04b7b9707102e2054b7296f92dfe0dc408b814702fe1c0404c82caadf31cb4050817f022e0b3495f8370adcb082cac296698e0e1ae2930d42704aa0c541f183e110c21d343fb8693106e19e4930863d0c761bdc0bd81790bd6205439696e500fe59a4b7b80d1041e0b2ab72c74d0fee5b94016820f2aee52ecb1e958305955b96b7f970906e2051c03d87012bbb034416552618e9a1fdc349959f26825b94b7b9707102e19643c0872d095a4862136c31507c60f843a687f707e220dc930826d2d7a5be41d581790dee1f3c40a93b12aee020c0428d0f246e0dc4ac296eeaaef1114926d5770e0e1ada37bc74d0fee1a4c3ef85650bda47343969585249a5774b5f86f70d9d09b64308be517d20fc493083e305f60c541f0874d0fee1a4c41b826d076e567c9a096e52dee5c1c40b88152e025c14b8196fd0e5a5bfc1b88117028e02040f991c924995c1e3a687f72dca00fcb7b86930fbe04f494084290e5a15bcb8383732e135614367924cae0f1fdc3a696f72c3e07cc1c8924d02861b3c1bd426d97ca2fa417d83f10e461cac12c825b04da5b94b7b8817102a4974b8097052e06143cb18853f019d5c0e9159702ae0b17640b2817106e15bdeb728085092a5bda136c2592dca00fc12d872317d20c5434983f1106e1f7c97c9363085200bca75924306f6343ca2e961f2b0a021c63d86b902e209b4b18922b05f62f94b81cb1b17660b8c2de9172a4c30c541f183e110c21d343fb8693106e19e4930863d2df20eac2f485eb0fbe1cb440a8782adf30c541db872b04b2096c2fa96e50f9e15b42b5803f25f200ba930c3150e9a1fdc349883724c20edcacf93412dca5be440b88150cb25bf439696ff2e020dc408b814702fe020c013809329761112b80d28f04295bfe3a687f71a1e587c9bc81f324995bf601f84a5095a4a642228117010a343c10a8370adf300fc9a0959f0fbe04f4940842902fe1cb42b780930b4252ec1ba8d0f2759498618a8693106e1c8c395825904b65b949308817102a196492e8513019e01fc03e87072def07cc35c5261807e1f7c97c93610852196401792431a1e51748fc82d2a037406c8b6c3f12d520fc4433916d23a3474439191b2a2db219c1f8867d0cea190c2eb8bf505f62f9c5d885bd22be102487d501ba0360f7c12788670d260fc441b831510220edc8b6877f27ee498432286430c7e0284b6b91cd02fe07f408b813d06ea1f841be8bdd17c62f9ca0ec8030eb61ba4363894d104145b61f8886710222f9c5f1916d0f2353148d9963917ba1d649bb86e910061f9c5c78b35169e3c7c170838117622084a97898516f6256c28f8790a6ef18145df516d8fce093c1f88315076e05cc408862110ae190c31f92611762127405085bd100a4e440bf811706ea0df4411897f126217945df501b90ce0fc441b831510224be480d863f298a21741f787170e461c843fd9679076e57742b5817b007a07a4a65501b90ce204418a937717c62f9c17d8bf507e25bdc33a86790c8a190cb7c874f283a0edc395825b09ae035c9cf8bb10b7a45c48b6901b09d22e3ab7dc73704d55076a0e83eeadf32e3c5d88b7b0b7a147c8b856f790ce204418a937707e2531442e87170e460edcb7b83ee983f47340fe8c1eadef0c543fd95dd03de0ce4a098372a6ef219c1f89376adeb00acb4153778efe0c54408929d284e188432286430c7e05ccb6b91cd03fa507460f8e0b1bae35846678dbd0fce158425183810b7a20149bb85e4983f2f8c3ad8be70fce1ba440186c724b6254c4b4898524f6207c2de8c1ea83b))))) (q (q (q (ReplayFast.packedGroup 6 0x45b61fe83b722071c8c94e50f7a19e18fc1fe898e89ab133426a872ca19f21849bb4fe787fe50923ebd0cf1fce062c88342b98fae0ae45f5507ba852488a15ccbe5293a0ae2829c7312a110ae61f185d70571407e04a80b69bff45e48a684152205336e127957285730ae4a1492bd07c6093c3aa88410f920ed43e0938919b637fc14b80f901260c049128377022e051c6a0d52f02fd336e1f1824f0eaa21043e4938928524af41da8cbb19921cc416b87c128ea350466d86ed1c22074c1a9823503ee1a841bb83010052537c49f814700fe040407e89690c761c24343878d290a1d6c3b086dd18f13846aff8093052d35061f1938928524af4127875510821f241da8cbb2e1605ecaff82352c1a00b480f8d409bff08d4b4583012c52040426c49498e621bb44a495029993380c664838107a238424a4d50b0f190ae693f81d3049e0f8c3aa88410f920ed49c494751976414c39882b905c231fc62286ed024a0e041e886a112920cba15cc3e32712093c3aa88410f920ed465d9053052a024c93f87c70f820a846ff82b9016641ec25493b123ae49b433c87831b0e562ca439516a0f70d4cacf817f03ee045c11b8376857302dcb14945d01ee41ec21a916f057141ee0d290f6a0a7332463983d1024a0b8482c47d78fae2faa6eec0f9017930ee38b872109ad1f5e6ee826d18761f5c2eb82fa9a83418c2be857922f657148bf4bf78ea6544a3ebcbf718761f5a66bcdd30c0234da3ebccd70ff21f5cb3e802d0052112c97f90530c363502829c2e307aa37fc8ac812d0aee05ac8af4cd79976335c6ff85d71211384609290629bff001482c857d0af245648af86750cfe124c22684490ea65c44b5e817e97ef30ec5fb830f0ff248b41da4cd787aa0f446004c3b87c230ec66b83a52c8e1c049b2959b1f55335ea1382fa98772fdc1d28cbb187641ec66b8dff1c2204940ec838120a6557c832507b99760b8c8bb819f20b530ee6188c3b180230f43768125070241ecb57906497ef2f9458d82e3203e2fdca2e95d9241632e665c819f22d94c8e3b0878ca61325fc46e832ca5ff186c6044ddd9bba4e245f5528383d200ba2ebc3fb0bad46c601392829bbb37741f08beaa2ef43d4b4f9176a31312743964ddd84da0fbc80f8ddca30f01fc8c1c083037145de82d90f50af21a0c8b2516f9a860e0464b516d9972064c858501f97d20e045a84ddd8e9a1fdc6ee83a51976407ca2e920b1eee3eaa82ed05b0af245927d5d343033e068c7d5501f997641942bc91830d063cd60cf91029bbb509c17d890917ee5174aec961f24160e440b88cb9032615e40cf90ba997340bc0c7903e98fb20142de882297ef43140cb818f03263f6c878813320ad242663e8bf718750ae630d8c9718a20494170905684db0ae4136886122d909b615c83f12d520ae4136916d07e2175c4844cb78dda5c4a232c05108ca00ba484c3f12b4e41745f44791879e24223acc23104290ae613683f1057232e43ac83df0f221dfc18a8811284e4a7432286430c7e5b5c8e681fd196e18146ee4cb797ce1f9c5ee941d0702181465b479187e22f9c5f188110f2218fc9bb4c1f8efe4a723acc811062a0fc43ac942727ee1914321863f2dae307c3028dd68eb30fbc408831507e22fd417d8be717c645bca6291b32c724cfc37f8bdd0e461d6437483b71e6a45dc9b7901f17aa2c6459a8b8f0e62090c27696daa2df2f9c33e86750c862ec42de901b21f60cec830c19f20c1382637496da9b8303ec7bb42cda45e0b3416a82352dd136b633e85ee99730ae45f54af9a95a0d3a57bc7310dc654c4a859408857309b441e8861107e0f841f18cb917d20fc482e8255284e05ec0bc82b928ba4afc57b96bd2106013c118820f072201d40174af7a84e095431e85e926ba0b2c16883610e3e476a15cc3f122de4174a138cbb02f205ec15c8cd715f22bdc6e08381024a49dc40285bd20d636b470442b987e24174a13817902f6095418a9475106e0ae433a963f2b1a5af41ba83710ffe07f4027820f2e2e00bc1c08a50857341741f891870e02051c1ba83710f9a082c15c92111cd1461e1f894e70dfe46c42de901b0d0a461c1c0840b19921bb48ba5187a2a246243c49186a36336dc6598c210dda0e041719154a2df18ec2b285ef0e4a511a65cc8612e0621841f0947507c620fc41e83f119720df4a2e92bf20ba0954a1394e72aee200c704971703fa420e16682cb0f024d7282ecbe516a22f5c58d9323166d377e39187270e564e2a65cc31507e232e433a867f0d06377ca13958d20ba205c1ba8593028a511c0bf80932ae1417637f947507e25c34b1f957706e2200c0fe8e09283a1ba4205840d21fd377e18a947507e22f945a883811bbe205c1ba83730b2607f4a23941d0d2a55da6efc5b9062a51d4b8a8805104626144a98ddf076e58fcabf971f06e1377e39187270e5636b4abb97050eb61ba49844dad906e2054abf924302ca051a65cc31528ea0fc441b8cb91b5a205c1ba837323da05140fe8ddf04aa509c109820b02fe1bfc04c8e692aee0b44401871f0f0216ac70486e9283a420c1c0840b193e407c277916e9cd3566c18181010d0d377e18a83f1102e0dcc0fe8375028a47b417d8be516a20e04b8c8e6920ba562c6ef85ad02fe5c4497f505da83a55dc34a94470ace576c734d6e70af2) (ReplayFast.packedGroup 6 0xb3618687f90f0a21049c487170e3a32dc1a581d309764d6416683f110821cbc38d93890fce4e441de8245129609a469b8cd7118e233c8f3896f073a1e4c0b9851f0be618f46ae44bb90821cbc9c4882f0f0a1f9c17d9391077a091478d8269118e233c4b7919718e634dc3b0878f097625728cbc6ed129532de9c487f90f0a0df41c68cb726b245643c286ff27220ef48b18303020203e48cb8ff3098a34dc8ab8d3ca2b35294b6c81bea2af54c4a92937a996f210438b93890f0a0bec9c883bd196e458ca8f949922b215dc8af4cb78dc21bb465b8c73102a1b6c1f9835922ad51463c2949d10cd4d6637094a5196d242622d890898435c449124a1f8dc21ba4a528c3692130b8c186878510ce1fe43f3949d1212287c50d9391107e5b9c30d8c09095254bc610855f100a16f4a848c3126f2542c2199417290e5294a288c3726b214d431e87810a1d505e3f386b9069e1b840919416aa1712a426f84d70cf203ec7bb9566a6f354bc254838d071e0ce48f99575299a1ae426e844326f25a2497a96a50c7a1a1aa84c7310dda207c4c2931112b6540c219951309ae303c28d875f0f154e463f3967d2712302461886010dda10d49c88c292a06303c98891d9130a3084928c80524a15196040870892971cdc350894b127e233c4b482690e221e32a12d33704d510fe19c917b299a1ae421f842926f22054b3c5417a8ca15fa9f0c6ed103e2614988895b2a061e4c219851b09ad4ca639b81d90dda414c35087b926514ede28f878aa7231d7c3768731086a147ca81950b0f154dde22d826d16d14d0e12283bd27820b8c47891e7266e23dcb7d81a3083946161718245077a106447e88f9266e23b4b7d8197073945e646a895b05521e340fe93e0a2d307f41be8372a0cf1a3440196f29c1f1ddc40686da9a6b1df4867445b90c62184136845b1a6a0fa45b38be317ce383c5a78b19230a20bc18387e72d3a1cdc1228b3511a619d432286430c7e2e3c5d88bbf0ebe4e4440285bd09463d6c4444d3590c621845b38be31c1e2d3cb4e8b3504961dfc46984010c8a190c69a91688ae71f9c2b94d3584265a94013926088b7116c69a886320ce0bea69ac26d08b634d4431906790c24d0a667cccf20cd34d64308be710c248b4a1282d710c620cc9db8be3166a1d844088d3502ea2efc99f8b7b282e45e45ea4d3590c220444318be3106634d499f93769a6b505c69a53b790c248b4a12886302e651d45f18b35061a542440881810c7e20cca9793b1276e047c3bb885902fa473401295a4aae72034ab2c6452c71557e38d872b052d433e25290ce88b7218c430845b26871004408830d11a6191432196d722d13826171841c92e318fc469495f807a00e414748d38efe10048d9445b90c209b422d895f166a21841f6886317ea48b45b38be316322f9c8c2882f048e18148ab8f1b177e216c42a88d3093a17ca4afc45b10c22cd44308be710c2218c5f1886105c21d844f989f50c0a2efc31f933f16f645e45ea9343004e00b425991b691a71cdc3b0895f1c12234c4b84e098e6e1d8470496db17ba1b843bb86daa85b145424e8714897b12f43c7533f8c7e559a8bdd4cd267e1ae222dc26d10c2116ca168be688b7218c4308bf507da2d9c8bd800508b605f4049951783463f72a16c86110c62f8c1368861166a5094a3a817310c248b4a169509a68634d2a3ac027005605f2a16c1810c7e218c43088332a5e4edc3bb877d22d134d6123876105c234d41df839d11e2256c3c686ed17a950964308b66a82f4f1c9f2967908524cfa9dbc1810eae12a49d896bb023e09440be538b8a8611229a1d3c727ca4cfe24a84449a6b1cd43988d34a55714d4943c4a509b948b65b383f31669061e0158186a44b04f40c3518596ce45ee1de8b18993b1fec64e5179886a25222d2c7490b493356a2e920a983f02b43a1826a896f020403d82f8857308ec17c426d84da218c4328bea84db09b415c83fd183d109e21384b6999f15e42be9184983f333c16b8cd50efe307c9ff9177284e026418a88112366191431f817f26ba045c835d45d06e93356667886117c60b8459a4ccf983e33541ff877f22ee333cb54942723660a0433e8cbb1f55333e60f8cd507fe45dc127886129ce333ca135067a0ce15dc835516997c62f9c5d88b8f1e3e2f7266ac3fd19a945361e88b4e99b3093c18783df0769335660f9177049e218418a88112d520edc65d9179298a333ca148281257a0dcc117830101fa3eaa667ccbb20b64534687937922d2049466a8cd90dd2333a8a6ce0f229945e640886750c86473482e9429045e0e44a0b517787be4eda87bc4a30bc940663af92aa92e307f44b84f258dd21e3260fc861183e3c9480c82d717ea0ffc12a92a10efe5b3c33e82d1197658f47d5501987fa4062867c5350a29116e87986832d3e116c8af5019983e175c60f886105f6455c1ea8b189e4b307ca164f21aaca4a1c1da4e69879e0e048a54e0f969e0e045f34e078efa4a726fece0f1bfa1b947034e0b8dda382a60fd0f707560e9443090cf0c7e05ec96c8e69183e2fd43bf93f705a2203c9ae807f00f603c407a85d90d0d39a617d877f27ee4984407822f2e1a39a260fd0f7074a433c31f94c525b205ec4309167183e3c9479080d720322f8c58c8be7166a2e3c5ee84ed1c13090c39b87611c11)) (q (ReplayFast.packedGroup 6 0x4f8640f85770d3d4e46346876509461c529c5c1450ad204829bcc6f529494dde34694069a7b1b9469e5309894a1dcc3a4850f2692562c98484daa6b3205c9b15343ac7a144a984c0b10166033a97fc1632579307e12182d9183d4bd604a80baa5af13749c584dea4a31c943ef51d1890e226a8e4c24f07dd45d618887dea2df5a94b6396bc8f771c4c3dd8398a2db12bc2f9515985ae0a4a1d9c3b707660c3c1f751578d3a10e28a2c1790bd25542447c52b111e2472863c76d0e2915c640f85712a05419e12282e327825b04b7d4f258dc252926dfc173278136de02780510dbd355e39582929a3b07fc460c8c11151341e3ad8f2499af021410a4cd18702233a664c80f0c864fda632cb1505b22cc2612cc2505b231920f4c61d03d132de0e4821499671d6c37488030d8d306e4658c1a993f203caa34c9787fa45da63ec7510d7531a61ec963498c724844808438988b1ba4401882098431d3c35d4c01862a45b259bc3fd23a1116e127969a83d3116c0f48be8950b48ec0984a83918621ca50fc3172d91261e257863d0be5252e12b8253005d238e09e817c91c305d421fc3f3048e0e72173c73d0d3d0b4e1c0843e83d3116c0f482d310ca2f92169c45b17d509b62b287de83d34ddc136845b0f0a219c0f482d311c62d441c08307077e252c47083e727120b9c5eb48e1a6ee09b422d878510ce07a416988e111c5252e18383810dc25294541952f0c0a252a471c45b26ee261c22d81e916a1232e3f3925089775bac93d42d385a607a49bb845b0f0a219c3f3826d143e238c1c083bb11960f9c9c492ff09764ca4664914b0e024d92465c45b0f0a219c418937705a6287c47187550542092c1dd830707025c2ca4c88b91196186c47788fb12d2341c20f875f031e500c3c648e383d2116c4714a1f83d24ddc22d88e3130f0e04b4e8b3691c7186c64b48dd902a1b72169c1e926ee116c3c2886704da0b8c17082d3077e23744718c01143e0f9c1c0830727120b9c61848e385c22374470c3bf0ea620c4150824b297223841c0830711c618145e048e38fce4094a9796a51506049419688e3130e233c41088031b7d2a0e3f386e91b7e049498488ce92971b8437494a51bb12386b8d90252a5e22e465996a511c2327a46ec3bf0fce31141c08307024a0cb44718987119e318ca97860518d1233e3f38c7c91971f9c46e45c38fce419a173c7e711950b4e171845b25fe116c9bb81e9077e0b8417482e705ae1e1443388310fce0a84169824b119e1fdcb85861b192e45bc1838125065a238c4c38a8515061f9ca4c8827104216f42e185c50aee200c68e8881196e159446181bf0426539c1aa820512764512484c75f276d238678f8cd091bb237c4a3832d0af2209a467c45b03d24ddc9ac83bf0fce186c64b916f1a6e0c1c465c125065a23844719311130e540c2bb882691731e04257872c89774d643c287e706fa456465b8803104225fc46e861b192e10fe183943085a70b8430d8c50859b112426c41e988b61e1443387f903d259f41dc875326ee2424a28830d106209b4166843f0e6e091445c860511960b4c25d81d304d24cdc46788fd12de335c93d83f10eb62f7c40a88cd84260dca25dc30d0f0a533435c834f088652b48c2870725ae01f4040820b025a0dc401183f123f24d0c0dc8197031e3f12169c69307721e141be838d071e0ce419d9575299a1ae401f8443239220543bd81bf00a247cc9bc8c2109761d7c6ab82d312ae4bd465c44bb8e6e49eca518967034612ea465c6e10dd252945ef48b9a6ee116c48481e9059a10fc12287370f0a219c3fc967d0772514418687e704da4d6430288cd11720d3c0e9919704d2374c465952f128e49446db48b984da116c484937728a207a4166843f105e1e144338753048a18144669359061a52b48c288b9204a12a4a8584490106431a45cc7370fce374c6ec868b117123363c288670ea61fe4b3e837d071a0cec8ac88cd204a12a4a85844900fe150c181920b09ba3ddc65c48cd9ba6455c6ec48b98eb6200c4a496db0aee12749f0443fa8a22c6a166c45b0f0a219c3fc81e92cfa0ee43a9937712120c343f382cd0e6e091421f88b90c0a252c8ba8c692a5e318c2af88050b7a4e4440f81d3119a26129c8d4cd0866505a8bac3f30ec2335ca50927a92971e4c4a548b9848a1cdc1dc86e10d72074c134933711fa335c3c9c3f3166d10fe166878508b64ddc484945105f6219c3fc81e92cfa0ee43a9826d17ae1bb421f860518d24094a97950b18c65a3c22485bd092645d221fc6ed0d16091439b882f0fce0fcc3b089492db649ec2bb849d12ce4f844768922859b116ca28845b163507a622d9377121251443c2886704da0b3441f878510621fe41668793087e0ee4186970b25fe409439b824522f600f40e981e904d24cdc46788fd12de4e44a4c878d0eb632dc40a81bf230a1d7cb3c80510236186c68388b904ae00baa4cc6e10dd2529465b53918c3631441f98cd7a5524d0a3c9c2cd07721fe43c9935925fe335c9c8861b1a6d4e4618687e7232e074c1a794ad230a32dc3ad88032a6225244b485772a75461640a821306ed335e9ac87850fce0df48ac8cb70eb6200ca944cb78c3634f23c9c2cd07721e4a4a5c37d23091e4e30d8c0918a234dc12283f30ec21bb49a1927b032e259c25dc8c92df5) (q (ReplayFast.packedGroup 6 0x5c5e3e385eeae2b00a40be570d848e5b5a64fc649193d0c7665d8131063a0ec29b6c7e726d95c2e37486c492c320044b045578aae4caab84d51503095b8629b96e09f2b1f9c2af8f94ae0b473caca452d812614b2b81c14706e15bf63b9853720c2562c26b56f9902e2a12b7bc76f102a4e9a677c3f90ed6091c67756eb8aca511a2b8d51502f90c86376873110021f9c4d189a10ae24c444a386a1064220822b8c6ed0d16200441587e71346268498889470ae225d2b74d3c30e42456aa4bd4970a255b5e3b6849f12b9431e25190c68b8b52b41b843858fce17141c28822aa5746fc8f3952aad5f083c93056a78dca26229d2d40d274a5512365c7630d9559a63188ba6ac330fe449353a7900a16f42af8929128e162c9d388ca83e707ccb7b9668ab4b4ca40434c99845e0bf2647cc99191d55fe32488d29eb30c5c7ac55538e5612cc25a95bd005d32fe2b28835107a4fcc91e4c99997e147c64c48f581765b7404b85f48c6f23d431b547f906a203c324915b247a1c9425a88e2a2f72124463514591da21ec9e0818f08353b6e1c0880122891d0e3a1947e9a5b4ca48bd433386661f7a5b9cedb0c3634b2169c2d316e5540e0c49074a93700f401d8350a8ff1da424f8e6ea8971dfc9e1c80f2aa54d0e1fb8926a2cb0e048a250d787c2321a7fac0ad280d334643587471081321e435874729353106125874b05e25c225e5c7730a6e1eba3dfc82b0f7d2cae0c9904a961f20bc47696ae92970efc1e88c86924f1dac93447b7a58e252c2fa4713a8fe37c22bfc815262d0b4e3db82d30fce2f2c3a98b0f0e262e9c2af85bd19a22d144bf897d024a249c8df857f0c0a49d42198bb5170a12a426b853710d52c3e5e587530f6e1fe438993c305a621ac5d385bd0abe0b4c78f8801037a174c5ae8605176a3104a4e840316562c3c88d82d9031e068c8b290d72c8e3fd2620c4a910621dd49fd8b0f188212a442589a1133e24a4476858b2782113c0b9922920c314dc9a1969a98831884b6495b08f6f1c4cabf8565095220d440b82d30fce2f2c3a991d90bea512ca8187b707e23c7c83095db168a2c3c0bd81792b4a31045e19283178d1ede169886b102e55fc2b28bcb0f6e569425485f502f205ec2f786210e26200442589a710f6268446f89a3266e540c8ec8753289620d43f38c41168a0e0409283d108320cbc16b81d316562f0c93f96ab161d569634987f723b5310618a83fb19ca4be493b47b7aafe15942548bcb0bde188438988011096267c47695030bea05cc16987b705423104953886a988305cc6208b5c8f6f1edc5ae5503aafe15942548bcb0bea05cc2f786210ea61c4c169949d0ff221041f08f1f16ba2004425899f11da4f0458754498dda540c9ebc577103d4ef61c094488f6f15cc3db52a7906a1dd49064f1f9e3e2d728a2c3cf133933de3fc93c298931e14435471385a62f322b9c3f5100220ac1c0830707761c4c2b98bfd91de2ff23dfc7130f7e25d44798bfd934254aa2e1d2950b86267a3dbd3c117f91c4e38987b697e72fcc67b83f7189141861fb8b2a9e3f0fd45e64ceb979a2ed43198b8499cb1dd49534c6b8e820f5c92f4c0d8eea5a9a5f9c3f507e631aa5e5c86905a70b4cad284a917963034b75886d22b6174c0de8ce5174e16f45ae83fd2aee2fcc17d8ceb203643ecaec906099cb12a48ad87531022234c200864b2896339418a94270bae4be40bd883d22893396469864b204a41746724cad82f605e493b42d3872656942548c0d2dd6456c5d3855f0b7a201481282d3195933d6a8a88e2995b2d14a948b2a85a730341df882f072656942548bcb2dd621b48ad85d310661f9c3bf88d327f6192c1f38cad1eb60c1c9eb82d299d72fcc17d916499cb33ac6728f1f19e930366068bcb10da1d4c3fc884107c22d7282ec8d30c965a9260ec8330efe4832606cbcb10da1d4cad287f910825274254915b2dd60e4c4198c0d05f6307442d88590bde5aec2f9856d277930765f985d320ba0cec60e505d9022165ca568c1dac324172606c30d10225694a4e84a922b65bac46984010c965b5cb748c1d181a3c7c61556e98fce2e9cb748bc4add72f2c5e355a590865692b74c5bd09755b9e2a2844898830efc21f942b18812f2e42f861d17954c2629b9308a39347241db56e58ada05f2b6fc4a922b55b6e1d5872cad9314dcb6f56c7916a2ed2b57c7bb12e55aa637a87ae99a32d146688ba6ac330fcc595494b8ad615b44a5872ca89701e401f803900e65864a25569b8e9214dc94355a78a6e129426d5171826a569a65ec66d22e132b664c8cad2d4a3c7c65e4bf385c60b845f955db87c65aa2ad2c6112b49569e1be8596aa130f84a8455a583d255faacdc34b2c1e0d42912d51524495636b4e8b20aaff18145da489da4862272abbc31507fa55d61f193baaaa307a45b985f90c1a2dc25b9c61b16e54a0e1c09282a8cb5a3424d94648db31ddc36c4f95900a3e5446553fb8eaa0a849fd532385c24c8aa5ac3f307760e04a5a963689771d6c3748803097554ee3fb874d0d7d547e170951eaa530e04b4e551f8ec21e3a994c03f007a1afa941c3cf265145ee941917aaa130ffcb67537d9a1e4df2a51c81d222d5266930820f251151460e48292a863151ca12c749282f12a426e54078e824eac16c8243284a2652a01ca8303fd) (ReplayFast.packedGroup 6 0x2dec5ee952f274e2ec2498c6052ab905de10281770ff22d9a300cd8d12c1170e39c88010dca0c249654451a5960e1e39d89a086170fdc594430993462684988894727c1081630e955c82ef4e644009457077e5e849cc88012aba1fe4bd5892910860e4c300840302ee06fc227938f127e515ca5286e10ff6562c10986c10536251c18f87e10f92208440f837d070e46145d885a70aee1a8c1739149040a4a2ca30417790860e4c300840322d24e64aae87c70ff25e9416997ab128e1f8440094570dca207c2dc925b2d4e4dec10e87630d8a113c465979307ea212c4cf893105361f048b88bb10b5a19044f88bbf171e15842e184a308a21794185830902ee500a8b8c44f0ff22ec43e387c12a1d45a63fc8bdc8c034e64bd586010ff22f7439dc94724b64e64a2b87c90f825a9c8b4937a8c034e6440087f907ea5eb4427899f11da1f1caae83bf2f56251ca2b97af22e21804386873b073a4fb4a9b8bbea7db05cc8ef8b7a8c031f1c3fc945727322004bd2955d05a60efc1fa884f133e23b44d1868b166a2ec421f973d02e612743008bbf0c7617da300c60109462dec9f68b8eaf6319049d257afa73220043f087c92da55eb63fc93992aba5eac4a388010f921f043b187690ed645c45d88b3517ba2e3c95d93a4af570fd44d09420ad6f12bcb5b5171a73216f42af9170af434cec4c691bf2f415ea63fc8ba0aabb1fe45d0939928ae1ce4bd288010fc21f1c5cb860b07b22e54aae91d70ed22dfaa33c80112c2519caa057a79736233459257a58cb6210c9c357a390025e861fa884aaf3f0fd4388579d830251a41278294a87b119cb9a93af287a051494c49238c662e32388c84d10961c4449150c7848e431a984d3092dc1266e4cd82e69fd710d47f5523183fa48c29ccd399173d55163718bdaa7bf1f1c8eb53998ff218745f353238ef21fec3e387c10c82551423385cf27310bfe3ae884c8557091c1e082e126760bfc1554f7ba7ee18fc43646ef85c21d8441487310d160f041f98247267626544c6899911aa256c38a91e710f64964a39951f264610fc20c841d043e038427286ef1ef605649ef579b83d221b2968c3c1087e4b44b1a46c79326251c4ca895310061f843e487c10d8e45a441057998eea1692a2bc7fb28ae2e629d2c7e10f8e4e92466c3fb0bae0cf44665797891e08e438457958f8e5e12466c7c90f822332bc9c049008e1b2abc8c1e905a55e3e3a48ce4a8af1874a2b578d87ea2d7a9c3c7f910d1262640193871311565e2cc85d2a8df4f041de82d92b2d45c63f087c11252251c2c691711045515e3fd87f917a951269a191cf087d366e3b48633108d365631e93b09b1b268c4d09311128e51224a4c7310dda25226bdc80128ae25824a4c78d129225a42bb89472a81357e6c68d9b0dca3652660d31d198135264ca895b28dd1a7e3fc978b1a2e1f04ab287fb0fc2182c6bc8d7b1a9235d439983d90ebe1bb441d89952622256c34f878d0f1651bc93d843305ae146c62c8c1109b21dfc6af578b8f8e1f0431f85ef0e422172bc4c84303d1380637486e31c010c861908960a8932004a245787891a11b280cc2e120315e16257864b0bdd5e0e088809902f95e061c08418ace71264b39577f87021fa4410577d87ee23fabbdc801108d5de612988b8aeef0b8420e577585c2090cb7d57738f5e1d1c43454bd9196519c99548bf8aca475a453c8a7117e52f2bb8c08b01855dbe1409646aedb124c01f804b01e64b929d4d37b0dca4ea2909c16724255dae7e381a920815da60f48868aecf129429b84d6aecb02ecb6e825b076957fe12782a107c61d1c41b927f2bfe0a5c3cd8094a77f09549df576383a6099a13fc77504960bc413f8294aec3128438a4ce5906e339260fc3d5183d455e2409156a0bb55fc82e46f784b21bda45cc8351171169641a85a4ad6f14f4b5b56cd87ee5b32a78c06d29e13c4e3928f12ad531d14b54573390125cca9f7c83527dd1b2e40386caab4f1d24ad353fb90624fea971c7f125c55afe18b96beaebf1a0cab154e3808e538a28bc37d0a2d4e0e3f293828233087c08c41db806a076aa04c73d0dca5024a80d50126f54d169a2904d03523f4a36cc80d0db15d7628d84dcaeb718fc9d857598c0a36aababc6051bc55d5637486e519894d6e8ad91d926b55d4e3a69328aea31b949b6950125f95d3e39886ed2a825494ba7554f8eb61ba4aa7574f8ebe148c3c54873927a21caaa7d54f25f95d361238398a0331cd480c573590265cd2ba5c2f12c915d266b985bf1acd5d1e2128446ae8b1dcc289520d906a1a543bd920cad531dbcb54553d8f5e135c370953ca7e31dcc9f84ca382a2328aba1c52509e15d06345873b2e795cfe39084deae7b20bc3b582470e2955063f295409917149c645572990625ca2b9dc4b10a295ce63748990ae6f0e4c1f3573588ce16dab99c7690c6a213a62ac76b18a95cc612582ce84ff599c167426f84de09fc3964c558ed23152b97d045034a41ba9f6c64127d911063a79285005e110426b572d849e0be2b95c7451a5b1fec6964feb815a3faab7ec4a52df95ca63c093faa7df1a549f7572782ea2ed2a24c7e728915c96097808103ed4e9e3b793a6ae471c5ca5d84df09221562b90c23b24655c7e01f803909bd5c762ee85b2ae371f742fa53ef8aca4fbab8cc4a92cfa)))) (q (q (ReplayFast.packedGroup 6 0x30568f68374932f098470f49718eca495243cc83f27a21e32422c131197651023fdc3df19b20c3c64e8e8126d51fe6049802e84db20d413647b98a160b2a39dc2051be616ec6e146ef877e0f6467f46c782ee00f401d834e8d3f05dcacd45fd896a12a469644eda45e1b7cbcb86da88bf0efc1ea8b02870f0b8c57f42ad895215ba154c173073905de154860502ee0ab439d87c72f0a117c15487f9070e18645c7445fa7320aa439d87c72eb60b4c3e287f90ff617f4bad864b10da13b460e96e0855b117c9cc82a905a61fe43078bbe82ef0aa430e9399055205dc15682d28ce341d42be918c855b184415441778e76218c9cc82a902ee5e44a2b939905520ab42de88050ff25d3c5f1445f88be0aa2156d39905520ab422f82d2855b0ab43fc8671177e2ec43fc873b055218348ad84a916f519c630782a88bfb183c5c744eda61221b2156c5f905531b1c5cb82a90bfa5ea2154c2a92f5225c43098b6c8553515c39d97a9273225c434f8b952dbe1f841e0933b1326251c5c985bf13e21cec3778b95173a21145bf93992f52515c34f83c1267626348f38993128e1f143b885a504821f8437086e505522e6c41194a50f722c941f983988553515c9cc86e50dc25ea44b8869f07824cec4cb8879132a23545ca873910521cec34587c50f821dc42d282411736529436d8b2503fa1db41f982ad05521c5420b84e509da19c234fc69f16ad30463728990908b21145ca49cd8f0a21b24b8c6c7172d25264ad96ca908b5e5439d46ef8f0a1b1c3fc886c8d8f515cbd487390d3e1cec9cc86ef10c633a43638c688ddf27349cc97a90dde515c39c873b0d161f1c1e09635131a1b1c422897118b225246294971a7321cecbd489cd0782515c39c9635131a1b1c42286ef0d161f1cbad88631a26252462f484592e2218c6bc46c7932a256c4e693992f521bbca2b87390e761f1cb65884518221b1c62c4c11aeb618fc60a46c7a7325ea44ca895b28ae1bb439c86ef0ebe1e3416b927b139a1cec608840104961b1ca738d7698a72e54bad8b6c939b182cbd446ef8d3e2d5cbd4873b28ae2dfc322886311a62c944e689c90dde2e7260ac8d318991ef63de85e48d3f1fe45d0869f0c2e2e5a34fc73b192e1a7c62987e10f8e1f04bad863f10c64fdc59b8c5f1a2630541dc8ff48d3f1fe45d087f90e761e141fe869f10d9314e62987f9173a315445a8b9498ab218c39d4c538ff22e843c2873b0c2e182c6b983fd0d3d301e9ec91f693e3201496d498986fa4dea422c75f1089253e3a59698929320bcb8649458952233426f85491eed072e0e5825c919b12a426b42ab8ec21bbc02182aa8f871cac26b473ba70e05dc351c1e917451806402938e8a0f4dfcb1a438796da4e6422f82d30c1e0e1a22fc17703d10e1e3fc8b7a861352945b04177870e1fe40bb862106121a8c3e393b10c362dea1c3c61d0d450cf64008c0686171b944bd43098d460c2430193990d4605dc184862705a618c4319862128ae1fe43e487c1171e27cc4fa8bb118a62f74372830b07e20fd41fb8b67166a175c19e859706e607f4105845e861720043f087c70f8227c2184c7f9177e1cec586830907e20fd48bb8b5a86131f84a2b93990d460c2c5dc83090e724a5c1c383c107f62d6a184c6e50e722004594830926850c2e3f0945727321ce4400850716520c2c3b586008a0f1f84a2b93990d4625245dd876f0e762c3439c88010f8a1f0c12582f1181a23340df821329ce0b3c5ad83f10a0e0f0492f876917051ceea2b873927321a8c0bb862110021f841eb93ab132626344a391bf26862ca439d83f118d64a5c3b48bb9170652949d286e111962e9239dd399100226348df93431652264c4a387e10f921cecb698bb888bf515c35193992d4e253c4a2936d02ee189c16986310c6618843fc87e10f8e1f044c485b90c062e3c4f98b7b17621e0486781430b5a032c22f808698a71f1c991853d2879309e1e083f524bd301eacc954093131b944c449498e7220043ae86ed12624cec4a484072d7124c63ae8801132a264c4c6895b128e46fc3c68821081656521c3c3872529211637693b68d4721143518b96908b05dc315862d108a2dfc8ec8b92908b1a8c0bb8b950c4e2e5a351d7a907b224c4351884528ae5ea439c939902ee20043f0933b132626344a391bf268631643188c572f62317494b83f10e7524c69ef86a3908a515cbd48739273220043f086a3108a515cbd48739273220043f0876907b2207c92f484592625ea442294570e724e6440087e116fe1da43004931af5221149ef81770c424e6440094570fc21f1c3e0893123962e6c37289f1a8b64a5422789a10b5a251c9d14931972a18c45c9484587ea0a6c9cc817728ae0fc44228b572f4e175c37283b90d8e4cea40fc3f716491a8e629876b07ee18061ec925e88a3256c208878c869320041e097a0840b17041694177840a4e64aae94570ff218045f1820527325e94aae82d3100205dc1a492cb108e18143b487f90f8e11444668dd723ae3582228c76b18aa475c63343499342251c4d18953262205dc10293992aba2004a2b87f90fc21f243e387c11262186c4f886e508a24decb53881f27c20df40fe85770e7a0ddc35194ad03a60d241ef83a5184e477c60349f19262268410287f9177e557430d820527325e9416987f90f82) (q (ReplayFast.packedGroup 6 0x1f14ad08093069e00bc1f58117195d349e7138af923de0ee469381d49b4b3aa475584171d45349e38f87250fb21a4c38c85f51b4a374c6f187390fd64cec30f8617132a349c6e593110a8e54f26d2c60b2eae36924cbc417132e3b026a1c23304292be649f8f4503aa383457c87c50fb60d2c8f68e6d19ba0f647744af99c1a389c49f8af90502350c1ef91ed1e8e2d429fdd3331cbd3d1eae695aa9e7f126c4754d4383aa2be449f8d429e3308bc9464af99c1a24fc3ed87c515f20fba774c7a91ec90b3e3498c3f19ba33fc1de82cf1dd9389e7138e0d02c2488a713c93f03aa1c7c39287d90d261a5471381bd27f61a0c342867d046617bc958870527b2143c24a922b1e7e3e447988f8b1e8e3de47c1815d0aee089c26080ed2725389e3ed87cd06ee05840ea886927f606e4607c07f00fa23aa5ebcf191dd20984713493f83a63d143498beb17ae5b1449f8c0ea7f71c7c38c86850f5d4f7e773869d1e4d4e9e26884469dcb1a5434b859d08d935fe772869d1e19350e3e687db05e20bd4140928d1afe0dca69ecd3d1a854e961308e2e9e9330f43728c369e8b1a4c7a297691b253d1634a97691b321b946d14e0d8f9a1f6c34a869906ea25e473c4e05ac123b02701cf451da135fe393871928c60a4a6b2c7270e320a4c17882f525191b2677f82611c710b3e70281d9187d0756435869303d2364c6b28be510d6219c15081e90d9207541be86950e621f941678d990eb6200ca934d6590d607a46d1432b860e0f1c1954d639cce15ec7934d5d84664a32654c12d01f6141260cc6930d2e5a3a607c9932a2123960f48da483ab1a5434986ff03a91b2634a93de83ab2f949d3869510d6357470181d51e6607a4167c2e3183107569d3886b03d2306443581e9274e0bec14d869517ca0b3c6078d5d1c063d247c9815d1dfe088c32d81d903aa32a4706838b0eb654c447288e912d222ec497925b03fe173423c86c899531a5443581e91b3221ac0f48be5059e4e9c3e28d5d0f9a1f6c34986952a6225a492d8cb3195207f4b484d5d8d2607a46c94c0f90d64e9c5f2871f0e4a1a4c2dc86830cfe19d49fd93a50a2a303c6bf8d5d1f1e3e5c2758e58981f1c7c39285150d2a380c7c78f971cb213ac6b18c0f1aca1f9425d53fb8d2a4edc9fd8e032b954fee6bf95caa7db06d46f553e18d262f5a9d2d3a505f54f7e6bf8e038dda1b8c7064d7f8d261a54b898e029a973e5c6b88d4b0c5e35fa167c6990d260b3c9d381f8859f1a4c34c82cf046a07d49d3c2a110cd4e963e687db05760adc1b942cf8fb61f149d2834d274e1c9c349871927be059c167922f23f60a529efd3a523df56ec8f753d98f9a1f6433e86830b594f46349869904f608d40fa42cf8f9a1f6c1b9837702c21c7c393840329ca0b3a9d2c345274e1f3439287d90fb61a4c34c8867054207d4917823506e64f642f7808100fa06e42018181274a4f44afe53d990ce0a844358be50cfa19e49db8403274a4f46b1e95cca76f3b8cae88ec6a74f4e9c1f08866a74f1c643e2884110cd3cee39286930e321a5c248844b89ba112a791c1172bc93b4e79d8f23082e3b4a9d2c71f0e4e082c16753a3acaa125c2ac4d899b122f229ccc49911d54e3e3ba93549b130b4c6c4538781fa0ae297dc49725f61772974c49725d11b2e96592790d9535f630b88b50c2235f29b6c2d31791367e3a09634995332a46cc8c191b3e2bdc6c951c9a3920ec29b5ca0b15c22b5c54f87e709752a6e1698a9aa6470b641718a2ea613081441151e19eb2478296dc7c10f8e494295cc5350a214a5e2b293b0a4bf203c2b29250993b12bc64e52578efa129428c52558ee6014402584a5257146364019256a30b1da4bbd51658eee20346db4feb80da01c42ec49318ee612bc41a94970f5d11463f187330eba20044988451080a101ca93445192621f8c399875d10025654b588451134524c639987e3126258d25f1c77b0426315c9fd48ff87a206d447f4bc7807a5982264c4c916c646145e38be517c618848b2971922e246345bb91d7173a1f1c3ee856b2712210422587552eca2c545e883d51fd545968c683e107c620fc5f0880124aa05e40bd83ab13d627a48b88b4b24ee22e458a9165166149564c39170978f2f948ec9255178e18b45c55255aa5e2ddc30d8b9ca4a3013402885b6a31b2eb43158bc6a30b13248bac83910cd45c65d68635171545a629a84d891232244062515b8eae544a87bc44b2b1614d4955963d0a2113265b183fd2dd2132487b8bc722935e245ce50f78c522eb2264cb8b0c42552225fc4c9097e1c527fac0b7017a1d2c04a4efb979208145cb443d80a210f26f9c72b0e3a5c7a6ebc4a509a210942894dc381f20404a694d8d977a189c5f44d778eaa21026b9c3150426509ca0c92bb06e635860b194149a5b0fd41e1487dac6e21f4b554d138eaa0f8c1279443108133a61e89042995f0e941ba43dd87ba4cea64ec77d0a3131ae2b190f698d318b45c64c67891611b24b8c80b12e1317e0bb88350e4a12d48ba45f7906a49442fb4c5d84223bea2fec56b0ada1c6c2fe4c5993424d0a4d2c0f3060123ae34a86930e091ec612283cb07ea23ac3d887b5195d1ec693487b111d524e6399883a926f24dc4d2893911e65e7a62bc6df0db610acb514c55847207d218dc31b04b20eda629c0950169) (ReplayFast.packedGroup 6 0x239634a869708da191c23548db8e3e1c9438c854b2ade1eba389c7250e32301a377cf710d3a3bca344cef90af6398225fce2f1c6a15ec70c42f784765c02179ce051dc5098e6b18f2c83f359648fc41d584c6075443281f8859f4fec15cc19b031639720fcc1f9037a12fc15c81bd05e6098c15086930d32315416782f7036a063c0d18c2d1b4a3ddc712899717ad0bde0ea87a71db236243e687db0cd2197c76e8edf093623ac04082330bb616641bb42cf83aa06f43d3826305421a4c34c8c550d2a1f1416794cf2bd23622179c1bd03f20bcc17b84bf9dc606d45698ad52b450bde11e88ea85e707e40de807900e207543d482f683f307540fc87ad04c60a840fc81d510ca06f425f81b51db21c9438c86691dba1a2430a84dd05e51a2639287191bba572426b44bf8d261a5438942f38d261a5469e8d3683f31a5413181d510ca0bcc34484bf05423d243498699037a0f540da8e1f1da21fac0fc83450352397a344cbc90dca37c225fc71904c61f1415c871f0dc207543d782f31082219415080bd1eee06d426881bd0d261a647518e05032607e41a28e5e85e70ae4179869304c607544328deb05423ddc96385ff1ba50bce349826303aa1c644328deb0e4a0bcc26f86930e3e1c6437081d50f5e098c4328deb05e61514af542f38d26185469b42b984c60a840ea871f0d261c6434a869900fe01f40fa870505720bcc3d780fb0a9e152c07f84bf18624fb43f544bf8d261a5c03f84470d320a8403e81f50d2a3d2469e93df097e02b471044bf8d3a4e92179c07f0d2a1a4c03e869904c60a840fa87250e3203e408082f32bd655bc69e84bf0d3a130477b44bf9c5e13147b942f383aa1a54349807d02020bcc94680f301f203f416b869904c60a840fa86891bf630c463982430ece1bbc7098ec11c3e390476182650d860a9c76b841d1e2623f425f8d368ddf1a4c13181d510ca4fb2364c3812a350ae603f86950d2601f4382806b00e60ae407e82f7ab463b8a15cc07f0d2a1a4c03e870504c60a840ea871f0e321ebc799854f01fe0ae477181b518590ae6349869900fa03ec0fa86c884c7098c4728868852f01fc2a280b684c724fc0ea8f4504c60a5c1be86930d2a1bbc11f87051f1201c417b82b88ddf1f3438f87d90fb61c6434a86970f8a1bbc042806f047656843d788692ed219fc29e867908d617dc2d68d4a8ddf3e2457c42f78e4e1f6cad083b50ddd0b3e3498695047e0bda14bc297059e2f7a14bc93f1e8a0a5c167c3b9127e0df415cc6930d2a5da4167429786fa1f6c34986950f8a29141a881d32ed2364c6cc8c3d1b45098e49f87270d261c6434c8263052e0e3415c81f506720a5428388db127e098c14b82b906722f7e7a28af987b23d92283c6930a0d236e34c8693127e098c14b838d057207d419c81d5129e3d1467f8c8107e6236c2018f6e91b7098c34c8693127e0a5c1c682b903ea0ce438c8727052a141e34a95c6857324fc1318297071a3d1439286930e321a5415c85071f12236c3829399092a136c57c8c3f19fe35141de8e2b1e9e130c7ab4af98e4a1c6426d86930d2a2be47768e2b1e9e3d5c2618c0904c2571c78e4af987820f5c60148db9c723bfc7b28265187e0f0460145078572098c14b87db0f8a4c9a17bc4950e090b3e6c98d991b46141c99d42b983aa1c9c38c82930f520754393871905260bc41318297127e359412f831f1e8a3bfc78b8f4328c2071c45788bb03fe0ae41ad8f6f07e62da215cc7cd0fb6100c1bd4297927e3d1439387191b8a291498f83e9059e51347b24263927e3d140ea8263052e01fc39386930e321a54a2e964f1c720ae458d82f7279d0ae603e86930d32097c0fa8eff04ca3d9419d8de6852f2f7c131893f06fa3d143498695052e097c15c8af905b2236c6394af98d261a5434c8f331c4a08fc6ae8c550e0a123c24a849b0062038c7808ee708e612647948f271e5a011c10c8f2b0846056c43f976909864da246dc73d190231e463f83d715f10a5e58d8263127e1c9c38c8c3707be0a5c19f88da987b5404b624c37927e098c61b8f452bbe0e945228e3903163afa61bc93f03aa1f3439387db0e3245dc6e282931aca4bfc1bd4bdf927e075439387190bae2f7c58d82f107be37141494bdf8bae0ee449f837d0d2a4f8439e8beb17be2fa457cd6350a0f4dfc9bd4263927e3d140ea8263284e175c9078507241624fc7a287250d261c6434a8ee31c3e397c11f8705092a126c24c8ed509b657bc76c84c31a31141e349869500fe0bcc9c780f12c9e3b8a131c93f1e8a075434986950a0e097c131807f2c9e1c7c38c8ee3270e03fc3d7426384be0ae413183ef0672482c3f5ce1f1d8e09847604263a416387c76882631d8d141e49f87270e32141c1dc83d907a230fc66e8297052a0cfc57c8dd48a0f24fc39386930e321a642838af90fd6371411b81f506720a5257cc16d24451fae393871905262c6a283c93f1e8a1c9c34987190d323b8c768823f0a0e0f7c3f581f705251fae7a28ee30f520752283c93f06fa3d143498695186230dc61f87390fd630f44018507104124fe3938719127e389c57c8caf0526349c7658ec7132e2c6a693c93f1c4e2be48f787270e3232bc14983ed16362f5c4cb840d1c4a3b4c1d2818b1b4932be7138af9127e47bc693803925e21f343ed86990d2e))) (q (ReplayFast.packedGroup 6 0x1a5c223807f091202f42898ed7054230da639cea3032e387a602c12318e6301261bc4e9186d31ce6398122995319dc6924c81810657aa639c0f7230657aa61bcc371a0a182c6804c378c12187c6aa44eb8d261a5c24893a6800702fc091871f0e4a1a540018c370126172428a924109d61f3461b85cb0fb21a54091871f0e4a02fc04985c90a2a49042db8c730d2a048c92095c917bd31ce38f8725017e14545c04c378246301679d95ea89d713ac7c584e91f052f7ead48bdf0b06161474a4bdf9f02162474d4b8782c250522e5c04d022e1fe2001c123244e5a8409195c9017e048c38f87250d26000cac5851280073b6476e84830b96397c0ab8b8701c2048c3e687d90d261a549208ed709d22f7c3fc81170b663a0c2c38d4d1a9e306477186e700052f7e2e58bc59cbe06a470f45cb8b96048a5c3ced91dba02fc38f8725009a014457c8e830a264c1476b45cb822214beaf58083025913ae27584ef1efd048e29781231ce22e1c2e581111d66063c3428ed48b97048c73894dd1daa2f140918e7129ba172c76a4b87970e3b542e58b871daa2f160c78eb2970f1c6439284d7024639c48a1969f29ba345c7598023054202ec6394af98f9a1f6402680510b651c4e02593e68bf71eb4a6045cb824639c40d281a31e9e38bc90792f12b4114be2978bc915f23b542e5866d1ee5172e57c8ed50a5e2f242e5866b1ee9172e0918b871ce114be2978f710b96012c0918e7117be4b1c2fd452f95f23b5438985fb0a5e048c73887c511ca14c403f8085091e3dd47be881d1e7a3e244348f4f2cfa0a840d08d4a8b972be476a8e4d0bf614bc0918e710e3e1c9422785cb0c8e144c5c28f750cd63bea5c2c16b092e176a2e5cb851ee61c4c2978657089e048c73887cd0fb2172c2d98b87892e56b25c2caf91daa13a43368b8495f317ec29781231ce21c7c39286930e321a540b381bb253e4f4c07e80ff01e223943828f271ee639342898f711efa1ebc3c484e917b230b46ad48b596c233c42298ce68e271a540de8ed50e2606d45e247138a5e17ec324864b037a3b5438981b5174d1c4e34a869708e23dc438981231ce20d7474886930b0e114c7ba8b8702d6176c372849b1ef91c4e5ed8baf08a62e322fdcd45116a1a4c34a85fb0dfe1e9c42f8c368bf722d457c8f7d0bf63014297885b1ece048c73887ad18fe3c9c2078ed48bf7048c7388f7d19023dd440e8f3d116a14bc42d8f6715f21c7c38c8f731952217c3d7823b1f123d3c2fd881d1e7a1c4c2048ed49953266c3378d36990322d457c8c81092e30dc42f8c04986f2be43928719186d320609195ad1ce130de26b85fa980b17fc4cdc6930d2a33ca45ac8b510d5236e0879276916b236c6a281d515f217fc30488b50dc214bc31087250d261c6434a82a10f4e135c6948d2b180a1f944cd92ca91b7351457c8f7d11b61a4c34a85ff0c1637bc3728de88bf74c0c2fd48db824639c446d8e2f186e31fc6404c379c5e048c738871f0e321ebc0d194f31da9236e150871f11b63774b3f977291b70a840918e710e321f144208d450e4a135c46d87ad23f23c9c01193751e7a32a47ba94ff186d352e05e8e2e9a8b2be469ec5ff179134de0de8ed4995f0c7c8f64ca98d261a5440e96051ef92be60918e7119520a840de8ed5031e068c7598af91c5d32a66e48d7d024639c415081bd1daa19ac3368f751ee605ac6578ca91c5d34566ed91f8995f06f4640452f995e3acc2978c73832e38ba297cf79195e3acc2f087250fb217bc0918e7100761f3438c86950d321a5c297804b012258f4b33802f0542135c0878e9118e634542db848b2c1534566d386171b5514be6578eb3024639c43e6871f0e4a1f647268d3709c6145428c80fb127e1604a568e910b6214bc0b58d149a6f048c73894ad195e3acc7bc85e10e4a1f642f787cd0d2a1a5c7488c73176a2e9432f85b10b6e3dcc24b846a995f1c943ec85ef024639c46578e2f2682568268ac1c31da932be0918e712d3e32060d18ed498ff059c9864c5580962f7a49fc6950d2e319a2e5c123295a39c2283c5c7040a172a091cc811e7a048c7938c37037a06a471780f70e4a1c6434284d7195d048e63f8c811e7a00e407c850718aa3c34027822f0246383469e81611ee6021c342929e8a0f3b5468a819d2ede3d3a091c0f91a6e320479e8123187e3bc41938d4502aa00cc34a869912f23d9c706893f2566239c1c5840d1daa058428381c29a6f011c0218d369a8b320479e8123044e088c7938c3f1de11fe634c869700721fe269ecc811e7a036407680e101ce03ac7938e4d1c5e3b5462a80911e1a0adc0674d379c9a3c34693c22f056e4a32640cc81033e3b5267fc2bb270133763d68302995f064c0d48eb328d238ba640d20b01ee31fe0d48e2e98f308fc9cc4c738b021a5434b85850b123dd4bc38f7098ab07f4911837d289d24fe349869508e624fc9498f7c927f11cc49f847b1dca3dc261fc7db0f8a4f441a695b88a0f141c7be881d0d063dd261ec091016907fe10e81fe986f105c76a4c3181ba03a47234c2d8dca1b8c5f04c099d12043c7334c078f1a49c449c4c03810206e25efc03b0d321a5c04c8111005d2f5e7438ea10d863a5257cd5a100d63dda4cbc9971dad2b5656a8487090a3e1a56acf111f25265e76186c31dc524fe24084871ee9) (q (ReplayFast.packedGroup 6 0x10ec18f857b23da38ea0d9c5390a7603740938123113639640d9899a957f138c06e8e4f0006048c44d8e590d3a1f343ec86931c7a2afc24b85391caa16cc2c381b31b5d2afe06e8e3d0006108c091889b1cb21a7402f80d90d261a5455f8e552bea161c22a8db11562244436189051c8a10ec117857b1c1a021c0b48e3a957f0374001812300ba036446c8e452c861b0c48a88c31e5d236602786069167016c02f81b68ddf000c091889b01ba049c72c86990d26517c721869d01b224fc245814109f6395c02880030d26476437785cb1dca38fc72a85e10aee35d2377c0390f9a1f642d88607a5ca3832093c12705db13fc0a041278246049c001804b2b421f64b2f85cb0072349c44d86990d26517c3e686950b6e568c0cf8e5b1cfa39847318e730d3a1b0c2c48db0824f024409181272591050634a869727f9049e30380390122048c44d81271d423afc45981891cfd049e34c81230d26517c04884e30a0613fc06c81271a4e000c3e6871f0e4e1f6c34a8ea71d4a3ad4b2181c729021b0c48a885d076e3ac45b088c303aa0fe4a6d41278d32048c349945f1136024430384e30a0613fc46c87db0f8a1f343ec85f71a4e017406c800308661c7c55f948110ba0754067829b028235fc37796430d86049a0a0c4ff0a06012c01c809124ee1f343ec8693176e18c43138ba9178616b40a0853525d20bb4a1a4abf80061a4c34a8e8517ae1a742f08dcc91b3048c69380030d261a5478a8efd1f063e5c34e86c3179d226e24c87aa8c0f0244025803924ee036430380d309c6140c27f889a836f06dc09c489b8206016c09b805f1152241c0c780031d76599475a46e788461152303c091009600e493b8607020618de02d81368c0f048c15d829b012202d469386990d26517c02e88ab1186181c2048eef09fa3c2a303cf0709fa3bb22e6cd1d026d06de454890708a9048e0748c311a5203ac7958123009600e404892770206016c00181b70afa399cad08ea90b9a138c28184ff1e623ca433085e10b1218dc09c45cd9a523a4c618452f833e063c73395a11d5106de0748c311a5203ac7958123026a000c21987cd0fb21c640db8b971d26475ca89850309fe2e54a1a8b6d1e623ca42db8607054216246b741238f9a1f643ed87c51d12172caf68ea90bee3cc409185e11729048e0258039012249dc604857d0007048cae4800289d71a4c34c88d928be3d0a001c123244e000a225c23f0a51000e09186930d2e1c6400187250895000e001812309d614bc07580e9198e3cac04880b5034a3d5a297c1230a5e57ac03f80710d26562c2e684eb000600fcad186e7031e067c72e46e7ac02570c3ec8ad52be61f3434986950b963ddc2d99603054232046b4861d1b6a36f455f86e70dca226a640d601033e33f2297cc8128fa14ba695c6930d2a1bb43748ad88a5f32049b2852f00060cec46dc18f1a5522ce02688da8a5f34dc2e6812309d61c7c3ed86930e321a643e288b30f5e517c297834a9167000c0c780030b9a048c2758ebf1d6e22cc0d28be11d5e1e24754852f816a008c2974d3799024d92695c1a51d5d320664081229a5303a40718e249a03161c4424cf390b655947494cc781d65782617cd830dca3602566c7cd0fb61a5434c8215058e0dd208ccf932be23e12001c1230232340400149218f5a21b2459ceb91d7e207475540038246000c08c8921116632040e18ded1c761c7c34986850d0619f47298e551cae433c2bc958b1c9e4f645664c198c3a5d62490c167037222ce349869700fe33ca2e6cc19024514ce0848ca28233000c09186930d2e3904b4792271dc6331c7608225006a012c01f8ed9090a1734ae48edd02323b1c9db8d2901da14cc45996751d06043c93b80910fd60d7c7618caf28c114ce07689212b923b74334853309721314b338e1e8233173476c804b007e1a6434b8c2f01ce387c048802f021e38342e6804b0d2e1a6401f8ed9185e039c70f8091005e043c74195c91dba331c7608d271d86071c0798ee3090a08ec91984891dae161c08c4c2f998e349c2e68ec3008e3b8c76c84851d82089401a8c2f1102230c7618ee3044a1a4cac589971e5d30beae48edd02a2573a2e6cee31db2121472f85cd1c3e039c6178d2b02aa055c765976d1db934ae6638ec11a4e3b0c0e38ee3044a00d49998d271d8603cc04c94e2985f17347718cc70e3e1c9c34987190d2a4edc3d787eb052630bc6168c328b9b397c2e681571a551736025803f1cbe3b642e680ed1d8e51ac15d891d1e4657ea48ecd270f9a1f6c1bd45cdacce3b8c6638ec1044a00d476c8485123a4acc4968883124212e4ae48e5f090a1a4c34a8edd0cd215e4299931d0b9924763498049123934aeae48edc9a533b2c771881d1a55331e7718d291d96489c34986992b923b7440e8d2b187e517c9e88c55198d34ae38f8719276e1ebc5f04d299b8a363c19c8ed10356397a682c23f246533ce67984469a033204a724cf38e4a1c6407f956c9337266c5e44cf180d6070a639cf8f09d23e1261bc4e30c5a33aa602c3411c6d2476ac58ed6912f230c44b47ab8d261a543d59300911f52b472f400382461c943ec8003180a3a8c63984eb1db203842fa95c91dba19a42418c370972223c76b84e90a56247497b81f0911f038434a924109c6223a61bc4eb1db202fc38f87250d26) (ReplayFast.packedGroup 6 0x1a5c389400f824e03940db81d70576070449f800f1e523a240728f2d0b0e048c76380d929de039406d8e4701b2000c2198e6704c606440558ea92c76138c9ae400f9c1a06dc09380db024603640078d2723ee3902007ce0d0576226c0eb81c1127e06dc091805b00be017406c8003097e47dc76e8ec3132e3b5c211858708b25a5c48a800f2c5512fe70681b7024603648fb8e8283831f343ec81c10b650d0600186930d1215ec1028e7f19fa1a746d942bb836e049c07280e70246036476c8f2b23ee38320ebc12703ae039c0918ed901ca5d7c79541d7836e03646928497036e049c07280db024603647208ec703ae140c3d6855883af0bb4091889b1a4e265c7718ed700963a0c24b80d9000610cc3e687d90d261a5476f85b70b1236c45598e0525ca08d461f816b25d106de09380e501b6039c091800308661c9438c8695036e0aec0eb8681127e19cc7418e411d8e3b5c76f889b1a4e1624263899709be346a0ebc0e70246075a15dc1d70f9a1f6434086731c820bb42db41d78d063b620dbc12701ce048c3e687d9036e16cc2d88641028219f476c41b7824e039406d8123000606dc15d84bf09ce0d04741867b17be075a273c0030d2a3b7472a8f2d0cf6226c6938bdf1d32131c68d44bf800610cc1cac7250e32137a1a0c65b01ca036c091805b00be000c34986950d0a39047638ed71136349c2118587132e116468d8db1121e10d449585c6857706dc09380e7000610cc392871909b63a5c7bf8f870b0e3e1c00181d7898e15dc68441b78cb6049c06d80e700be000c21987250e321a5434b893f0d6611c426d8e971ca63e1c7c7850b1f1616141a08eb718aa35b473b41278246387c0938e31036e075c71980e10576385a0ebc68103ad0aee0938e31036e0aec32d81231c3e017c341800308661c9438c82ed09b638dc70d87cd0fb21a5434b8e350b6216143598e390682387462a84bf1ad10d062c280030d2604246518ba9086a2dba15dc1231c3e000c21987250e3214c433d8e3509be38cc260857716d9075e49f81c1891657d20dbc1271c621a5434b81b71c6e075c49f81c108e1075e0938e31036e38dc29881231c3e1a5434b929f08d657d40e0c50b1c66038470b41b7824e38c40918e1f01b21f343ec8621036e34942d841b78f9a1f6c3e986950f8a4a7c21641279c36000c3e687d9089e108c0938e19020a070431085890b6e075c15d81b71c2e13bc45941b78b12000c211805b00be03649ae84e3036d0aee2c486210006108c3e687d90fb61f142fb88b3174e18945d241d78246387c3418589000610cc25f8b928383049c00184231c36048c70f805b086638dc15d8e3301da38941a081c10cb619dc25f8e350982161c0eb434182da38320e0c1230382387a15dce370246387c33d81bc824f386c0918e1f024e16242c38e371c6a19dc0918e1f02ce070606c81c0824f000c2118e1b024e38cc0708e1718aa387408482bb1c6e139c45942bb8246387c0b3805b01b2000c21b93311c69049e0918e1f02ce03640938e1701be3894602889b1c72385c22787cd0e3e1c943ec86930d2a188427785b70a3235346a786e30f5a3542093c1231c3e000c211844f1c3603643e687d90fb61f1462a8e1d021222cc27181271c6e16dc2fb800308661c9438c84df2ca6178471a85771acd049e0b383408247017c00180e301ba048c0938de51c2e226c6938e391c460bb471884230d860aec70d86d31c3a04241ca86ef08b25324af146ef85da38c42c085890b0e38dc71a867317090e5609380e30576386c02f8de501ba385c0918d271c46226c71c82ed1c621b0c1ca80030846012c06c8e190812161c71a84970c0d1b4e00182ed1c62108c62a965f1c3238dc2c484098da6260215dc0e3024e048c6f2889b1c72037470b8d271c460bb471886c3072a012c79182ba872b000c3498695007a2afc56b42bb824e038c09180dd1c2e349c7118de5113638e41768e310d86012c00187cd0fb21c9c3ed86930d2a3874204803b02be236471583b516c20e5471682bb06ba4d1c2d692e9046a1bba55fc69d1c41236609380e30246037470b8d271c46379444d8e3905da38c436180030d261a549e886ef9c421a745e7440981c6049c17bce1d03123862093c12301d603640938cc7187a02447ab948108123daa0d9d4d7115d049e34c81230d26517c06e80031136049c72c8e430d3a1bbc0d98e5505ee23641af95c11c91236672a8e4f0f9a1f643498e3d0b66161c5d442f781ba049c0d986ef1c9e000c091889b1cb21a64349945f1c861a7406c8e450d86236411d871f0e4e1eb417b830105420b54200886691b3395472c86930d2a392440e8df68367037409386ef1c9e000c091889b1cb21a64349945f1c861a7401c80d90d2a125c0d988d91c8a1b0c56c86068367125c0d9800301ba049c3778e4f0846048c44d8e590d321a4ca2f8e430d3a00e402f80d90d2a01340b28087045e39143618d590a2e242c8ab84b92b6a1554b258863122a395c0ea863508b1145e0e3805d2c5506ce06e81270dde048c34c869328be390c01c871f0e4a146455f964b0072049c34c81230d26517c06e8e430dde2afc02684e31c9e000c44d8e590d3a017c06c87db0f8a39540d98ad51c8a08bc1af80871c92057c28b8e3a95ab000c211869d2c86244445889052c42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x596cb2c82bb13ae18848e588171062234c4fc89cb13ca26ec2b081b70d1a201c0e389b7060e5bcc4cf83f52529075e3fb9752838f098c1dc83f5038e075a15dc17f284d098e0bb830d293507fe12587552b79075e40392950f7e26841828307128e26dcb3c86c713da26244ef41c7900e1f743e3803d0d8e0df44f692951342251c4108c4526f61b844f4834313bd06de3f389ec80af1884469805713f102be027804b0e561c8416a405780ae02bc0d9c9d50c6a271a057c051009a188440b85b70aca02764e3863313b1015e02881bf009e012c02686210a221e048f484af094a58c49a9871b05aa0b5c1f88057102e16dc96d93ad13b2189c4ee853d249a27ac4f794fb13c1015e4ea863113b1014e4fc89d70c62274a020c1770a524f1c18187450dfa5692003c047008642ac8499005013a001c0208fb700ae02bc3a4874f245e014c84890af01de425c1308a15141a071c34e90ad099e429a077c0f3193102be04e90ab015e1d140eb80ef215a011c8498057013a02bc3a2922f212201047db84c3140629c4130869d212e1e8485740ef808e424c02b809d015e1d14917909100823edc855848b0f4a1e7cba39097215e429c130869d141902be0219005215602bc85680f5036d02be05790af038e03ba057c0af00ae01047db8007013a010c8028047212608cc35486ab214e42442618a0304c2425c07982fc81df015c0208fb7142a02b453d40af80ae01047db8047212642ac9178053212242bc0e38add14f61a7415f9747214d015e0208fb7013a011c84990ab0eae1d2c3a88053215e015c24582bf215a071c53d4057813a1d443a58757008640148559747214e015c85680f50365015e8558047212602743a5875100a642bc3ab80411f6e071c2618a7a8083001c04e8043200a011c84990ab1a8e13fc85680410eae0a2c3a587512122014c85781c703fe2b72029c233091e1b543814041808658f48024007808640140038fb701de0102003c00704be0aec0219005008e424c16390a5056e425c13090912b0a0ce4205909c8083001c12f80430f964012003c2bb013a010c80280071f6e03bc048828d04c602e2003c0472126082c10988d30086401416390a5056e425c14d90ab000e014c02b8041081e102c847909d01e205b41618087240e122c15f90af215a02bc0e382ea8587011c02489ad0d9626aa15fc48b091242b426190a68577011c8498043200a0b1c85282b7212e101c8514263808e424c10988d3013a01243ab8a1d0d9628420ffc69d03af429c2449746813b010c802809d01e2423c0799097008e424c0eb8359082e42720ebc043200a0274078908f01e6425c20790a4813b010c8028047212642ac74f8e9d03ae02742868c7a838f071c3c49096813b034c01380250136027436b8cd708d5075e0219005008e424c8558e9f1d3a0b0c16482bf01a1071e3c280472126010c80282b7045e26920dbc48b036713fc2aa412780fa02046b591f8818351140bb9656815702040429365025a05dcb7a4013906220dc1f5400f8026003c09181bd1d05016e2f78d16801f048c0098e83001e000c21987250e321a1474b80e11c7a135cb3340138026016c34281bd0025017e6be96c680b7004c00780d9000610cc39287d90e32135ca1f9469054217d468b4013801e048c3ec87db0d261a6409380ab0246049c751810900b6003c06c87d90fb6004c00f8023024247e402f8ec703ae030424c8d0505be048c007805b024e3a8c08480130fb21f6c09080d9004647e402f8ec701be39040eb8ec1003e03040d98ec3038e0bb476b825f00ba3b2c0ff94d7118622bc45594612c360c7c67d40c18246000c21982f3018106ce24c823324662b32060c7d90e4a17d4349861d0c1635d202fc0231d4602d40db401382463a8c007803901b21a4c34c805f1c82037c0478ec728be226c76080c10026014449f848b0c0e0702060c6990d26517c001843311360bcc75180390e3e1a5c0278f19005e509c5af83cd02ea3b445db828109a659fa009c00302463b5c2118ee300a6017401b8ec3132e071c0098871122e22f4b2180c10401049e0078123000610cc34986950d32049c76c81b30ff2017c02780511c82037c763945f11360bcc4cb8ad88367048c007811104c6390406f81b31d8d098e0018123024e3b640888e5f0afa1f6402d87cd0e4a0bb4b2f8ed71dbe17bc2db85890c16359a0d9ce5f2ede06ac7684127824603640d9405b8246036402d81271db206ce07080ed1c823b1c67f891c824f003c06c805b1eee0a84091800308661f6c34987c5024e044472f857d1b2206ac768828705e631e41a795ab194d049e09186950ff2017c038804f00a22bcc720899701be1eac763405b801e048c02d805d01b2000c21986930d323a8c08481270366017c72080df1d8e517c44d8ec105e6098c15087ad05f60c0c14d822f1d8604dc46084fc84c71a4c5ea41b3824e048c751800f01b2000c21987250fb2008c8fc82a10bea098c15d81b32c0e0bca15dc0031dba07042bb893f1ade161c76b42638246008c06c91f903af0a1c0dbc1991da106ce3498dd10bfe17846f486731dbd049e091800f0fb21f6c349869901573b6407080ed1c823b1c048805f2c7a517c090825f0156048c7608d271d86071c02e80d9063e06cca3040ababb2383202fc0390d32) (ReplayFast.packedGroup 6 0x200403a8073007a00fc03b8079142614341908a0b0d76533437086f513fa283c1c0882112fa014ca9c43218a1a0ffc509832100ae07fc4f687e300ea01cc00a807700f2014c1a486030b86283c10989ff140e1a5498d825511720342286c3ff14260c840ff87490c322802285d4a5141d0ffe9928057108645d40ff432193da07fc02b803d007e28149928aa708a21b843768c7d153d07fe28685610a6214341ff85610b4e15d40eb850b03fe2814505832114020ffc5098a050ac2140c50385f910ca4db2190c05700ea01cc03b807900a60c82285c56103ae14341ff85a70aea142c1c0807700ea0e4401d807914b627fc52b932514ba1c24376812520d9142e02b85730a162a7a2bac1d700ae00e401e8a4713fa28e412593250eae0a4c0ff8a4b05ae15d451b45a78ac2075c1ff850d04c60f841f289ff140a28042d38a0a8aeb0fd4a7d456180ae210c1ff8a19264a219a1ffc9f30a1a15d4298807700ea0ffc18f839103b200ec01c803d070241440d48fd687ff0ffc298caa914fa140c3028ac68a071d4c01c803f0ac10ffe1ff82631472140c2eb8a368a07015c400807500e601dc03c83f500a6212c4cf88ed278205cc8ee817514810ffe3f28057100201d4039807700f20ffc51c83e114a60fd4029830d10961b1c4d0837d128e20849bd853087ff17842fb83ff146e509c28186111535140e3a9825f007e25143028a4087ff0f843f28057100201d40398039007e01dc03c8053061a140c363946706fa297441195a710ca25f452a8a9b237e0ffa2fbca3d07c2295a2f0c25f2e6e142c2d3c30d0d8e0df402b83f50b4d140e01c803f040a136433c85028b4f01dc03a807300f2014c3f280571002212cb5989a1128e2084411937b0dc20814a52933515d115d60eb850d00ae01d4039807700f22b8453788010aea291c13183b907c2296c029830d07ea1b1c425837d133e45144d3457583ae2b8454f807500ee0c7c1c0839104be01cc01d8039007a00fc03b81251f4e4144130905719ba13622b0c4a909bd14c637094a514e9143630d89ca85931f9402b88010591142e3f28057100201dc03a807300f2014c16183f5109626844a382c990424dec37082c88a0700ec01f85770af241fa27fd1d310760f2c51b44e7948e1bb452542bb86fa0aea267c04526cd12fea1383152396084c40a91cc87ff18b48c243e98702549a1e6c72f0e721ccc9948ada868343a4194910080af01d4039807700f2015c4fc40698702333a02bc06900ae005c00a817c80af015c4f642eb88a6493a02bc06900ae272c4318205153601d403c85dd10be4c943f3803b007a00fc03b840105d60f343a4860f14ca2864578882f0d1a200c1f4830d299a1b1c572870506fa1b9439e93a910460d0484043e994ca28641de807500ee0fa21e6c205153601d403c85dd007a00fc03b83cd14ca28645788a81077a200cba88ae50e8a53341f4c39107d2293c1c0917e85d7100446994a5037e084c17587a90f710f363078a9a872f0fb413142eb880201cc00a94a504261ea4aee405780d2272c03a8073007200fc03b807905d629744698401102207a42ee8a9b040a0e5c0eb8af50c2629e402b874f037e4ca490487c909b64aec9104397905e1f9c01d803f00ee01e43848adb294a1a2c57488030dca4bf484091a7068343948ce897f0aea0e5c4b942eb93965e444e5801b00ee01e430782eb0e0e1c240eb905d0bf22b2a175c9cb05d6183c4b4807500f2196c2ee85c106821bb487280391ffa00ec0c890808683196c4198073007200f401f8079294a0d0439787350e6e1aec5378a0b15ca0a84a5c855909b10d062e08039007a0d040eb8ad726d61ba43ad824b0eaa45643c6434180ee01e45788ae51006553c02b852715010bae4e5894706820baa1a1ca5b03ae29921a0c8030dd24bf2175c5c10fce183c17586e10dda529456b81d715e10bae20088d313e2209c1be89e500ee01e4a5281bf04261c241b881d70b4e2b02164d4a515450b0e1be8381147a0aee18686c680d301a44fb41ff87c607fa0e3c03d007e1cbc35f93f880d3509c1ff81c705762aa41ff88d3102235cc55188030bae0ee418a807500d2005c00a801b007e01dc1ba837b06fa0e440fe8c972a12281455687410fc620eca0e8993154e251c9bd8821153e1b849f5972a8577204418a942711a60ffc03a80730076005400d803d00ee01e40e38375072205dca8482bb0c96192431f85e91ef6034423485d923ee4ee49c787a906820afeb008edc8577509c00b801502fd071e03a8017002a5054a25817e836f1a2c4ae88c7269d015e01e803f0e9e1c1c35d405380ae021c31088d32cb2596c02989f910560afc3c084af139606dc8ec814713a618ac404855f13b6071c4df82c313be10d415d94a505921b844db92e3061a1b1c98889ed06fa26142de88248577277c4e9801b007e188423689e50a1e14f44f4870305750b2634581b7102a529410986e125c6250c4438305060e0dec1fd89ba8587075c30c89f2857f27144e5863513a6188415f89f3247a05f431a89d30aca18842f78725102e32fc2eb42bf8c5a276c31a89d32a5e18644df426d902e05dc186826c85771b8c8cf85892151071e01c803f22d1014e0298057010e275c4e5860313e5014e31088d300ae021c4eb805313f218cc4e28057010e)) (q (ReplayFast.packedGroup 6 0x327a161c56100ee01d41c8801900ae0854281807310be0c04408834903ae00e400b803d028e0dc41bb83f110b60c143ee85ef0be21cac0b98293073623bc4a382c3145628a42368a3085870d240eb82c3153611b4523952915b511b63f284db0c2627c43068a9685872b84526887d142d006e1a4807500f2177430380690ac2217c0398039007e006c2ac84d90585006e02b807300ee158442f8301107e0d9430383490072005400d803d00f21df406783e705261cac6f9855b0a261454326846c86cb181c2b0834903ae015c03a80730072005400d803d00ee01e43bb885f107e20f4180939b0bba01a41b28469019e19ec1f382931be60b0a33dc561069201cc03c85030c9612bc2ad851486cb0d2403a80790bba01a42b0807703ae217c3848e0f27361ddc0398039007e119c2ac84d905864fbc1b293c28587158442f89ed0cf606dcaa88a3d154e0b0cb4e467b836e015caa88a268c2727c4535460780ee01d41c88561107a015c03a801900ee204418a83fd06ea0dcc946821523b6589ca6245f7862a0dea2f0c03b00724cba2b0c561036e0d2456981b500ea01cc0e18057146a00ec01c8a1b26320b642e1d03f0b4f06a47e24561836e158452883e504c515860db831f06922b4c0da807500e6070c01d803900ee2bf41c883812ed513fe0bb951889b71bb43728ae887ff06dc4fb4349836e21840f48aae86871dcc29e863d2a6506de2d381d7036e0d242f0880107fe268c4cf89a7266e23b443d83f706862b6c27f85c314ba1584131824714260ee426d44ff8686178402b807300ee06dc18085a7069200f493f8a131db6184c52543438bc2015c0398077036e0c042d381d7069213fc01e96cd0bee0d0c93f8a0b1db6184c52345f786921784b6683f710020ffc4d3887b133e23b44d193370b4e075c0db9529148e158413185f71415178603b81b700f2169c0eb870900ae01cc180834900762f8457083f705c2178457686950c0e4d0c17f8809157650345498633158e140c1368aa914fa155452681250a3e417a303c5a703ae2b8402b807300ee06dc1808349007a268c99b860714c249fc50b96ab149a184e1f082628c0f06dc5f083490b4e268c4d3887b133e23b499b83f72c6e29342b08263142e17de1dc90668bc31cc41fb876b258649bc94a45c3900206dc1a48a5d149615d61e2826a89430b841a443a3807a00fc99486bd0e5e5b4215dc4c522d509ae1838cee836f12841a484ff036e0e8c400826b149e098c1dc82bb133909ae1a483f709420e8c4009343134e21ec4cf88ed036e097c02b931905b213fc01d803903ae09ac523826307c20ee41a1841d03464f040c48fa484d712841ea834907ee12841d188012686268c39e824305b2269c43d9337083a068c13543a3836e0d2425083f7048613fc1d193431346267c4d3933711da21ec57d81d715c2293413183e10772298426dd6c327810e8e27f8afb100e1d1c0eb8831036e0d241fb84a10486097c3b58057002a00645708aed149a1cf434a876f04c60f841dc8a6104ba462473741b78942097c02b931906920b641fb82430ed613fc415803d079e3b6c26d880715f620c40eb874715c22bb439e887d03b21a543b781b714c244d489b849d07461cb226dc34909423b6c27f934313464cdcb558afb03ae2b82250c34909fe15d42e1874704c6128426d895f2b7a0b5c1278a61146e20041fb83812686269c43d83d10831136e2ba84ff0692170c13189fd142e20049a189a1128e47144328205140912862ba834904c612844fe8a17060e20041e28cee894313fc1a485750b861d1cade872312be0b5c01c803d2abe0a841fc826303ae1dac02b803f0bc2291c52688012686268c4d088d5125251cc05f88650f521eb426d8a392e82128424f8a41147624c428a8a3d089e18843238205249e28fa2f0c2d706920fe43b583072a360eecb1b838119de23c43ff880711aa2bb492c81fd0f524c5a2e1ca1915f6257c3a582d72b7a098c1278a4f0d9229922bac5750b4f13fc4f94575877201d403c85a70aea0f8c43285dd00d2170c52186111479170e1a4830719de20045e48611155101a603b8075072200ec01f8a61146e01a452b4575942e0d241fb85a713fa0ee440083812686269c43d85748b4f0ee41a4876b00ae0f941f0932d13fe091c747830d0d8e0df42bac41b036a2194504456180ae01cc03b83e50602257a298c03d007e3082286c757007200f401f955f09bd142e02b8073007200f403b8757049e0c0414944519012114227fc61d13951146315884687ff4d0c1a4c05713650c8650c81d714150b9e3ae878c859309541fd94e683ff1d7493d405780ae0d244f683ff1326251c16182c880af0d2402b81ff13da1f8c03a8073007200fc03b807900a60ffc2e1898d237e25848c282e70dc252945748a8f2b4e186453a42e780ae07fc4f6880107fe264c4a3899526220d243f1832127ae0b9a1ffc1ff06421d044f687e310760ee42eb826309fd0d26190805703fe27b43f188011072210c03a807300ee01e49d58993131a251c8df805312c24b2ca10918507e20fd41a486e110420e0422888670e8a0ffa228ca5b15ae12fc54643ff807a00fc9bc94cd14910d2601e803f294a2ba456b87450d750c860ff89ed00ae0ffc19084510dc21ba4285432187fe015c0ff89ed0fc6) (q (ReplayFast.packedGroup 6 0xe21ebc3d71b3d03be15b80ee897f0fec25f44fd843213f23fec64b19391fe606d97708fdb0c649c547cb82ee4f2a3dfc17727710d2e0bb834a86a305dc1a8434d82ee0d323dcc1770ff9001e02280068f57192492f47a58792419a3d0c1772705076e11081da8f3f1c84b914791894a41823c6c7492df91e2e38e8dde8edb1f948cb42b38ee60aca39fd5eb24311cf63af9742840b0814ba447138e36554a384c7e925051c0e39b95228deb1f9482946ef906a5aea369c8012d611b2e40096b28d9300dc9c946c7999a000a362c1772a591b0e0bb950c8d13005424d823d25e519ee214968e8c27181c216c6d50859181e0bb962c8bf709f4b2345e1a3b6238a2b0c7730a6e1d24254883523b25a6c26b8433000653a404a851324ba562cb5480b5271114c643b88ed060e53dc38683988a1b10043bf93fe8a170f8c9c4450386f60dcc08d96d489e70f842eb44e78ea6486a26dc01502f61c8425794988943005465692c6893f277430889ce88db01b4028804d00e21f043e3971c88ab1f043e385b2883f0f849c4441982b6056441143db87b627721ffc06d19e10f6e2ff89d8879b0144025912b202213a489343a98cd244aa1d1d3b12ace12a4a97939f25ba122c246921f09b21a1c3ab9016872f14d49a585111b7652ea1b2c01504b2531a1a7c3ed07de0ea41a4c177069d0cc61988205179216ec5d74331972e2e4c2df8b9e8643058cb13947a860b005492192a4853f13e406a80d10ab2154c04d877529c10a762718c3719d618945e0428f802a59ca062c2612c5e002c0ee400d912a241c062800d08a9098e21184750875075e11b87df0662522c35787092c9e1dbc62e41c78062039c44041b78062036c43a418780fe01f438340cd900a1d7c22986e90d8a246427840c186e250141ba40a3972a18745df40798c6a2e9203bc4970bf501d60b580c080e702648ff40578e6e090c16d8268807f009c0c3403d81263504a34403b82a204e201cc257019a028a00dc37512f20dda00cc015009a4c2a00bc64508d1005602b89b3002e00544dd40178032005c01c803f278e0fcc4ef8019061a1b1c1be801b07fe0f0499d899910f6106c4318076807327a401c801904c60ee400d8177079a00ec00a803f13fe297453093c72c6a296c4a4899480730b841f9801b0782091c00c8177079a00e499d883b0f6a1fb4ba688f112b62a9c54f8761074500ee12f8017802a006400b8396807300644c6899923ce21ec1cc8419060a0df43634015836e27dc00c8177007600f48f283df003601e40e3828f07fa204402b9319077220a40398015019e0a74ab2803903ae26cc4d789ed13d2271412187e32c6a1d84a0389952926066c2728e650e2900e600c807300ea05dc01d803d23ca06e4147805707be4c6401c85c2853b01e400b886c80f30a3c4318078851f00640bb803b007a47941ef805713660b644d741d7807600e47ce819b200101e600c807300ea05dc01d803d23ca06e402b83df263200e42e18077836a276a00cc01713e6075c00c8017036e01dcbcd8a6880ef01e437081d70a620a3c03b8a1314161bb450b407780f21b84298805703ae01dc5178a2b0dda28c203bc0790dc214c44db807707b6277a03bc28f00f21b84298805700e601dc0eb8301136e005c01e8adb26460fbc3c8407983ae005c0db80792f362a9a03cc07903ae26dc00b81b701a65e6c556428f80ae01cc03b81d70602005c285828e81a73524a53407980ae075c00c8321136e005c5198a2f144a288c3f7875f2aae27ec28583eb0a1900661908057003228940eb8a910ec2005c54a873f136e06dca5382e1132a256c3c78527151607a4543401980ae26cc1a4801713e6147c39a807300f2075c19084b90aaa26dc01d803d007e20a43f780191076034c2639141065241f2069c03b007200f47d883291fb1006628f87350eda127c039807903ae0c8425c855507fe005402b80d3136e006403b8995131a246c4ad878f0f161b8414f84f31ca2113cb6b86d9053a0854809429f8a3e1cd401d803d054a0a7c15196d71e1e3da473a8ef506b20c9c7a0432187fe0d242508017064227ca1a4c1d713d10c864db805703ae1df400b832117c228bc1c0951b14ba21b4322929c864326dc1e987ef00ae075c00b94a7132626644a3887b064228c41c08c45083228b443683f12ae50c864db94a7133221ec4c691e700ee01d41c883d300ae01cc0eb8301007600e4b1b832120ae3f6c0cd841e864326dc0eb801707022984161c81107fa5594436428f87d6257a0ebc1b703ae27da132c81107fa4c4a0ebc01b10c60b0c30789ca803727cc00bc0170ac2075c41c805700ea01cc01c803d00ee01e442f82630e120c041c8828f0036285c19089fb13fa284c1c082e10dda455200dc1d70ac2217c00b8263007a015c039807706024c8c00d8ae10f22293200dc01700ee158403c81d710be1c2402b80730602098c991801b00ea0e4473484e6803700e401e91391fc609948b14017869201d4039801b07ca070c00b82c300ae4c6401d81b50c22289c50283f305b251bc0b98cb885872a6c5684017869201d4039801b0386015c1f2931907c200e400b8015144229644ff81b505b217847e28185015a140c5294069833606247dd401b86ca181c1dc8561069201d403c883f0bba01a400d82c326b6) (ReplayFast.packedGroup 6 0x33d2237c48d08dd0a2613a82888faf2aa420b87d6951f1a0c33f8aa715351b5e4198e0f0db22a3c36b4ae98eae1372572c19f03463ed2553caa9154d2b86186834895bb0c441a44adb8e2e0a4a549cc0107d5169e54a954d1526102c2d34ad79faa06a48274ad583523f52569cad30816105c88e4ad3a2ce103487e439f848a0e7a54fc19f153d2b464a2851295470ff4a17428b85c60b845f64277851609da52ac71b1aad18e63c297550dda330a1a0ca5517910ca68a990c50c72405209fc2e1027d0c8e1a0903d20820c8c8214325864a0ca48398327227d2a7e5518a9e864b0ca4192832320a92b367008e0b1bf10ca689e9069065245f2565c033006e00c47d64a97ad0a073454b48c18cfe2302563c785191e148c6454ac1a95e5c0255fc6ed18691fae3c286950dfe4eda179c2f30fd62c4255dc0990a292ace5598bd30dd22f3a559c6ed2a8924ae61d91b28f871c743e140c190220302090c12112552abe469946a955b2d0c1c08bbc95530b84591851f16412a46548917d082a453a1c3c2e1070d2a9e858900b0c7243f2552d0f9220e10448884a95952a4122551c417081e419254fd05b081a415a54dd049032642e21d0c83310aa0e843ef4a978d321f7a54ad03f0f12413a549d0f10f124432548c413082e4572547c42b08d11a7601a869d0902575a546c8b103bd2a060228a809517013c117808686830d04192832721d52a1e38e825304964fa2540c043200529f6112821f226529d623e843a9467012c51940db94ea402c06d8fc494f729ec5408a7c8a4f149c2918b6a9503039c0708f9a94fb3f3c06d900e94f7038c07580dd1f3d29e63358cbc847708d411d83488533124414c4a7581c603747ce4a718e661f8c6034a6f85c60b845f8429981f60a62530c15314c129ae3839165010d29a60288489010d2996336866b235d039606f80e51f35238e02288e294c3055c0a5908c94bb05340ad902a8533596414c4a5b8d321c643ed93e9069129663a49766913320cc41a86528dcf216c43441f18b0213a40f888990dcd06567e8819521750cde0bb83370fbd295e3d482b52851275e18a89d694ab2f8429385231a05294e40985b280170a8c0054a51836a2d12527d3c523ad29361718bee949705dc34a8815291929261258a478d261d44396433382ee0cca521c23504f60c0a520c7250e3e144a51fc023019d28f627481f11132115a51dc47d18c614aa147c0f5009605c41474a39839248fc02784950d6248bc13789312ca128dea75955a827f0fcc1dd813e946b05d45b14a3381e6021a518d72716b9289e2588a27179928be25287790a2528b6026804f06e128ae0278233010d209e32d88268a7f069c0d0904c8a7314fc29c808694531c6c38b804b00a21462513d6691769189e7f8907703364452258c62709622f02313c62b0c4e2e92512d5b10c5a18ac5c04827904e189c5c14a238ee6561a510c6e110025dfa50ec4b5005d0e7612383f907390e6618383bb073127b625989ec94371f9c98444bd8eba091417183f5077a21245038e6f12ca12f225fc77b04aa0fec1099427097e498404c82d49433020c9e64a17847208fc1a440cb81960bbcb984a159b6e2bba509c3f524d2473ca154a11849a485a507d48726721e5436f4a0d8bea045409748a789a2111227bc09509ed14c601880e525650f1e1e3853089b70954a1383fb015e136a403c801100e2f6a2e6c30d0695002e10d88a71126030c004800b0b99282e1fc943294131dac5984a07848a1d74171917b2df528165fb8a03ab160e5a4f2d34928d65a6a37ac1d30de91e5e0f48ba08df72f241698b968c47091c1e0876105c21ccc8bc88f1132a5d342bfc7b5127108b61168cb68963188c5d9420d841a1bec2bf413f883a4c544c14015902a1de46db929108ce50341088233002a1f544ce84b1275e146424c80f5013631ec3cb874f027d0056a0692910466084423388150ef236dc4f285ad2e6a05140b28945002a1462500c82d2ec110c6253843093ff02ec05e8023282127f6049817c93f752b41a447f18fe247d24fbc99124f249d24f9c853150918de08492f7114618dcb084015802a4ba24f8c01525f527b600a8c5e887b005421e49e9802a47824f2c0152879277e00a93f08883005422049dd802a3c824edc0151eb11ede00a87b693af00549ac4465802a11924e9c0152dc5272e00a91f2938b005455249bf802a4bba4ddc0152a7d0c4600a8310936f0054a6549b3802a47c24d7c0152b4526b600a955893570054aa149a5802a51b24cec01526c1262600a936292f300549404971802a4bca4afc0152371257600a9244929300548dd4945802a4a624a1c015251124c600a92849257005493b491d802a46da48cc015242923fe00a9206805f00540174087802a021a471c1511a010aee47184c70575238e7f084c11fbd23661d283ea918f25c493c9732918347aca4a48b38efe1ddc10a444d802a125c9694137829e04da0f7c08509a259140f6844c815702ac0408085025a4d9401581ef0891226e1fb88fe85570fcc15540c58442031244ac81517c5221e3ae94bc90fb20b4863427f8e9609fa3c8c7730f211e2e394878a86cb027c1b24839906e4efa195c7ef065520a64298cf2904f210c61b48258e42315a365c7e50d9504a607a81288dcf11d437340398962)))) (q (q (ReplayFast.packedGroup 6 0x2e7c3af87e32aad1b5e01f85d315261e1435b83030d06210c65c86b583d21abe1718b088b87053c00545a7833606747ee40b9812602e2255d5c904f510be26c802709564812199c333034a2f3a199cb45033206b47dc42ad834a068c7f642898b86068c0cf8fa480d32d74034818b1f4909ee38c872509ad09ce20590f283cb32e43c48aa8839b0c341a64097ab0a4e841b9403f8ba619d404b81e5155e174c33a867f0d6e3fac0f28097016200fc4198785055a073424d8a57281623ac406877704e60a2409e827b088212a41268a4685131ab4357949f176909ee419970e839b174c33f81e5055a1d5c01f81cd02e2176422d8493119a06020e6c785007e025c0f286b70ba619d4156833310b209cc42a88610cfe3fac13d87b9039909ce3ab827324a64a840c084a90ddd07363ab88332a0e04f40e6949f176a2f5c5f8975a84f707943ab85d30cfe0a24156833310b2025c41987850d2609ecb45827309aa31f2144c6d90dae4e7c3e1427b83ca174c33a8833012e0ab4199885904f61f2435b803f10aa58fc2178a47049a0a22217c83310b209ec3e48855293e079c14443338ba619d404b86b7007e531440888d308b62e92156c5d303ca4cfc155c861108607a45d0860b172909eeac784cd1ebd04863ed87d9024107363ab8277039a4ecc49841cd83ee073413b802d00520ab43ef41e583ca05ac2ec849b0ba6218433a803f108609ec0f488d308b62c945cc8b5713920aac5d0427ba7ca51120f2c0970f0a23040f285d30cea2a4c13d41e58f0a1adc549809710660ccc24d8a57281623ac3bb81e486672a4c04b83330db25244b3543338ba60ccc341803f10861f5c57843338666025c549869310661d4442c901e8667174c43086751526025ca3492cf1a2d09eeb33877d179907963a8901e812f00fc2e98843012e05ac2ec939d02d6176424d8683288a4f943eb8afc812f00fc2e9868315dd00fe3c2803f0d2a295c01f86950d26210c04b86831fd61f5c060c9af1dc5025e3c2803f054221b201fc5d30cea218454980972c4a00fc13c828d28d20794b1f80c083cb216442a88d902ee2fba060c0972c4a00fc2e986b70cea5314060924b1022234c8fe83df13f903062e98675298a1adc060403f8ba63fac04b86750cfe1e1401f875715d24aac26c849303ca2a3c13d8a57101a531415a882484f7174c33a867f012e3fac01f84d90926079413d8ae9094e1124a5d886127ca0ccca6c41e589b22ba425384490eae534c41982930d6a079cb4a8930807f174c35b809710c219d43c281e50936295ca0594c5074a00fc9e388d8807f00fc222428991a656ca0f2c5d30cea1e140f288d3151d07962e986b7012e19d4341867f108658fc2178083273a079414485a70bde1f1ca6c87d715ca2b5454a45a783020f7c1d283910183234c06042898ba6025c33a81e52c7e1adc430883305122fb442888591a2e17bc3ee837a885f025c2e988610cea17640b881e5085e016c3ee87cf069223641f5885d049e2b6a217c17103ca174c341867f10660a2442c85a683cb025c0f285d30d6e218433a88430e361cac52a842f143a2b7425786d70fae2b9256ed59f03020f7c0fb4a1d90c21cac38d86831086345c25786d70fae2b5a35bc085143910be390871b27ca1adc199c8d90f8221720f2c5d3012e19d424993ad088a56442f791b0812f174c43086750d0620cc3c281e505020ccc24d968914ae176440691650eee05ac04b8add2546210c217433390660ccc40880748667174c43081e5012e0ccc146827905021a0c33f88331086301442c84d522b61b5c5ed4c058cea1a0c33f8843298a2f6e3eb8aa886670a3413c828710664f94a6c86bb07d61f2426a88592391025e0f285d31526218433a80b7012e0cca549c07f00f617620f2c5d310c2079433a81771525295e24d8707143b02042ec41e5902207923ebc1e9198107962e986750cfe20cc3c2807503ca1d5ca6994bb15d24aac26c885d094e124c22485d901021f5c3839471104a295c14947d790c219d434188430f0a1b5c9f296ed07d64fdc217c1e917b62c920f2c5d310c219d40f287210665079660285d310c207944c38d1683cb174c0f2842f0cea234a217c67510c21e145478a55066717cc68b41e58ba621841f5883304ea09ec14487d7066607949a9842f26be15b450e47d79066174c430807507d60ce43eb8332980b174c33a929c951f59eca1485d88faf174c33a86830cfe20cc421827b05124d7c25a80d7151e1f5c65c4bf1892610a4b414bef9066217439684a9174d00feb5e803e8b4f2a7c2d34add84f20a343968095050e129c03a8add07d52fb60e488b297c7103c20b8fe484e30a0c1384bdb85c232e25ebd21d24492d76034902e85ef0efc1ec8b66859f06d45ae42b9859e387c15c82f6979f068c0c78fbe955f2abc69a4a33847a28ca5e6d73b016d2f0e0d48fce954b068c7d845a78b4e3eaa548ca9115492ed605880b31b0d2e9e09e83a52e112e968fe89fc970b09cc142872c968b3f240cb90b495fb2bf40d181a51fe52bf67ea81ad222d2bee6c380b695e32bc40d2819f20f12bd627f945c95e3445c0d5904e95df2bc457781ab035a3e8a578c1a5033e068c7d44aef9f9206a48214aed8dda1ba46974aa99552067c0c7903a95532a540c990be8daf4e7436b4aa79066) (q (ReplayFast.packedGroup 6 0x44b433491309917053c8464c818f7204f263ec7750f6d2dce8cd866d22351cee3f485e5900253e441042b185621f1438c884110d1155e1e7934e89631d742ab85e485631bec43582b10962194c39d8331225d0ac643482b1190221aa158c2b110d5252665d8aee85630ac44a488690e8e33dc65d8b732dba2bba5b9c9410cae31f439d8b72961f0c1c1dd8b0e98af0efc5b442b1856221aa572cb5716be10d45a9484b87ea2d8a158c2b10ca612c40c081988e770cc48cc841518ae0ea2158c86919a205dc3e38ae519760ac40da884b0e76322c6b8484ba09606ac88942b18e8e320466881771062212c3e38ae50fc21f243e08331036a0ac2645c5bf0b76368a425cb59175e2e4c2b98b40856318ac4049113225e195c2f587730e5a183415883f1080e0fd41fb91cd21f60abc58f42b19096446c4d084030562251c87d841110453206b8c8c558ac2195a572c5f50be212bc32b47b18e821ec232fcae521f90ea632f83a8988f3154623454b8a9615140434a918cd22a42625cc4b0cd619b48c9424d849a00ba63eca25176618a45c84c79822215c2631cc63080e10148784c639bfe104487a4c5d882645421d4cc5d075244ba62fc835255d197e32e86610cbe44a262ec66b0cda46b20dbd2f7036d315e3d6917298ab197433091129897444c3349110988f44543359198986f1e6461b4c3f8e964a6a306cb790c1a2e7a61ec3f724924d0a61cc7490e56096c3e184df0a9647e2263c003098e130471945f7862a17dc1ba429f81ea0a7a2fbc17128ba343c48c85f6986f1e8c3964a0fac9a07245074c358006120423a8f849863012c028851098432eec3128b8a97af0fd41fb8b1e97971d245e54bc387e65d32505c3f507ee312a28ed1cf14150096012971485072ddc28e8b8a83cb0a0c0f28785139a0a845e143a18e62549a141c9cd106207943c2956317863084141828107ca0f8ca228c49101e1dfc5eb83a1244a2152610d4292cf61772166c2cd09b92f0e3809655259a1772166c4a705990af615882bd0e5911de8f187f8881311dc2044a3d88ee28f25d3cbc905a63432211c42308ea1162413c1092bc51fae08b9438895715948ef41e583ca1e1443682a110d606f434a86930dfe59544139677274612ac3f580bd156656fa413c1e50f0a21ac0de87cd0fb2216c92886950f0a1a4c37f8ab3018107960f28785074315944358bd728fe0e84b74478993b60dd20f2cc4903ca126c3c2968d28ca020403687070eee20cc40780752caa06f43c28bd710da20fc3c488552b3e54546104789812a407c46c9201099a1afa0f2cba7189220cc40780752caa06f43c28bd710da1e245e181e4853b0a74675882717212e9e24b87850bba59549d1816b143212940de878510d62f5c43688330efa203cb3b875311b22e9c42a4c21933a2fba281c7dd0a053026117927c905b20b49c844bd8e6a12f20dbc043036d01e63198078980f0fec6b94c0584323cba270c14b09c12aee07b8aba954720445514a5d82a62972453c491114d2fe610c8c3880ef19fc03b4305945a0c124e9c76122f121e63fb8878847b0fec4e94041847a01023dbc8350f6d2fbe5e7818091b3025446c4bed87ca58f2523c83107c6291a5edc5ff0c2a18446854bd7907a21b2523ca4703092f3e41b93f2979b3e6c0d48ffe978720c409e80931eee0f8c0c248d991b247e25d2ca9b16f6186c5d04b73a22a06ac8264aa5833e2a9230fcacd0c3e2b52576c3f707ea311a572d10b0822445256acaed15a90b9e935926f05cd0ab65728afd055a53a25aed66722b658f25a2cb451fee13047fd4b45898a131c8d14afd95fa063c0d18fc295fb42f40cb8fd2939303a406e901c833327240cc81a52179272688a818f21a9045657e89c9022a06648164afd939204548214ae995d242f40c9904c95d3063c0cf903895cb365c76f42ad9dc2063c75e41ad855a06b2552c1a31f5d215642a8aa51f7206a48164aa5832e064c7d14a95954a2f0c824478985122aa43c48a95154b067c5524a9585122aa43c48bc3152907960f285d495bb53d43c74adb8e621cdc5884ad7804a073c8da4ad59a7634ca55dcc9329b9028e0518aaf8c0a182c5d04aa995ca2b5a1e4cb0507922d4a072c733291e24e206dc0e501b52a6e30f861d16d92a3e990947294af1d5c90e818094ab2dcc5cb4a47854204f250ed0e1201213a486e49c9835604540c990b4928b12a49ea48d98eae09e4396406980d24cba460c09523f121763ad8761165d14be2978ec690ab067c0c781a31f41039607480e48243012ca7480910241214638b973e904b0f441ea8bf88017037c00545c381be170a0d6cfcf035a44422eac5d515351af61408ddc8d6b0b849fa45d5833e063c81b450f87660fb208ac19f034a063c819403f8d6a05ac2ea803f0d7a1df435a816b10664d9409681770056045408992032f0e143c392807510aa55223ebd59f268205fc4a28aba8d7b00fc32287850d7a21b22d3c5a7034a06b47e245a7aa2e43ca0d3c1a70b4e3e940d09058834f43cc7e281a7207d175624b867f0ba91af643085d2807f00fc2e986831fd61adc54986b502d6021c9ce849b092651f468a886110864d940bb88250fae0ccc1a286bc8daf5af48d846b58dae00fc2e98a931eee1e1435b83030d06210c35a8288904b07a45bf8b091742) (ReplayFast.packedGroup 6 0x100c3e089fd023a045c9be8374800b1d2c0c081bd04ea2bbc4fe8117012617aca3a8183191221a4324864b10a6215c2e98d1b1ab617244908c990f4e0a5c338800509722bc423482290a7e000c00786c91ea514fe13b86ba84eb0fac150875504ea20f443583c590a6215c553427587d60a840c085eb0bd251d40c1885f107a09d44fe809304f2007c61f8cb684eb060c0c085eb07d60a84606885f080620f42f49475037a18847d58bf3145a09d4a128c070c2a2bb213acc0d186e1e9c128827513d2536429f83c49ab7312c37d4cc7a0de067c88741a5834a331a6acc8170cad33d6098802b0f11327e41a8c9f176a32b21e2cc1d19ea301c30a861110120f12684d57d042932fe9638c5f245132de4f48656954b2a9482381a91f9914feb73853e9903571468446bb8d763202650c0fb258e3282645ccbf196e322c88446d198c61b44ba24d578d2a20d4257943a9a1704444fe41a195661bec3088b9c832b079401f418d9a1606540d0818d1f8135563b887730ca9354e40b83769aa3487c2354285850a03e444c901f128a2e120c4ce671d8e0624754428d851a22645da8945203d119e2338a528aeb2f945988b4b0aea2d8a6a7c989076d3536400952110452b5e56b82149a971d4c9554ac787022b1a6a4d06f032643426a2c24f27691f563e387d50f9e1f645424d438cd219b488442258456089489d4d41839e5142647c6d51a851a76112869c8f3301b44ce45058e8e20c43cc44cda6ca04c403d8504884f13342134c8d9fd206a48374c3b8346067c7cc47998f3213de07d84f6948b291473c4be397c63f6a333c667191e3232530c8372db5297652e8a60976b09e4146872c934b16bc02889a496bb136461d8b5d219d1be63e087c70b61078e26c893117690786028893b0912109453492410892110437c81e303c134ee30e860b198235e269bcaef19760cca493cd370c22249a69bcd850c0a371a69ad0b703264112699c7550ea65b72560c0932caa47e2530ca61158205448134d29903a4742693cd291a4e46bc24091a09a53120c6944d2fa1f6207487f4d199a32444a65fc15b197d342e8898d0b21a534a623e8485234d349e23f848723493476b458c0903a13436686915e802b1a5400a4d1b9a36410c0ab91129a37056c0a990749a33540c8694d0da2fe428481085c3228d342e0c58fee9a13562c2d94ad783922b5a644c3d11911340e880819f20c531b637486ed18d934069b28131288a53c2647c6650cc64442412c3bf10492b1e5638c8e992b46642c390a2958f196c5638c948cbb442c32e9108825751748f681690256246267fc51b075131063ba8c4099130efc1ec8c8899fb28b40174cfb8702200461e4cdf90020e0418383f52a5652ca1e2c3c519bd28b6037806d072228b2493c5ff1af1202e1fb887d2382249a175c80b05d533d630a86111a1131367e881a920950f1668c83c5189933c665d81310ada477a646d1950cde445260ec6110c2a3232603c6110c2a34622b1c5830b124282258c56309612c3e58786330c623542587cd530c6a36a249bc937082e102c85b81971f952b3656681a3031e3eea566d0b1032e3f1249bc9370346063c7de4937926e42ca500ca01033e063c8184a01a166064c8204991a1e2067c82b49519e6a41924a6d76b033e068c7d34937832e3f1a49accf121650ca6194914e92330dec1ba8d0f123124ce1fb8927248e25423b3c68d0ece2802470c1890659231e40a8c0690fb0fdc95b44f58ed2114c46382a309e91ef61e897808b1f1da42c74787929a31122c7c175094618cc2c7473daa3a1e3c052849d2eb91bae5668dfc8d6b0b8439a89d28c5f091c1f986b48b1f0efc49b87bd1839162e22986008a430efc47044f185c24aa4968424988a61d94405868d0ac618bc2518b0f126a24cc48d8953125213d4278873d1322162c2c787870a421bacb3a887d105a224c12480c2999f46448c78585213d2c3e3178b0e878b0f1428e462387e6188a1f4c7e907d132c618a91c8994f1ecc38a4c6b8eb20dea057c4b5096602bc017496f92ce25bc47688c910f61e923fac55f0fe92c3e0ba8c6a94e30b841fcc6e914e10e761fc97050739260e12a972c8feb1fd4587451d87f214744c14ca587c635da60ec3f52ba62132523d2551b71197e60e865e8c4f024c5238f76833b0674313453f8952585a0cec53f1fa606747d949ed9b7227b2154c8ed055132862fa871b906a1c6c39084a9203d30766679181082e45822e0c5c10aa11e26516878895ef19746534ac194ba29848254431973a2c245cd8b3f15ee2e62192ca2d06ea1e243ee843086470c8c33783248b832b0460e94a88a4f149c2e085bb1961149e65085bf19490a0e293828299e712449d64cf199e2103c20690c499e3432420b90cc836324640d84091812251ac107802e99d70b2cac9804f0f6d337624a8a2a99af0af42014ccf882a104c8a94c638e3a1c8c3d7427398c6443c1399100999b01fc47546718ce215dc2bc9070998f06ac8254cbf82a232fa656c0fb195a59fa65fc15d211132f601b803521d932de0ac814d213532b69da8378994f45cc33590fc89a7134c8fc4c9d8ea6505a53cca79193a43e264fc4a9095e1542524c7811491327633490fa993303eca344b7396e619a43359118992f05dca464c939ff219b47e84a6594ca))) (q (ReplayFast.packedGroup 6 0x595a192c38718c90c8e2d485a10f7d0bd6136818085731dcc32742af91320d02098c72b0e5204c42fa428d8e461ca438e8c78842b1ca411782af039e292c10a4283837a00141f2886910da1dc44298283106609e45da805f0b4a179c4f64283800a0f94434817710a621b43b8874b07be2a9c42a833b0dce5c1a098c7cf2cad04ae201836d2e6102ee41a9210800b001409580bb0d2a1c6434987db0e4e1c7c09883b5075e0a0cb238f771b8201fc03e87052bf10a0e05d87270fb6001409883af05421b9a098c0bb0e4e1f6c095800502620a8414083b710b604c405d812b05420a04963800308661c7c435865514b21af405e967f181e5dca140c00308665b746e0827a82630fbc434885b10da02ec09580050fb647242e5800308661f3439286950d32024c551829728ba4b84b2f8afa823b4b1c02f40bb817604740958131000a047466d80bb81760a0400283e3025620dc41e883f10ae214c42d809523f201eca2e8837062a227455140bb800a0a0408e812b07c620dc41e883f10d6127c05d82730f2253f41d3895f0b3e194a05dc83701764bd4141825b1aaa15941a04283a5ea23d46aa4281823a00143738cb084e719542558656844b214c09e41a595ae0dda08ec12b023a34cc0de8005034a089443588410f9257dc42b95750572591c1394225906e0f8cb6e875310d620f442b88530649069608e812b000a20dc3a3885f0502069407c96470f5a1e6c17a898309aa0a320d2c11d044a1d1c42087c9037a04ac00281a52aea3704139cac10df6312c53c840716e50696140811d044a217c3a38cbb271206f40958005106e0eb42828341051a1bec1398f7715825174b148c4b14f206941918a510822350c8834273837a1d1c65d80050256217c14693892b162104059927f04e61154625835b15220692140c225037a04ac64c94692caa1bec62583d11839089608e885f0256001408e83e3106e0eacb6e94fd0e8e0d041418654823b21b4140812b0126001437388690ee204747bb807b28ba0894551411d8e9648749dd811d01410ae641b8dc11932093c1bc4281850221b2146d2b509ae17ac32a427381264f74b06802d005257140508afa844b045ca0a864902fd04ae002822502561f6c393871f076e06f415c91ed284e0ff4139886b10d20a8496395710ca607049b284b72ee509ce6ae8a4482570a340de8273044a001418a886b10a621540958c14884f2d2c76d8b30851b57dc139c225000a09cc42f885b196109ce1128273044a00140de88690e8e215441e8427106e194c32b8341095e0a32213c7d5288d0d0632992ad0cad0a364af806d141908960de822505190a5e6358374851b06f44a48005106e0a3414b886b10a620fc41e8857064b04f40508a60852f0a3443640a1814217ac0bf428d8502217c14686552d362f6c37d428d800a0a043a385eb14c21dcc32b8283907a5baa140c00507de1d2c434877114c217ac02f422599760686ae68bc4822701eca0a8aa2802730ec5e640058026044c1f38005026306f426681148227004c1f38280802700140de8013044a044c1508c891d5e3b440da8a30822706848f6828d10621d54141811310d6216c42b8853012a04ac67a411385060a343aa88310342089442f8d550ca6195404a93650262020c03d802b022602dca7e84a5297214dc3c594590b3d0a3602f8225802600140de81a123da4d9409894452bb2020c0408149005215b4146869300060a84aef800f11ca23ac0fb803719123284b018f531eca3a347ae8f391c06161c1128d28851b06840988113004600a49b2807b01025764a2291ed106a004c00282830e3602dca7491dd191221b437388690ee230343248b8506623424686428380260a060028273837a0cca0d0c013000a06f408a401380260fac150883d051a5be4146827307d620f43aa82a1002600140de885505020a1c13c834110b6214c42b885f2cee2ed404a84f7052e1afc19281bd0baa1bec14184a7084e343cb5687ed145a299401796bf0341109e37d8b731972102c5004325802606f40028855012a4df4b2a95970b2a0c9480f43418eaa0a8443586551aaa291c28294fd187e0254b24901f095a01fc03e96550e7e1afc382881325220d04a7589ba86834a44233821113390a3613983eb107a0a84009865313e60a3214bcbb5012a109a146c01307d60a843aa8857037a001442a8095176a214c42d8273107a194414684ad00f65174b36878884e70fac41e82a1002600140de829710d651fc42988570c962a1442a8c9f051a1754059945d04e6280214bc3eb107a0a84009800510be0a5c54287cf0bea12bc6ac429787d6217c812883d0542004c00281bd10aa09e462f8cbf093e195c25a85e713d109d60ba8b6484e72b1c1a04005800a21ac42d8272800b00141f381810bd651d40de82750e8e210469b96dd1eee370403f945884eb1b9c434827390a632ec00283e7037a2bbc4fe8f77022e04748354005997606042f58183037a09d4577800510d621b4324864b10ae0a842e98b8504e6356c0d2894b07a2149a139c86b10b606f4a5f8d0f0df606d41394005830206f413a8aef13fa045c00f85eb0bd251d40c1800505424e246bb885f181a1f0414b82b1190214fc35d83bf07a2184464146bb8806331c338881f174514fe20181bd17e6252c663429790be) (q (ReplayFast.packedGroup 6 0x2b7c5758c2d02310ae63498695162230b455f8c32855f0cc4796840f1ed90a36349869519821a4c34a8d5e8087000c01b8f931cb2010c44242858e4a1f640de8dad1a2d0a0e2bb88e28503000c2bb857d1cf509ce001869314da2a6421a8ab0844b3b5c0cf8e72841709ec68b40bd854202f20dbc07100d6156a0c4c005013606dc08e8177106606220dbc273013604740028177031352b419081cc823b026c0028189023a082c0db830f10b60ec20dbc189023a082c002809b0ee220cc0db80f91fea04543a480952b0609f45c28285094e203c11d83110d3d06de08e88330312082c04d885f10a6216c17b81b70ba60cc48c5915f1a32102cb07917e8417001404d8225106605dc429885b027a1efc2f4820a844b024c4198177044a05f2139c83110d1096e5e482d3185d08ee00f806d0259047604d800502ee04720c4c09b066600140bb809b023a2bbc0c48e8106d9082e0c094552471062604d800502ee216c08eccd110d1026e0de809b0312047412d85cb0d261a5437f804d0182266c0da8ea30326223a08ec18901361c7c39387db000a0474150827327a2082c5f680f9295a08ec1a482f906b60d7c16a4273823a026c0c4825b0542000c219871f0e4a1f6c38c800510be52b413987af09ae285c66680bc84e7172cb03967f179609ca12dc09b0416062208ec1890136082c2e5811c841752b40d0418981360014105825b067606244ab81a08313001412d833b0136082c43682a10e3e1c9c0d095f717da0a0416892c703120e1c493425b800a026c10587cd2bee165a105c20b10be001412d833b01360a0c0d0976f02390a0e002825b06760ce404d87cd0e4e1f6c34a86990dce0a0c14b92df051a58f40d0428d800610cc3938719052609ecb33428381361b9c3e6871f0e4e1f6c34a869905060edcb2f82d1052d0a0e04d86e707da1f343ed86950d320474b2f92e1052d096e105809b0f9a001442f86e70b2d0856038806f11d5082e04d800308661c9438c80050416085419d87ad09ae1af40d0421581363834105c09b000610cc38f87250d261c6434a800510d20a84105833b03420854bb984d72c9e01fc05e421585024b1c3e687250fb21c6434a86972cfe03ec29b8d5123f2193c00e85b327ba05c44f8420b800a026c43483e10e3e082cbb987cd0fb21f6c349859706ee100c16392b1046629044758657093616ca105c09b000a21a415083e12c0e1f34002859703aa000c21987cd0fb21f6c349862107e2100c9788377041607f4917825b0382195c329878d258e23d40b9821505e5096e00180050866296c3498621092e05ac04380fb05e6063c10ac2cf036a1a4c34a8bc92842268c4cf895311da4f0461596a71621026e0de809a82632bb462883f319c50326a0b86b9088d026e141809b10624baa04dc283000a032412d804b2c7a026c098885310b608540bb83ed0a1e0c3c4c4413181360a0c12d963d0192001443483e1107e215419d8335068a0014435963d10aa04c4a5688d6826352b415c409b800a026c42980c90506096cb1e885b0262085642f82148263012c1f683130a1d026e141825b2c7a0324002817710d221ac41f88550096194c32b82af095e026c0988c7d28ed096e0648283000a05dc14682c1061e0f8419185910b3e1b9c434831b0766214c12d8989068201c4037806b00da07e442a42c1800a0c3414183ed0582217c42d80c9000a0a344298857107e05dc2c886fb042a32b404a91f900f6595c17a421582ee215419d96570e020852160c00505060a341f6883f10d60b0406482c506f50bd617a85d486f705dc24f86551aaa0dec04a859f08c20c42162c56505890dee32a8d550f224bd2160c28307da20fc14680c9000a215419d8335068a52b4002886b11ae0ae60bb840304da205c6a98a1f0caa48ec02782c113bd0a360648283000a0ae41f086e710d2214c1f083b3061e21a47f3828d1a8a01ac189c95f00bd0a360bb885506760a34b2b42f58cda19a459590ba858b477c47a42b985060fb441f80c9000a05dc15c885710a6216c42f82c50676595c03d870111820852162c28307da0ae442d885310ae20fc064800502ee215465692f5012a314c8fc894500d601ec26b872d2cda0b143288dd70a260c444c587df0ade00a4a0c825c858b4094675831104ba073c1bd42b985060fb441f80c9000a21ac3298657095e1dcc2b085f525ea15b442a833b025a01b463e8403051b12dc10ac93715990326002821507c20bd40644215819221a40dbc64900bd0326141800502ee0324b2f94e90132174c1d3821507c220fcbc18025078a21ac157825d058a3eac78f8331036d0856141800502ee0fb44348853179d0326002817707be0f8441f83c510d60a3400283df07c220fc0bb83c510d60a0c06496dd18aa0602064c00507be0f8441f8283019106de64981a31899032600985d3000a05dc1e2886b0572060401294750cae0abc2f5856109c61dcc04f857104ba0c4c08b813d053629742038a7b2e8a24ec22287a919ae08ec10a8aa91a4e3eac5438f1f066203246498a7d036d1116ba286d10d66318a203c4e30026010c3d687a709f614ec06d828915522a94222822908f62b2c43a92f701910a3614682ae8573047c2f482b92e110f7e14183ed000a21a442987bf074f17a4a0f436d9022165a1a0c5b30f32) (ReplayFast.packedGroup 6 0x151603e82352f390a5666785631929069e14a81a6854351d4150453f80f22e0a29dc0f526b914e63198b8e817705d45b34003800602ea27bc00309ed0476001811c8313000c0c4453780062982297c0031769149e00185c0866f000c19b451d80065de2289c0032f31143e0018cac8a0b000c61b4503800630fa27fc003192d13ae0018570857b000c15e44d78006236226ac00317dd134e001966c899b000c80f44c78006295a138c00304e113060018af484ef000c13b44b7800628da258c003147112b600184d48957000c41c430580060c12253c0032f1d09be001826e853f000c14f41d78006075a250c0030bc109b6001826c80eb000c03a446780063fd2230c0030d3d111e0018ce4888b000c953443580065452203c00329710f7e00188b8878b000c2d243b1800630321d3c00312810e56001926c86f7000ca7e42b380060aca1bcc0030f7d02560018094827b000c09e43558006595a1a4c00306a90d1e00185aa868b000ca754341800651e219ac00323b50c8e00186c48643000ca74431b800653b2189c00309fd0be6001834685eb000c1bc42f3800631ea176c00322490b56001924285a7000c90e42d180061cb2167c0030fbd0b1e4218796858b05144d242c182ee0c3c6a742bf800655520d3cbf5034d0ae63ba974a855f244c36642a1804e00b4259891c851b045c9ca9547028d0a16123824316050a0e599851d16990a065d88631177d09ee5dc84bf165109ce3c3823d900608f212dd79b1b3908f63ad970a844b5e6c5ab4215975e49d45c6420baf362e7a102cb570b7a2d620eacb0b0c6a2c1a0e0c80110122eba0d0c0032dd5065e1ec914c81a7034c59f415b8776337a0a0c53516b9048e31884b082331dac49940bd8b722bda048c04b012101de1278c38801f1f3c007405f877a281a02dc7cf0a05010e3e38bf08037123c309400f8ada08f2001c003037a003a001c01b001e000c219868504f5006e0078683001e1a4c34a801b05422194342943f0dfe010c0078e390352065c73f969f1d7d006e142800f800610cc34986950d32006c007806f009e014410a805b132e3b8c5678ad91c0a07d4150861715e5016e007823b001e01b4038801b0bba0a0415f866b1539003e001843300ee09ec02d8497003656b4001805f017a3b8c02d843300ee09ec24b84b900361c9438c86950d2e397c2ee857d029205c40b2828d1d96003c52c822b0d92354411240bd800610cc05e807680bf000c219807704f6016c24b801b2b5a04643708003086601dc13d839501f6016c24b801b0f9a1f6439387db0fa61a4c38c87c527ba17740b88165024621041a6805f152e4b1c706965c8247016c001843300ee09ec00d869502321a4c12d8661072a03ec3e687c50246017c31381411b2d048e2e98003086609ec1ca80fb0e3e1c943ec85ef09a6192415088688233016c00d93dd1e7e26ba03bc01b00ee1a4c34a811880ef016c00d93dd1e7e3b8c0918f8f092e17740b880772b95048e00184c10cda2e9a02dc01b0d261a5402d825b0c22000c2198123072a006c34a869300b6096caf487190d2e1f14146854514b211ac0ad82a11082370496395e700361f343ec809b0bfe06d42d682051db9056e00d86950d26016c12d815b2bd20a343d680030866048c52c83950e4a1f6402f92c70bde172c0e08d690cae16fc42d82af1db9056e30b8da08283026c46d412380361a54349805b0233096c30a86110281030604d884080b70304001843300b602f6b03827a80b7581c00d95e9174e131c52a8c0f0179006e3e687d90036016c08c867324a23faa08cc21500a2013432d80030d262be40ad8547024609cc08c81a10c3210d44328ae68343007c00e8693138a2aac3728aa082b70854028804f009a000c21987cd0e3e0b14160839509d6056c1468d2b0aee3a6450a415b986a003c00180371f263a841418f8480b7006c001843304f6016c0ad8db9098d056e349869514fe29dc3728a7282470144026821515f209cc08c804f0d2a29fc53b81410b7a3a6202dc04b00a22904001843304f608547c78e59098231cc533401b800610cc39287d90d261c6434a801b0542219443086ff03aa048c33c867f0bde030415c828d0aee0a047c8815b00b6544c1ca854928462c3c68a82e30e0214ba0adc61b0519048e00d886502460a34001843304f6186c02d41238d2a1a4c37f80c08087000c219827b051a016c2bb81228037006c33f804280b71a543498ad51a6230b469c4043803619d439287d90bde000c219820a8037010c00d86790a8e1c943ec805a82831a4c34a8cca824713047c3401b800610cc13d80430f9a1c7c3ed86930e321a5434c8d17258e048c0d094ad28fa3a0404180810e0a006c3d74123a58e000c219827b0e3e1f6447a946901f2303cb2440438cb6000c3e687250fb21a4c34a86ff058e0b3c33c85ef05a624fc0a082ed0b0216c429a815f05a214e47718f93042e048c23f857702b6010a169c2cf0cf20b1c3e687d90b5a1c942f786950d261bfca568bdf183235bc69d80c085a31a4c34a86eb051a1b1c30c86031a410b3e001843304f60b1c34a86930dfe345c96384a11a16131c060861f0d8e34c2163c6950d261bfc140828d01810b160268051042a2be413981190d260b0469586c715c50b0657c821500a201343498695156e))))) (q (q (q (ReplayFast.packedGroup 6 0x20c400f801d019a1404323817f0476045426b8854819b07e408e8069036e1d4c001846d0bd627ac0f2884080d31b34001c06d00d606e40fc8003003e007403480cd02fa4c1c51640cd834e04740358071130e155433c956680d307e4036801f003a05fc0668069025d0336036806f00d601c406689f913aa2764318801d003e05fc0d3885515d236e429a8658834f04740db806b00e2156425281f90ea6069c25589b513aa27ac036806f019a27e437d862b00064c1c44d89b8834f0474036806b00e21bec0fc81b70ea6156425281bb1062007c00e817d0bfe27648b691dd0a02135c37340cd834e03344ec41a783f204740358051009601c443087fd0ab103360fc80cd10c2047403580710d721562066c01d003e177c0bf89d500da01ac06681bb013604b408a40cd8c4245944f3811d13d6146c32289c7094603344f7405393ce271c4ec82490d8a26f2001c11d034e06dc029801f003a05f49a086fb074a000cb8c86d0800704744f581a700da01bc035807100a2012c2ac805326821ff44fc801f003a05f41d68183036e0fc4310850105fe000c2f3899f0ea61d3c4d8887713ea0f744f041a78cf2014c00f801d02fa0e941d69341023a1864035806f00e20a5405b855514520f7c11d89cf149e0c0430e81a6852b5c644fa83d90cfe0a52029c06d00d606e402981f98aa627d2029c05300d304744f5806b003a01bca4e81f880a701a408e806d00d6007c00e806f00e204bc08a89eb07ce21546dc80b5099632e417089b52e52014c2ac867915d10a56028804d0b5e0a544ea40698a360474036806b003e01bc381812f13721c140348d13060501a668980688e0b04744f589f5294e1ccc4ca895b2a3e509c4da4069823a27ac035801d23f226c417180688e0704744f5806b003a01bc66c81f9a3f226c418182e315990086036806b004201bc0388db903f25164652470180da01c4a9a85d8879b01440269127211e44bc1e68a888dcf08ec42a411d823a154e30e89ce87b716fc314912e823b27d408e886507b5047600f86e7003a05f4035806d03722194380806d009a01c408e86fb0bb6154c1d44701aa6a01b4028804d00e204742ee85ae8dd71dc416846e78e8e33dc516806d003e04bc3a3804f009a01bc1c8831506ee1f0437383a510811b9e035806d03722154036806b00de01c40fc8d4507c60ed2371c75d15b91b4630b89f48d9b19fc33c85ea8aa701ac038956722da154a072c2e101c919063208c308d9318f4618464d8c9a271a362c81107fa1b12363c645186113f6b10928b09f91b1618a92f88d7f21244b281fe8d7b012c0288511138d1896036806b00de01c453586290c4a1afc36286bd157a1eac56446c5956e1eac56246bd8a461ba435e46bfa2ca2ad43d58ac28d7b014402591a909de408a35dc7690f6119ee5cf8b9d164a5b345cc466197762ef43768bb6817b02f48b9866121f51276170849c8bcf129433d449d87821ccc4178761048e0fcc35d883b0f661ed42f38bc3017e23c44ad87152a3e127493946bb848e1d844178995131a23544ad91e727ea547c3dd80bf0a3650b2188c17706220b3a35cc04b00a230c492b81b68d671cd43b3467b8eae0b422bac7352efe549448443878c0e0b3a142d11b25aa466a02fc75d0e6e0b8c1228849077a017c4b2873c85071e14351886a83ab0fd41c983bf0b1e1a7ca97902503820a1493581d51346267c4d38baf171a4cdc476887b0c6a1e9458b949d241a0a0a142c1c1108620c4b528403166215d4a4e8a4b162a19ec02d41d5aa5e07041c9902507ea210c418926b1346267c4d3933711da21ec3d286b3293a0754b528a4b08062bfc1c3805b050a48c2359c3f52a5e070493589a710f6268c99b899f11da1e943ae83bf10860e4c3598173073a284c58e889516011ace81284a90be617d48ee867d19e215b41f38855241a0a1c13c80b108065afc67e469f877e0fd45de8bbb100249ac4d0899f134e237c476887b0b6a2c34a4e8aad1686106c18387e911c250aa2c7c1750b1e2e345c588010eba54dc5098245167a5274583469991a62ca234bc1b50df500e604a80388487090c2f146958a6e13aa33dc1fd0231172e0de81888b6b0fd42e54015a39600521a3c3470b690cde358867b066d1426284939e8d270cfcac24673a992209a336c14d1f1919560b096708ca71264515442b804e10ac57d465189f64e7a327d471005a5932313c23f11fd0b6e12182db13a5187e3a384468c3301b403581b88b8f15e42e340178c86005a20cc6e90dc633e21c4c4190712106a309c4972905180e40b83728bd701349a645e787e62a3c5e145e38e6e0b8c2d0d33712b616822f0c73512110e7e3b2868d094620bc3a08245073e178c44445d58eb60fe22e5c3bd00be0b8cb6093c08b831b8437483088b671d74171873707ea09144248e8f12ca3824336878e8aff23b443b857f178516ae0da841d11f223dc47691bf0e2116a644b87f88a7f14fc5f245a586fa35322d0c70303a621e22cfc7170e9a20fc276835084a309446168c750dda31da128cc7118da31ba126c2510499165e9c4958a801b0384274800c80234ae4008934a8a7f2eb43188bba89ab507c26a4079a45614fc91580790c622e02169c74b05a516561d884f925c116465378c248ae30b845264563a5ce56522b0c12519d1) (ReplayFast.packedGroup 6 0x2cc26b87790302101c20183b90f0a1bfc1778a050c422f5c098843106ee0942218c18f223d0dde0c7977c85df19f4502401197ee18f445f925d0021069681a90b682631e1437f8ab321b1021629a8d4b293a1e143aa8a4f2cfa04c43e487c1016202cc2528831080e093c1da84e7236205fca2c8117010a343cb3d81a4826359f43e487c127121d54527949d0302281433e81152bb247b415a40cba93a0ddc3aa80cb07c6093c18a83b51c2208dc09894df2c1a3292098c0cb07c6175c127837706fa1d545278d5716762df459086fb100e0f440da8c3c81970ddc1be8755106204c419080cb167656345a940cb8f0213341778dcf019504c61bb95d90eaa04c4125878107be0604218885481971e04065443182da482c91180f11b9e5cc2098c403026233547d5442fae2e35da1bbc377293a2cea1bbc31f06ee0f8c127884516da04941e8906307022de21bbcb7d16f22d4c2b98b6c86eb0d642e64147a85234749298c09257a56041bb8465028d0ad61bb837506a6100c12582b505210ffe37c84fb08a90fe63108a27102e26921eec81709fd0b060ea878505822e8c1b283dd2aee15c417d8861172e00140de8b37032a02f21eec365173e2cfc5ab952916490d961b288d2879b0f8cb3e43c1a202065432e42c183aa2db4a4e8177058221845d142c18f0a1d4c4188b9710d617fc5ca96df095259f401f809b2ace17bc2b681bd0d2a0ea43be877f0a4e15c405e41d58f0a210c4358b6d058207541e08b09293a2cfa1e0c75300be2d5a0eacb9f16da57543c2883107021fa4aca86d3134e1ba443d87bd05c20b8c5848b57164a2e6c20381d4862318cc2e085e485831e143a98cf705820c445cf8b3f07020f442b183f10cf612fcaed843086230b0417082e30782305c1888c6087831d4c67b880105c60b5c5848b99167e49fc1c086f48583142c35793890a161d4c67b8b0907820b044c28b9f164a2cfc25f83810fd231145cd42c18ea633dc9c4875d0a160ee458483c10e6e1fdc99b895b0bc607fc933887904821b8428d81d32b0a4e1413380a51a9652ec21782c118c20fec93042c183fe1b8439b8d0705810f063ae83c104870ee412143c187ee268caca8b9e8767136c30f43ad8eba1afa1b6c3c10afd0d964308004826b1634411813506fa0db21a2c67d11a50a36146898e86230f8c2eb414194060502181c5d307510b563a984eb2acd0b0659294a517350ac6b1b8b248007000c188424d80060932150c00305410a560018ad083c7000c0f1424980065c8211dc003056107e6001844a83cb000c1b241c3800611320ddc0032d2506de00186888367000c6824041800601020d6c00313e1069e00185fc830b000c220417580062772097c00313b504760018712819b000c3db40bf8006275a007c003001d027600189ca810f000c4db4077800626ca038c003135501be001852880db000c4bc406b800625c2034c00312bd014e001895c80a3000c4a1404f800624c2026c003246500be001802e8097000c043402180065584419885b10a60de43a489ad004245dc42f81770ee2012c91c804d0765012e0018379061e05dc12c825500ee10a42b782d5068a0e3c1c682970a96012c03f8dc32d521122026c537027a5bfa010c00306f21dc441980210581012e6a294d2804315a421a817e803b1e1442188d30096008400e8e070f0a210c1128e07102258e417b83f10efa210c02682e100a223f40274051848e1e1446a86b50c5e2dec05f90cf10d90136408877d0c45008600e8e070efa234c0108b2f17ba12745b0402191a6217400e8e07102258e417b83f10efa210c0108b67166a091c170804d177e148447891e711aa23dc317841d017e4cf486786b316f5013600182e116ce0a8402688f7009f10743cb933c809b12bc46891e70c5e10fc05f81730a2a14648ea8c6680430074469878510860084025d79b1649008670382f70efa0b8424e83f916c900764698b8f164600845c4801d171900864698b23102253143bb83fd0c462d5200ec76107b229c2001c07100960144036811d0006013400e851103f2008443085db07fe1bec0da83cd0c4a271a010c021009a2752010c04b00a2000c00e8511138e012c0288003003a1444026806d00d601bc03889f9036600740018051009627bc0108ec50b7a273a010c04d1fd5007600e849e803f185c37d401d83f2013c9a0801f014200740be806d00d606e400186c9138e04744f5806d003e008464e89c10a3e2a540d683e1025d013e0268003023a01b4035806f00e2013c4f589a913aa27e48b2863f0d8e014a027c04f138e273c00186c913b201a430489c080d301344ea811d13d6000c36489d900a2012c51789ef13ce1ba4443404f809a275408e89eb10861884028804f09c619644f78961134626844a989472e72279c4e780691196477c37087cf0db901a60ba89ce809b01440268069013a16bc31d80cc813b01a44e7809d268254bc0bac61b13810276036806f00d601c40ba89f900d208ec0c286750d062ba4380809c830b01a4001864082eb1eac066c9d90c0a273a034c003023a01b40358051003e0074025806f00e201a48b287ab14d603340c289eb13de279c4ec89bd0dd205d450e864d0d7903363628069823a21aa001c06d00d601a40e181f9023a01a40db8753000601ac0388559094a)) (q (ReplayFast.packedGroup 6 0x1d20aac31f01a3077c775406380b2015403086910d1e1a340688e4b00c6040c08b810f1d5a39ac047815510e23cdc45e835f0293080c782406380c601840a48e150d221a3c346955b290a48dc2c085931ea213fc22c89151186080c0d540d180c601840a48e150d1e1a3407880d12ab6521491b85810b263d4427f8459122a230c0d281ab9e0a0d7c79b91ed02aa39aa068c06300c20524348868f0d1a00ac0118145147e043c068829b1cd6138c0aa8f3706be0d8c7828201118a245c22b8f51091a189c0d841a58d221a341014199ae5e067c0d5910e830320043f48381060e056c4708a12828f1594407883309fd04c62b6802e82471fa41fa83810da5036e1fa8245077a1d0a063c40b04d102ce0598b9d172a21942ff8b96816b093c70894df0a8a07da059c0b309720b02059cb950c122db204ec315284e0fec25f959f03e60204947961f06e24e541b94087964a12fc5cd4085894a12aa03cd49d0009014e3f1954b2755004e0da83d51c1100460bd808680170f441df8b38800f12e43aa828318925274003800b102e54bc00883e3049e576c68983cd0a16537c42283f1236219d43e38925016600f40a28c810026503c160867107a22d1a009cb4d03aa0f4433840119892002ca97828309720ddc13a400b85060704005800718921d540088679282d0046624800b00f21e1425c80110026014c003862105061d743aa808502f2027440a8b610cf2106442388cd13462684219931112a6251c4bd81d5116a232c3f88cec813b20c400584a91892001c009878509720044042802b00a605e418c8117013a20f409e409da93a1d54b3e87c10cf20ad46879458810b02c40598053293a1d540be83e3049e576c18a85d7079a0e543c186790f8223340a3859724fe521c0d2405389521d548ef91dd00a615b42b582ef25ad01e600980071892002c2548621293a12e414180110f0a1d541c9902525ae0fd403c817323be4774029856d05dd01e63ae84b9109e26844cf894711da50ac5a680790dda18e490683bf087e310a03cc1d511962d02009c0071892002c2548621293a12e4141875d00221e143aa88310fee142c9c49025077219e464e88cd013a02c414380b5064214bc221812f24ca0bbc0f386e10d9e15b42fa84a102e61ffc40a88470f06267c16588ed07e2004c5a6937116c9004e3ae88471342251c009977f03aa232c64240138eba211c4cf88ed1342251c1cd83071682232c160400b800e12e40088658800f527425c828300221d5409180072e324e2400580131a6e01e42658199098e060465d87232bb60c441f88353281e18145cc40139892001c005867f0a9259f43e387c127125c64091949d0b6234040a28115007a567ca2a8924801712e41418c490246001cb8c967d0f921f8434385b9293a511400587552712173c16680b30ba2012c3ae8311022a060401e95db12d6045c1f885a51aa5002ea22938900221e143aa8a930d6e0454005959f0bae07dc18096b4800f12e40088c490246001c0098084813b09e4a69408587c652744188181010a002c03c8afd04f20bd4a228686810b205c68088550fda02cc143827905ea12b434381e30b9e174418b81d10412012a003c01307c6048c624949d09720a0c0088785000e205c0c08d0110aa1fb405980b11b760bbc2b38855016a1fb440b8831107a0b3c04e836702860d0404282cb17ad02762b3802d134a16dc2e8867f03c210aa003c01307c6048c624949d097200440038687288a002e0c0807915d1001e00983b902463124a4e84b9050600443c28543013a01e45748afd055a47b40588287016a1344003953b018e42f486d9007210a430486589c9029a002c861939721ce1984302869c818f0ab40c7800727925df487791212022423c65e90fd044211fc06f863702a221d204ec01307c60602009c3e3024652741418831095217bc41e8cf10f9e004c9068bd7080604c2009c4a9189217bc2b696bd0eaa1e1441e87dd049a12e400886ef05de4b5c0f3802f0112048c0dc95670a76137c3e7949d19e20e8c3c196ed05360a4c50781ed013a052406d9345154a004c1448aa909de08a40638893138652aa0f3c1e714225afc10496ee85df093417741b9895217bc2b696bd049a4a5cab38755193a23343439711050e124c35b802f00865afc383412398921d5409184a9085e559c2f783e30d0a5c44b7241239892048c3418685293a334c9c4967d09720a0c0088311037201e41a983778c0a07521a9cb9506a632d465585bd28cd06e63e387c10df216b40a1958b037202cc26c4353824a0f4483b431183aa18145de412387c63124a4e8181077206bc25c82830eba0044091827506a61fa467d838102b62d541888b1e86a71e142c78b3884eb1e1434f8b5a82470ee45a68bbd05fe06bc13a89230c0a1a1434190df0246438a17fc3f516c9048e24182ff133e269c476887b2b3a298c52f8ce7083610742518525044e0dfc091941a85df02c4143802f143e5afc3c141a586a61b72065c621002a289a008c011019504c68128fab016204bc167856d02fa02169608d348023312425288310eaa352c05980b1010a135c3bc86a3002220c420383e317ae352c0c084030eaa129405984d70ef20a1ca4e8785107a04c4b77808103724d940d28193031e2f5c82241319a960f8c3aa8831094a) (q (ReplayFast.packedGroup 6 0x2a2c11a8f050a2e3baa048c16f092e022634085dc80df1a3423f847d090211d47ad8f551ec63d440b780ff0ca62f1c7828c051dd5018e482891f1206243c01b801b1d160114348868f0d1a018c735810510de02240378ead012238a404580a9014e392c8d580f109c6115c7a8961d02523d847aa852b0cb6198c6928f5a8123018c48688a100363a2c735868f006e240c0228691020a21bc270806f1d5a015470a8321202e392c8fd816d1e6e0c9c775827d1e36089c06f806680df39ac00d8e1502e606440478e290242392a031c903006e006c74580451c2a1a4434794dd0206044443781b11d590166481801b1d16011470a86910d1e04240d8886e808f207424382af0091006e00d8f050122058c0318f4d01a239ac0238217043e086c7b18f1b00de03f407c8ecf033638a2023c0d11cd600cc0318f4d0122058c00d8f05008e01647ad80550d221a3c3468203118a22ec461891701ba08dc0758f1b01de3d5424194d5110238a406c80e114d2392c7a88e9309c6115a077c49102020062075c09101ba08dc348868d00363c1410188bb01a239ac01980631e9a0d6c7a5804700b23d6c02a96811eaa12444df840f1d9d0376348868d00363c1410188bd1162018c7a6809102c601647ad868b1dd62fe412f80dd0906121c7aa8f6300ee08fc78d829904c238a206ec6910d1a006c7828203117a22c43458eeb17f202441ab80d106a223144ac88c31cd600cc0318f4d02c6011c02a888101b207e47b186f105ca4bfc78d40d18122006c78286910d1a1a2c08791ed29a20c7c775821928a5018e03194ad1cd5018e02c8f5b08fe02441ad8f4b02c6006c78286910d1e1a34031890b1206230c4878203040e087c10d829b054e3d8c78d8e4b146603cc24793811ea23ab422b819109c6351c714409180363c1402c8f5b0d221a3479b821d040622f448294ad1cd602447a6847f00c5024679b801b1e0a0874348868d040622f402c8f5b118a25640248f63295a39ac0e688b10122193c77540918d221a2c19381de80d712542e6833704721ac41c140498d1a1a2c40e822b090e1bca00dc36b1e960d7c79b836900b23d6c02a868d0d16006c7b1881d0456121c379895512b224f448288e907161034205831f1d9e3c6c8f6816101fa08bc735804b064e3bac8e1827d1c52018c7a6848909223d447aa8049038d018e347868b0af610ea00dc36b1e960d7c79b814d00d605140a180771eaa006c2d185671ea2018c07080e71c960244714401b80b23d6c035814300ee3d542418581003608cc1b58f4b06be3cdc1b783691c2a1a44347868d0d160f7416791ed0c0e39ac775832703be22bc48784591ea2103447f80fd1d9d01ae1b58f4b06be3cdc1b78e1500d613fc8f68e6b081a3b3c5c3809783263ab2035c36f06d238543e3811b00d6018c7a8848f085901ae1b78e1500d63d5407584b71d9d01ae1198499137e3b3c07180dd1c52392c15b946a80c701647ad84790092006c1af8f3700aa3854348868b00c63d3425885cd1dd647b401a8e6b10fe0c9c546406380b23d6c23c804900aa1a3c346868b006e584c03388e7122e243422c843b0b7a15ec1c58caf1cd5006e119835f1e6e0dbc1b5836900b23d6c70a805d01a2088c11387c702363bac78d81c9096248fc7a68107003601ac7a891c3012e07d40af86ab00ee018c03f86fd05fa03bc9ab8295060a0b440d3935e820f01647ad80550d1e16040a18077086e3d52035c26f023a5bfa031c68f0d1601dc519804b1eaa392c07e80f909d23b3c714866f098628ea02cc16500b2018c782835f1e6e034411585932d0e3d8a031c0591c2a087410c821f00c63cdc7758f63102e164c2ce83570936075a031c21d043e3cdcb448f6280b352b4735803302ca0154348868d00b23c1402382031176018c767806b020e392c06e887508e61762083c06b0d221a3402c8f05040622f402394ad1cd600cc347963f1d5a041c438808d1c523854190406b8d221a3402c8f050406231448b8e150d1e160440b8599028a164c2ce84ff1ec23d44353845d1eaa138c2778e4b1d2614ecabc40638d221a3402c8f050406231448b8e150d1e01ac2c085990b3a018c7b08f511ec61a9c22e849b1eaa138c2778681053e392a035c6910d1a01647828203117a011ca568e6b006638543478b871d5a041c0dc405986be0dac79b8f4b02963b3c02c8b871d5a0594347868d08163c6c07e822f0d0610f40e186551ea23d5451e8e4a80b3052c767836b1e960d7c79b94ad1cd61a3c34685810b3a3d440358f4d08ea116448889050afa0162035c49300d605362058f1a80d708bc035414b86d63d2c1af840d1e6d034670a821d0456088c7828f631dd60da41b7838680c71a3c34685810b3a3d4423d845880c3086c10f8f1b036e3d8a02cc68f0d1610ec53a826308e63d547a886810b3a52da02ac6910d1a018402a8ecf02a605640a68e6b1e6e3a2c1af91ed1e0a4bb4348868b00b1015603086910d1a1a2c02a8f5b02ae05440ae8e6b1d163cdc1af8f05040622f445891ed00b30c7c19f80d080ab016402a80611c2a1a44347868d00c63a2c0a5814f1cd63cdc0d28f05040622f445881551d5a04240dcc8710363023c0468e4b064238a20aac6910d16484c4b18154834b018c745814f1e6e052c7358e15034906ae78281a586c2) (ReplayFast.packedGroup 6 0x88c78d8f3702020922019c03b0cd63b3cb4f80331d5900ee018800100aa00ec7b18487008e3cdc020892d0a0e1a140d18ece8083003401b8f4d0002124400d8e8b008a0154959853101b2092478d403b801a000401b8f4d00363a2c02286910d1e1a340d18ecf01fe059cb4f8cdd1d5a3c14084808d15063012019c031001a006c74580450d221a3c084808d10e2229401d40318b02000401b8f4d00363a2c2c285871ec219447a8400d806e3d3400080331cd600d477580311c5200347ad80fb09a21a344f1849100363a2cac481ef19e610847a8804d14a63d8c2c38f37103a2ae2006c0fb092205ac0f7804a800301040068ecf00c60004b128f5a80830034767818f1d59003601b8f4d00023d6c2498f5502de003475680411c5200c4046805d1c9603c40258059032239aa02ec01b1d16042404440598d1e1a4400d8e8b001a3ab408480411c5200c4022808d10e222f47aa80e7006e3d340008f5b0926015403e821710fe01742428f62808300047ad816f006e3d342498e1501ee06ec0208e6b026607ac055807503f21f42020c097001b00dc7a680011eb6124c00d8e8b1c2a00342c094b70cee3d842c48f512b1624ec9cf874f0b360c84943400d80363a2c01b8f4d2d3e39ac08280331eaa0114348868f130222944548871001a3d44ac5893b0e9e010402c8e29250e022c8d58e4a80b300dc7a680011eb65a7c735803309263d5400d8e8b008a015470a81bb0642085c72580e12565010601b8f4d00363a2c7aa80011eb65a7c735800d1ea224ec25c84251302229444588ab116e1a443458065090a3d8c0db94711e363bac0ee80c504be405c714400d8d1e1a34204400180b23b3c7aa806f1cd6006c7458001021201da000cf5500b23b3c0378e6b02ce120c01b8f4d00363a2c0228055001a392c07880670076023c45488a30002241cb4f80611d5a3d440468a692b1638a410b81332d0202ac0208f1a80cf006c745858500ce3d82047c167006e3d3400d8e8b008a1a44347803b114a22a44388907006a00c40308eeb014e38a2006cf5500b23b3c0378e6b02ce120c01b8f4d00363a2c0478089006a00c47758e2901ee024401d88a9001a029e0f584891ea1024602c8ecf006238a400d8e8b0b0a4f6c33e8f608113038401b8f4d00363a2c02280550d221a3c4388089114a138c27481391ea216049cf408f80de39ac0478077ad3e3ab2037c0371e9a006c7458045006604140378f6100ee16042c380671ea2392c244939f0a12488407084e30112022c0478e291d5a14b480b8669098e18f437d40898d221a3c448407780363a2c2418981115a24bc33480550b8d01be00d8e8b020a120c2c286630af2328a02cc05900c5019e01b8f4d00363a2c2c085872c2a3d42030c68f0d1a161c22c40598346063c7148ead022232ec7408f3713fa1b0c2fd8066806f1a3c345803700b23d6c23f8577087501660308f55092e0164767816f0111016602c806280cf105c78d40618d1e1a2c01b80591cd615f453a4059806e3854347868b02d601647b18481087212e43098f55098638a40968075004602dc40b8a9280b305ac02c86131ea901660308f510d161a3c01b8059087212e40b584c31c5251f475696671c9607c4b43406182d63854a44807480b3126c0b586910d16019423e84751eaa3d4403b8f1b00b23b3c03780ff117a012c5e388b11dd6077c0ee831f04be09840938e2880b305ac03b8f1b00b2392c14784171e6d01660b580771e36126c00d8e8b00b206cc5158f370b863c1202cc6910d1a03ec71480591e0a0a8c2d4820080b303ec714801b1d16015436a80590a82061a02cc6d52cc611bc0168581191e0a6c23b813a806f242c48188c325ee00dc239806508fe11f424084751eb63d547b18f5100b23c6c0548e6b00ba03d407d8e4b1c521fe4b37829b0546138c7829663005a323a02ec6910d1a05ac515814880b300dc2408f6308fa3d5423f8f5b00b23b3c03b816b00c500de02c8ecf1206228c48588b700363a2c01b80d900ba029a01bc0d11cd600dc48680611eb6006c745804500aa385403380911e36089c10d81ab1e6d024600d8e8b008a0154486803700ce085c0308f5b01a239ac0b580591d9e240c451890f0d1e1a340e18f550122392c079843d1ea2115c271935d014f19b4756409180c23d6c0688e6b02d601647678903121e00dc0488f51014e03e4714818b2c4a3ab2048c68f0d1a0242068c9030153228c00d8d3f1d150246274845680c30164767806100c7067c73540618d1a006c7458903121e02447a88037121a016476780611d5a228c97b890b127a22dc022805500c601ec0b48f3700923d8c02e8067044608741138eeb1e0a3c6c0e48c8f05360adc72581370012030a048c58708450176348868b00ba03a40718f1b1c523ddc2fd825f03ba3baa031c90300c251f475640619146006c74580551f19016648588c3006e01bc03180611eb615ec735816728fa016475640619216230c0378901111a2434481803700363a2c02280550d221a3c0488f550152036407e80f101ee019c78d8e4b1c52018411382212c82022c7828f371dd6097c4378693020a39aa054c0911eaa05bc48588c300de240c487803700363a2c0538f51113e32a47b040a7921a242c00d8e8b008a0154346848d087a085c03380ed1e36)))) (q (q (ReplayFast.packedGroup 6 0x218440883fd1066009c00b863f2f16006c469963f096e01b200bc86107fa00341be802715460c544318833005e53143bb867d0062472408b9415236251540508083002e0ebc168939b0ea20fba018c833154652b418a881102ee45dc3e584d300f600c41db93b510a900c640884d4805f21841fe800d06fa009c1328aa3062a2044419803110ae00bc04b822d011e3f9a017c3152392045c017943701424dcc9aa827107dd00c61fe8811001a0df4551826510c2009c4698c01005f50540409412804f09945518cc90c865ba40a294ad0dee531494e8c01166e5154035822d0e2e1fac1178293069d006e31f898e801b003418783fd22ee05dc013867d298a1a0c342839310c62184421881105860d1494e8c01166e0bec38b901729761b5c8c3801b0e0e00bc55182970672567c06481e916da2d1415d8571099100be36b846b02c20a3468b400d804e19f44318861068a4a746008b370e2e006c66a907b07de01ac5518265001a3502013c04300e232ec03883fd0062009c01780870efe498c950976f1299021e03883fd004e00bc0218861108607a40cb894d1a065dbc4c88a9f12a240341528b2480e33004018c63f0555009e01783fd1086196c043808d0cea19e43228643105225b49b780d701aa4b14013807f2c4607a449a803100e10236600886310c2029a043c8d3284e3324017864502264d72038d0b32112441489191090b0e14ca018c18b17c500be021886310c2517418a82c3005e03549ae8fe6805f010c430831507fa4724021886300e24afc1fe803110ae498c31f86430cf2218416183151022517468791cd0462021ca098211005d021e0438f7709b1021e05c8086805f2044419939f27361b6435486ad086a0afc09e8429005d021e4318843010e07a45b64087864a0aea038c0310c7e190c4318043062a2044a2e83fd049e116c1db83b91ac2246404382d7285212fc4318861108607a45ca80710c16096a043c6431a1e218c43082c3062a0ff412783b70c7e46c42348811239a51749ae86f7108614343ac86c10db21b840f4808d010e034c3cb408d90c64522018c043011a0ff48d987230e2e53144698c01062a204401896e91ac217dc036c6870a3601b2018c03128ba343c0bf959f01260a5c97f95b7003102360218b3710c20fba038c84303d2218c4308b9b0f2e17541054043811a024403880a911a60ff48bb8863064a0bec02185a706760a22021d4c51b825b747bb86870982061c021892a8153024404b8aa2814f234c161936e812f0c3c4fd4071811a0ff40bb88530c8618fc04b885306f205dc419813d0c7e19e404f8259005e10a43e18070812302341fe817710660244a62880d0c8618fc09e945502ee025e26a923881230ff4046808f045a0244429864300b60de2048c22d220648e419c8264811f234c1fe96cf199205dc429863f09a902361fe93e3061e0edc8bb88630e460c3c7f382fb02ee20cc4218325159a32e41908d450a1e0cec03d832910a60d52038c86110861e5c0f4963280db210c0f4886310c21e5c1058b9d164a1f8c1ec876101c9018e30a861116d9018613685d280971b8420c83088083527408a89ff066500a60209719005259f2020c09b037a55a2010c7950f3a0b42004c061001219e40c4400980c21e8c3d387ad004201b4046804b0f960d74020865f00c601c4004841522fe1994047400999162a0491a910921123b248068ecd221a121c2c280df13a22ebc5d993671106206c40c8009021a042c449897518b2030a038c08d00da1eb43d3806100961f2c1ae865f00c6452c8788071011f1bec43285471749018e031808f082643ec8438d2f2985023e84a915f22c62074a6140638822105c889808f00c6530a020c83709f203d4223804080e3199462e404b80e2153c2a6804a80e30084046806100da08ea030c30f0d0a03fc63f91f706990086408883702ee0c3c167802100e215ac0ba81e50f4617b4030402190be00844318d1e80db0c3c0bb8837017e0f740d094df076a01b4282408fa116426484a408d861e02341a6817106a208dc0d6408d82d6184a025c38d071e012a045c6ed0741003608b8b8702c20032044cb630ae62e7203ecaaf0c0a177c05940778eaa344c1f1850b016901d6a82938c80df54bc31e84af106a1d3cab393b12a260e5c29a84dd2d7a024c08f8443063606142cd825328d501ae94e88b304c9019e3c98b6880cb132429f4063a946444a030c8330dd501761408bea805305dc0024023804600a440b82c480b32c6c5868631161501561f6802107dd01261c892bd046e0a42023c2bd05f501165e98381168d010606a877305e500f6065829c80770ef42d94039830613aa01bc7e5231900460288010806710d401c4031863200a408b8296805b18d427a402b946a2eea00dc07d1805003607b803d261d00060008e29001a06a47354001806e3d3400088a7004e000401b85c91e990036006816b0c260002006cf5b00360034714401b8062000401b8f4d00363a2c2689589157632647a88ecf1d5a11e43398060801b00cc775803b00663bac01b8f4d1c2a3cdc006802b1ec651c4358802d00d65c92015c03100aa011c33594dd1d9d003600680371e9a006c74580450d221a3c0158103022251c47568f63011a21cc024403b867e5762019c0371e9a000424880330442) (q (ReplayFast.packedGroup 6 0x5a942b68039095e0332023c0590c0a011c37086e9294a308a038c26d0c0a2c32019c07107ea56544d1895b009620fc67b949d005620c416086090bc22e5460587810066020a038c04b293a00ac37086e9294a304a025c04b00d6012c41f83b91002003403d800700fa021c1fa83f717ae2d4c12580710aea2d541ef860916b501c637086e900e1021e3f483810eba56542b186d313420b8437086e911be0604038408187ea2ce203ec07b001a001c59d861b167d01ee02583e680af2c443768b0102462c0a025c83d005621946528b1500960fdc5808aff07021fa425f8b130dd235ec310800f00fa2c32025c3b9107a20fc58a88012b2a26844a3804b16222c041c0977f0ac61b84170926500ae2bfa025d595134e21ec4d089471346254c98888010fca1cc437694fb1a220cf41c4977f0d420b5c174848303b60a2c1648cb317fd01163f287e9198900ae4008865008a012c0158a0b010e0ef45049269133e23b49e08b31031e202a015c04b008a21945b18081008a012c432884b00f620045ce8b8b0ed249a44d0899f125223b49e0802b02e609b48b78bad22e2162c5ec4081808a012c432884b010e2e7404480812781022647788f3128e269c94a8bd9294a472c37088cb1759021e025804510ca2d8a041d0250a3a04c48eb408182e6261c015407b80960114035c86501122d2a025c04510ca012c03584bf17b101ae598806b1db62d2a035c31504be200420f8cf707c24c1c38b872f0ea601ac03c89a30f424cdc370807b1a72307c63a407b902a1b6c276837480f320049a18b3080d7097c6378df5023220540fe84ed0dbe1b6cb6c834a80970c54022825f100221943b1804b05f6109c20f8cf707c24c1c397875307e249a44d193370d821bfc1ea806b185a094460f8d3080d7458c3d082d918dd012e022825f10ca13cc2eb883d107e012c3708c2d17a2175c41f883d09e621949328057ab0a509c12a83fb0bae02740d0817900ae290c841405780f65174b81404b84be20040258bd10fe62d2a025c763072602745a584c907021cea022c25f100221941718737008a1d343fb938900960f8403583f107ee015c3748d0712d225944a391bf2efe258458e8621013a003e00784db0bdd015e9c483e1062a1fdc3ae8801106201e458e8b2f07021fa440a9527066a1b84932958500ae237203cd38907c21fdc3a6880104aa12fc04e8b490342003c26d83df07022eac2f78b890c4249d437189a10a3e251c46782c080d720041f083b90e6e0b8c3ae959505ce158c4d186e90702090c5a484bf1639012e02293890e6e0b8c3ae88010096565417389a30dc21ba40358243048a01c61848b1e80971cdc171875d10020fd41fb8b1f009601c45b094a516721b841f4407190021ba46838969128e5dfc59c404b87ee0fd458f83f1008a4e241dc87f70d361cdc171883100da2d843748d0712d2259c4b2925b119246fc025406d861a292c0df821300af0d1c02d404b92c2188418f8801047a32cc22784fd04ce02b45a9839716aa27dc6cd8b5904da2d6a022c2e30eba2004022830d00ae012cb6687e50dda53ec04581ff075a0fc41be840512d22c7c3b6925b128e5b4c0e98b6115c25a9c0fe85c48097015c02281770e6e0b8c3ae880100da5e34aca82e71346267c4d386e912b623b443d92670a3616d499b873719c2012c5b0967d163e20541dc82db2eea0294a5d406d897a2d7a02bc04505c64c1c1f8805707aa158a02bc75d008a4c1c1f895951346256c933933705c653ec279817707c259f41be85cd03a60f5402b8267098a313a022c2e30eba20041ea806d062a011438496cd0fca1bb4a7d808b163a07fc1f8837d097e25a44b28b4924b646fc25d92cb06165a9c2c181fd0c062d02022c73705c61d744008071168e011425f87e91566549a036c2e300da01145af83f50ac501c65a38edb165901b638486ed075a2ce2035c7370772168202fc6110df5011e4b089a31342256c4a381ff1835010e5df853917d500c6433800d10d9009e013801d1399009e00e8bc90c1a009c5de801d1a7900be3a981770181009e00e803100f22c5c25488310ea600c4013885705a2090400e8bc9005e2e34291875f05c6499c4b388c900864e24b3e8bd302ee155c5a64043803a026c018c02f171a00745e480272dbe2ebc314803f066206f434b912e805f009c2548753106200745e4878523b24b64bc2877d0c9600fc2b5856d05a209340de8b17008e0b8c05e402798920076006801d17ce00bc3a9800700fa2ef4a8580271b2a18f4037856b21ed009e00e8be7005e1d4c006800717d2009c67b807d177a542c219952f03822ebc58b82e307aa1cdc5a6875d171a085431a89a30dc64c4499b895b0a361a9493d8c9d17a61b84052976324c9009e5b28027005f2de430d8b9e804f00745f3800d17d21d4c003805f162d00763c2800d22e9006e37d86110c2e2e8200bc9870d0e55acac3400d90c2003431f80a2801b005c00683bf108607a4431886111a6006c592801d087e05cc99f8ba4803b003442181e9002e234c4308863164a091c1df882f11e223cc46a895b13322e743998761003a18bca8f893909ca329a00dc8d30036182c594401b877e0fcc00d87330c160db45de88f909e1006e3058bba802f2184163400d90860034431886104490036006837d1546) (ReplayFast.packedGroup 6 0x6f400487690c5a21342d589a705ae21ec20d809b15a6100c22280248027001c5b4801316060f9459c803316c9004e004804b16aa1da400e86fb0c5a21344d3887b0e8e0ee434b861510fa2d4c58f84a90eea026c01c4007803a1bec004804b000e0f9401d8b5516c62c0c3af852300265284933403b800e0f9400e86fb0012012c01d8be517222c6c3af852312de499a01dc00707ca010400e86fb0c2200ec5844041803a1bec004804b17162c543b4862d01b621345bb899f095223b46df9228800f0f9c0038049169500d630a8b6a800f001c012c01d0023018c37d40098022002400e809a802300440bb8009003a00942f4831319a1009600e81bd002205dcb3e80408023002400e80048013004401a817507e255ecb8c95db2dba002418e804b004a1d1c0288447003a06f442f819d1e060fdc01ecb5100662fa2004c011006a00740de80250df6002403083a8806b0044012885f009600d401e826d003a174c0de8697066244bc8898a2518ad0096023801107e2007402597190aa21bec0de8024809b15441814025add20c0a008c3f1009620c402b87c70f9e00440128721009a46cc0224025803a06f41f880570022159402d85f30aca007437d85d30ada012c418802502fa0ea404f883f0a0a1a5443594af116500462b2801d0df6174c02d856b0f8e012c41883e1131e0f8c1d58011037a56142f683a9042220fc6e085050a6e5bc42a8879f10a201fc224405787e2015c02c8045003a0f8437d85ef0952185459d803316f101668d987210bdd015e1f8804b003a20c4469800f006a00f427f826d037a17bc3958721095212d49308361003a1bec2e983310752406c3d68550809b1cac39084b509665abc09780af0ada0b3a025c04b008e00740de84af009a1d1c3b98189007317cc2f7856d0071013600e81bd009a12bc00e88310e8e1dcc168818900d25af40f2404d808e012e3258e072f0a15b43e787dd0f8e217c8ec801d0ba61bec257864b0be61df441881bd02fa00e416a83a901321d5441f8a190ffa311c1aa848b104a167c039402790be009c024c03317c101165eb8066804f00cc013403d81022d4201ac03305fe2fa2019c01d0df6005601987e9063e00744188005037a0e0434b803d1a1e517440888d310be00d49be83a90ab2156c3be96390ea6129417983f105a214649de8241089e23ec47c894711da471c1cc8b5916c600541398b60807b00cc00e83d10d2e0e040de831f000a184442f83c1173900d600e81bd000a343ca2e937d10be381c2ac83a8806700645d1801d00bd00662ff803502b600f476d8381003a0f3c12f831f106200140de804500922ca4019874d0fee012c687945d2c3e02741fd94272496013400c877505da1bdc21a83f92689012e00e81bd22160a7430a808516e10126023801d000a0ecc00e804913ca4a5c78183310051012630a8b20808b00740de831f07ce44045ab95d90ac100f601a815b007a2c0c1e885ff19f62d6c58f8047088a18545a9403d806a0e0418f801d106206f400283d119f617fc01e875507c6093c8809115009218ac316817102c6576c2eb8b271646199c1ff94b1069100f657f8255161a011c2898615160900d600e8696806700d45ad803d108600cc1f1804507020f8ca6f801d037a1a5c1278831000a0f4488a9101053a21acad7837b2bfd011600e8bc9000a06d41e881bd1b1a4452019cbbd003a00f40198bb70d2e33ec1c08b0d281209ea01ec01d0df601146e98de10702011c0258c2903b250246ec820d03f6007400281b5037a00f4877404b808a011c3a38315003a20c41f1824f076a06d40de800507a202d488a837b0539011e00e886a808b0074abb885f000a06d47038365166e06f417d801d0b2202f487e8195184100d65de8035003a2f0434b815a806b217c00e8697177604fc002869880670f541e88bfa803b0074015c1e9001a2e8a00ec02b10ca00745f0402b80960e044328033005635dc3e49389008e52740228755100201ac02b8d13049e55d442285d7016a537c05983f100f224944d089a701621fac46f894710f605fc4108823070a233c08184870f7a0f44598812505be0b74814832f006a133a02bc02b0066012c4328047293a01ac1c9824f108a175c26480791342251c5ce8381119e2eb41e881250c7641da025c865005652740238b4a805721940158b15008f00cc9c4802b008e012c1fa959513464c4458886ed0fca2b6c35081d30d960df41c985cd00ad012e02383f500664e24a4e87550096092ca07805902462d1a02cc6e10dd2529466185731b15012e01980472712200402586ed00b20eec2b9826b18b50166a4e8b46809700340199389008e52743aa80071aee1f843e487c107ea0e4c369837d056a100c1df94ad191a35242968198808f00cc0238d770f921d54a4e9389001a001c02585d7049e55d41f88077281e565452789a312b601646218c9b2032324202cd595134e21ec3de82e11659012e3f08b5f10025b3439886ed163e092ca07808115ca0e0403a404780664e240158b112d9a2bfc2eb8b02806700ac41f804b293a33dc581804b10ca52740158b15009652741dc802b00660fd4aca89a710f62bfc1ce818f2eed00ce1fa95951342251c006804b107e33dca4e802b106200cc0388047204a016458986e911962c2a02cca4b0ef6))) (q (ReplayFast.packedGroup 6 0xc4020805d265626844a3809f006e00e2018c03f005e00a4026802d008e200441a80311342211c228862100b61bea018c0470b7a251c46580370dc200e404b809f0c420222017c001001601bc00c4021812a00ec010899f11da00b401783f5285500be01089a1128e013402380350062013401089a1128e025403180390076267c4768047005a1b84372802927ca00bc1fa93c080c700ec0168047100200fc46586e1294a01240319448812b011c005800f00a3000400c4031919600fa010c02d008e2004010803b00624b2c42380390ed612fc0244031805a0134023800100ba18ac00786fa8043000c0188021005a013493a804b000201742578835005a011c400961900920e4c22f824b0131000e0018021805a5e8c0234003860e00d4016804710025864024804d24ea012c000805d0c5620d425786fb07ea4a5404a803908c62054a528003004100c6018802d008e20041fa8bfc806301340168047100233bc024803f128e011c016882b0fce157c465937700a1003e0078030807b00f4018407780ee00c203ac0750061005e00b8030814f172c01840a5857200c2010c0210061028ea18803081435584018409fadee00c204ec5950061026e62080308133140c0184097979600c204ac3430061024e23380308123253c018408f888a00c2046d3790061022e1d8803081130acc01840878f2a00c2042c7750061020e3b8803080ff1d2c018407985e200c2036c5470061005e00b898701325ada030c17700d9016e037814080b305cc4c3404f80fe011a01ec04f094d00b6000803c804b01e4017400f801a003c0308ba2801f009431e916d23b2003c0bd8016804b02040258785005a013402d872f0e161d0439c8059004900b6025878524ea268c4cf895310ee020c0428059005a0122042c04b0e5e1d1402d80290092304425f80388107020c0259275134224a431a803f0b7a5bdc175803881070a6c0259275133e21dc3c2802d87b2016c1eb933b0e16009603c8801010618744d3887b1346246c0128b9317322c943fd83f7167e00b43de4083a4ea4d0c593405b80961f8c1ec800d107626348df86a30102200493a9343230a2c9c310800e80b3136c223405588a6180401f4001800200c2028cf250071000601f800d0df600042fc80408003000400680828003003437d803f011201342dd8771010a0f1402385d310220004189856b0ada093422f800300aa072c12e81cf00b6216c02891990b9a18a40e2804a80ab1dc41e287491066027c04a81bd00aa0632001c25304ae000a000c7e7100a157c01d882f006a018c18391c7010e25fc02c8973088a0002044c03b001a20cc2b280472afe0f7402b8049296a00d2043c805238e1fd44bf4085801a0042041c5cb2ac1012e5bf861d00950206003800b00cb54bc0354025804a18745ce402580ca002c0e0808107b21da4784861d15361d045cd84a9004a01e2040c6170df6002c042898d237e4d0c041863d1712231c59140658016070442183930c42019404086350106267c43b808587ae187403c83a716fd020e00593430c3a2a6c5928b9b16fe4834b6440818c3a2e4a011c0230a7a00c2011c8170fae15a408b802306f217da03fc61d173d01f61fa803a80f701441bc801280f318745844071a3a626544c9898d266e237c8f38071078501de3ba82f10496253c13f84071a4501d63a5877518820bc4a0096670255005e31e853d0ee6288c00b8a93019d01ce1e5839e80e309143a083d3018e0caa00dc83504ee14bc191846113fa5c6a001c8350262000a003c0070035010e003804280bb001c02e406b800e2e9202ac00700a901a6003935080cf001c05d4063800e0bda030c0072ed10166003922c80af001c99e4031800e00c2028c00707d901360038bb08097001c5c74049800e2cd2023c00717cd01060038bbe807f001c5d0403d800e2faa01dc00716cd00e60038bdc806b001c5a74033800e2dea017c007163100a60038bd4804f001c3dc40258ede0b4a00ec00707d500660038868802b001c31d80a28027001c1f7400b800e028a004c803143500061f38000800f007400386fb0c2202ca003c00b003a1a5c0de80070df60024009949d002a216c04d802f221e4c1c30a83c8802b051c00e81bd0df6002402580150ea612a419885d319fe0a1467b88590071005600e81bd0df6012c026400b803a1a5c0de800b000e1bec0258b3d169a00140098b4b002a5b7c60e4015968200fc1ed401390be001a005c027000f007437d800700162fa400a8c8716a1002e00e80070d2e06f402580190016195c13680048017007437d804b0052004c88a826d0015006600e8697037a012c0128019005328941989568804b007486b8004803300740de8697000e1becb8c8019222a0f441368c1c8033007437d804b002731a4316801904da2cf2003c01d0d2e06f4004804b000e004c01284a924520e94014809b252d00a632b8a252239004e00383e10079001e02580071722007434b86fb17d200545a8826d176618a42df8029180d001e0038747003a1a5c0de86fb0012012c00983e7006618b404d82a1223a100c13687752d4a185401c84710952449c5b7845316e900ce00e801307ce1bec34b804b171a09b45128b810b7e00a401a401380960f940098b3d00662e32009c01d0df6004c00383b90d2e) (q (ReplayFast.packedGroup 5 0x475c02587ff009e1f8c0078393008a0f64015876924d2309c035899f0e1a0aa48ef40038002013c3f1800f0726002400180250102005c015804b0ed22004613861d00d61ce459f8b990952028c9f280870035003e0358003011e0092004c003004a0024047800107b20e4c18f801d000e003400180250012092c41a807f012201dc04280790116026c03a809309ee013c1ac820f293e047407b80a507020be468140098002007c0008393060e003402283c70c3a23e415880010fde0f6447788df009e0e049de819f0659000e00480190002002437d82450e82000c0088b9f07ae26544c989991252251c43d80830026003c5924013862615740008b9f0fc620cc20088d300c218845cd880300260cc409a8b92802759dc9e1804b105a2e52008c00100120042001c0090006017c59f40118c1e1bea007c3f32379000e12f800100121bec8e9807103b2264c4c691e7078658dc1f88083000646cc310800f0c9200442fc8b99011a2c92008cb29011a2eda007c947001e02345cc8bd3013e2ea2007cb1d1666471c59340098002002402586bb005500260158001009e0f5c4c691e707ea25dc0b989870015000e0278001004a474c4c989470702000c0408bab119e2e6a001c381000200948e9898d23ce200c0298003001202040158d2d0409002600091d31326251c401838100a626348f387ef00120064041833116ae0f0c18383f12cee4f0c02580731729000e0018005801e002a001c0a701420062000c00300a2004c002802d008e20049a18049000200543c09427002249a41f888470c42008a00ac5d7106e205c2b284af034201ec52480268003004c002802d008e20040288011108e00040078042802700b400880471002001403e9268800b001401a800304da002a002c047000a01244d3887b1342251c016880107ee47142dc8013277a015c036806a8027000c02393bd035e015c00a8686800b001401d88371342251c023802d07f6008401a8013013a28840524021800a00eca1388370006205c0bb826d027a0104acf803d0c1200ca009c0050076175c18f8012800b002c0168005000609b401a8047100200445094005800605cc01480410042159413680050be100a61c980668043000c03280408023000c016876b0ed21d8c024804b239600e2001c03f005a00443b180390ed60124a5286e1004205cca13803b0e1e0134023882b11963e544be91bf00050046026802d008e0044025806924ea26840148039013e00fa014c02d009a00440259275134224a40348055008d0046014802f00220164010402f805200cc3048040805300bc014804d008e0004016803f0b7a) (ReplayFast.packedGroup 1 0x2001c002804e8003000c000861d16ad000e0058001003e003400080030f9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38512 : (runProg 6 (evenMask 217) (s38512,get4 s38512 0) p38512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h46 h64 h78 h79 h91 h96 h106 h124 h128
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
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s38512 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3000 57),Z6889,(R u1 Z4 1)⟩,⟨Z940,Z4142,Z940,Z940⟩,⟨(R u91 Z1597 91),Z5087,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u46 Z2353 46),(R Z5860 u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u68 Z171 68),Z3352,Z7165,(R u68 Z171 68)⟩,⟨Z1116,Z4506,Z1116,Z1116⟩,⟨(R u4 Z1834 4),Z5312,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2498,Z6170,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z379 68),Z3620,Z7434,(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),(R (R Z4905 u15 15) u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2011,Z5655,Z2011,Z2011⟩,⟨(R Z2714 u124 124),Z6402,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3860,Z7694,(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1407 32),(R (R Z5003 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2189,(R Z5768 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2848 117),Z6634,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3074 u64 64),Z6996,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z4198,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨Z2401,Z5974,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z219 65),Z3420,Z7252,(R u65 Z219 65)⟩,⟨Z1134,(R Z4568 u106 106),Z1134,Z1134⟩,⟨(R u53 Z1879 53),(R Z5373 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2582,Z6226,Z2582,Z2582⟩⟩,⟨⟨Z436,Z3691,Z7465,Z436⟩,⟨Z1290,(R (R Z4925 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2036,Z5681,Z2036,Z2036⟩,⟨(R u117 Z2744 117),Z6457,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z666 14),Z3883,Z7803,(R u14 Z666 14)⟩,⟨Z1474,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1474,Z1474⟩,⟨Z2228,(R (R Z5786 u106 106) u124 124),Z2228,Z2228⟩,⟨Z2898,Z6732,Z2898,Z2898⟩⟩⟩,⟨⟨⟨Z88,(R Z3209 u110 110),Z7071,Z88⟩,⟨Z1023,Z4282,Z1023,Z1023⟩,⟨Z1744,Z5201,Z1744,Z1744⟩,⟨Z2432,Z6042,Z2432,Z2432⟩⟩,⟨⟨Z291,Z3503,Z7317,Z291⟩,⟨Z1166,Z4614,Z1166,Z1166⟩,⟨(R u46 Z1935 46),Z5402,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2613,Z6294,Z2613,Z2613⟩⟩,⟨⟨Z523,Z3762,Z7540,Z523⟩,⟨Z1329,(R (R Z4943 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2066,Z5704,Z2066,Z2066⟩,⟨(R u53 Z2762 53),Z6509,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4076 u15 15) u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1504 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2254,Z5813,Z2254,Z2254⟩,⟨(R u121 Z2930 121),Z6774,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u128 Z3293 128),Z7113,(R u4 Z155 4)⟩,⟨Z1088,(R Z4410 u124 124),Z1088,Z1088⟩,⟨Z1802,(R (R Z5274 u106 106) u124 124),Z1802,Z1802⟩,⟨(R u46 Z2458 46),Z6114,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u4 Z341 4),Z3568,Z7386,(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R Z4682 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1976 u110 110),Z5526,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2666,Z6340,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z577 68),Z3806,Z7649,(R u68 Z577 68)⟩,⟨(R u91 Z1376 91),(R (R Z4974 u15 15) u79 79),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2810 53),Z6557,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z890,(R (R Z4100 u15 15) u79 79),Z890,Z890⟩,⟨Z1533,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1533,Z1533⟩,⟨(R u46 Z2299 46),(R Z5836 u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3011 57),Z6930,(R u1 Z12 1)⟩,⟨(R u91 Z945 91),Z4162,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u32 Z1609 32),Z5137,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5865,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩⟩,⟨⟨Z175,Z3359,Z7191,Z175⟩,⟨Z1120,Z4520,Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z5338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2507,Z6186,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z398 1),Z3637,Z7439,(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2020,(R Z5663 u106 106),Z2020,Z2020⟩,⟨(R Z2718 u124 124),Z6412,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u14 Z653 14),Z3866,Z7725,(R u14 Z653 14)⟩,⟨(R u32 Z1413 32),(R (R Z5007 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2207,(R Z5773 u106 106),Z2207,Z2207⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u53 Z3110 53) 57),Z7043,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4226,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),Z5171,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,Z5989,Z2406,Z2406⟩⟩,⟨⟨(R u14 Z237 14),Z3427,Z7270,(R u14 Z237 14)⟩,⟨Z1151,(R (R Z4578 u106 106) u124 124),Z1151,Z1151⟩,⟨(R u117 Z1905 117),(R Z5381 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2598,Z6246,Z2598,Z2598⟩⟩,⟨⟨Z469,Z3719,Z7474,Z469⟩,⟨Z1305,(R (R Z4929 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2051,Z5687,Z2051,Z2051⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z3898 u15 15) u79 79),Z7821,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1479,(R (R Z5023 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2234,Z5792,Z2234,Z2234⟩,⟨(R u128 Z2903 128),Z6738,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3233 u64 64),Z7076,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z4294,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1762 u106 106),Z5228,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2439,Z6058,Z2439,Z2439⟩⟩,⟨⟨(R Z306 u15 15),Z3528,Z7334,(R Z306 u15 15)⟩,⟨Z1174,(R Z4640 u124 124),Z1174,Z1174⟩,⟨(R u46 Z1944 46),Z5407,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2636,Z6305,Z2636,Z2636⟩⟩,⟨⟨Z546,Z3780,Z7609,Z546⟩,⟨Z1335,(R (R Z4947 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2071,(R Z5709 u106 106),Z2071,Z2071⟩,⟨(R u117 Z2782 117),Z6526,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u14 Z1508 14),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2266,Z5821,Z2266,Z2266⟩,⟨(R u121 Z2934 121),Z6783,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u128 (R (R Z3313 u96 96) u124 124) 128),Z7122,(R u68 Z159 68)⟩,⟨Z1098,(R Z4474 u106 106),Z1098,Z1098⟩,⟨Z1813,Z5291,Z1813,Z1813⟩,⟨(R u46 Z2465 46),Z6126,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u4 Z351 4),Z3587,Z7400,(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),Z4694,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1984,(R Z5547 u106 106),Z1984,Z1984⟩,⟨Z2671,Z6358,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z586 68),Z3828,Z7658,(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R (R Z4978 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2125 121),(R Z5755 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2820 53),Z6577,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z899,(R (R Z4106 u15 15) u79 79),Z899,Z899⟩,⟨(R Z1548 u96 96),(R (R (R Z5055 u15 15) u79 79) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2334,Z5841,Z2334,Z2334⟩,⟨(R u57 Z2950 57),Z6839,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u91 Z3038 91) 121),Z6943,(R u1 Z16 1)⟩,⟨(R u91 Z958 91),Z4171,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u32 Z1617 32),(R Z5149 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5870 u124 124),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3384,Z7212,(R u65 Z202 65)⟩,⟨Z1124,Z4538,Z1124,Z1124⟩,⟨(R u68 Z1857 68),Z5357,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6202,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3644,Z7447,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z4915 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2025,(R Z5667 u106 106),Z2025,Z2025⟩,⟨(R u53 Z2729 53),Z6430,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3875,Z7751,(R u14 Z657 14)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5011 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2216,(R Z5777 u106 106),Z2216,Z2216⟩,⟨(R Z2884 u64 64),Z6678,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u117 Z3136 117) 121),Z7057,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4242 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,Z5182,Z1706,Z1706⟩,⟨Z2413,Z6002,Z2413,Z2413⟩⟩,⟨⟨Z264,Z3489,Z7295,Z264⟩,⟨Z1157,Z4600,Z1157,Z1157⟩,⟨(R u117 Z1913 117),(R Z5387 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2602,Z6258,Z2602,Z2602⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3735,Z7481,(R (R Z491 u78 78) u106 106)⟩,⟨Z1316,(R (R Z4933 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2055,Z5694,Z2055,Z2055⟩,⟨(R u53 Z2754 53),Z6482,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R (R Z4052 u15 15) u79 79),Z7846,(R u32 (R u14 Z772 14) 32)⟩,⟨Z1496,(R (R Z5027 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨(R u57 Z2914 57),Z6742,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 Z3242 128),Z7084,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4310,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1777,Z5257,Z1777,Z1777⟩,⟨(R Z2449 u79 79),Z6077,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R Z329 u79 79),Z3536,Z7353,(R Z329 u79 79)⟩,⟨Z1179,(R Z4662 u124 124),Z1179,Z1179⟩,⟨Z1963,Z5411,Z1963,Z1963⟩,⟨Z2647,Z6310,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z555 4),Z3787,Z7638,(R u4 Z555 4)⟩,⟨Z1339,(R (R Z4951 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2077,Z5721,Z2077,Z2077⟩,⟨(R u117 Z2786 117),Z6541,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z859,(R (R Z4085 u15 15) u79 79),Z859,Z859⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5043 u15 15) u79 79),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2275,Z5826,Z2275,Z2275⟩,⟨(R u121 Z2938 121),Z6788,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3319,Z7129,(R u68 Z163 68)⟩,⟨Z1104,Z4491,Z1104,Z1104⟩,⟨Z1817,(R Z5300 u124 124),Z1817,Z1817⟩,⟨(R Z2479 u64 64),Z6138,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3594,Z7423,(R u68 Z365 68)⟩,⟨Z1212,Z4702,Z1212,Z1212⟩,⟨Z1998,(R Z5556 u124 124),Z1998,Z1998⟩,⟨Z2689,Z6370,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z592 68),Z3833,Z7673,(R u68 Z592 68)⟩,⟨(R u91 Z1388 91),(R (R Z4994 u15 15) u79 79),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2138,(R Z5760 u106 106),Z2138,Z2138⟩,⟨(R u117 Z2834 117),Z6602,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z908,(R (R Z4113 u15 15) u79 79),Z908,Z908⟩,⟨Z1553,Z5065,Z1553,Z1553⟩,⟨(R Z2344 u110 110),Z5846,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z2954 57),Z6845,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3060,Z6973,(R u65 Z22 65)⟩,⟨(R u4 Z973 4),Z4182,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5156 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u46 Z2365 46),Z5958,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3390,Z7238,(R u65 Z212 65)⟩,⟨Z1128,(R Z4556 u106 106),Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z5366,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6212,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3683,Z7455,(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4919 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2029,(R Z5671 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2738 117),Z6450,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z3879,Z7760,(R u46 (R u14 Z662 14) 46)⟩,⟨Z1469,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨Z2222,(R Z5782 u106 106),Z2222,Z2222⟩,⟨(R u128 Z2893 128),Z6713,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3158,Z7065,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),Z4266,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1735,Z5188,Z1735,Z1735⟩,⟨(R Z2425 u15 15),Z6022,(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨Z277,Z3496,Z7301,Z277⟩,⟨Z1162,(R Z4609 u124 124),Z1162,Z1162⟩,⟨Z1924,Z5396,Z1924,Z1924⟩,⟨Z2608,Z6274,Z2608,Z2608⟩⟩,⟨⟨(R Z515 u15 15),Z3741,Z7510,(R Z515 u15 15)⟩,⟨Z1325,(R (R Z4938 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2061,Z5698,Z2061,Z2061⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4060 u15 15) u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1500,(R (R Z5031 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨(R u57 Z2922 57),Z6764,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u128 Z3246 128),Z7108,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),Z4394,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,(R Z5269 u106 106),Z1789,Z1789⟩,⟨(R Z2453 u79 79),Z6094,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z334,Z3550,Z7368,Z334⟩,⟨(R u32 Z1184 32),Z4676,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1972 u110 110),(R Z5415 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2660,Z6326,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z563 4),Z3799,Z7644,(R u4 Z563 4)⟩,⟨(R u91 Z1372 91),(R (R Z4970 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2081,Z5738,Z2081,Z2081⟩,⟨Z2806,Z6548,Z2806,Z2806⟩⟩,⟨⟨Z882,(R (R Z4092 u15 15) u79 79),Z882,Z882⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5047 u15 15) u79 79),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5831,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2942 121),Z6800,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3337,Z7135,(R u68 Z167 68)⟩,⟨Z1110,Z4498,Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z5306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2488 128),Z6148,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3615,Z7428,(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),Z4720,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2007,(R Z5574 u124 124),Z2007,Z2007⟩,⟨Z2696,Z6382,Z2696,Z2696⟩⟩,⟨⟨Z644,Z3841,Z7688,Z644⟩,⟨(R u91 Z1392 91),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2149 46),(R Z5764 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u117 Z2844 117),Z6618,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z915,(R (R Z4120 u15 15) u79 79),Z915,Z915⟩,⟨Z1568,Z5074,Z1568,Z1568⟩,⟨(R u46 Z2349 46),Z5855,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 Z2979 121),Z6869,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3001 57),Z6902,(R u1 Z5 1)⟩,⟨(R Z941 u27 27),Z4143,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5114,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u46 Z2354 46),(R Z5861 u124 124),(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u68 Z172 68),Z3353,Z7170,(R u68 Z172 68)⟩,⟨Z1117,Z4509,Z1117,Z1117⟩,⟨(R u4 Z1836 4),(R Z5330 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u128 Z2499 128),Z6174,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z387,Z3632,Z7435,Z387⟩,⟨(R Z1234 u96 96),(R (R Z4907 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2012,(R Z5660 u124 124),Z2012,Z2012⟩,⟨Z2715,Z6404,Z2715,Z2715⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3861,Z7700,(R (R Z649 u78 78) u79 79)⟩,⟨Z1409,(R (R Z5004 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2194,(R Z5769 u106 106),Z2194,Z2194⟩,⟨Z2857,Z6642,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3075 u64 64),Z7025,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z4206,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),Z5167,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,Z5978,Z2402,Z2402⟩⟩,⟨⟨Z225,Z3422,Z7254,Z225⟩,⟨Z1135,(R Z4570 u106 106),Z1135,Z1135⟩,⟨(R u53 Z1885 53),(R Z5376 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2584,Z6234,Z2584,Z2584⟩⟩,⟨⟨Z440,Z3694,Z7468,Z440⟩,⟨Z1299,(R (R Z4926 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2038,(R Z5684 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2745 117),Z6458,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z3884,Z7805,(R u46 (R u14 Z667 14) 46)⟩,⟨Z1475,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1475,Z1475⟩,⟨Z2230,(R (R Z5787 u106 106) u124 124),Z2230,Z2230⟩,⟨(R u128 Z2899 128),Z6733,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3211,Z7072,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z4286,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1750,Z5202,Z1750,Z1750⟩,⟨Z2433,Z6046,Z2433,Z2433⟩⟩,⟨⟨(R Z302 u15 15),Z3505,Z7329,(R Z302 u15 15)⟩,⟨Z1167,Z4632,Z1167,Z1167⟩,⟨Z1937,Z5403,Z1937,Z1937⟩,⟨Z2623,Z6298,Z2623,Z2623⟩⟩,⟨⟨(R u91 Z529 91),Z3775,Z7568,(R u91 Z529 91)⟩,⟨Z1330,(R (R Z4944 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2067,(R Z5706 u124 124),Z2067,Z2067⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4077 u15 15) u79 79),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1505,(R (R Z5036 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2256,(R Z5815 u124 124),Z2256,Z2256⟩,⟨(R u121 Z2931 121),Z6776,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u128 Z3298 128),Z7118,(R u4 Z156 4)⟩,⟨Z1090,(R Z4411 u124 124),Z1090,Z1090⟩,⟨Z1803,Z5284,Z1803,Z1803⟩,⟨Z2459,Z6118,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z345 4),Z3570,Z7389,(R u4 Z345 4)⟩,⟨(R u32 Z1197 32),(R Z4684 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨Z2667,Z6342,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z580 68),Z3823,Z7650,(R u68 Z580 68)⟩,⟨(R u91 Z1377 91),(R (R Z4975 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2095 57),Z5746,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2817 53),Z6561,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z894,(R (R Z4101 u15 15) u79 79),Z894,Z894⟩,⟨Z1535,(R (R Z5052 u15 15) u79 79),Z1535,Z1535⟩,⟨(R u46 Z2302 46),Z5837,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z2947 57),Z6827,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3013 57),Z6934,(R u1 Z13 1)⟩,⟨(R u91 Z948 91),Z4166,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u32 Z1611 32),(R Z5138 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5866 u124 124),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3373,Z7192,(R u1 Z176 1)⟩,⟨Z1121,Z4526,Z1121,Z1121⟩,⟨(R u68 Z1851 68),Z5352,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6193,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z401 1),Z3639,Z7441,(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),(R (R Z4912 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2021,(R Z5664 u106 106),Z2021,Z2021⟩,⟨(R u53 Z2724 53),Z6414,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z654 14),Z3868,Z7736,(R u14 Z654 14)⟩,⟨(R Z1418 u27 27),(R (R Z5008 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2210,(R Z5774 u106 106),Z2210,Z2210⟩,⟨(R Z2880 u64 64),Z6662,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u53 Z3116 53) 57),Z7048,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4230,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),Z5173,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2407,Z5990,Z2407,Z2407⟩⟩,⟨⟨(R u14 Z243 14),Z3428,Z7275,(R u14 Z243 14)⟩,⟨Z1153,(R (R Z4580 u106 106) u124 124),Z1153,Z1153⟩,⟨(R u117 Z1907 117),Z5382,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2599,Z6250,Z2599,Z2599⟩⟩,⟨⟨(R Z487 u78 78),Z3725,Z7476,(R Z487 u78 78)⟩,⟨Z1310,(R (R Z4930 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2052,Z5688,Z2052,Z2052⟩,⟨(R u117 Z2751 117),Z6470,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z3955,Z7824,(R u46 (R u14 Z671 14) 46)⟩,⟨Z1481,(R (R Z5024 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2235,Z5794,Z2235,Z2235⟩,⟨Z2904,Z6739,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3234 u64 64),Z7077,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z4298,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1763 u106 106),Z5231,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2441,Z6061,Z2441,Z2441⟩⟩,⟨⟨Z317,Z3530,Z7340,Z317⟩,⟨Z1176,Z4642,Z1176,Z1176⟩,⟨Z1954,Z5408,Z1954,Z1954⟩,⟨Z2639,Z6306,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z548 4),Z3783,Z7633,(R u4 Z548 4)⟩,⟨Z1336,(R (R Z4948 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2072,(R Z5716 u106 106),Z2072,Z2072⟩,⟨(R u117 Z2783 117),Z6533,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1509,(R (R Z5040 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2267,Z5822,Z2267,Z2267⟩,⟨(R u121 Z2935 121),Z6784,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7123,(R u68 Z160 68)⟩,⟨Z1100,Z4478,Z1100,Z1100⟩,⟨Z1814,Z5297,Z1814,Z1814⟩,⟨(R u46 Z2467 46),Z6129,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z352 4),Z3589,Z7401,(R u4 Z352 4)⟩,⟨Z1205,Z4696,Z1205,Z1205⟩,⟨Z1986,Z5552,Z1986,Z1986⟩,⟨Z2673,Z6361,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z587 68),Z3829,Z7661,(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R (R Z4991 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2126 121),(R Z5756 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2821 53),Z6578,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z901,(R (R Z4108 u15 15) u79 79),Z901,Z901⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5056 u15 15) u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2336,Z5842,Z2336,Z2336⟩,⟨(R u57 Z2951 57),Z6840,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3039 121),Z6965,(R u1 Z18 1)⟩,⟨(R u91 Z961 91),Z4174,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u32 Z1618 32),(R Z5152 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u46 Z2362 46),Z5895,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3385,Z7224,(R u65 Z206 65)⟩,⟨Z1125,(R Z4542 u124 124),Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5358,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6204,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3647,Z7448,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,(R Z5668 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2732 53),Z6432,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z3876,Z7754,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1447,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2219,(R Z5778 u106 106),Z2219,Z2219⟩,⟨(R Z2885 u64 64),Z6682,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 (R u117 Z3142 117) 121),Z7058,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z4246,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨Z2415,Z6006,Z2415,Z2415⟩⟩,⟨⟨Z270,Z3491,Z7296,Z270⟩,⟨Z1158,Z4602,Z1158,Z1158⟩,⟨(R u117 Z1914 117),Z5389,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2604,Z6262,Z2604,Z2604⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3737,Z7496,(R (R Z492 u78 78) u106 106)⟩,⟨Z1319,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1319,Z1319⟩,⟨Z2056,(R Z5695 u124 124),Z2056,Z2056⟩,⟨(R u53 Z2755 53),Z6486,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4054 u15 15) u79 79),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1497,(R (R Z5028 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2239,(R Z5804 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2916 57),Z6745,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u128 Z3243 128),Z7086,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4374,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1782,(R Z5258 u106 106),Z1782,Z1782⟩,⟨(R Z2450 u79 79),Z6078,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z330,Z3538,Z7357,Z330⟩,⟨Z1180,Z4670,Z1180,Z1180⟩,⟨Z1966,(R Z5412 u124 124),Z1966,Z1966⟩,⟨Z2648,Z6314,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z557 4),Z3789,Z7640,(R u4 Z557 4)⟩,⟨Z1340,(R (R Z4967 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2078,Z5728,Z2078,Z2078⟩,⟨(R u117 Z2787 117),Z6542,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z864,(R (R Z4086 u15 15) u79 79),Z864,Z864⟩,⟨(R u32 Z1513 32),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5827,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 Z2939 121),Z6790,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3325,Z7131,(R u68 Z164 68)⟩,⟨Z1105,Z4492,Z1105,Z1105⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨Z2485,Z6142,Z2485,Z2485⟩⟩,⟨⟨(R u68 Z366 68),Z3596,Z7424,(R u68 Z366 68)⟩,⟨Z1218,Z4704,Z1218,Z1218⟩,⟨Z2000,Z5566,Z2000,Z2000⟩,⟨Z2690,Z6374,Z2690,Z2690⟩⟩,⟨⟨Z599,Z3835,Z7679,Z599⟩,⟨(R u91 Z1389 91),(R (R Z4995 u15 15) u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2140,(R Z5761 u106 106),Z2140,Z2140⟩,⟨(R u117 Z2835 117),Z6606,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z911,(R (R Z4114 u15 15) u79 79),Z911,Z911⟩,⟨(R u32 Z1555 32),Z5066,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2345 u110 110),(R Z5851 u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z2955 57),Z6846,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3066,Z6977,(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4186,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5157,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u46 (R u14 Z2366 14) 46),Z5962,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3412,Z7243,(R u65 Z213 65)⟩,⟨Z1129,(R Z4562 u106 106),Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z5367,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z428 65),Z3684,Z7456,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z4920 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z5675,Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6453,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z663 14),Z3880,Z7782,(R u14 Z663 14)⟩,⟨Z1470,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1470,Z1470⟩,⟨Z2223,(R (R Z5783 u106 106) u124 124),Z2223,Z2223⟩,⟨(R u128 Z2894 128),Z6716,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3180 u64 64),Z7066,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z4270,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1736,Z5189,Z1736,Z1736⟩,⟨Z2428,Z6030,Z2428,Z2428⟩⟩,⟨⟨(R Z279 u78 78),Z3498,Z7302,(R Z279 u78 78)⟩,⟨Z1163,(R Z4610 u124 124),Z1163,Z1163⟩,⟨(R u46 Z1926 46),Z5397,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2609,Z6282,Z2609,Z2609⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3754,Z7512,(R (R Z518 u15 15) u27 27)⟩,⟨Z1326,(R (R Z4940 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2062,(R Z5699 u124 124),Z2062,Z2062⟩,⟨(R u53 Z2759 53),Z6498,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4066 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R (R Z5032 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2243,(R Z5808 u124 124),Z2243,Z2243⟩,⟨(R u57 Z2927 57),Z6767,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u128 Z3247 128),Z7109,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z4398,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1790,(R Z5271 u106 106),Z1790,Z1790⟩,⟨Z2454,Z6102,Z2454,Z2454⟩⟩,⟨⟨(R u4 Z335 4),Z3563,Z7374,(R u4 Z335 4)⟩,⟨Z1186,Z4678,Z1186,Z1186⟩,⟨Z1973,(R Z5416 u124 124),Z1973,Z1973⟩,⟨Z2661,Z6328,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z564 4),Z3800,Z7645,(R u4 Z564 4)⟩,⟨(R u91 Z1373 91),(R (R Z4971 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2082,Z5739,Z2082,Z2082⟩,⟨(R u53 Z2807 53),Z6549,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z885,(R (R Z4094 u15 15) u79 79),Z885,Z885⟩,⟨Z1518,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1518,Z1518⟩,⟨(R Z2293 u124 124),(R Z5832 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2943 121),Z6818,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3339,Z7143,(R u68 Z168 68)⟩,⟨Z1113,Z4499,Z1113,Z1113⟩,⟨(R u4 Z1828 4),Z5308,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2489,Z6150,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z373 68),Z3616,Z7429,(R u68 Z373 68)⟩,⟨(R Z1230 u96 96),(R Z4722 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2008,(R Z5578 u124 124),Z2008,Z2008⟩,⟨Z2699,Z6384,Z2699,Z2699⟩⟩,⟨⟨Z645,Z3854,Z7689,Z645⟩,⟨(R u91 Z1393 91),(R (R Z5000 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2151,(R (R Z5765 u106 106) u124 124),Z2151,Z2151⟩,⟨(R u117 Z2845 117),Z6620,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z916,Z4122,Z916,Z916⟩,⟨(R u91 Z1590 91),Z5080,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u46 Z2350 46),Z5856,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z2981 121),Z6871,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3002 57),Z6914,(R u1 Z7 1)⟩,⟨(R Z942 u27 27),(R Z4150 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u32 Z1607 32),Z5131,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5862,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3355,Z7185,(R u68 Z173 68)⟩,⟨Z1118,Z4511,Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z5331,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u128 Z2500 128),Z6178,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3633,Z7437,(R u1 Z389 1)⟩,⟨Z1235,(R (R Z4909 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2014,Z5661,Z2014,Z2014⟩,⟨(R Z2716 u124 124),Z6409,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z650 u78 78),Z3862,Z7707,(R Z650 u78 78)⟩,⟨Z1410,(R (R Z5005 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2196,(R Z5770 u106 106),Z2196,Z2196⟩,⟨Z2859,Z6646,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3076,Z7028,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z4210,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),Z5168,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2403,Z5982,Z2403,Z2403⟩⟩,⟨⟨Z228,Z3424,Z7262,Z228⟩,⟨Z1137,(R Z4572 u106 106),Z1137,Z1137⟩,⟨(R u117 Z1900 117),(R (R Z5379 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2585,Z6238,Z2585,Z2585⟩⟩,⟨⟨(R u14 Z459 14),Z3696,Z7469,(R u14 Z459 14)⟩,⟨Z1300,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1300,Z1300⟩,⟨Z2040,Z5685,Z2040,Z2040⟩,⟨(R u117 Z2747 117),Z6459,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z3885,Z7806,(R u46 (R u14 Z668 14) 46)⟩,⟨Z1476,(R (R Z5021 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2232,(R Z5788 u106 106),Z2232,Z2232⟩,⟨Z2901,Z6736,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3231,Z7073,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z4288,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1760 u106 106),Z5207,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2435,Z6050,Z2435,Z2435⟩⟩,⟨⟨(R Z303 u15 15),Z3506,Z7332,(R Z303 u15 15)⟩,⟨Z1169,Z4636,Z1169,Z1169⟩,⟨(R u46 Z1939 46),Z5404,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2634,Z6300,Z2634,Z2634⟩⟩,⟨⟨(R u91 Z535 91),Z3776,Z7580,(R u91 Z535 91)⟩,⟨Z1331,(R (R Z4945 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2068,Z5707,Z2068,Z2068⟩,⟨(R u117 Z2780 117),Z6514,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z811,(R (R Z4078 u15 15) u79 79),Z811,Z811⟩,⟨(R u14 Z1506 14),(R (R Z5037 u15 15) u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2258,Z5817,Z2258,Z2258⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u128 Z3304 128),Z7119,(R u4 Z157 4)⟩,⟨Z1093,Z4414,Z1093,Z1093⟩,⟨Z1805,Z5288,Z1805,Z1805⟩,⟨Z2461,Z6121,Z2461,Z2461⟩⟩,⟨⟨(R u4 Z346 4),Z3581,Z7390,(R u4 Z346 4)⟩,⟨Z1198,Z4686,Z1198,Z1198⟩,⟨Z1981,Z5535,Z1981,Z1981⟩,⟨Z2668,Z6350,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z581 68),Z3826,Z7655,(R u68 Z581 68)⟩,⟨(R u91 Z1378 91),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2121 121),(R Z5751 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2818 53),Z6562,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z895,(R (R Z4102 u15 15) u79 79),Z895,Z895⟩,⟨Z1544,(R (R Z5053 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2321,Z5838,Z2321,Z2321⟩,⟨(R u57 Z2948 57),Z6830,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z3036 121),Z6935,(R u1 Z14 1)⟩,⟨(R u91 Z952 91),Z4167,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u32 Z1612 32),Z5141,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u46 Z2359 46),(R Z5867 u124 124),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3375,Z7197,(R u1 Z180 1)⟩,⟨Z1122,Z4530,Z1122,Z1122⟩,⟨(R u68 Z1853 68),(R Z5353 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6194,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3641,Z7442,(R u1 Z402 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4913 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2022,(R Z5665 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z655 14),Z3873,Z7743,(R u14 Z655 14)⟩,⟨(R u91 Z1422 91),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2212,(R Z5775 u106 106),Z2212,Z2212⟩,⟨(R Z2881 u64 64),Z6664,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u53 Z3122 53) 57),Z7053,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),Z5177,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2409,Z5994,Z2409,Z2409⟩⟩,⟨⟨(R u14 Z248 14),Z3430,Z7280,(R u14 Z248 14)⟩,⟨Z1155,(R Z4582 u106 106),Z1155,Z1155⟩,⟨(R u117 Z1909 117),Z5383,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2600,Z6253,Z2600,Z2600⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3729,Z7477,(R (R Z488 u78 78) u106 106)⟩,⟨Z1311,(R (R Z4931 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2053,Z5691,Z2053,Z2053⟩,⟨(R u117 Z2752 117),Z6474,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z3971,Z7834,(R u46 (R u14 Z672 14) 46)⟩,⟨Z1487,(R (R Z5025 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2236,Z5795,Z2236,Z2236⟩,⟨(R u128 Z2905 128),Z6740,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3235 u64 64),Z7079,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4302 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u106 106),(R Z5248 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2444,Z6070,Z2444,Z2444⟩⟩,⟨⟨Z323,Z3531,Z7344,Z323⟩,⟨Z1177,Z4652,Z1177,Z1177⟩,⟨Z1957,(R Z5409 u124 124),Z1957,Z1957⟩,⟨Z2645,Z6307,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z551 4),Z3784,Z7634,(R u4 Z551 4)⟩,⟨Z1337,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1337,Z1337⟩,⟨Z2073,Z5719,Z2073,Z2073⟩,⟨(R u117 Z2784 117),Z6537,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u14 Z1510 14),(R (R Z5041 u15 15) u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2268,Z5823,Z2268,Z2268⟩,⟨(R u121 Z2936 121),Z6786,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z7126,(R u68 Z161 68)⟩,⟨Z1102,Z4480,Z1102,Z1102⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨(R u46 Z2469 46),Z6130,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z353 4),Z3591,Z7403,(R u4 Z353 4)⟩,⟨Z1209,(R Z4698 u124 124),Z1209,Z1209⟩,⟨Z1992,Z5553,Z1992,Z1992⟩,⟨Z2677,Z6362,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z589 68),Z3830,Z7668,(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2128 121),(R (R Z5758 u106 106) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2822 53),Z6582,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z903,(R (R (R Z4110 u15 15) u79 79) u124 124),Z903,Z903⟩,⟨(R (R Z1550 u78 78) u96 96),Z5057,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2339,Z5843,Z2339,Z2339⟩,⟨(R u57 Z2952 57),Z6842,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u91 Z3040 91) 121),Z6971,(R u65 Z20 65)⟩,⟨Z966,Z4175,Z966,Z966⟩,⟨(R u32 Z1620 32),(R Z5153 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5914,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3386,Z7228,(R u65 Z207 65)⟩,⟨Z1126,Z4546,Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z5359,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3649,Z7450,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4917 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2027,(R (R Z5669 u106 106) u124 124),Z2027,Z2027⟩,⟨(R u53 Z2736 53),Z6438,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z660 14),Z3877,Z7756,(R u14 Z660 14)⟩,⟨Z1450,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1450,Z1450⟩,⟨Z2220,(R Z5779 u106 106),Z2220,Z2220⟩,⟨(R u128 Z2890 128),Z6684,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 (R u117 Z3148 117) 121),Z7059,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z4250,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1729,(R Z5184 u124 124),Z1729,Z1729⟩,⟨Z2418,Z6010,Z2418,Z2418⟩⟩,⟨⟨(R Z275 u78 78),Z3493,Z7297,(R Z275 u78 78)⟩,⟨Z1160,Z4604,Z1160,Z1160⟩,⟨(R u117 Z1917 117),Z5391,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2606,Z6266,Z2606,Z2606⟩⟩,⟨⟨Z493,Z3738,Z7502,Z493⟩,⟨Z1320,(R (R Z4935 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2058,Z5696,Z2058,Z2058⟩,⟨(R u53 Z2756 53),Z6487,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z4056 u15 15) u79 79),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨Z1498,(R (R Z5029 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2240,Z5805,Z2240,Z2240⟩,⟨(R u57 Z2918 57),Z6746,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u128 Z3244 128),Z7089,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4378,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1787,Z5266,Z1787,Z1787⟩,⟨(R Z2451 u79 79),Z6082,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R Z332 u79 79),Z3540,Z7359,(R Z332 u79 79)⟩,⟨Z1181,Z4672,Z1181,Z1181⟩,⟨Z1969,Z5413,Z1969,Z1969⟩,⟨Z2649,Z6318,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z560 4),Z3794,Z7641,(R u4 Z560 4)⟩,⟨(R u91 Z1368 91),(R (R Z4968 u15 15) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2079,Z5730,Z2079,Z2079⟩,⟨(R u117 Z2788 117),Z6545,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z871,(R (R Z4088 u15 15) u79 79),Z871,Z871⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R Z5045 u15 15) u79 79),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R Z2290 u106 106),(R Z5829 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2940 121),Z6791,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3327,Z7132,(R u68 Z165 68)⟩,⟨Z1107,Z4494,Z1107,Z1107⟩,⟨(R u4 Z1822 4),Z5303,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u128 Z2486 128),Z6145,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3613,Z7425,(R u68 Z367 68)⟩,⟨Z1221,Z4714,Z1221,Z1221⟩,⟨Z2003,Z5567,Z2003,Z2003⟩,⟨Z2693,Z6377,Z2693,Z2693⟩⟩,⟨⟨(R u14 Z609 14),Z3837,Z7680,(R u14 Z609 14)⟩,⟨(R u91 Z1390 91),(R (R Z4997 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2145,(R Z5762 u106 106),Z2145,Z2145⟩,⟨(R u117 Z2836 117),Z6610,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z913,(R (R Z4116 u15 15) u79 79),Z913,Z913⟩,⟨(R u32 Z1557 32),Z5071,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2346 u110 110),Z5853,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z2956 57),Z6851,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3072,Z6979,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4187,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5158,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5966,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3413,Z7245,(R u65 Z214 65)⟩,⟨Z1130,(R Z4564 u106 106),Z1130,Z1130⟩,⟨Z1871,Z5369,Z1871,Z1871⟩,⟨Z2576,Z6222,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3689,Z7458,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z4921 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2032,Z5679,Z2032,Z2032⟩,⟨(R u117 Z2741 117),Z6454,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z664 14),Z3881,Z7789,(R u14 Z664 14)⟩,⟨Z1471,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1471,Z1471⟩,⟨Z2224,(R Z5784 u106 106),Z2224,Z2224⟩,⟨(R u128 Z2896 128),Z6719,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3197 128),Z7068,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4274 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1738,(R Z5191 u124 124),Z1738,Z1738⟩,⟨Z2429,Z6034,Z2429,Z2429⟩⟩,⟨⟨(R Z280 u78 78),Z3500,Z7304,(R Z280 u78 78)⟩,⟨Z1164,(R Z4612 u124 124),Z1164,Z1164⟩,⟨Z1928,Z5398,Z1928,Z1928⟩,⟨Z2610,Z6284,Z2610,Z2610⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3756,Z7516,(R (R Z519 u15 15) u27 27)⟩,⟨Z1327,(R (R Z4941 u15 15) u79 79),Z1327,Z1327⟩,⟨Z2064,Z5701,Z2064,Z2064⟩,⟨(R u53 Z2760 53),Z6502,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4068 u15 15) u79 79),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2245,Z5809,Z2245,Z2245⟩,⟨(R u57 Z2928 57),Z6768,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3263,Z7110,(R u4 Z153 4)⟩,⟨Z1070,Z4406,Z1070,Z1070⟩,⟨Z1791,(R Z5272 u106 106),Z1791,Z1791⟩,⟨(R u46 Z2455 46),Z6106,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3564,Z7381,(R u4 Z339 4)⟩,⟨(R u32 Z1187 32),Z4679,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1974 u110 110),Z5417,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2663,Z6330,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z566 4),Z3801,Z7646,(R u4 Z566 4)⟩,⟨(R u91 Z1374 91),(R (R Z4972 u15 15) u79 79),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R u53 Z2808 53),Z6550,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z887,(R (R Z4096 u15 15) u79 79),Z887,Z887⟩,⟨(R u14 Z1520 14),(R (R Z5049 u15 15) u79 79),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5833,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2944 121),Z6819,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3341,Z7146,(R u68 Z169 68)⟩,⟨Z1114,(R Z4502 u124 124),Z1114,Z1114⟩,⟨(R u4 Z1831 4),Z5309,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2490 128),Z6158,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u68 Z377 68),Z3617,Z7431,(R u68 Z377 68)⟩,⟨Z1231,(R Z4726 u124 124),Z1231,Z1231⟩,⟨Z2009,(R Z5581 u124 124),Z2009,Z2009⟩,⟨Z2704,Z6390,Z2704,Z2704⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3858,Z7691,(R (R Z646 u78 78) u79 79)⟩,⟨Z1394,(R (R Z5001 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u46 Z2154 46),(R Z5766 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u117 Z2846 117),Z6622,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z917,Z4126,Z917,Z917⟩,⟨(R u91 Z1592 91),Z5081,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u46 Z2351 46),Z5858,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6876,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3010 57),Z6929,(R u1 Z8 1)⟩,⟨(R Z943 u27 27),Z4158,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u32 Z1608 32),Z5136,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u46 Z2356 46),Z5864,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3357,Z7190,(R u68 Z174 68)⟩,⟨Z1119,(R Z4514 u106 106),Z1119,Z1119⟩,⟨(R u4 Z1838 4),Z5333,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2502 u110 110),Z6182,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u1 Z392 1),Z3635,Z7438,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z4910 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z5662,Z2016,Z2016⟩,⟨(R Z2717 u124 124),Z6410,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z651 u79 79),Z3864,Z7718,(R Z651 u79 79)⟩,⟨(R u32 Z1412 32),(R (R Z5006 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2198,(R Z5772 u106 106),Z2198,Z2198⟩,⟨Z2871,Z6654,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3078 u64 64),Z7038,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4214 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),Z5170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩⟩,⟨⟨(R u14 Z230 14),Z3425,Z7269,(R u14 Z230 14)⟩,⟨Z1146,(R Z4574 u106 106),Z1146,Z1146⟩,⟨(R u117 Z1903 117),(R Z5380 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2597,Z6242,Z2597,Z2597⟩⟩,⟨⟨Z464,Z3708,Z7471,Z464⟩,⟨Z1302,(R (R Z4928 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2044,Z5686,Z2044,Z2044⟩,⟨(R u117 Z2748 117),Z6462,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z669 14),Z3886,Z7810,(R u14 Z669 14)⟩,⟨Z1478,(R (R Z5022 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2233,Z5789,Z2233,Z2233⟩,⟨(R u128 Z2902 128),Z6737,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3232 u64 64),Z7075,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4290,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1761,Z5223,Z1761,Z1761⟩,⟨Z2438,Z6054,Z2438,Z2438⟩⟩,⟨⟨Z304,Z3527,Z7333,Z304⟩,⟨Z1172,(R Z4638 u124 124),Z1172,Z1172⟩,⟨(R u46 Z1942 46),(R Z5405 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2635,Z6302,Z2635,Z2635⟩⟩,⟨⟨(R Z541 u79 79),Z3778,Z7592,(R Z541 u79 79)⟩,⟨Z1334,(R (R Z4946 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2070,(R Z5708 u106 106),Z2070,Z2070⟩,⟨(R u117 Z2781 117),Z6522,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4080 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1507,(R (R Z5038 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2264,Z5819,Z2264,Z2264⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u128 (R (R Z3312 u96 96) u124 124) 128),Z7120,(R u4 Z158 4)⟩,⟨Z1097,Z4472,Z1097,Z1097⟩,⟨Z1808,Z5290,Z1808,Z1808⟩,⟨Z2463,Z6122,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z347 4),Z3585,Z7395,(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),Z4688,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1982,(R Z5539 u124 124),Z1982,Z1982⟩,⟨Z2670,Z6354,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z583 68),Z3827,Z7657,(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),(R (R Z4977 u15 15) u79 79),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2123 121),(R Z5753 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2819 53),Z6570,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z897,(R (R Z4104 u15 15) u79 79),Z897,Z897⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5054 u15 15) u79 79) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2332,Z5839,Z2332,Z2332⟩,⟨(R u57 Z2949 57),Z6833,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3037 121),Z6940,(R u1 Z15 1)⟩,⟨(R u91 Z954 91),Z4170,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u32 Z1614 32),Z5147,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u46 Z2360 46),(R Z5869 u124 124),(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3382,Z7199,(R u1 Z186 1)⟩,⟨Z1123,Z4534,Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5356,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6196,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3642,Z7444,(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z4914 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2024,(R Z5666 u106 106),Z2024,Z2024⟩,⟨(R u53 Z2726 53),Z6425,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z3874,Z7749,(R u46 (R u14 Z656 14) 46)⟩,⟨(R u91 Z1423 91),(R (R Z5010 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2215,(R (R Z5776 u106 106) u124 124),Z2215,Z2215⟩,⟨(R Z2883 u64 64),Z6666,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 (R u53 Z3123 53) 57),Z7056,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4238,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),Z5179,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2412,Z5998,Z2412,Z2412⟩⟩,⟨⟨Z251,Z3488,Z7290,Z251⟩,⟨Z1156,(R Z4586 u106 106),Z1156,Z1156⟩,⟨(R u117 Z1911 117),Z5385,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2601,Z6254,Z2601,Z2601⟩⟩,⟨⟨(R Z490 u106 106),Z3732,Z7480,(R Z490 u106 106)⟩,⟨Z1314,(R (R Z4932 u15 15) u79 79),Z1314,Z1314⟩,⟨Z2054,Z5693,Z2054,Z2054⟩,⟨Z2753,Z6476,Z2753,Z2753⟩⟩,⟨⟨Z758,(R (R Z4050 u15 15) u79 79),Z7835,Z758⟩,⟨Z1495,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1495,Z1495⟩,⟨Z2237,Z5796,Z2237,Z2237⟩,⟨Z2908,Z6741,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3237,Z7080,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4306,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z5252,Z1765,Z1765⟩,⟨Z2448,Z6074,Z2448,Z2448⟩⟩,⟨⟨(R Z328 u79 79),Z3534,Z7347,(R Z328 u79 79)⟩,⟨Z1178,Z4656,Z1178,Z1178⟩,⟨Z1962,Z5410,Z1962,Z1962⟩,⟨Z2646,Z6309,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z554 4),Z3786,Z7637,(R u4 Z554 4)⟩,⟨Z1338,(R (R Z4950 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2076,Z5720,Z2076,Z2076⟩,⟨(R u117 Z2785 117),Z6538,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1511 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2273,(R Z5825 u124 124),Z2273,Z2273⟩,⟨(R u121 Z2937 121),Z6787,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3317,Z7128,(R u68 Z162 68)⟩,⟨Z1103,Z4490,Z1103,Z1103⟩,⟨Z1816,Z5299,Z1816,Z1816⟩,⟨Z2472,Z6132,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z361 68),Z3593,Z7408,(R u68 Z361 68)⟩,⟨Z1211,(R Z4700 u124 124),Z1211,Z1211⟩,⟨Z1995,Z5554,Z1995,Z1995⟩,⟨Z2678,Z6366,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z590 68),Z3832,Z7671,(R u68 Z590 68)⟩,⟨(R u91 Z1387 91),(R (R Z4993 u15 15) u79 79),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2131 u106 106),(R Z5759 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2833 117),Z6594,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z905,(R (R (R Z4112 u15 15) u79 79) u124 124),Z905,Z905⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5063 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2342 u110 110),Z5845,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z2953 57),Z6843,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u91 Z3041 91) 121),Z6972,(R u65 Z21 65)⟩,⟨Z970,(R Z4178 u124 124),Z970,Z970⟩,⟨(R u32 Z1623 32),(R (R Z5154 u106 106) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5954,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3388,Z7235,(R u65 Z208 65)⟩,⟨Z1127,(R Z4554 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z5362,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3651,Z7451,(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2028,(R Z5670 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2737 117),Z6442,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z3878,Z7757,(R u46 (R u14 Z661 14) 46)⟩,⟨Z1459,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1459,Z1459⟩,⟨Z2221,(R (R Z5780 u106 106) u124 124),Z2221,Z2221⟩,⟨Z2891,Z6702,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u117 Z3149 117) 121),Z7062,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z4258,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1734,Z5186,Z1734,Z1734⟩,⟨(R Z2423 u15 15),Z6018,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨(R Z276 u78 78),Z3495,Z7298,(R Z276 u78 78)⟩,⟨Z1161,Z4608,Z1161,Z1161⟩,⟨Z1919,Z5395,Z1919,Z1919⟩,⟨Z2607,Z6270,Z2607,Z2607⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3739,Z7503,(R (R Z514 u15 15) u27 27)⟩,⟨Z1322,(R (R Z4936 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2059,Z5697,Z2059,Z2059⟩,⟨(R u53 Z2757 53),Z6493,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4058 u15 15) u79 79),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1499,(R (R Z5030 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2241,Z5806,Z2241,Z2241⟩,⟨(R u57 Z2920 57),Z6761,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u128 Z3245 128),Z7107,(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4382 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1788,(R Z5268 u106 106),Z1788,Z1788⟩,⟨(R Z2452 u79 79),Z6090,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R Z333 u79 79),Z3546,Z7365,(R Z333 u79 79)⟩,⟨Z1182,Z4674,Z1182,Z1182⟩,⟨(R Z1971 u110 110),Z5414,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2658,Z6322,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z561 4),Z3797,Z7643,(R u4 Z561 4)⟩,⟨(R u91 Z1370 91),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2080,Z5731,Z2080,Z2080⟩,⟨(R u117 Z2789 117),Z6546,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z879,(R (R Z4090 u15 15) u79 79),Z879,Z879⟩,⟨(R u32 Z1515 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5830,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2941 121),Z6795,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3331,Z7134,(R u68 Z166 68)⟩,⟨Z1108,Z4496,Z1108,Z1108⟩,⟨(R u4 Z1825 4),(R Z5304 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2487,Z6146,Z2487,Z2487⟩⟩,⟨⟨(R u68 Z371 68),Z3614,Z7426,(R u68 Z371 68)⟩,⟨Z1224,Z4718,Z1224,Z1224⟩,⟨Z2004,Z5571,Z2004,Z2004⟩,⟨Z2695,Z6378,Z2695,Z2695⟩⟩,⟨⟨Z619,Z3839,Z7685,Z619⟩,⟨(R u91 Z1391 91),(R (R Z4998 u15 15) u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2147 46),(R Z5763 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u117 Z2843 117),Z6612,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z914,(R (R Z4118 u15 15) u79 79),Z914,Z914⟩,⟨(R u32 Z1562 32),Z5072,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2347,(R Z5854 u124 124),Z2347,Z2347⟩,⟨(R u121 Z2977 121),Z6860,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3073 u64 64),Z6980,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4188,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5163,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5970,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3417,Z7250,(R u65 Z218 65)⟩,⟨Z1132,(R Z4566 u106 106),Z1132,Z1132⟩,⟨(R u53 Z1874 53),Z5372,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2581,Z6224,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z431 65),Z3690,Z7459,(R u65 Z431 65)⟩,⟨Z1288,(R (R Z4923 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2033,Z5680,Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6456,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z3882,Z7801,(R u46 (R u14 Z665 14) 46)⟩,⟨Z1472,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1472,Z1472⟩,⟨Z2226,(R Z5785 u106 106),Z2226,Z2226⟩,⟨Z2897,Z6725,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3199 128),Z7070,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),Z4278,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1741,Z5192,Z1741,Z1741⟩,⟨Z2430,Z6038,Z2430,Z2430⟩⟩,⟨⟨Z281,Z3501,Z7305,Z281⟩,⟨Z1165,Z4613,Z1165,Z1165⟩,⟨(R u46 Z1933 46),Z5399,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2611,Z6286,Z2611,Z2611⟩⟩,⟨⟨(R u91 Z522 91),Z3757,Z7525,(R u91 Z522 91)⟩,⟨Z1328,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1328,Z1328⟩,⟨Z2065,(R Z5702 u124 124),Z2065,Z2065⟩,⟨(R u53 Z2761 53),Z6506,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4074 u15 15) u79 79),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5034 u15 15) u79 79),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2248,Z5810,Z2248,Z2248⟩,⟨(R u57 Z2929 57),Z6769,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u128 Z3292 128),Z7112,(R u4 Z154 4)⟩,⟨Z1076,(R Z4409 u124 124),Z1076,Z1076⟩,⟨Z1796,(R Z5273 u106 106),Z1796,Z1796⟩,⟨(R u46 Z2456 46),Z6110,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u4 Z340 4),Z3566,Z7385,(R u4 Z340 4)⟩,⟨(R u32 Z1190 32),Z4680,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1975 u110 110),(R Z5522 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2665,Z6338,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z574 68),Z3803,Z7647,(R u68 Z574 68)⟩,⟨(R u91 Z1375 91),(R (R Z4973 u15 15) u79 79),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2086 57),Z5743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2809 53),Z6552,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z888,(R (R Z4098 u15 15) u79 79),Z888,Z888⟩,⟨Z1531,(R (R Z5050 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2295,Z5834,Z2295,Z2295⟩,⟨(R u121 Z2945 121),Z6821,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3351,Z7149,(R u68 Z170 68)⟩,⟨Z1115,(R Z4504 u124 124),Z1115,Z1115⟩,⟨(R u4 Z1833 4),(R Z5311 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u128 Z2497 128),Z6162,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u68 Z378 68),Z3619,Z7432,(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),(R (R Z4904 u15 15) u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2010,Z5586,Z2010,Z2010⟩,⟨(R Z2713 u124 124),Z6394,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3859,Z7692,(R (R Z647 u78 78) u79 79)⟩,⟨(R u32 Z1406 32),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2160,(R Z5767 u106 106),Z2160,Z2160⟩,⟨(R u117 Z2847 117),Z6630,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z938 u27 27),Z4134,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1594,Z5083,Z1594,Z1594⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5859,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z2999,Z6886,Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38512 ok38512)
