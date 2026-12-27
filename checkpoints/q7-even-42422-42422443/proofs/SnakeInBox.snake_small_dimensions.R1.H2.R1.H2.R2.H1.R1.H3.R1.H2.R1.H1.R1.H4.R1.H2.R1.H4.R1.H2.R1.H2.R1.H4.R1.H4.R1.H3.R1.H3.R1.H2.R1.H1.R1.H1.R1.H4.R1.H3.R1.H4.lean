import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s38778 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 7969732118148251156512) (lf 90117)) (node (lf 15637881001) (lf 1026915279751987244) (lf 15637881001) (lf 15637881001)) (node (lf 5436448837) (lf 9298240000213807661152) (lf 5436448837) (lf 5436448837)) (node (lf 1941707) (lf 140752723673156) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7231871364596804927524) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 639028) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777875) (lf 882783598934523918) (lf 1777875) (lf 1777875)) (node (lf 132507057856689) (lf 8191102043237306908684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270046982567772170) (lf 1035923580867362862) (lf 7231952435987167510576) (lf 1270046982567772170)) (node (lf 105015642841255) (lf 9298239977124063477814) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389353549) (lf 1022420480244023328) (lf 8389353549) (lf 8389353549)) (node (lf 140753999036632) (lf 7674593210272011567118) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 11476967587) (lf 981896878013235276) (lf 8560289152679581302844) (lf 11476967587)) (node (lf 1597507) (lf 139653278580836) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 7231952421693516349462) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3260743) (lf 7010555469509138186272) (lf 1335435)) (node (lf 12550758539) (lf 981880382318608430) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 138004279394403) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194605) (lf 140752723771472) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863553039) (lf 3482023) (lf 7674692301558441803812) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 139646433083444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151126) (lf 1022407285433204758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 7674692288364302270476) (lf 1007735) (lf 1007735))) (node (node (lf 1269901) (lf 12214255623) (lf 1153029268558086192) (lf 1269901)) (node (lf 1405154423445192728) (lf 1080966172667134010) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 12913153249393756520526) (lf 140754333990944) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 140754468946156) (lf 7674728318260832927758) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 125905692565667) (lf 1080981567373705302) (lf 8560181070686570725444) (lf 125905692565667)) (node (lf 11953940561512800755716) (lf 8855419052257054507084) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1022424879901212728) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195163) (lf 7674737329858134196246) (lf 3195163) (lf 3195163)))) (node (node (node (lf 139271) (lf 3473751) (lf 7674692299359418548256) (lf 139271)) (node (lf 103915728511141) (lf 126455514972206) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 828739303894351884) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 7674485122781442850828) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 3539325) (lf 6789194543922755797030) (lf 5435957261)) (node (lf 3691421747) (lf 1080990361923141684) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1022435872735952918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 1153030365653811212) (lf 1728691) (lf 1728691))) (node (node (lf 14966595727) (lf 1144016568389681159) (lf 7674692312553558081592) (lf 14966595727)) (node (lf 9224227824150620029082) (lf 131955086458956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 972867686110003236) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106302) (lf 6125039690877872898070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059377319) (lf 1080989262411497479) (lf 1153049061244076102) (lf 100617059377319)) (node (lf 126457193447558) (lf 1144034160575987790) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129454243941) (lf 1130512370738184252) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 7674566195271317061658) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3375457) (lf 7674737335355692335136) (lf 1384583)) (node (lf 34637904994343) (lf 8486484154289517969454) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329734800) (lf 140754333827084) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114718439) (lf 6493974566855176880140) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570256915) (lf 94567060324396) (lf 7674701309857208188966) (lf 5570256915)) (node (lf 1499191) (lf 918834384776822838) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 855768598240018458) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 1153006176531857422) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581619536014) (lf 15033491552) (lf 8191210156016643063868) (lf 999903581619536014)) (node (lf 69823216705583) (lf 138552827412566) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 882796793074057254) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 8191093041535610290198) (lf 3195139) (lf 3195139))) (node (node (lf 7046766631) (lf 11543363628) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 8855473100950141190230) (lf 6107537483) (lf 6107537483)) (node (lf 16175145129) (lf 891817186468347966) (lf 16175145129) (lf 16175145129)) (node (lf 3309873) (lf 8191201130125690634266) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3309887) (lf 6789149504627947126816) (lf 155655)) (node (lf 3959791659) (lf 8265123224305089069100) (lf 3959791659) (lf 3959791659)) (node (lf 7315497029) (lf 137998105337868) (lf 7315497029) (lf 7315497029)) (node (lf 1958091) (lf 1022435875957178438) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 7010555471708161441828) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 15301640244) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 972855591482097678) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 7231916387398939181068) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269899) (lf 425989) (lf 7010609521500759752752) (lf 1269899)) (node (lf 135801968320663) (lf 119859250413626) (lf 135801968320663) (lf 135801968320663)) (node (lf 191323345518668) (lf 1022424878290599968) (lf 191323345518668) (lf 191323345518668)) (node (lf 140753059381432) (lf 7674638246268285353998) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12013887651) (lf 1135019265344110668) (lf 7674737351848366751806) (lf 12013887651)) (node (lf 13356277955) (lf 138554572243056) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022431476434206768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211535) (lf 1153022669743390742) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3490125) (lf 7969786161343779700768) (lf 106501)) (node (lf 33538393350181) (lf 1080959575597154350) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 675616916563476492) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 1044953867785887832) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593105863866925062) (lf 3424627) (lf 1153025969217847332) (lf 9961593105863866925062)) (node (lf 132503030849709) (lf 1135024762163740724) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881991) (lf 1022413882503069718) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 7674701295563557027852) (lf 811059) (lf 811059))) (node (node (lf 1548449) (lf 981884783385329718) (lf 8560181059691454447664) (lf 1548449)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 1022413883442593828) (lf 15101321435) (lf 15101321435)) (node (lf 139105000063164) (lf 1153030365788028942) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 125355601207458) (lf 1026940570868416602) (lf 1153035866970128452) (lf 125355601207458)) (node (lf 15369609413) (lf 9298167931624653324364) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777063) (lf 972878681226281016) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 1153030366324899862) (lf 3211553) (lf 3211553)))) (node (node (node (lf 139269) (lf 3227993) (lf 1153024869437767712) (lf 139269)) (node (lf 130304812916909) (lf 918829986730311726) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843418129) (lf 1022421578413490188) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523751535) (lf 6493929530858903093260) (lf 8523751535) (lf 8523751535))) (node (node (lf 9731956877) (lf 3441023) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 1044959918186889238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8191327223218675843084) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966546583) (lf 13691314252) (lf 1153025970560024632) (lf 14966546583)) (node (lf 1548349) (lf 14630469710) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 1044959919126413348) (lf 6510288977) (lf 6510288977)) (node (lf 17249067261) (lf 7010483406417541988374) (lf 17249067261) (lf 17249067261))) (node (node (lf 127005338427555) (lf 1135039056553410672) (lf 8560289163674697580624) (lf 127005338427555)) (node (lf 4899528773) (lf 1135032458745249870) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 999902478013808700) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326247) (lf 1153011674895384602) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006739467) (lf 3375461) (lf 1153030366995988512) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 8855446057362144362542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 720654012348891150) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 7305631306099873546252) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 1035922479140667399) (lf 8191237165519779430438) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 981884780365332534) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586587) (lf 1022431474957811738) (lf 6107586587) (lf 6107586587)) (node (lf 16577781943) (lf 7231844330904412749838) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455625232) (lf 15435874309) (lf 8191237177614407335996) (lf 1297089471455625232)) (node (lf 1432213954964701230) (lf 126458467762266) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1153045214564909216) (lf 972868785621631014) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3416479) (lf 7305658333195195957270) (lf 3416479) (lf 3416479))) (node (node (lf 3825606697) (lf 125355869110316) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 8486511200076538052698) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 1044939574134726718) (lf 1007725) (lf 1007725)) (node (lf 3473717) (lf 7969885237237047148570) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7305658338692754096160) (lf 548875)) (node (lf 11745468587) (lf 8855446056262632734764) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 137999850168358) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056395) (lf 1044959921408114758) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 3457387) (lf 8560081973902582349860) (lf 11610988683)) (node (lf 8781505959783715651726) (lf 17046683700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 140747018625038) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107210014896) (lf 8191147079233580695564) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698111115) (lf 117656804573236) (lf 8560136023695180660784) (lf 14698111115)) (node (lf 9076626847213796245654) (lf 131953878499386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 972865487086747680) (lf 69825498701915) (lf 69825498701915)) (node (lf 1007707) (lf 8560117990604973473806) (lf 1007707) (lf 1007707))) (node (node (lf 29140078370853) (lf 125353386082382) (lf 8191291221909447508030) (lf 29140078370853)) (node (lf 14161633475) (lf 1008918473160114252) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1044959919931719728) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326223) (lf 8560136009401529499670) (lf 3326223) (lf 3326223)))) (node (node (node (lf 122887) (lf 3457359) (lf 6936804522011184791584) (lf 122887)) (node (lf 59927477723173) (lf 102266258800686) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 720652912837263372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 140754334449752) (lf 16980517101) (lf 16980517101))) (node (node (lf 783705509597364358) (lf 3449251) (lf 8191246171619522560036) (lf 783705509597364358)) (node (lf 132503030833297) (lf 1135026961187029044) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 1022420479572934678) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7305793435686459179020) (lf 2023651) (lf 2023651))) (node (node (lf 10805797015) (lf 1144014369366392839) (lf 1153035865627951152) (lf 10805797015)) (node (lf 32439015923739) (lf 9371954898024021098554) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699612375) (lf 1022420480512458788) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902398014) (lf 8191327224318187470862) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 30239724199971) (lf 1144034161180262490) (lf 8191291226307494019142) (lf 30239724199971)) (node (lf 56630687899719) (lf 9372026965513663807564) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1044959920468590648) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522851) (lf 1153035863883120662) (lf 3522851) (lf 3522851)))) (node (node (node (lf 204817) (lf 3391835) (lf 7969849211738563002400) (lf 204817)) (node (lf 6936768500368374268044) (lf 981880382318821422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901283135817486237712) (lf 1022425976460066828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 8191029985643268849676) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 9060122629) (lf 8560118003799113007142) (lf 10805715085)) (node (lf 31339638579237) (lf 117659958689846) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977352) (lf 1022405086678351898) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8523800631) (lf 5903633721598635327502) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819030159) (lf 14362001413) (lf 8191246182614638837816) (lf 12819030159)) (node (lf 68723570810925) (lf 16107044942) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738332016672) (lf 1022413883576811558) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249067233) (lf 7969714098252183502870) (lf 17249067233) (lf 17249067233))) (node (node (lf 8486285992611741450374) (lf 11543150636) (lf 1153049062854688862) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 8265123247394833252438) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 1044959920737026108) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457325) (lf 7969786158045244817434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403029131) (lf 3506533) (lf 1153035864554209312) (lf 10403029131)) (node (lf 105015240155307) (lf 9298194936729743179822) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586579) (lf 747675610113163278) (lf 6107586579) (lf 6107586579)) (node (lf 111225344864161882050265136) (lf 6789140486433576091660) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117659959222406) (lf 95666571739182) (lf 8191291208715307974694) (lf 117659959222406)) (node (lf 101717107957927) (lf 8855419040162426601526) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1022407286104293408) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249001657) (lf 1153009475066789902) (lf 17249001657) (lf 17249001657))) (node (node (lf 1297089471455625232) (lf 16107233392) (lf 8191246184813662093372) (lf 1297089471455625232)) (node (lf 12819325103) (lf 125359358771296) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 140752723427366) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 6789194535126662774806) (lf 3211529) (lf 3211529))) (node (node (lf 11879653543) (lf 139649520484396) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 9371981937213971415130) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 1022431477776384068) (lf 909355) (lf 909355)) (node (lf 3211577) (lf 1153035864151556122) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 8560036935707285307424) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 9298239971626505338924) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 138001326563388) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1022435876628267088) (lf 1941613) (lf 1941613))) (node (node (lf 13758505101) (lf 3375473) (lf 7674674287159932289060) (lf 13758505101)) (node (lf 62125695688749) (lf 1080976068271767604) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 693636812631130134) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818463007429755056) (lf 7305739392490930634764) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14698373275) (lf 125351036878855) (lf 1153025970023153712) (lf 14698373275)) (node (lf 31339772813353) (lf 8265060181606887161914) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938767) (lf 1044923081460310048) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056411) (lf 8560136005003482988558) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 981902375571374166) (lf 1153040264614051902) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 8265105227498765598796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1044961022799544484) (lf 140754334122032) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277079) (lf 1153025968278323222) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1171591) (lf 3260753) (lf 7969822190140798730272) (lf 1171591)) (node (lf 97318390292645) (lf 117659421818926) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 747674510601535500) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 140753059471464) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473615) (lf 3391869) (lf 1153035864822644772) (lf 3288473615)) (node (lf 1080961229026328720) (lf 1135030259721961524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609976533143) (lf 891795196235792406) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403))) (node (node (lf 10805764239) (lf 12483354682) (lf 1153043562209460272) (lf 10805764239)) (node (lf 94905178115550791936065562) (lf 119860458373196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479638) (lf 1022424878559035428) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358887647) (lf 1153043559927758862) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120682653817520134) (lf 1080987064931844192) (lf 8560262136579375169606) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1008926169741606990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 1130507972691607612) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 1153049058022850582) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3162463) (lf 7305793446681575456800) (lf 598041)) (node (lf 8707709974640019669132) (lf 1135002771931119662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 1022439170599796748) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 7674539165976971395084) (lf 7449731119) (lf 7449731119))) (node (node (lf 14027071633) (lf 11543085061) (lf 7674692302657953431590) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 126456051843126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691792317210438467608) (lf 792718203456716826) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 7969669057857863204878) (lf 2089207) (lf 2089207))) (node (node (lf 855771900466610318) (lf 14630469639) (lf 7231979464182001549372) (lf 855771900466610318)) (node (lf 138551150198956) (lf 123159664394326) (lf 138551150198956) (lf 138551150198956)) (node (lf 141302345490641) (lf 1022420480646676518) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224686305) (lf 6493992586751244533782) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1384489) (lf 7527091331768779194412) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 8412724221582542372950) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 140750105829436) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178801) (lf 7231952423892539605018) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11476787339) (lf 3424615) (lf 8560289137286418513952) (lf 11476787339)) (node (lf 131403519221927) (lf 12482723892) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 828740403405979662) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363505) (lf 8191093036038052151308) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825475609) (lf 11677319175) (lf 1153040263003439142) (lf 3825475609)) (node (lf 135802505339063) (lf 9298167919530025418806) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 1022413883174158368) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248887001) (lf 8560027918612425900046) (lf 17248887001) (lf 17248887001))) (node (node (lf 1335331) (lf 17046683653) (lf 8560226102284798001212) (lf 1335331)) (node (lf 140200551833775) (lf 139653010145376) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 846773493613166640) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217))) (node (node (lf 12416524453) (lf 8486421102795223040044) (lf 12416524453) (lf 12416524453)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133264657432618) (lf 1022439174357893188) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359035) (lf 7010501426313609642016) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 8191093047033168429088) (lf 155653)) (node (lf 8560118009301034123428) (lf 1080958476085739564) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 140754334285892) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3228009) (lf 7674593222366639472676) (lf 1155085)) (node (lf 105015105904783) (lf 14362001460) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728709) (lf 1022424877082640398) (lf 1728709) (lf 1728709)) (node (lf 141303419347121) (lf 8560036924712169029644) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1270064574753816586) (lf 1144009971319816199) (lf 7674674293757002055728) (lf 1270064574753816586)) (node (lf 100617327796375) (lf 112162668904506) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402701) (lf 1022421579755667488) (lf 8389402701) (lf 8389402701)) (node (lf 140753999036600) (lf 8191102044336818536462) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 12013838499) (lf 1008918475777507404) (lf 1153043563014766652) (lf 12013838499)) (node (lf 4765294659) (lf 131956831289446) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 891809489886953520) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 7674674279463350894614) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3293511) (lf 7231916398394055458848) (lf 1597579)) (node (lf 1417261) (lf 1008901980485484590) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 17181925475) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501029) (lf 140754334384208) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 3506545) (lf 8191201135623248773156) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 981902372551442484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038389123694614) (lf 747680008159674390) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974947) (lf 8191201122429109239820) (lf 974947) (lf 974947))) (node (node (lf 1548443) (lf 12214919222) (lf 7674737344151785357360) (lf 1548443)) (node (lf 1405154423310975000) (lf 1135009369000886330) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12913288357932669026382) (lf 747687704741068836) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1153060609606910140) (lf 8560172033800502018062) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125905692598437) (lf 1135024762902249558) (lf 1153030369411907652) (lf 125905692598437)) (node (lf 13758931139) (lf 9371927886321861476428) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 891813887933464632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244315) (lf 7969885235038023893014) (lf 3244315) (lf 3244315)))) (node (node (node (lf 204807) (lf 3490135) (lf 7969840204539308245024) (lf 204807)) (node (lf 97318390243469) (lf 131953073193006) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 846753702403866636) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007367613317292) (lf 1152999579327774732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3288604689) (lf 3359103) (lf 6936768496512700645414) (lf 3288604689)) (node (lf 3959857203) (lf 1135033558256894004) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 1022439171270885398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1126035161941164210) (lf 8191291194421656813580) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14966841505) (lf 1144016568994218042) (lf 1153024871048380472) (lf 14966841505)) (node (lf 9224227824150619963546) (lf 138552156323916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018385) (lf 1022435873675477028) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099733975230) (lf 6493974572352735019030) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338443943) (lf 1135032459483644004) (lf 8191327260602071187536) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1080987063388209230) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498697) (lf 936852083230507068) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227943) (lf 8560009910810986151962) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3440993) (lf 7969885240535582031904) (lf 1384593)) (node (lf 26941189316623) (lf 9298140893534214635566) (lf 26941189316623) (lf 26941189316623)) (node (lf 131955422757008) (lf 675618016075104270) (lf 131955422757008) (lf 131955422757008)) (node (lf 16040911023) (lf 6789122472035066576908) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 963864887317676076) (lf 8191210143922015158310) (lf 1237015)) (node (lf 34638441930791) (lf 8043699250522946633782) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843417) (lf 882790196004290586) (lf 1843417) (lf 1843417)) (node (lf 17114783959) (lf 6493974567954688507918) (lf 17114783959) (lf 17114783959))) (node (node (lf 999903581216882830) (lf 15301640197) (lf 8560145037491505184828) (lf 999903581216882830)) (node (lf 69823216672815) (lf 139652339056726) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441441) (lf 1022424878693253158) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227907) (lf 8560027923010472411158) (lf 3227907) (lf 3227907))) (node (node (lf 3288670245) (lf 117659287601196) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 9298194958719975735382) (lf 6107553867) (lf 6107553867)) (node (lf 1080992019110461608) (lf 972881979761164350) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326257) (lf 1153024869035114522) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 6936723457217891975200) (lf 548871)) (node (lf 3959808043) (lf 8486484153190006341676) (lf 3959808043) (lf 3959808043)) (node (lf 5167947789) (lf 137998239555598) (lf 5167947789) (lf 5167947789)) (node (lf 1958059) (lf 1022439174492110918) (lf 1958059) (lf 1958059))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 7231916400593078714404) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 15435874356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587207) (lf 1022435872199081998) (lf 48934106587207) (lf 48934106587207)) (node (lf 132506789224625) (lf 7305703363693911605260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1532059) (lf 425991) (lf 7231970450385677025328) (lf 1532059)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 891800693793931296) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 8191147080333092323342) (lf 2056315) (lf 2056315))) (node (node (lf 8338730055520019054755) (lf 117656804573262) (lf 8191246185913173721150) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 139654083887216) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 972874283179769904) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244303) (lf 7010609507207108591638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3359055) (lf 8191147090228696973344) (lf 303109)) (node (lf 26941055082509) (lf 1135002771930906670) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 1022399588180606988) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 1044959922616074328) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956875) (lf 3473779) (lf 7674728330355460833316) (lf 9731956875)) (node (lf 132503030849705) (lf 1144031961552699444) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881943) (lf 828744801452490774) (lf 122610110881943) (lf 122610110881943)) (node (lf 679987) (lf 8191210129628363997196) (lf 679987) (lf 679987))) (node (node (lf 12684894349) (lf 1008906381149601846) (lf 1153030368069730352) (lf 12684894349)) (node (lf 34638710399003) (lf 9298140900131284402234) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862871) (lf 828752498033885220) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 8191291195521168441358) (lf 2089087) (lf 2089087))) (node (node (lf 125355869642914) (lf 1035947770123173978) (lf 8191327254005001420868) (lf 125355869642914)) (node (lf 125358017388738) (lf 9371954907919625748556) (lf 125358017388738) (lf 125358017388738)) (node (lf 135805324288199) (lf 1022435875017654328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244321) (lf 7969930271034297679894) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204805) (lf 3277145) (lf 7231979448788838760480) (lf 204805)) (node (lf 130304007577741) (lf 8043699246124900122670) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 882782499422896140) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 6789077436038792790028) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715087) (lf 3473791) (lf 1153018272770555942) (lf 10805715087)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 140752723296278) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 12819062927) (lf 638981) (lf 7674728341350577111096) (lf 12819062927)) (node (lf 33539064504365) (lf 15033172046) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288929) (lf 140752723410980) (lf 6510288929) (lf 6510288929)) (node (lf 141304359002353) (lf 7231844335302459260950) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127005875298467) (lf 1144052852877934716) (lf 1153043564356943952) (lf 127005875298467)) (node (lf 5436416071) (lf 1080990361923141710) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 1022439173821022268) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375405) (lf 8191102050933888303130) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1812045835) (lf 3391845) (lf 7969930276531855818784) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 9298167915131978907694) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 1022405085873045518) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 7674566187574735667212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044238889312262) (lf 1080958476085460999) (lf 8191246172719034187814) (lf 10256777044238889312262)) (node (lf 93696104730989123407855638) (lf 1080963973643878454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107521051) (lf 972862188551864346) (lf 6107521051) (lf 6107521051)) (node (lf 16577650871) (lf 7305631307199385174030) (lf 16577650871) (lf 16577650871))) (node (node (lf 158336117121048) (lf 15436144742) (lf 8560172059089269456956) (lf 158336117121048)) (node (lf 105015911309487) (lf 131956025983066) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564843680) (lf 1022435873809694758) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795))) (node (node (lf 7046832169) (lf 126455380754476) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 8855446081551400173658) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 140754334236734) (lf 893003) (lf 893003)) (node (lf 3522869) (lf 8191246166121964421146) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7674593220167616217120) (lf 286739)) (node (lf 11611234467) (lf 9371954890327439704108) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 124805710831654) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 140750776721478) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 3506539) (lf 1153018272636338212) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 981896874993221684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 140752723230734) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 8560081960708442816524) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698373275) (lf 119855827861556) (lf 1153024870511509552) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 138550948364346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001999) (lf 1022435873407041568) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007675) (lf 1153022669206519822) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 126452897726542) (lf 8560226103384309628990) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 1026932871938031692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 140749300326448) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 1153024868766679062) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3490127) (lf 7010591498306157215776) (lf 188423)) (node (lf 90673421238059478307651620) (lf 8264979110216524578862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1022405085738827788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177933) (lf 1044959923018727518) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 3187075) (lf 1153030367264423972) (lf 1187857)) (node (lf 797232803100295312) (lf 1144034160575987764) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631495) (lf 855766399216762902) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 7674728317161321299980) (lf 2023635) (lf 2023635))) (node (node (lf 10805797007) (lf 1144014369970962486) (lf 8191327243009885143088) (lf 10805797007)) (node (lf 94905178124558541550665770) (lf 9372080998813587701818) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967070935) (lf 1130506871569350692) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544365527102) (lf 8560262105793049591822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 56628540203047) (lf 1026943867054456839) (lf 8560226107782356140102) (lf 56628540203047)) (node (lf 56630687948871) (lf 981902372551442510) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 140754334187576) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178789) (lf 8560262110191096102934) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3195229) (lf 8191210140623480274976) (lf 335889)) (node (lf 8707709976289488486564) (lf 1008901980485697582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 1022431474018287628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449927727) (lf 8559964867118130970636) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456909) (lf 100064618266629) (lf 1153022670817132582) (lf 11879456909)) (node (lf 33538930286629) (lf 119858981978166) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 738675007928172570) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 6124994650483552600078) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966513807) (lf 14362001415) (lf 8191291218610912624696) (lf 14966513807)) (node (lf 12685107373) (lf 16912449614) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 828753597545512998) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358904033) (lf 8191075027137100775446) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322021408760414342) (lf 1008900880973856812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 8855419057754612645974) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 1130531062436134972) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522861) (lf 8191147086930162090010) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476770955) (lf 3539301) (lf 8191327234213792120864) (lf 11476770955)) (node (lf 97318524510351) (lf 12214255668) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761491) (lf 1022408384407977998) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510795824) (lf 7010501415318493364236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797335) (lf 819750793317302279) (lf 8560226090190170095654) (lf 2214797335)) (node (lf 101717107957911) (lf 9298140897932261146678) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868874) (lf 747685505717813280) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577798361) (lf 7231862345302922264590) (lf 16577798361) (lf 16577798361))) (node (node (lf 1319057) (lf 16912449541) (lf 1153030368875036732) (lf 1319057)) (node (lf 140200551866543) (lf 126458870415456) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 140754334040102) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 6936768487716607623190) (lf 3227913) (lf 3227913))) (node (node (lf 12416524455) (lf 918828887218683948) (lf 12416524455) (lf 12416524455)) (node (lf 981896882577490058) (lf 9298239996915272777818) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811051) (lf 972885278296047684) (lf 811051) (lf 811051)) (node (lf 3227961) (lf 6125057710773940551712) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1153012774809681952) (lf 1138823)) (node (lf 12550791339) (lf 9372026947921477763116) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 138001460781118) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1022439175163199568) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758734477) (lf 3408241) (lf 8560118002699601379364) (lf 13758734477)) (node (lf 62125695688745) (lf 1135019264605519924) (lf 62125695688745) (lf 62125695688745)) (node (lf 65427317907479) (lf 720658410395402262) (lf 65427317907479) (lf 65427317907479)) (node (lf 974965) (lf 7674674273965792755724) (lf 974965) (lf 974965))) (node (node (lf 1319067) (lf 139646432870405) (lf 7305793455477668479024) (lf 1319067)) (node (lf 31339772813337) (lf 8855355991966666555450) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 1044959918857977888) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056379) (lf 1153024868229808142) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 1153043563148984382) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8486466156383682871372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 846777891659677752) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3342673) (lf 8560118000500578123808) (lf 1237127)) (node (lf 103915728511147) (lf 119858445107246) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 1022408384273760268) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 140754334580840) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 3416479) (lf 8191327236412815376420) (lf 5435957263)) (node (lf 1080961229026295952) (lf 1144037459110920244) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068439) (lf 1022425977131155478) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056371) (lf 7969885229540465754124) (lf 2056371) (lf 2056371))) (node (node (lf 12819112087) (lf 102263641718842) (lf 1153049059767681072) (lf 12819112087)) (node (lf 105016045559987) (lf 123158993305676) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 891802892817186852) (lf 1843297) (lf 1843297)) (node (lf 141304358756543) (lf 1153049057485979662) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88859811120685952352403462) (lf 1135030260460388448) (lf 1153040265150922822) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1035947767908483150) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 882808887701962812) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 6051252716781923729434) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3244383) (lf 7674728328156437577760) (lf 598057)) (node (lf 8707709976289488437388) (lf 1144009971320078382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579089) (lf 1044912086344032268) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 1153006176397639692) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 11543085063) (lf 8191201136722760400934) (lf 14027202705)) (node (lf 11363716799950966136882) (lf 131953610063926) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549291054346862616) (lf 828747000475746330) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2023655) (lf 8191029986742780477454) (lf 2023655) (lf 2023655))) (node (node (lf 999887088542466190) (lf 14630838362) (lf 7305766440476973973564) (lf 999887088542466190)) (node (lf 1564735) (lf 125358687682646) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1130506871703568422) (lf 123710025113761) (lf 123710025113761)) (node (lf 17248952545) (lf 6789140491931134230550) (lf 17248952545) (lf 17248952545))) (node (node (lf 2751782949) (lf 102266124582956) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 8855446079352376918102) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 140754334220348) (lf 15638257833) (lf 15638257833)) (node (lf 3211569) (lf 7674674281662374150170) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13624270987) (lf 3457383) (lf 1153043561135718432) (lf 13624270987)) (node (lf 105015240155279) (lf 1080966172666970164) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1022418280012775438) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 8560027917512914272268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 11678048302) (lf 1153043561538371622) (lf 5972959257)) (node (lf 101717107859607) (lf 9371954895824997842998) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 828750299010629664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248886969) (lf 1153011674090078222) (lf 17248886969) (lf 17248886969))) (node (node (lf 2617548835) (lf 17046683655) (lf 1153035866433257532) (lf 2617548835)) (node (lf 17114325175) (lf 126459138850916) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 1022420481317765168) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 8560081966206000955414) (lf 3178765) (lf 3178765))) (node (node (lf 15637749925) (lf 8855355984270085161004) (lf 15637749925) (lf 15637749925)) (node (lf 5167996997) (lf 8855464099248444571744) (lf 5167996997) (lf 5167996997)) (node (lf 1958125) (lf 1044942872669610052) (lf 1958125) (lf 1958125)) (node (lf 3391803) (lf 7231862355198526914592) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 8560027928508030550048) (lf 286725)) (node (lf 1400875) (lf 1144008871808450604) (lf 1400875) (lf 1400875)) (node (lf 7315529805) (lf 9298194966416557129828) (lf 7315529805) (lf 7315529805)) (node (lf 1958115) (lf 1022431477910601798) (lf 1958115) (lf 1958115))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 1153012775078117412) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 14630469684) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777861) (lf 1022425976594284558) (lf 1777861) (lf 1777861)) (node (lf 132507057660081) (lf 6789194529629104635916) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1270064576834265106) (lf 1144009971924451374) (lf 8560118009296671146032) (lf 1270064576834265106)) (node (lf 105015642742935) (lf 12482887738) (lf 105015642742935) (lf 105015642742935)) (node (lf 191321466421324) (lf 1130507970812559392) (lf 191321466421324) (lf 191321466421324)) (node (lf 140753998905528) (lf 1153012773601722382) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 11476983971) (lf 1026932871938015239) (lf 1153049060572987452) (lf 11476983971)) (node (lf 5570601027) (lf 138553901154406) (lf 5570601027) (lf 5570601027)) (node (lf 64328745918533) (lf 1022425978875985968) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326221) (lf 7969822184643240591382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3342663) (lf 7305703374689027883040) (lf 1597603)) (node (lf 33538393350187) (lf 1026916379263402030) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062963875027648652) (lf 639588119544446988) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693645) (lf 999917871176597592) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 1153024869706203172) (lf 9961593089371192508422)) (node (lf 97318524526761) (lf 1008923970718318644) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 8560136003903971360780) (lf 974931) (lf 974931))) (node (node (lf 12684845197) (lf 100064618463286) (lf 7969885249331675054128) (lf 12684845197)) (node (lf 12416639145) (lf 8855401027962940342330) (lf 12416639145) (lf 12416639145)) (node (lf 12913288357932668993614) (lf 1022408385884373028) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 140754468946108) (lf 1153029266276384782) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 94569275629730) (lf 1144031962157006934) (lf 8191291225207982391364) (lf 94569275629730)) (node (lf 125907840311491) (lf 8412724216084984234060) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277083) (lf 8191246163922941165590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335879) (lf 3178841) (lf 8191201133424225517600) (lf 335879)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1022420478901846028) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 3383707) (lf 7674638259462424887334) (lf 5436088337)) (node (lf 3557187619) (lf 1144040757645852724) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 1130525562327777302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8560226075896518934540) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111055) (lf 13690830853) (lf 7674701319752812838968) (lf 10403111055)) (node (lf 9224218816401005428890) (lf 139651667968076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018337) (lf 1022439172210409508) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099197104318) (lf 6789122477532624715798) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 1135033558995271782) (lf 8560262142076933308496) (lf 127005875314855)) (node (lf 126458200121478) (lf 1135030259721961550) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454243913) (lf 1022431477239513148) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260711) (lf 7231862351899992031258) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11275468934) (lf 3490145) (lf 8191246169420499304480) (lf 11275468934)) (node (lf 34637904994319) (lf 8412724199592309817390) (lf 34637904994319) (lf 34637904994319)) (node (lf 131956429430928) (lf 1022399588314824718) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114718383) (lf 7010483400919983849484) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632912558071889926) (lf 1008900883591462956) (lf 1153025969352065062) (lf 10256632912558071889926)) (node (lf 34638441930775) (lf 8265060179407863906358) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1022424877887946778) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 6789122473134578204686) (lf 17114783927) (lf 17114783927))) (node (node (lf 1318945) (lf 15301640199) (lf 1153025970828460092) (lf 1318945)) (node (lf 1432179320012849198) (lf 123159932829786) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 141302345375905) (lf 1022425978204897318) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260675) (lf 1153011674626949142) (lf 3260675) (lf 3260675))) (node (node (lf 3825541157) (lf 119858310889516) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 9372026971011221946454) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 1022439173955239998) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 8191210137324945391642) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7010510433512864399392) (lf 155659)) (node (lf 3959775267) (lf 8855419034664868462636) (lf 3959775267) (lf 3959775267)) (node (lf 7315496973) (lf 137999447515168) (lf 7315496973) (lf 7315496973)) (node (lf 1859787) (lf 1130525565549002822) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 7674638258362913259556) (lf 9887797121270329483268)) (node (lf 8781505959783715651750) (lf 16107044916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587159) (lf 1044913185855660046) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419117745) (lf 7674638245168773726220) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1794203) (lf 1105972) (lf 7674692308155511570480) (lf 1794203)) (node (lf 9076653869361651925158) (lf 125356808634426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1022425977802244128) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024123) (lf 1153018271159943182) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 119855827861582) (lf 1153030369009254462) (lf 1351717)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 7674692293861860409366) (lf 3260687) (lf 3260687)))) (node (node (node (lf 565253) (lf 3408207) (lf 8560081971703559094304) (lf 565253)) (node (lf 33538393350157) (lf 100067235512366) (lf 33538393350157) (lf 33538393350157)) (node (lf 43435743043599) (lf 693631315072991244) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315497005) (lf 140751984681048) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745239183) (lf 3539315) (lf 8560172045895129923620) (lf 11745239183)) (node (lf 132503030849681) (lf 1008926169741606964) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415303) (lf 1022418280549646358) (lf 135804250415303) (lf 135804250415303)) (node (lf 111830139851395718072385586) (lf 8560145011103226118156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1548429) (lf 1035927978913873974) (lf 8191291214212866113584) (lf 1548429)) (node (lf 33539064422427) (lf 8855446063959214129210) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321431) (lf 1022418281489170468) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 8560226076996030562318) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125355869667493) (lf 1080983766396960858) (lf 1153040265016705092) (lf 125355869667493)) (node (lf 1630279) (lf 9298185946023162839116) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1022439173552586808) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277089) (lf 8191291199919214952470) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335877) (lf 3342681) (lf 7305766425083811184672) (lf 335877)) (node (lf 103915460010125) (lf 8265060175009817395246) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 1022424876948422668) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 7231799293808627335180) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456911) (lf 3506559) (lf 6936804525309719674918) (lf 11879456911)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348809) (lf 140754333909014) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 1153040261258608652) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966546575) (lf 638983) (lf 8560172056890246201400) (lf 14966546575)) (node (lf 68723570860085) (lf 15301640270) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 140754334023716) (lf 6510223393) (lf 6510223393)) (node (lf 141304359002337) (lf 7305631311597431685142) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005875364007) (lf 95669054717996) (lf 1153049061915164752) (lf 127005875364007)) (node (lf 5973286983) (lf 1135039055815114830) (lf 5973286983) (lf 5973286983)) (node (lf 13282128667113555558440) (lf 1130525564877914172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391789) (lf 7231916395095520575514) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1812062219) (lf 3424613) (lf 8191291205416773091360) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 9371954891426951331886) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839151123) (lf 738668410858405902) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992464) (lf 7969714092754625363980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777044238822162438) (lf 1144008871808172039) (lf 8560181054193896308774) (lf 10256777044238822162438)) (node (lf 93696104730988573316399126) (lf 1135007169977630774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909905995) (lf 1044919782925426714) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249001705) (lf 7674566188674247294990) (lf 17249001705) (lf 17249001705))) (node (node (lf 158336117121040) (lf 16107044869) (lf 1153029269363392572) (lf 158336117121040)) (node (lf 12819325111) (lf 138553095848026) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214162190496) (lf 1044926379995193382) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3383707) (lf 8191102048734865047574) (lf 3383707) (lf 3383707))) (node (node (lf 7046897705) (lf 131952938975276) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 9298167939321234718810) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 891820485003231300) (lf 892971) (lf 892971)) (node (lf 3424567) (lf 8191291202118238208026) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 7969741125347505913888) (lf 548883)) (node (lf 12550774955) (lf 8855464070661142249516) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 138000521257008) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 140752723689542) (lf 1663147) (lf 1663147))) (node (node (lf 112711552835723) (lf 3539307) (lf 6936804524210208047140) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 1008918473160097844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641470487) (lf 140747018821646) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445818464107209818288) (lf 1153018271025725452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627467) (lf 123151745187847) (lf 7674701315354766327856) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 139650460008506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 999887084851019808) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072827) (lf 7010609502809062080526) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 138547525812302) (lf 1153035866567475262) (lf 55528894341157)) (node (lf 1613893) (lf 1080976068271784012) (lf 1613893) (lf 1613893)) (node (lf 1062977070778040516) (lf 140752723509296) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3211543) (lf 7674701301061115166742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3178833) (lf 7231952427191074488352) (lf 319495)) (node (lf 90673421238059478307651596) (lf 112161863598126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644899552838074382) (lf 738667311346778124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177901) (lf 140752723886174) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973581) (lf 3219847) (lf 8191291207615796346916) (lf 1140973581)) (node (lf 1080961229026328744) (lf 1026943867054456884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118211661586583) (lf 882787996981035030) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 8191237151226128269324) (lf 2023603) (lf 2023603))) (node (node (lf 12819112091) (lf 12482723845) (lf 8560262124484747264048) (lf 12819112091)) (node (lf 94905178124558541550665754) (lf 13690847308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 855774095798157348) (lf 17114587355) (lf 17114587355)) (node (lf 115457101795695841518534718) (lf 1153040261392826382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88858040197222780681601030) (lf 1026943869403299936) (lf 1153035867104346182) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 1080981565829988430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 855787289937690684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 1153040261929697302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3244381) (lf 8560145022098342395936) (lf 598033)) (node (lf 8707655931444491223180) (lf 1035923578652573742) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901350691461164236816) (lf 972854491970469900) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 1153003977374351372) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 1105925) (lf 7010609516003201613862) (lf 14026940557)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977304) (lf 1022407285701640218) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 7986798647) (lf 7231799294908138962958) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841495) (lf 14362402902) (lf 8560226100085774745656) (lf 14966841495)) (node (lf 16980091067) (lf 17046683726) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490649) (lf 1022418281623388198) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050865) (lf 8560009908611962896406) (lf 17249050865) (lf 17249050865))) (node (node (lf 8486322024707362447494) (lf 1080958476085526572) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028805) (lf 9298140915524447191126) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 140750105632828) (lf 15638257893) (lf 15638257893)) (node (lf 3408175) (lf 8560081968405024210970) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13624254603) (lf 3359079) (lf 8560262115688654241824) (lf 13624254603)) (node (lf 105015240155303) (lf 918834384642424884) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794259) (lf 792711606386950158) (lf 1794259) (lf 1794259)) (node (lf 141303419363561) (lf 7231862344203410636812) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410071) (lf 819750798753185838) (lf 1153035864956862502) (lf 3825410071)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868826) (lf 1022408385615937568) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577798329) (lf 7674584203072756809742) (lf 16577798329) (lf 16577798329))) (node (node (lf 1843361) (lf 16912449543) (lf 7969930291925018607676) (lf 1843361)) (node (lf 17114325179) (lf 131956428636256) (lf 17114325179) (lf 17114325179)) (node (lf 811075) (lf 828759095103651888) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 7231916392896497319958) (lf 3260681) (lf 3260681))) (node (node (lf 15637749927) (lf 8043699245025388494892) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 1007659) (lf 1022435875822960708) (lf 1007659) (lf 1007659)) (node (lf 3277113) (lf 6493992592248802672672) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 6789194540624220913696) (lf 1335431)) (node (lf 11745452171) (lf 11677368366) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027697860) (lf 138001863434308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389533805) (lf 1044959922079203408) (lf 8389533805) (lf 8389533805))) (node (node (lf 918828891648401546) (lf 3441009) (lf 1153022670682914852) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 131948912164916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65426780905495) (lf 1022405086409916438) (lf 65426780905495) (lf 65426780905495)) (node (lf 958547) (lf 8560117989505461846028) (lf 958547) (lf 958547))) (node (node (lf 10805797005) (lf 139647037456436) (lf 7674728336952530599984) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 1008908577555464250) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364451407) (lf 140748226584608) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072701) (lf 8191210130727875624974) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552483) (lf 1026938371845161046) (lf 1153049060707205182) (lf 95119098552483)) (node (lf 11953940559313576148996) (lf 8265123241897275113548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 1022420481854636088) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 8191237156723686408214) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3408215) (lf 7010609512704666730528) (lf 1368199)) (node (lf 97318390292621) (lf 123156980039726) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 792710506875322380) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484301) (lf 5903597691702104670220) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 3441021) (lf 1153040262869221412) (lf 2214731789)) (node (lf 1080961228892078224) (lf 1080989262411497524) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804116066455) (lf 1022431474689376278) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 8191246158425383026700) (lf 1859795) (lf 1859795))) (node (node (lf 14966595735) (lf 981886982408585274) (lf 7010609525898806263864) (lf 14966595735)) (node (lf 105015911276715) (lf 125358016593996) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338137) (lf 1022425978070679588) (lf 6510338137) (lf 6510338137)) (node (lf 140203773386943) (lf 8191048005539336503318) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 96218610196643) (lf 1144037459715145824) (lf 8560289158177139441734) (lf 96218610196643)) (node (lf 127008023044291) (lf 1080983764853276750) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1022424880169648188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326245) (lf 6936696432321592819738) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014184452) (lf 3277151) (lf 8191237162221244547104) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 1044959917515800588) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 6051252709085342334988) (lf 17114734831) (lf 17114734831))) (node (node (lf 7674638256168252850316) (lf 11543830572) (lf 8560136018197622521894) (lf 7674638256168252850316)) (node (lf 11363716799950764785700) (lf 138550679928886) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272279) (lf 846761398985261082) (lf 15101272279) (lf 15101272279)) (node (lf 2023639) (lf 1153003977508569102) (lf 2023639) (lf 2023639))) (node (node (lf 999903581619568790) (lf 15033171973) (lf 7674701321951836094524) (lf 999903581619568790)) (node (lf 34638576148527) (lf 126458199326806) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345490593) (lf 855775195309785126) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124345056) (lf 7231862349700968775702) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 3288670247) (lf 8855274919476792344620) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 882809987213590590) (lf 16175145189) (lf 16175145189)) (node (lf 3244337) (lf 7010609509406131847194) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11476885643) (lf 3506535) (lf 1153049058693939232) (lf 11476885643)) (node (lf 131404458762415) (lf 1135009369000722484) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 846754801915494414) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347177) (lf 1153011673955860492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155865) (lf 963865986829303854) (lf 1153049059096592422) (lf 5973155865)) (node (lf 135802102669479) (lf 8486529194683838267446) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510305357) (lf 1022418281220735008) (lf 6510305357) (lf 6510305357)) (node (lf 17248755897) (lf 6936723447322287325198) (lf 17248755897) (lf 17248755897))) (node (node (lf 87650737709102135901454371) (lf 17046757502) (lf 8191327249606954909756) (lf 87650737709102135901454371)) (node (lf 17114325167) (lf 131956697071716) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 855780692867924016) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 1153018271696814102) (lf 3195149) (lf 3195149))) (node (node (lf 12416589993) (lf 9371864818334892130348) (lf 12416589993) (lf 12416589993)) (node (lf 42336231399437) (lf 9298185957018279116896) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 1044959921273897028) (lf 1941731) (lf 1941731)) (node (lf 3440955) (lf 7305649331493499338784) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90119) (lf 3244351) (lf 1153011675298037792) (lf 90119)) (node (lf 3154485291) (lf 8855401020266358947884) (lf 3154485291) (lf 3154485291)) (node (lf 5436448781) (lf 9372026979807314968678) (lf 5436448781) (lf 5436448781)) (node (lf 2056431) (lf 972886377807675462) (lf 2056431) (lf 2056431))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 6789194542823244169252) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 15033172020) (lf 131403384938639) (lf 131403384938639)) (node (lf 14497235140) (lf 1022431474152505358) (lf 14497235140) (lf 14497235140)) (node (lf 141303419314385) (lf 7010555458514021908492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1270064576834265098) (lf 100064618266676) (lf 1153022671488221232) (lf 1270064576834265098)) (node (lf 135802505322647) (lf 117660227125306) (lf 135802505322647) (lf 135802505322647)) (node (lf 191323345518682) (lf 882793494539173920) (lf 191323345518682) (lf 191323345518682)) (node (lf 135255501242552) (lf 6936768483318561112078) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 12013854883) (lf 1080976068271767559) (lf 7674728344649111994430) (lf 12013854883)) (node (lf 5570650179) (lf 139653412798566) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304280644) (lf 936845486160740400) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 8560117995003019984918) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106663500660870) (lf 3457357) (lf 7674638256163890004000) (lf 106663500660870)) (node (lf 33538124898341) (lf 1035923578652360750) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232238784583) (lf 1022395190134030348) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 1022439175700070488) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961593105863934074886) (lf 3391859) (lf 8191210142822503530532) (lf 9961593105863934074886)) (node (lf 97318524526737) (lf 1080981565829988404) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748119) (lf 792716004433461270) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 1153024868095590412) (lf 974899) (lf 974899))) (node (node (lf 1319053) (lf 963870384875814966) (lf 8191246178216592326704) (lf 1319053)) (node (lf 12416630952) (lf 9298122885732774887482) (lf 12416630952) (lf 12416630952)) (node (lf 123710025195735) (lf 792723701014855716) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153060609606910140) (lf 8560181040999756775438) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1026915284316102818) (lf 1008926172358901850) (lf 8560226106682844512324) (lf 1026915284316102818)) (node (lf 15369543875) (lf 8486511192379956658252) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178785) (lf 8560181045397803286550) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598023) (lf 3211609) (lf 8560136014899087638560) (lf 598023)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 855760901658624012) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 6051207673089068548108) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436219409) (lf 3408255) (lf 8191147093527231856678) (lf 5436219409)) (node (lf 3959873587) (lf 1144046255204073524) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 1044917583902171158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 1153035863212032012) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819062935) (lf 13690830855) (lf 8191210153817619808312) (lf 12819062935)) (node (lf 9224227823600260169882) (lf 14362001486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332689952801) (lf 1044925280483565604) (lf 53332689952801) (lf 53332689952801)) (node (lf 9408965512754617893054) (lf 6936696430122569564182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059360931) (lf 1144040758250029158) (lf 1153040265822011472) (lf 100617059360931)) (node (lf 1035945575395639430) (lf 1144037459110920270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227529) (lf 972880880249536572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309863) (lf 7674584209669826576410) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3514795) (lf 8560181050895361425440) (lf 1138699)) (node (lf 34637770711055) (lf 8486511175887282241582) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898653840) (lf 693632414584619022) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144046262788341934) (lf 7231844329804901122060) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10256777027746147745798) (lf 1026915279751708679) (lf 7674728331454972461094) (lf 10256777027746147745798)) (node (lf 31339772698647) (lf 9298077847537477845046) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087579) (lf 1022425977399590938) (lf 6376087579) (lf 6376087579)) (node (lf 16577781975) (lf 7010483402019495477262) (lf 16577781975) (lf 16577781975))) (node (node (lf 158331889188880) (lf 15301927012) (lf 7674728343549600366652) (lf 158331889188880)) (node (lf 1432213954964701238) (lf 125358956118106) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1013431976446263456) (lf 1022431475763118118) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293443) (lf 6936723451720333836310) (lf 3293443) (lf 3293443))) (node (node (lf 7046766629) (lf 123156845821996) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 8412724223781565628506) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 1130525565012131902) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 7674728324857902694426) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7231871362397781671968) (lf 286731)) (node (lf 3959775243) (lf 9298140892434703007788) (lf 3959775243) (lf 3959775243)) (node (lf 100344827885064449117683724) (lf 137999715950628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 1044943972181237830) (lf 1859755) (lf 1859755))) (node (node (lf 9731940491) (lf 3441003) (lf 8191147092427720228900) (lf 9731940491)) (node (lf 8781442908838841073806) (lf 16912449588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 1044959917650018318) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107210014928) (lf 7969786150348663422988) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627467) (lf 9060335668) (lf 8191201142220318539824) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 126456320278586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034767) (lf 1022431475360464928) (lf 53332690034767) (lf 53332690034767)) (node (lf 1040507) (lf 7674674275065304383502) (lf 1040507) (lf 1040507))) (node (node (lf 55528894275619) (lf 123154362794062) (lf 7969930293024530235454) (lf 55528894275619)) (node (lf 14161600707) (lf 981896874993238092) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1044931877553332272) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293455) (lf 8191201127926667378710) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1153018272367902752) (lf 1105927)) (node (lf 33538124849165) (lf 8264961095818015064110) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104501263) (lf 1022401787203895308) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 140752723837016) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222795) (lf 3252619) (lf 7969885242734605287460) (lf 11745222795)) (node (lf 132503030833321) (lf 1080983764853276724) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441649815) (lf 846759199962005526) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 1153025967607234572) (lf 2056439) (lf 2056439))) (node (node (lf 103364831690892) (lf 1135007170716205110) (lf 8560226095687728234544) (lf 103364831690892)) (node (lf 34638576050203) (lf 9298167921729048674362) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603743) (lf 846766896543399972) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 1153035863346249742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 1135026961925505114) (lf 7969930297422576746566) (lf 1368103)) (node (lf 47834058006599) (lf 9298239989218691383372) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 1044936275599843384) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 8560226081394077073430) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598021) (lf 3359067) (lf 7674701306558673305632) (lf 598021)) (node (lf 130304812884109) (lf 9298077843139431333934) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553310987325458780586000) (lf 891789698677653516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523735143) (lf 7674521151578461880332) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 3539327) (lf 7674674288259443916838) (lf 14026940559)) (node (lf 102266796662946) (lf 12214452278) (lf 102266796662946) (lf 102266796662946)) (node (lf 53332287348761) (lf 720660609418657818) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800663) (lf 1153043559793541132) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966841499) (lf 1105998) (lf 7674737348549831868472) (lf 14966841499)) (node (lf 68723570860077) (lf 15435874382) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287299617) (lf 792724800526483494) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067249) (lf 7674566193072293806102) (lf 17249067249) (lf 17249067249))) (node (node (lf 6715398561535624495238) (lf 7527055302971760164908) (lf 1153043564893814872) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 1144046255204073550) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 1044938474623098940) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440941) (lf 7674638252865355120666) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597722763) (lf 3457381) (lf 8560226086891635212320) (lf 9597722763)) (node (lf 97318524510375) (lf 8855473078959908634670) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107586627) (lf 1022407284896333838) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 8560009903114404757516) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14429905047) (lf 1144008872412823596) (lf 1153030367398641702) (lf 14429905047)) (node (lf 105015777091763) (lf 8265123229802647207990) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 738678306463055904) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001689) (lf 8560009904213916385294) (lf 17249001689) (lf 17249001689))) (node (node (lf 1297089471455625232) (lf 16107044871) (lf 7674737350748855124028) (lf 1297089471455625232)) (node (lf 140200551866551) (lf 139652607492186) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859683) (lf 1044959919260631078) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 1153012774138593302) (lf 3178761) (lf 3178761))) (node (node (lf 11342766245) (lf 138550008840236) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 9371954915616207143002) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1022425980218163268) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 8560226083593100328986) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3293509) (lf 8191102054232423186464) (lf 548899)) (node (lf 11611234443) (lf 8855473077860397006892) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 138001058127928) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 140754334302278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11611021453) (lf 3285391) (lf 7231952429390097743908) (lf 11611021453)) (node (lf 1450033) (lf 1026932871938015284) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 140754333843470) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464106941382832) (lf 7231952416195958210572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111115) (lf 123154362794036) (lf 8191210149419573297200) (lf 14698111115)) (node (lf 1515577) (lf 918836583800078394) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 1022439171941974048) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089211) (lf 7674692289463813898254) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 139647037456462) (lf 8191327250706466537534) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 1144026463994495052) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040484) (lf 140749300523056) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227927) (lf 8191210135125922136086) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3244369) (lf 7674674284960909033504) (lf 581639)) (node (lf 90673421238057828838834188) (lf 11677581358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022407284762116108) (lf 1712209) (lf 1712209)) (node (lf 16980484325) (lf 140754334498910) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731791) (lf 3375485) (lf 8560226089090658467876) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 1035951066443415604) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653068487) (lf 1022424877619511318) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056419) (lf 8560172032700990390284) (lf 2056419) (lf 2056419))) (node (node (lf 14966595739) (lf 12482723847) (lf 1153040263674527792) (lf 14966595739)) (node (lf 94905178124558541550600218) (lf 117661435084876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 882795693562429476) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 8560289127390813863950) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88859811084653856798556166) (lf 1035951068658057312) (lf 8191327255104513048646) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 1144031961552699470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1022421581634715708) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 8560289131788860375062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3277149) (lf 1153025968949411872) (lf 335897)) (node (lf 8707709976289488486540) (lf 1080959575597367342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353741) (lf 1022435872064864268) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735087) (lf 7010456379322219577356) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879587985) (lf 819749699241558060) (lf 7231970444888118886438) (lf 11879587985)) (node (lf 11363464596172608782372) (lf 125356540198966) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1549287205854838808) (lf 747682207182929946) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986667575) (lf 7305586271203111387150) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966841487) (lf 14630469637) (lf 1153035866164822072) (lf 14966841487)) (node (lf 16980091053) (lf 119861129461846) (lf 16980091053) (lf 16980091053)) (node (lf 123710025179297) (lf 846767996055027750) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249050849) (lf 1153009475603660822) (lf 17249050849) (lf 17249050849))) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 9371927891819419615318) (lf 5973352521) (lf 5973352521)) (node (lf 16175145191) (lf 140752723607612) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 1153018271965249562) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403045515) (lf 3408231) (lf 1153040262600785952) (lf 10403045515)) (node (lf 97318524477583) (lf 1135007169977434164) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 1022413881966198798) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 7674584201973245181964) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893719) (lf 837765192095219719) (lf 8560262118987189125158) (lf 5972893719)) (node (lf 105015777091735) (lf 8855446061760190873654) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331803290) (lf 792721501991600160) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16577667257) (lf 8191093037137563779086) (lf 16577667257) (lf 16577667257))) (node (node (lf 15100813457) (lf 16912539772) (lf 8191291220809935880252) (lf 15100813457)) (node (lf 12819292335) (lf 138553498501216) (lf 12819292335) (lf 12819292335)) (node (lf 811043) (lf 1022418282294476848) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449))) (node (node (lf 11879653541) (lf 8265060173910305767468) (lf 11879653541) (lf 11879653541)) (node (lf 5436448843) (lf 9372081016405773746266) (lf 5436448843) (lf 5436448843)) (node (lf 614443) (lf 999906876060319812) (lf 614443) (lf 614443)) (node (lf 3309881) (lf 6789140497428692369440) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 6936768493214165762080) (lf 1597575)) (node (lf 12550758563) (lf 95662746533934) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 138003205611608) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194637) (lf 140751447810128) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3457393) (lf 7010609514903689986084) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 138546787237940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 738672808904917014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958515) (lf 7010609501709550452748) (lf 958515) (lf 958515))) (node (node (lf 12684894363) (lf 837769590141796359) (lf 8560172052492199690288) (lf 12684894363)) (node (lf 11511025036863824265240) (lf 1026922976333381690) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418639) (lf 140752723378208) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347516) (lf 1153025967741452302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905424130211) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 125905424130211)) (node (lf 11953940561512599404548) (lf 8412697194487219961932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273252903) (lf 882806688678707256) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 8560172038198548529174) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3424599) (lf 7231970441589584003104) (lf 1630343)) (node (lf 103915460059301) (lf 125356003328046) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 1022413881831981068) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484269) (lf 6493893502061884063756) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 3473789) (lf 1153043561404153892) (lf 3288473613)) (node (lf 1466419) (lf 1144039658134208564) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 972859989528608790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 8560181039900245147660) (lf 1859763) (lf 1859763))) (node (node (lf 12819112079) (lf 1008908580172857402) (lf 7231970454783723536440) (lf 12819112079)) (node (lf 9224227824150620029098) (lf 126457528238156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338129) (lf 1022431475628900388) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 6051252714582900473878) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100616656707747) (lf 1035953267681312868) (lf 1153043563685855302) (lf 100616656707747)) (node (lf 117661100425350) (lf 1135026961187029070) (lf 117661100425350) (lf 117661100425350)) (node (lf 1908841) (lf 891816086956720188) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7231844337501482516506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1187975) (lf 3318163) (lf 8560172043696106668064) (lf 1187975)) (node (lf 26941189349391) (lf 8265123225404600696878) (lf 26941189349391) (lf 26941189349391)) (node (lf 131956429430988) (lf 140752723214348) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194287) (lf 6125039685380314759180) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812127763) (lf 918828887084204039) (lf 1153024869840420902) (lf 1812127763)) (node (lf 11363716799950966136868) (lf 139650191573046) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1777879) (lf 1022420479841370138) (lf 1777879) (lf 1777879)) (node (lf 2023607) (lf 5903651735997144842254) (lf 2023607) (lf 2023607))) (node (node (lf 999903581619568782) (lf 15033171975) (lf 7969849227131725791292) (lf 999903581619568782)) (node (lf 69823216705591) (lf 131955757547606) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 1022421580158320678) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162371) (lf 7674584207470803320854) (lf 3162371) (lf 3162371))) (node (node (lf 3825541159) (lf 112161729380396) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 9298185951520720978006) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 1022424880303865918) (lf 15638241449) (lf 15638241449)) (node (lf 3260721) (lf 7231970438291049119770) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13624369291) (lf 3178857) (lf 6494001601647080685604) (lf 13624369291)) (node (lf 131403519221903) (lf 13690830900) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1022420479036063758) (lf 14564352197) (lf 14564352197)) (node (lf 132507057856721) (lf 7674593209172499939340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 1008901983103090734) (lf 6936804530807277813808) (lf 1269787)) (node (lf 135802102669463) (lf 9298194941127789690934) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402715) (lf 846764697520144416) (lf 8389402715) (lf 8389402715)) (node (lf 15638143161) (lf 7305658328797149446158) (lf 15638143161) (lf 15638143161))) (node (node (lf 11208532131) (lf 112159246368844) (lf 1153040264479834172) (lf 11208532131)) (node (lf 1144019321196298414) (lf 138553766936676) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859747) (lf 882802290632196144) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 6936804516513626652694) (lf 3244301) (lf 3244301))) (node (node (lf 15637815465) (lf 1008900880974069804) (lf 15637815465) (lf 15637815465)) (node (lf 5167996941) (lf 9371981940512506298464) (lf 5167996941) (lf 5167996941)) (node (lf 2056429) (lf 140750642503748) (lf 2056429) (lf 2056429)) (node (lf 3473723) (lf 7674584212968361459744) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p38778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37025cfc60717b22e7c0fe85e10d212e7e3da8b9ea5ff03640324bd98f6a1abc38185e1173f376c5cf871b16192e7e5bf8613069e259c4f48065056226a604b82568f6b2e7c35787b50e06178438292ff16fe34844d486070d2a388c06b8065244200e470b8c97085226425cfc6af0f6a1c0c38292ff16fe4c645cf93150d5e1c1438c871709c6137c5f38bd90a364c5a98ac54d1c4535363be88b50f292e7e2f089a98e32138c4d484ff1a9a4c524d4c9a917ce116c2818b9ea6334bfc38b8b80a62f14e471b49a99352019298ac9b500c94c4e90e8770a61b21ec3f44d4d8e32116c22e8ba50a022f9a3dac7b50dfe080497f8d4d26194c461e6930f89b61dd602e877510954c3630386950d72184c38d848706b204b412a81a9004a00741d5930b88b601926a6c12d25fe1ed43458e230c2231842108d4ca60b4c143b9530987ae03ec2a784db08aa4c1e4249305915e20da981c2b100c935362038b3c8f6b181c33486910d1e07f406d8e3b2606088c123824118c2353401481e7260a174444088b50f6a06640bd92271ae54c161e792211c2d4c0e38d8358a60300e414a47b7915e1eda97fc6b70c0e1c6c2ee86910b2e09041ac52fd819e019297dc2a90cbe0a42394c7150e514be623c838f077d4b5e38c84f709ea182496b52f7a5a213e430b847d25eb085c979c213004d4bc61c78389090d4bbe08591e786a6479a976c2cd25014a3e38b8665251d4bae38b86e10cc21d02974c71306be2192390c7150e4120fe458883ea5cf11d4279488d8c9610f42fc888d08614b964338832a5c7192428d86cf250d4b860fe92df81b6019296ec80d100521ee450887aa4af17e492b87fea4a31c4c1af92509187230c3fc872f8e1e1cbc3538332a5b7481c45b52d98cde0a5c14652d78d661d1a96ac5ff0bf60dec8ea482b918a20aa92ec57324b94b4e366864f0e594b4630686bd09f14b3e1d985a0a59b0b34965c48725930e8c01352c787d611d427c52c58e3647641a291db059a4a0a961c7a70f3f22cc3cf52c182d20f3495fc7ad257b1dd402e51d98e36185410f822123b14aee3d587f3915e1fca446c88d117620b23fbc85f0fed128623584a0a54f137495352b98c661a3a95bc6490e594ad644885f8a567197439f52b18cbe0a3245cc71b117213d2957c71b022613dc27a861511731b041a347698ed222e23b6c76d116e1c7a956c21b0c2d4aae1d4841ca553042c94e52a788e6130a951c64125454a9610a83532547026c12b484f918a213a399c70f0e654a8632a8732a3ff1c6c8ff48658da21cc23b5c76b10c94a7e32486d10e59495638d82c924a94a7638d82c906da0d0294dc477004d0ae638d83750e8d0ad615c806305694a6637580ef06294a5e44c8672898f06f414a44c1898e1acc26052958cae1c3c36883630e5d4a4e38786cd0c9e1cba2d2c5730b494a4626e8566a51f0dcc3a0528d86f21d02945c1f503de165a944c57b0afe0742943d1e30e59222e3b6888b0bf14a162fc88b7118a222a938c71b24e1214645d8850a5070fc41f78026a5030fb41f48026a4ff1cb4902d20510a149f692f88c8a4f715f42bf8026a4f311e429984faa4ef1b3c28f872c904f228441347278c7a1c9a93ac8b91176226a939d1df113149c61aa8728a4df1924936c70f0e5d49ae2bc86370b2d493638d924ca4d3061c16481d6a4cf086c14852658af218ec914526381360952930d24b1185497e458887884d3082c13451e1a3c217e292ec3b30b49496e43d88a11081496606982baa4af2284448525586da0cfa929c09b04b14946163833284bf17b42fb867304be10ca927c4790dd614cc07784c88e5b1c3c396524d82160d1a925c8c5116d1f5e45087d6a493073c33181d2a48f0c8402e87f50eeb225c3ba45a987120f0213cc03d0b5209e40e8441580ea105404e524583de05fc0d4524385ee0c9a920c8b50f51041e23c84f4820b041c0068104a47f02f40b3523d800e002408051d78dd2475a91dc6b50d8212fa91cd239203a07b4816523983d207ac81d44b78b5e12da91bc57b0b62185a91ac17f034d48b601f922ca467154c23052318af215f41d5522f83e207bc129522ba456417c1e8906ea0b3416483383c920bd41661e783d520b148b61c683bea4570f641ea905aa4531c6c10a8616896f00f425b5227807a48960f98064a4470fac30b44b783a600941e144b3896e12cc3615221807e019283ed07d0cd641c290fd02b0e7640ba90ec8b50f69486e01e8064a43307bc01e817f03a5485e06980d5204d485613a9213807a07c40ea481b9166206a908c1750a5e15a2907c7150c6e1c8a906c5e70bda1ab419988a911621ff2905c117004d482623c871909f60fbc1e05207918a1fe2902c769118d0cde38783610cae082c39991ed066d47a62b886c90c4e47a2901c0ef098548062bc8594a3ff0d0c3018728a3fb1e5c457878aa3f71bac36151f98e320fac27c51f78e2a18f43944861a3be21828fac3a5004d47ce2bc83a90b3547c6363862b06a21c7a8f7c70f0e621ccc34d85e50e3d47b646387fb91761fea8f5c2c3066547a60ca858ca3cf08541a151e58e1e195c103872f23c717e446391e1917622328efc8c5118547763b588cca3b713e43608344a3b313e423e8026a3af15ec33181cd0b7947563728746a3a7144c1ef83b30861) (ReplayFast.packedGroup 6 0xfc2d447278e2a1c9a93bc65524ed49e638c9278820f1c64083523583de48d225bc1f5096d485e0689216839f00f40e741d1807a07420e9c03d03a5075e01e81d6878f00fc1e343c1807e0f021dfc03f077d0f1601f83c48e871c5c3a147418e2e1d023a2c7170e891cfe38b873e8e8f1c5c3a351d58e2e47520eac03d03a913de38c84f689eb1c6427a43478e360d1a27dc71909f513ce38c84f289f31c6427c52e78e324b9a392c7150e49062e2bf818a872715f41c940b1807202c22dec57b0b7903c601d80f08b2f15e42cb45998af216622ddc57b0b7516e62bd85b88b6f15ec2db45b58af616d219fc71b067d0d0638d834086871c6c1a143458e360d128f8c70d23e1166e2bc859a8e471c54391535d8e1a4d725fbc70d17ed4b1e38c92c68b2b18bc2ca52d18e324b42944c03d251139f611682291cf91d7e3af8018a6df01ec30b50fda1fa19ac87a536d9712291414c89ee87870f0c2be838f0d854dae3078221043e1b0c23dc47b004d4da6824917b0a9e45fa9b3c60f0c1a020493d51dd861a055418845a38c9e168a419d1dd10654d9610880cf01aa0a3c90c8254a6c70e341e053618d621c029afc039007a0a3a997c57b039a4cba9aec7110e262caa9adc5790b2e4d3638181f926994d66313819504652fde388870f17ed4d5e01f84c0a6ab15fc30781a904a94d4e2b885731809480e2969202a69f3c7c13190e4977f2efc9a753518dba137c3824bbf8a2e14445df534f978a14745f6534d864e1c0a9a5c4750d854d261928064a68f2e141d98b60a68b1b7c2f083250e054d0e030801d03514d0601d803d06291db6386876ca67f477c434533d8ae6194c36a933ca677188c362820b06c24cea99ec1b30b454cee32b88c38e1a230a99cc57110d21f942c482d90b7e0c5c38153378d8a188c38fc70d0e3d4cd62bd932ea6671b64690528f8db24a3a998c7e90fa322843e851eb841647aa997c5d70db633321f9c3f30476185a996c5d72497196c34848c38e3e492c4615323a646458a418c8a110614c8e2c191588ff3146c396476d8eda1fe2252c4a50d854c8616786c2a6271c4c105835d06654c1616c886f90de22843f447cf846621b445887ce9c6f182c34a4e31832a34c2711c1db1add385e991805c9c070174991808c9a4319743a04ccd8cb616da5e8c537256516562bc859490f321e4458882e973f0b2418645958bba16523dac4df097d1e1e450886e8ee7193c2d046bb915e1dcc02e44eda60a0172229cccd09da17843038bd10d2a1ed45cf86bb0e1619a469084530dfe1e1c0324db380ba4c4c0cb4c6190da22c445e47879b6603e471180c501a603346308c9700d200c40528787116620de3d3923e88a7388c3858d21018a38c41eb80fb0a9e114c41b8849915e212426d4ccd89da17843038bd10d2a1ed45cf86bb0e16175c3348e231a4203146668e3101f6153c9908e231c620f5c24484d9109222bc41b84551c2e16a42008e02999b388c9908065019a325c666842b095238da990c3c51c2f33346b9c0cd00c924b613a81d082c312a42578160924f21143c9c8b30f251aee2eb85bf0ae200e401f86bb0dfe249c666892c914f22ec45386ac999b388c70b8429192d24b635c803b007e1abc262898b1c62124c70b49278076333235dc03d00761c6438b86bb0d5e1c141888927199a24b41738db2925b00f46b94927899624cc494892d124a193c28e932109c2249c23583b311214c8627f892a97a313b49908bd0a6574cac4ed834d13a14cae1a7835114f12f465e8868b0bc24cac0324d5b82d2356c3cb532b9c62366435c86af0c26181c01d8039007a00fc6668c971ae60a3c70b84c52653098c24988fca64313b45e885d700be02cc06c9320a64f14045d5532587a6136a990d3211a414c8e4018770a64338c407d86b90a96121c2d48e17079a49066e084da97af1eac0b84bd197ae117426f87190e2e2f425ebc6ff0d1617845eb4bdd8a0213fc4c14bd780ca181c01c8613007a0a3c01d86af0d760c446d98d99199a325c6b982e704c623d25e8c5391c6e1c5c5e88bb797ae14342878511176d2f5e9208bc70a322f725e8c7190e2e2f5c5f78bb90a3e2f425ebc7190e2e2ecc5e0cbd70a262f025d9c5150a2e2eca98fcb79263b2d94920c51b16b11df6920877ca6370ec4923531988ba019298bcb8d06c229125eccd33171929de16182c714ed1fb645887ec973f13b42f08bd90c0e2e7c34a871908ba116c5b68b7709fa2d0a98ac6c9115322c445486aca4b722bc4244e3b8f4e374e45987869b8305a44248d5b915e1eaa5cfc4ed173e1ed2699cb1306be2b725cfc5e1173e2f664bb8064973f160438d82b1035a2c4c38d835913de2a3c1a581951a652246369849f24b61682401c8b50ef91c2e06b806489db1ed435b86af0c0e1a44347870303fa036c2768065244e00fc2db870b138913b6362862301b61abc381857109d91c2e71d8d730b3e385a276c6070d6e1abc91385b703fa019401f871b127225ac27682a911ba0d3c1ac8bd889db1c5c4be86cd0c9e1c644ad871b12721c2c47d8361041624341a682c306661ffc3fe8803114222c440688911152233c2fc86ad09da1cd23dac6b70d5e181c38d87b5173e1774348868f0e0607f406d8065244e00fc2db8977127225ac5ec834d12192f666e98d5b0b3e)) (q (ReplayFast.packedGroup 6 0xe24a2487470b5e40342ce9053007e015402d944d019e035406d8ee705263994810806904c6294c536851d0146297c0af878b022e009c3e18179036d5136032944b8bb21192a24c4b9077d511e1e085d308c551160068086a8871efc3d954418f7e06e2a1fc2e702f606e2a19c069286550f64018788a8772de45a28503171950ce05294330f1150e637c9056a86f037c08180e70f2e1e8aa1ac48520a150ce4018086a86301ac042942f820650b63cf877aa8571afc35883108e5f1c4ca1488890ffe232c39754298d461aa4a13d26d284b47b41995423842a4dfc1a982cd04ae0964a10c1f70351507e0fc81a6a83b1b7c186541b8f2e039aa0cc71b0e2a505e9958a8f13de0d2c589541580de02728bac4790985410e8be91750a8e410a630cc610b0d1a9e3538332a827037c0725411817202dc813540f80da0292a06c0c501763b8aa05c3d71c3911460ed8450a81338246b5859f1c55501e3b8885f0ba1065e0bd8196a80b090c0d354038e360b248fd53fb85924feaa00c6570e694ffe3f382daa7e7079c95e53f185920dbc9f893f2a7fb0d041a186b50c161d029fdc36b27f3086c1a353f7924e135a9b5d36b067d4fd60e6831496372c8421d8b1aa7e71b941b78740a7e3182c1a353ef85921b0a9f6c20506894fae0ca86c90b114fa63538734a7cf0d3444b53e58cae1cca44fc6e50cca227a9f1c2cb03a14f862808b40a7bf084412b53dd84220a429edc2110c2d4f6605e808ca7af065416c4a158c4618ac50a53d58db24f4e2718700a7a319941b98746a77307dc15d443587c6196421a47458e861d1435a93b8a79f1b9c36153cd8db21d0a9e5c06f004d4f2636d85bc94df195c53753c785821b1c9e1533da4fa4cf29e2c6e70b6d4f0e2b986d51151482632c9208a78308841a153bf8f6222da95fd2bf02cd4ef630a8256a77707cc0ea53b98c160cfa9dbc3a3090d4dfe1a9937ea76b15942af9072a76718ec2cd52c582264b129d8c3eb273d4ebe10482c306714eb631f93ab86ae1ca29d4c215067d13b6320809b084911462768450a3ff0d548ff53a7843e4e96110929aa7231b6c9c853a38baa4b8a9d0c6e10cc21cfa9cfc641013610829cec5bf0e014e6e2df83ad0b694e462ea85b50b7617ec331928b2722073a9ccc475090d4e5e930871ea72b060c0d25393819e0a429c8c17f0b2d4e3e1c483be866b1c7c96d8334a71b11cc243538ba0e241a42148ef0a71320441cd53878732202c02e5385914e231a9c1c63724014e0610085e2a6ff08541a2537d83fa0c9a9bdc291052608640e953798fc21dc29bbc21b067d405680a859f20e94dd63b887e105413e667cc849323314dce1d48486a6cb1e4c3b2535587524d2e23984dd090d4aae31c92aaa6731994984c6d90e7d4bde2718708a5c718e41d49200915710ec45552cf8c6e1c8295ac63d0e414a360ff85e285471dc43f082a2a4a711e4279482f905e483641f849ea413081c444520387120f1a8f5d1e110ed476e07c9246a3a71d7c3b24e038d924ce25e8c0291c0524b638c92f6918b1c3c971488d87be223212fc65904bd22ee1539364916b15e49aa48918ae622422f4c5e9241922ce062930891631b4c96748af807e4822456c71b23b522ae32891d28b4715cc2d148a58dd6480a450c7192695227e38b928c912f1c4c8f547738ae61dca44ac71717a1224e01e892c910b07f438548838c82494a263c219098d219638788648b0f15c42c345a18ae616820ccc02b0331066e015819a832f00ac0cb439f805a0e7a1cdc02d07350e660168398873b00b41ce408980520222045c029011502160148084810f00a4043408d80520232074c03301d1039e01980e681db00cc07640eb806603aa072c03301c9028e01880a2814b00c405240a9806202a2053c031014d06de01a81b6837300d40dc41b5806a06d20ddc03503750e8601683a0876f00dc1db43b9806e0ee21dac03707690eee01b83ba8e631c3c39847cd91761f32435c8bb10d51ec646287b090eb231443a4019912e006240ac89710291f1644b87c48f73225c3dc4781912e1e02433c89711091f7e44b87de8f1b225c3c64839912e20e2410c89710411d8e4578762903f22bc4414813915e204a3e1c8af0f851e5e4578796901b22bc40f417d901a05f23f5c80d0fd51f4e40687d29087219c421482990ce20a2444c8a1256921b6450889e8fcf22c43f34819916221b2405c80b1031221e4058888909b202c426483b901620ea412c80b1049217e42f88869013217c40447e190be1f823e3c85f0f8d1eee42f87ba8ec322d43b04853916a214a408c8b510211e8645a87a08ebf22cc3af485991662162402c8b310091efe45987be8d5b22b4356488f91561ab23d8c8a50d5917e644a85f88ef3224c2fc4777911e17e20bec7b102f901763bc805c8ee31ddc02e476f8ee201723b2c76f00b900663b280188ecf1d9c00c47638ec600623b0c76100314dc60c6858ca5431c3c95043338e260cca19ac71306690ce638983388e6b1c3c39a44ef8e2213ba2c4c5710b11162e2b8858a8b1b15c42c65363807e4d8a999c7172665348638b8d20999b15ec66652a58c824a92229c71508a54be601f92f8a3cf1c6c8f352ef8e364bba97dc21125f54ace38b92b2a4d300f4934427983e209e2924c03d24914a2e2bc928a8b53) (q (ReplayFast.packedGroup 6 0x21daab4cb710b822dcaab3c07724f555663079558aacb00ec01e942aaac72c2cab0c35f15a9557e01d955d821249eaaadc0b7190d556612c954f04ad555e3358d0ea45f48bc0e9554b8d621afc09f81390629551eaa38dfd07a23872711d54b1c463522aaac7f50645554e05e955180d60212aa7c5790afe5082aa6c1410529552e0f381e11a495526016802b1a71551e1ec83d51be136ce0bd8db2aa8b02f40628c52aa8701bc0585541aa8236440ee8d6eaa8307ac0f08d50aa7f03dc248892781ce249c269553d816a4af2a9dcdd3014554e605e806b010a54de3be8168aa6b518c3d355338af215fca815531a40e1f92a97c5831a1154b607980e6aa5700dc0198cba8547030c15155298a9633f2a93c6b10d7a15ec2be83c1098954962a68e1caa4715342a58e18aa4315e42bf81fb0351547e0fd8254aa3b0ac434a551ba56a48c245ac06301aa036c45a5515aa2a33d2a8cc85f0ee1545e2bd857d09520f1aa8ac59f1a19544e4018084aa230abc1008690aa1f017440583a0aa1b15e42bd80610bc5542e69685831b4154262bc857b136e26d42e089b8aa0f01940fe81f904a9541606a8460aa0707e40d455018d92160c16c4e279c16389c2498cc2a9ff0aa434854fd84020c9aa7dc07124f553e61d98e10a9df1a2c8265479864e0b849fb80e88b6700cc2d98edc8eeb1dd426945b3806e00d47948f0529de16bc2d885b30e021c0c2579478a9ef061c16754ef806a3c1401d94ef06120c0c17d9351006e3ca464b83c2a9eb4914a7294f38c764802a77c0351e0a00dc7948c97192653bc0e9818729ce03c2a77c0371e5253bc79a94f1895e03c2a77c0351e0a07cc0fa84cb0e1153b60058043008e134c1ce8815902a212aa75c1f50e1153a61c783bea9cf12d425e86c292cb07cc0e9490b9216236c0ca8964a9cb05fc0d250c384ce430a512c6c70d8a2892a71c1a9248a07ec2db54e1859a087c19f54df8b3607ec9004a49888e110452454dd8c820962a6dcea3214608ac88754d98de21b0aa6bc6850cf6185aa6ac03b0072058aa69c46b09dd5346368926c835b07e40d654cf8cb6175c34754cd8f1a1e9234cd3970e591a5e34c85fb0d2d22c62b988b089e31b0427891d9068d532e3a492b4a99321d445b54c7917e21b433654c588f212fa3fcc6cf0ff1530e3b4871ea9831aec5eb54bf8dbe4fbaa5ec63b04ad52ee1ef8430a97316fc33654b788820f8c21853ef8e364fbaa5ad1df25a552c696e88cf24d90a7e0f580bf010a52c414f54b3817e0a7404294b190061f6aa57d26d0be20ccaa56c6e70b690cc62f98331114d223e444888ea95707ec0d654a98baa1c1aa53c3b324ee147c4658831086122461d98890a94b192430f84470cd9528e1048332a9431444969549f8b7e0a5c337549d87521652a4dc17f039d4e96360946d274a0d12a4cc3eb07de0eaaa4bc395084552561d18392a92721ac44d54918c721074211920101aa177c032548f8b82161aa46c6c7069a1c7aa45d2730e594dc61ca9370a913044c9635487a4e619b2a42c37b01e1520e2f08064a90311942eb83c4a8ff1bcc361547d84ce06d2a3dc0b702cd51e637f86f70b6e51de17d80f0a8eb0ed43c8c8250f2151ce10c81c928e3198c14653c9a8c61d92212d3c90bc5107e2128601083d51be1658326a8db0b3410f8344a8d71eec40b546988321182a33c0c517ad5196174859f0371518e3c980e4a8c3163c20b83aa8b4f169c1e0545f8c0618542104dc19b82134aa2ec5af0781516e412879c920700dc0198fa491ef19843a348f3920623dc1af88f2a8b30e64a2bc80b0f09515606d8466a8a70354232545181ca004c0da544f857607f40ff8708a89b11d408684f4a88f0fac97354438bf6182421053db8c824f6aa1cc4e7286150d60318464a8370aec0fb8258a82b0f3c35d504d81b61192825c6e90cc607342db50338826106c30b431383ca00ac01980f525790c2e18986b5061511fe23f86c2a0430324a0a500d844606927fcc1830351340e17081b8822f340c82a83d52096045ca1a4f49895e4e3a773c2ff05e61b0a732c1990f071eec3c14d058f6e1dfc0424d03822e50e4828411787ae413c81980cf1dce510c1eb904f2066035473280cf1dce01a406d902100c6045c7a483d320960f34826838907b6415402c80551a0634141fa8411082e0efc1e084890b3a169c2d78617201a3fe42d580890026506c3bf4ff9844608ac7fc85930302069a819c1171e920f4c82583cd209a0e2401f83db20aa016402d806503ea07ec100900d1ff240cc0bd82e7077e0f04244859d03721f1c3cd80eaa8870f6c82a83d320960f3482683890756164c7fc858107ae413c02d83c1288e16742d780d501b64034732902102f6098ca214117879a41341e9904b022e16a242ec78d10b9045e1eb904f079a41341e9904b071251241ed90550996016c2ce85a70b5e403408b85690d0e513422c80cf01aa036c1d58ee71cca40842c0859304c63fe40bd9443845606dca218198a89b0f3482683d320960e2401f83d7209e0f6c82a8d031a0a019423181fb03fe0fd420c8411082e3fe48108e650c2e05ec11585ab1dce01e40588219004d16ae02a805b04c601a40db808910061f0208bc3cd209a0f4c82583892892414c29e83cd209a0f6c82a85ab0b4e0f5c82783d32096) (ReplayFast.packedGroup 6 0xaf2b5cc10b2d655ade2cd94df03495ad608593faad670b241b68346ad63086c1b88346ad5f222c44c56ad8c6a1a52a4fc663051a527c2db56ab813605d409756a98432071c0c556a7a3ae4be491684f8ad4b188c3628588ad475a7490584f72d430fc4013569f8396062ab4ec47d07de13cab4dc3eb01361904211537188ae026ca2f841f26e2220ab4cc45900c95a5e36084f2ad2b18d410a8252a5b3198c82581cd0b7e4b62b49c2110c6a185aa6ec3bf23ad508632094dd2842095ab48c351040e0a648f893592d1f1f4c460568d8e12158434b5397a72e49b2b45d48d25b64f9aa51c2c30696528aad1c5732b454dae38d936aa59b1b0496651e38e1e478a979c61d25e552062a99480902b0f4c40a559f8792567ab09c0f52c2556160f09584878700fc1e1488d8c3e2232a58c6d129615a2607e8320aca702d4b294d5b81be356a291c06d0a45580605d9600ab6302f4ad854a781e605a2a32c0f928f550a60f094648beb1954a5343318bea0cc22f7c5ef28515a0e1639682a9a31924a68566f81ee59bab36c3cd2cd959761ed965ca5ff00ec97f55938176564aaccc0bb2b31562607b9588ad0f03cca9c5571819a55c2a88c6352a2150ce05a9432a76b15649da53d58ea24f520bec57702f959ee370967a89ab034c26a566383f6598ab11c3ed2c4556ee06495baabd707d4af555a58ac256920cbc1db032d22d62fe88b4a75718dc9d555598bfa5562458c651116150160fb9404a82302eca08540d818e503250ac61d1429168e36685a28ee71b343b948958dc62252449c1f1112554ee05c82a12a761f62b42c75725691d663ac9634a93707bca4d45b3806216caaa1c0c92a8523de37088f688a717fc22954b186be52c4928568384120d7c19951e38ae6478c94952f3a72e5342088c09b0af20fac49684230c2e04441d292f2a7bf0aa49ef435786ae1c8ab1fc6d92c7d5a060b98064acff17942f69426acfb1ba42de567b8a6e23dab3cc1fd00c913560fb8243057912c625880f0894f0bec25380f089a3134402c84d4acef2044440567590ce212ab39c2ff0dba03c2b38c4830d8559be24980df01d159b62478427076959ae01980f70d7555ce0f0858302f606629b7c0cd016255cc9b756698db616d2a2bc05b00a60234a2b839aaccf10ac053566589c21302b31c5930351598607e86baacbf18d4349565d81fa136ab2dc02d10261aecb2cc00b0731595e000800302051df63be923eacab48b4abb5653881650caa40c4a929015946131956cac9f19a4231564d87ea1182b25c5fb0c16094a3efc7df0f59592636e84c8ac8f033c058561581aa585203fc1ff25bd01f603f807d0c2d591606c8466ac8700940d35641819e118240ac815073158fe3a792b2ac7b19941be8740ac774dfc9149639821e49eab1bc57d0af61af435883c1097d2f5e05b8bd6ac6b18c439055eda81e037caf64293801a0392145c2930c160a2a350c6a30d4217e2b19c5d5209558c631b8728ac5f180c394562d919e1ccab15c6c70d3158a693d83890d86589e1668026a6ef0b249bb548f8c36523a430d2b710c21542b12c61d2919588e04a821701013cc679891c3085246dab10c65b0b69587e27c813709e5494e2999252ac3b14d43a1561b90961362b0cc8032bc1585e3178596ac2b106404e5613863e518c3f756118b062a22b07c4072c1b01a4b0651f38c7247cab06c0b5010d582e2738102abbf109caef452189ce1482b04c17b0369581e01683d1257954dea9b8086ab2701b4ac9560580520314b01c0f32b4d58062039432abff209402e55fda2120b9487f55fb8f5a05a2afcc3d5257d57de334845eabeb15340b4425b88b60eaa128c2510c06096aaf9c6f50d8557c6074945b077157be2a7816eabdb47f40724815902a134a13fc3b904fe0e72af5c5af03a557a624483beabcf0694a7981a8aa6b54d40b3485d8a9605c2291c0bb085614fc27380a510ba148aaf2c0c10806021aaf1c4072bc301ac04355df87960ed26adc0f31ab6039aaeec20100c9576e23a84f8abb303d40f680e52baf0c843fb879aabab0becae9c1f3064d574603495cf816a0292ae6c5dd0c5e1a42ae5c3d12b9356c4adf55c782ce571695d8320ab871ea40b355c1816e4afa999c74f266556fe3d48170ab7b10041cc42f9842a4952177c2f905de1b0aaddc3712a8556e60fd9220ab63200c40895b0ab6f1b943a155b588ea13d2ad9cee701e156c620583990022021aa0ac037282956be0c182ceab5b006c03255ab8796109c2274015802a00342059459010d56a62058086ab4f00cc95f55a581b211821c5c38b0755568e45388770b49568625483beab3f00dc1c1938697fb2e945f3850117f9567601b802d0792530203ac07300ea185aacdc5930755566621580a4ab2f099c05154e583de5392acac7ab02cd564e21480a4ab23092415a551d8c6a5472ac7c473099103460688064ab1b157c233558ba86e040c02887a50f02021a13fc811103909ce139827f0c2d562624980e6ab0f035420980750139561601a83cf0b3e1dc43e381b8ab0700ac07b803307b64fcaac0c0f301be356c072557f804602c2abec1db02f6066aabdc20103f2165aabcc0c3298155de23284612aeb18cc211557380f209cc058557184ee074401080b0aadf00b41e992bcaadb01b4051556b90d6)))) (q (q (ReplayFast.packedGroup 6 0x11cc452581f88e6137c261426f83e2061413781ceb03b1b643a34db383b636caa28c7970f865142c0dc0690145606612094e4b02f1b7c193581581a60af2c09c10b2d6160460d98b86b01f00643d28100ae37086c085971ab01b18ccb5886bf25da4ab2c05c641042a0d4c441809b075206849408422b013042c9bf54b990da52e2c03c92700061dd2c02c3e1111116de93594e50b6d600e4f89801832a2a42bffc34d152154461579510adef1c44b7b52ad8e364ab2b79c6392de5488e38c9222accf02ecb33568983da5a22bcec6cf2f394f3e38c93ceaedb1b34bb657498dc65d228bac52722e95cae307972a975b18745d6569f85965a7a9f5c62727d5540e0c19502affb0d5408997db11594f2601a93c8a8f303dca3c5629807e58a2bfdc1750a5a5ee2982c62727d6065498257f98c661a42bfbc63f0e515fd62e992e2a4af082c92b9312afe714bc99c43578c7e0d5a2dac6e10b695fc60e18244afdf5d0c54245e78bce5232bf6c5bf2fd15fae13a974e82231c6408857e98c96110433657e78c8e19b2bf2c06d286d5f8e2208b48afc328d414c89dea6270b1c98957df821a056abeec20b06655f6e3008728afb30f6c3ba57d78552597abeac10d09f15f4e1c483aaaa9b050caa654ff8c6a197ca7f57d1888219cabe7c4470c3e19cabe6c6490cd95f2e32a96dea97710eca5d57c989fe140c4fa47df8fbe059a493c0f7124d5bb601596ed2af90bb601a803305d95f1e0bf9662ae2f18a4b8b57c58c12108ab7fc0f72dfd5f0e38982090c4222225c9c441088e2e4abe0c0ff02b55efe1ed86baaf7b084432f82a905195eee26186e70b515ee626e8568af3f11cc26e979eaf6f2d2c2888b48af6b4b3c390863116f95ece28f8b56af5f0824bd757ab8caa147439a579d8caa147c39a579b8cae5eaab3fc2c706be59fc38f979b2f395ec6108828eaf5f1924a5857ad8c02182434842458dce198c2db42398472091430b57ab8caa2962bd4d38f0b715e9e08480af02bd5e960498109025d5e8e04983ed08415e863098290a97b0854a5e579f8dce130abced67f272d5e6e45b85f1240e49429e7c57b279d52b633194acaf330f743bb57978f4e05aabc4c6350d215dbebc488ca82235dbc08852f38c924bcabcad6c90b795e4e2329442af23192432a8bc2af1f00ec01c8158a7ff4ffc45e53cf88f24f3abc6c209296154460fc964b2a214e6e464873482db0f7c336939b086105ae0b5805102d9527e10c949eaef3082cbbc578b84360d54b5f57898e260824b6f525387d6494ab6fc3df2dbd5e1e0fa81d4af0b14cc5b25205a40a1fe2bc1c6490ff15e0616182dcaeff06549f5886f05b954c61618209032a0ce4a9882dca84f0d8432b820b284d5df632a8b4aaef7481c43457798cb20f7c445571387c65c4a906d20d11915dde3058256aeeb18bc90057738c6a0952b50c6c12ec20fbc27d43a5874a0e4ab4ed69d2d4213cabb8c63504ad5dbe30592a2aedb193c2d2576b84160ce29dfc2c3277e5232bb4c61b111155c60f89570aecf07c415b57658dd611e407785330985594605c9650aec7060c36157618596009abaec10d2eb95d7e08c975d8a66041abadc7fb0d524782397c65507be1cbabacc64f23c55d5e32b9396aeab1ad43a357538c525a2a2f7c70f0bdd4aa61aa92a8a95f195c93646ad8c9218749cb45f3857e1ca41a483328bdf17bc35688a925ba2324a5745ef8be617baba8c45b244d4ab632f92ac811301a405a8088ad27197cb49574f83e20acab7bc57307c65bdaba6c7170cca4ab2ba5c5352e7d5d2629b8742ae8f0dec3728740ae8b1b941bd8d20adaf14d41ba81192dad5d0e29a9446ae830aa410892a2ae7f0dec8ea573d8c522e92b9dc1590e76056ab9cc35526ed16d633085b4adff5bfc07357318dc61994b9857378a6e1d1ab98c5372e615cd61ba92eeae671994b98c37d0e8d5cbe0bf8254ae5b15cc32883e3111123063f588c0ae571ac4164836d2d6604549a0927aae5307aca60572786ee4b62354c5f30d520cca8bac4e10dba45d2a4fc1c9293d5c9642f85ccae471384078572187b21aeab8fc1192d655c7610d971b86e20d0ab8cc6b50e0d5c5e1ef8888ae2b1f0c0dc57138cb22222b88c7c50f595c3e01e803f0b795c3630a8254ae1706d43e28798ae130d4c962570782265b62b82ce3b02d15c0e03580bd2a6d21d643a866eae03192c33747678f8e1d9ab54c2cb2d514c860129320a7eb0ddc9fa56ff80321e62b7ec15f015a0192b7dc10d0a5213d2b7cc4790d855bde328888aadeb14b4077815cade700941d296b6addf192cb7756f19d36100474b480990121e6ab77c43d0cd9524ea49866caddb1eec3b356eb8cc21b842db56e9812204bab73c6010c2a0962b72c66506f247521fcc3f90ce52eb630f861b1759488e3199222adc71b9c66656e181a60272b6fc62d11115b761b996db84360d0ab6cc4f509ee1b0430a8344adaf0d1c30586150e8e1acc27d53f986e64fe2b6ac6dd09855b4e2fd860908395b461ca841cac5f58bc1a256cf8c9a19bab66c5d52d971b6c2db537786d64ddab64c03f077a009ab63c60909f55b1691a828d052a07dcb5d487590ea2262a38c1cd28e14fd637493f4ad87036c15e48b99172185427b4bf5979e2fd4b60c51917c95afe0858342ad7b4a0421056bb819a) (q (ReplayFast.packedGroup 6 0x62f630285fd0b7e285434995650cd215ec2bf98bd03e20744c78c2ad00c962f6a8585bf2a8e63a417086b10d7e0c3409d98bcb1df15ec2be84af078d62f60f695492a5e03e4c3f8035317a34fc69e80c50b3e60eac5ec58302f637c46f780c52b0961fe69285831ac538c6b1c8346848f559435886bf05520abc123928930fe0c3245ac3511c610b6ec6c85bf0bfa285430282db0d262e343079533152222d499b91f10692094c4f848b592fa2a4418b98bd13e222d49a458bd917a1f9c3628351032a0b7a5d1d20b1745096e2bc857d04b64d2216dc97d0af22e045c698ef0c460c5c54898bd162a5ffca4688bd0fce1b1416182dab1df0a5c18b98d9152227c41a898bb2e562c52c76d639068963ae30285fd0d1e036c9a458e98d621afc2bd857f061e224ca15552faa5e33c2c71c12702364d9ac61c13b062161fe358860f0d7e17f412a987f05520abc18898c3318d61fe30785fd04aa0aa41579288a79f15e42bd93cea64f00ac0f294c097472e8c27f932697472fbc2818ba297ff18342fe987e97e32ffc27f8bf0a41715fc2be920aa79f2afc2e08ac4942b2e2cc718a150d7a4f3c37d86fd114a63542bd98e91c22480cc6b58e996c615ec5c383b316a9639e161834d05b16396548953331aa15e45c089f1032a352437d8d4ab1c728545c58579279e1d749d695330df62e04c6a89f1152206546a453cf942a2e2cc6a93cf1c7162e60ca89f0a79f15e42bd9380942b1ac435f93cf142a62e4186831131c204ecc718b789b2b352c6ca822b18bd638e2fe8721171a347c2a084ff1c6a2dbc0a492d0b1c31ac4c1e58df83ea4a22c30c0630bc5284e2238a12942b2e2c2bc8b81279e28543ab8b79275a27c42df9861113a20649f58a90b0c315e45c0861b2fd22d5250ac579279e1be42df9861171a28545c089f10d8a635c1ca8587103222f48f88a90b1af1af42435861971a2e2c9e798d70af21be435e861d1702121c36285bf0c1e15e42fe857b30c163762bd8b86b0c30e542c385e3103207ec45e986104a51ee618f87b9032d636e2bd857d0781635e2bd8579251a4f3a905d20b25a163562bc857b31aa2e02c67ca47053227c298dcd91006e36c42bd80f901862e1c98d8b62a79f6364c6b93cf1a92633cc0158d98af22e02c6bcb8b0af663562e08b86b1a7048c0969366b1a319ac6ca58cf8d624eb4381870709c61d72c66c5831701632e12998c9825a09529e7c57f0af206acab2927b012255942bc86b10d7e4914188830d279e631e0a89366b18b1c0c38384e10eb94f3e35f86b1279d630e35886bf0af615fc0e893ceb18315e42bf8241317f07dc0d355579a36555c67c58bd8c0a183435f85fd2c7562ee16186c9041206549ac933105b162e62bc857b03ea178aa01c579280562de301860b0d2162d611081152d6562ce1f083e3166962c626184c50a160eb4bb650bfa17e44e41158eceaedb4b4c93e976cb15f28ec14c89e4b15b5caca0158aba26242e41158ec6839700940e583c0a80711cca0158a98a9a152c8e358a789be1c028fdd76123f5629645588791161628e797842f236962868e591bf08523ce2b6bc6e308f25b5ac4fc30b059d62761ef85f4b1371984370970eb133175cb3458558c566152b6bc03b007e1322827c543209d5b1e08c96d70d6a1b04b6358978dbe2282ad9c4ab090256cac4ac407085650cac49c0f7286d624617381b8b11f23243f382c306961b24c46c19505b9622e07c94c0b1130d3c10483612f17195c34f56a186e25e2a9e7c30d028e0c42457c8af279e49e41f896a0a4bb1b4c92e5887919649dac42c6cd0e69620ea5191ed2f395da62b89768b103033415d587f8126108a942c5710c464a1499b587d8d425eaaa12c58d103222f499b48c38f0e4faa34fc8c330fa1a7ca12587da4da1a6c461587b869e5a0aa68c35f29a161e630e871eb0ef48b42de58758c3a5a2ac39c1fb034d61c6166821f068d4976328925cb0df1b3434c56f98d9e1a623b6c1f506151aae38c96f88bcb1aac34e85f10bca1db41994bc1976e2f028c7c547231d36ce01a8db2a573197495c567b96c259ec5c256c7ad8e1d1ac36c64124c561ae115829ca57715c495d53df8c6a4f7abbcc7132ef161a6347869130cf036c23058658c2a1072ba7d1210b06424a927c0cd04ee5d3a457c8af249d618e1b08363159161861a49336b0bf1474582585d86c64e5ac2dc237017e08ca95dc62724110c7695d831cb0b34ddc56e5261a4c21ccac2bc3610e65615610391e08d4f1ccc39885f10d4d614e29a9732b0a3082cb8952b388ae15b23a9c7530a5e4aca991d323213d613e28e92a0a7d31c3c32a83df11121ffc46593e90665613631388888f731ee43fa584b8c921ccac24c5c11161611e06d8462afcf1704bf3567f8da259fac22c65f2445610e3408616a55b18cc95658418caa1474396583f86ea14bc3a14a5b8c96193452d583d89c61c12ae6c65d0db25732c1dd5190b9d60e636e8706b06f56d497381232fb560d631e91f7025a108aa43c649290e4adaae6c62f0bba573434792e10e0526a631a89a8b067035c15e583188523ec2c17c3a9083e537cb4c582d8a6a58fac15c6310eaa1c82c14c515304f1b3c95b51f9821a47e2c12c10d258d56de1bd95b6b047138c2b656fb88ea5bea419c6d1086220cc396582189ba) (ReplayFast.packedGroup 6 0x23bc4a14ac5942a4eb454889f10696604458a4a15a8762e32329c6470cdd16966528cc90b3e32ea136c2470af615fc12e81d704da0dfcc5f8d5e84db091c12e860f0d7e16941368345318215ec2bf81d70af22e04a158d2526fe600a2d2c97d2c7109b612e82470af662fc4be857b0afe091c12e81d71aa228541a486050af217f42be8027158a27c44e3826d0d221a54c3985e11a4a08ac61d80d52b5909b62bd8b870daa194c1238579170209742bf81d71aa2304c4f889c7040e1d545c69337250a22fc3eb887b04da16942168b54958b1afcc044a158c1e1afc2bf857d068a04544be8026940b32c41738d58920b28544828a0509c64d82502c9050eb61bf448286b10d7a15ec2be83c1140a2a8629684be940b15ec5c38a150af6091c2be83c115420c9c0fe8579319a0eaca998b630c1e15e42fe8b81158a352470881950766498c5024ac58af22e042e08b8a954315e42bd8abf158a2b1c5508aab0b8253e24e3d8cf1715241648293ad319a546c3aa98ca937b271c70249a5937a3432482cb8d142a18142fe89a5317a241437e868e920b2694482824731da285435886bf0d6e15ec5f858bd8af215f4c6689a50756241412398ed142a1ac435f86b70af662f45f8c75d09be0f0c9058d7117e162f630285fd08b659e437e8690934b28549b098cd0af616a44d2540ba8160f6c1ec8e18a817502c71549a5934a6372705c3cf079a38aa4d2c75d120a54ccc66824731da285430785790bfa15f4a0489a5079a382c4e3868d07560fd420c8255317a26f407d80371c4663dc2cf8c5d1a92364405f98f2b1ef34946a88c3b018663ce1158bd0b17b091cc768a150c1e1afc08d8129068a4c6cc5e859f1ab1382e334824731da2854c6686050bfa10dc34985790afa0eac44283f5116626f24e3ce1d0b3e359a4deccf50b3e346a4d2d5331a7a1d74c668a150c0a183c2bc85fd0afa26940fe83ab0d26361420c825518a208ac4f849a5942a1d7448298cd0af215f41d583f5261619a430285fd0d26381444288b31a192416c66824731da285435886050d7a183c2bc857b0afa00ec01c803f138e26f41d58d710dfa13144d289970a260ecc27f8d651c1626c448292c7029e0a526b8cd711c7163b62bd857f12c963ae1e08dee9c2b37bc2c18d3c9ae335c42cf8e14b1bf58e4b58493388162f42482c933138e06cc48258cdaa66637cc6658e583fa5b0ac6fc6bd0dfa121ac6cce391c02160c6a5552faa5e346ac66ca150af238e470098cd1a95632ec728b8ab1870a5415a58bfa856291a477c60f0d7e17f41a2812111dd604630786bf31d950aec088ade942b091ca7e436b962a0d7456f42ad8fa608da123c247142a1ac430285fd0eaa25f4156869131d61c0a156c247275a27c44be85790afe28543aa9345034e18142fe82ad0d2a0dac9a480d51b290dae30285fd142a091c3aa82ad0d2a546c9d689f112f225ec4be8579170215fc9a281a705c20dac97f8a9129060654059845b1a7234b46788b45072e36948ed436b848e1ac42df93ad13e215e45c086bf061e50ac1ad98df06d62c54548977ba7d65deca5142ad942a16fc2bc8b81048e4eb44f8862712fa1d542fe872306922a441569482974715e42bf98be8f9f31342038df0854718342bc85fd0afa10841d54247b1960d245c685791702188c4be98c3048e0a8c50a86050bfa520c37d8a9117460ab614b82b1055a27c4523819527d6081c3e758cb971a25f42bc8b813186091c50a953329062a44c6582b131ed632e12398c30df625f450a9483171a18142fe8ba38d2a117422d8ba2b187091c15185792a6635245c08a91032a27c45c68247318654cc50a860f0bfa25f4096920b04aa2dbcc7584ff0eb62de2c61c2a30c1e1afc6e898c302420d14bffcb8d2ffe2c52c61c2a3048e54cc6a48dd10c1e17f462e8259045e27c2c5ec359171a4cac6e85801986633e41158cf091df09644779638ac7707d40e842db8c1e17f4c644247971a0b6c12395650c1e17f4b1d825501362d14905850116dd58ee5488b8d0af22e0415189f127d6206445e91f0848f0b6cab2860f0af217f41238b81171a2a4493d943b1a6206544f8809104b150ee54886050c1a1afc2fe97ff06a22c54b1d89f0848f2854a1d82db048d50eea1d8358aa3b0544186551583e24a22a1dc60f2d665594b1c531ba6562e326d2c1e503d234a216dc6b105b6548438342db85b6559450a86050bfa3694c7986929b4b559430285790afe1784c3986f92a3a019216dca151b4a545416d4da58d621c1c343870485b7285415182db05c21ac435f86b70af654846d887030d1a36444bc81e909be4c6c1e18e1085b7548468d42a38d6216fc16d870731b262f4a1d82a31b495456ab286b10d7e036403281ef31860c326d2c57b170e1ac435f8579248a0c3418898ef02765452151c6b10b7e1c1c50a87030d1a19a435f85790af615fc0d481ab248a0764111831131de2e1c4bd89790b86369407c82a31b0a167c6a84da59aaa167c6d254978382080aa1dc6b10b7e0b6cc5e8a150e061a34c6c875b171a183c2fe98cb0d8a188cc7c8349266e22fc3c389f1025a600430685fd0b1a525ca1d58f9952263de45a89f0b1eb10641d558bdb1b2285435885bf05b61c1cab286050bfa1a4cc7498ef31e61214c5e58f38af215fc0fb9303034d))) (q (ReplayFast.packedGroup 6 0x37bcac98c8300724f2a6afd27505c203cc2bd83c51bde4c040b48d5b0f56124c3f98df51abe3684a9998ed0dfe552471194151bf9357e17080f30af60b9c6af8d63064648641698d38a60315ec1e28def05c203cc019854b1bea380437c86fd1bfa36841e781ed05ce358c95f92192a9149d607980df2a6936063c9894298ef15ec06280c3016e37c46c08c83078a00e40ab8def00fe377cab88dfd0656358c2cf8b0e875f342407980df1412313403580bd24ea0ebc07295810f2a200c3d080870fbf13f408143af817a0b8463b8da105ce0ebc6b187dd0fbd31de63b937d1b010ebe17082e5075e055c6ef52758c1a17f42118c4d01e6037caa996870efe15342a587971be237d470080e505c2590437e83af1b41498e40195c2a49b1a34a2a4a0f84ca54ea482c26514611f1607a82e7120a0c843e287f4941337e49268ce509ce183435e84f30af217f42bf8a0f275a1ca40d581291a7234242a08a08941f18342fe9263084631346fc924d19ca139c35e84f30af215fc93a81ab1a7228242a08d09025236f411797c9141d28265f38aad032a282293ac6bd249a33949318c4d0c1a17f46fc84e709e6183c11195590252342405e85412a7250c44d380f9142a49ec6d080ab2a0d498e6fc924d19ca139c30686bd09e6049c684854116c9493692681211899493690a8c831bf2046c68485410d6e374cbcb522f8a82529a90ac0392acd474e2bd857d078d2e8e111822f045a34e45d18d809c6307c413b92889b6f08ac6bdc06b017e02126afc5790af607640f681e91bfa360434585e2999301a40424c7f8aca380263bc5790afe088c115941f1a71304e05a981a97e312242bd857d09320f1c6f74ac7806a07843b74ac5b1de37ba1d8c11b12390ebe64183b1075e358a1d8c0bd0af615fc0eb87df04ba1f646e9981a875f320c034803107621e5c07c80bd005215ec2be81df0d7622ec3d38dd32b9e565c35b8ddf1bf20f040aa8def196e0ebca9648bb81f248fa3f0c22301091f7e2bd857f03a6075c90c831903b2097445d43b1990602d40348083006215ec2bf80130fbe28540a3814f026a32dc6fc8d0901e61adc3c5878910061f0c1d88d6303ae09743f046b780d215ec2be95cf085e63aa1d8c0290762368409195331b7a34e4117808487631e5c35886bf0d6e15ec0ef82e703721aec075848907620f0c6f74a1599ca037c65b891d80764d9a482c1df05ce06d23f0cc83016a606c3c787e10af615fc0e992190632076445dcd3930d636023efc6050c1e1f7c14a831905211f7e6418ddf0ca615ec2bf81d71ac61f7c65b80df05d2339447a955c8fbf020c36ac03b2abe4d9a329c57b0afe097413381d71ac517965b3819513c9170e07c85a581860cd63ef829c84db02dc0618c76848f1814307838481c31694070835b048e18143078a47066a09b41c2c039007a0a5219ac6050c1e15ec90c954f051909b61c28a1504da0384123860f0af217f42bd857f0bca0b8c19a8d311ab248bc48e43358b862c542d28a47070a183c2fe835931920e145c685791702188c19a8a908bcb0e145c685791702188c50a8a91048e170c58a85a501c20d6c52389051b3a0d642f28335852e0aa45c5962524ea0cd22f2c6050c1e15e42fe857d051a0954477809b1b620eaca8545c381c20d6c30786bf2499169613680e106b6183c35f835d162a25f4718456f845652ca1c2c3850ade0d5458a456f81c20d6c30786bf067e2c521c2c26d275a27c4548834b158909b61238ade81c3091c56f826d148e0b6c07043358af62e1cc6a865281c315ec5c386d50af22e045638b8d0d8a188c38680e1052e170c1a4856f162a0b1c99b88bf117a22dc43688a9240e1794199820913e20aa45c598d50cdd0c6e35885790af64a3438143198af615fc0f881d285b70b6c01e86050c1e0dc498082db8d7e637a070c0e11521063e242870681c32fc4070860f0c0a4d7c35f98df162903861948bf1158e170c123857b06b2038463f8b8705b61814307857b0afa4864a90828f051a35bc17383c102a21692070c329158e170c1ac80e117e20d2412386050c1a15e42fe857b0b7e2e345c098d50d8e188c5c58693266e22ec45f878705b60634126858d072a55da070c0e10b7e241435898d50e061d6c5c540e186522b1c2e183590e260b041a4856f0af215ec609875b18fe0c6418d8b8d12f22e1c5c0897b17161b1c36a8623266e191c19a88bf117a22dc3c3887b10da22a490385890b0e1684336866f01c20ccc0c783850792031c10791d298ff24146d8952105b5304e48298e097e309b45234ac78b860d245488ac58bfa1c849d6857905822e044f886c90c4e1d545c598d52efd23be2bd857f03ea074a2e1c26d31ba23bc2e18db6923b2a44c5c8b808b8724146ce891d0b8632c409d815124f6340463f806701f22afe05b891b940a028a2e1cac5120a367412385790af615fc01982e701ea35640e981d7050a48540ec81f518fe35ec6e880b912362afc9e785c326e92b164828d9d123a091c2bd857f06322b146ac81d303ae0a1490a921903ea31fc6bd8d311ba22b1c66f94fb188a08ac03494b2958f01b4c6a953a958b24146ce831b05ce32c40a3813b02a2337c6808c7f016e55b4502cdd312871e9c0b3491d807600f450248ef8af217f45629343123a1ca44e58351069a) (q (ReplayFast.packedGroup 6 0x1e5c4ce818f2816548c1968a0b1c46079c01e955d19a9282e12388e30f2e282c01880e12a465302505c02b0a46048466a4a0181c226740c7824711c61e5ca059523191e38ac6a4803101f600ac0b487ab0d76388c01e891c8acb03ec0158564933b2674123499f806e00d46b248e380c224723cbc5790afe06a236ac02f12391a1e07d80f91b5515960f394c08a4700ac0148c36865b00c407082470af60a8c0b4825d0f4e1eb46e985a9063a4af40158d3f2b2634f218ec1d92512388a151d7052ad9063e062955a81c3091c36a87970d0e0c740c78039019604a4093832d0bfa1ca490582a3007204a4c0880cb0d6218142b29227027e04e40a0954b0e8e03842918de51b964cac699432d8c1e17f412b825903ee019218ec6870f2e1b5419682470bfa0a8c094811b25a2049c2b2872931c6280418e46878f2e1b5412388e30546638c343950c9223037c49348e3848e1e5c151879701961b542b2883b8d0e11923cbc2470daa0cb463585790afa0eac01c860d0bfa15fc3cb93cb08411e5e2be85791076121468983ab07ea15ec2ae86870b521bec50a8c330bc6343467e8cf90f2e076401b83cd01fa238a41dc039133a033c41d9679031d20ee2ae8c3319f202fc30785fd12220954c008d1b0af616a468683cf006e15e42be83ab07ea033c67881e70c1a1af424292151a2620ec66884f919fa2f4491380f7134a327450584e702a6345a4cec039123b49ec2bc85fd0afa5e8c1d549119222063e358818e9223346c48885790afe07e40d3860d273e48c2488d5330af215fc48882230355244667e84851075238e05f8bd0907715e42be83ab07ea1574619857b1a260f6c07e921519a201ac045877f24b6597426b853d0912345c9018d0d0926054c64e46d5865a1b5468f47978af215fc111987330011b5636a8246863b15ec01c803d190a323c639859f06391b560ba8c9300721814358955d028204e4968873f0a4638d2196c2470f2e1b54123832d05450ec6034953a865b091c2ae809f0762091c242857b0b521af435884c50af215f41d5855d013e20ec19688e30aca2eecc71803d1ae2267a471c32d0c1a1af427986b1098a027c2bc857f31c604a4030899b13322674aac81a91222143c47181951a8920ee242857b0b521af435884c501b218342ad8465023613e429c814326651b562bd85a91a1a10a468785790afa0eac1fa855d186658343bf925b0aba121468983cd0daa327424980f709ad1b5604f86d48f2f091c2bd8797107616a4686483b848e15e42be891d0aba0eac1fa883b28663142500c03f26cd24761518246906b2f24500834f163d1e5e123883517460a8c2bc857d07560fd4a19855d189a30fc08d80b90aba30bc48e8c2b281e1e2c3cb8bf0923b027c48e478f8f8e1e3a626c55d013e320c617806d18fe014462680a498ff157463f825d2a2a30ec1338c49027630bc0368c2b196e050c62c4cb789ce1264a1b4c838aba1ac4302860d0d7a587c0988137026a31643a381750a4531fe2ae809f185e01b40548c4d8f161e5c5f8891d18552fc606f9589090a315a5ddc6b10af215ec2b284570ac24e043824a158af215ec50a4bb3879a59825d1c5790afa343c2ae83ab18660fd4a194a158d164a3241ac437048e20d450a82a3824e0a8a50accd102422852562c6690bc5285621b82a2906b183421b86bd0bfa15fc2be80ff09f220d450a850309fe2e3c4c697a3004d285630684370bfa15fc2be923108425e8c50a8995004d28562fe812d0e5120d62bc857d106a0fd41d54835879602ec22788351ba6564a41dc57b0b511f3e71c98d11c411ade32786988abb15e42be98f48a47038435886bd0af616a42648bb7080b2ecc98e432d9c4e0cb4247849119750cb670484991981091e1238ce5065a046c684432d865a37e41238ce51076320c05b8123024236f46268ba300d21adc1fbd43d01090cb61238ce502421f3a123d8d7048e2b14c6b824718fe157441d8c831bf2139c50a86bd0c1a03fc27c806d0bfa15ec6f8841d2b3210ac2918789171e2eec32787a102be04b420283f7020a0d6c6de832d23c52856626883b01fe2854641806d0f9e37e427386b7299a040a3e7cc4d1076320cc6b82470aa6545c6f887cf1bde10a4a19483b848e635c41d8df9158b1554700483b9a7237c441d80c5158920ee41d8cb717e200e4ab38ce5048e14ec6ad8ac58aba342241dcd391be200e4c6b82470a76054c93d8df900ce01bc62687cf0182021c3c2883b2b562b1269cd8d7048e31fe2af8e0098ef1e4cbcb4a098926356a2aec2470c1a1af42fe8127023613e42118ce514121f3c700855d1bf2139c59c4a0998fe091e12398d68ca700ec01f84c4848f137c12343af85a6584a18ec9ab136e13fc4e242479412183435e860f0af215ec2bf8247007604f40a480f102aa054c93d8d0919ca0b84c5a8ddf1906020409680911b7a0cac58784870356545c69c8def075e0bec6d080f928ca0794169831c875f1ac435f8d63061a167c37f8dfc848f32dc12383af19c9091e50486b10d7e4854084814f24f6320c6ef803d2682091c6b1865305d223d21d7ca090c1e1afc07f83af024e04a40a081431b7a0d146ef832b12724d9a1d7c0ff14121af430786bf0afe15f468480f3075e04b46de834518ee357c6f8854d02d2121c3d395171ba6) (ReplayFast.packedGroup 6 0xc66136818f024e0c6468780bb09910c660c7826d024e15fc2bc88ef280a33c40908cd101be1afc307812d068a34042fe8729008203841ca857b142a54bc3438c6b00da636c68683831126347c18c8cf5134a05ec587834d2dd90c66346857f0afa00f418c802731d20244c7248938af215ec2bf8c0502b2224c4d248ef84da063c0938cf9017213263438c6a84db132413680c1017e362405a8c87016638c46b38039197a03842bc857b0afa0f04b3c80651b4e63a40fb81ff05ce34fc70e89bd0b062bf2264c4c9016603841ca860d2aed132613680bf016a03040c780e1072a18342fe857b0daa1324477856123a6154c64e8c6b19f2343468b8a151c62126420589a508462e6a477c0c1031e23ba264c8ef0d621af42a998db099123be68785631c41239630685fd0845238e40d884509a51b56070839531ad09b613698db18a109b6615818f186602cc07083950c1a09b424c849318b2315c2ab88e3184e02ecabb8c5284db03841c18c2b04da314c05d8c27242a30bc06f88e518b2109c36a48e58176309c471c18f028230ca136c18f186603841ca860d0d7a17f421195a5090d063e02a80b301c202f405b826d031e55146138a151c62317461d98db18a20e0c2cf88e31856485461780df11ca0ee4a2d952c91cb636c62880e1072a183424c849318b2315c2a9957691c702f40c780b7184e00e4ab3818f017a09b405b8c271c6230ecaa28a1518ba636c628859f0c1e1afc2bd8c2f11c631141a28b0f0656054462448e3831e02f413680b7184e38c461d9545142a3174c6d8c510b3e03842bc857b318230dc2c18b7a831f238c343818e91c702dc34398db190a03841368a15191e15fc2bc940518de160c059857b11ca31944718c730b3e26fcb3c98e918f60b9c57e48e581c202dc34398db190a0e0c1368a15191e15fc2bc940518de160c02a80b3007601940f88c730b3e014c40b839c80a70154029972491c700f418c967931d11b5602880550da922ce07083951c2a167cc3f46d58daa039a1dac38307691e5eb8580e48dab1e6441083b484db282c1368687807201bc93d4247818605c2070c247090a03822aec3cf2981148e1e592bc88a31ea40b5444fac321dba196c6050c1e15ec2bf81f303a2074c91382f501b64e4a18ec03b24f5096e1eb844f260e134a070c0e1048e15e42bd857d063a0eac1fa952104b6157409080992a46238c48e85e3244200ec01c802f007a19a43cb818f065a38646a18e09191635ac1e5802b08521142196c8b319d238145048cbc84b70c742be82470af254841d580e10c1a17f42108523142a282c19686871b1a34a407d854b04b623bc36a81db1aa1096ea9082470bfa15e42be83ab0c1a108450a8d290c1e09542bd899d2702096c22b89b5122e065447246d5942a36342bd88ef163e3544a938ca9006a480c36a8d84933b091c2fe85790afa0eac3068421142a038450583f50afe559401380672a6d1a1e19680e1063a091c2fe85790afa0eac3068421142a282ca9083f50afe28044ce803b163e009c03380870efe200c3f987a904b61a1c1708bbb1745096e2bc857b04b64e025ddc2e102ca05c4190952897472e8c1908daa933b091c18e85790afa0eaca9085fd0c1a1084500832d01c22854505852307ea15eca938797240626746a1822b0efa02325d1c6fb1c5d280650a85790af607646d281e303ba178c69697511a492676a95899d0456328469e854b0da9267604688030f522172196c0e1063a091c2fe85790afa0eac306842118ae152c19646d5879a1592196ca15187e548461b81e30a46038407d8247142a282c2bd85a918a200dc960431d81c2091c35886bf065a157418e803b0daa2c7c4ce80b3018602f40328c27187e38c40fe951c933b091c196855d063a2c7c170857d0afe00ec01380670af20eac1fa80e10af6267402b80fb0d0e315ca9982fb0b52021c6a18d6b28121dfc0bd9714933b091c196855d063a2c7c01d8a012aba15f42bf82470076009c033857907560fd42ae80e10af64d9c06785a900ca26740ec857902a62eec9228523174600dc7048ce718a2152cb814bbb8d621afc18695330a46267c5d1c76f0d76200c3d5808702d2315c2a28c58963f00ecaaf80f126ce054cb1b4a018076091c2ae955f318d1b56123857d0afe0c7401d80270af20eac0708165013e634cbd2431d848e0cb42bc857d07561574307857f0daa027c18e81ab2686634ca10431d81c202dc2bd82472a4e480c4ce87972a561574291831d18ba315c6158c51186e152c24981e70ee90c76123855d0a46038405b85790afa0eac1fa80692c1a1dfc3bd86bb1ba60c7412e80a28dab15ec123832d2a4e480c2ae80e10af215fc500921502461b54aac81aa94030384123855d0af6549c901899d163e15e450086d526864d9a500c0e1017a00a42bd82472a4e480ca9585790afa0eac1fa855d0afe00e4067802700ca019c0ec8a00963f309c62b8c2b18a248542a58493122230ba505c0c3017a30fa500c79729821dbc40180870a96315a4cece0b1c120f6c708479781f603cc66046d58a4654ac6478c8b18de309c6328c8507b603ec2a581e7017a15962498774865b038412395232816238c3cb899d031e28041968c8b18de1b542b2432d81c2091c19680fb01e6330401d891c865b2804070824711c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c5a6fcc70f2f9537d636493049be31b24a984def8e225c4a6f2c75b2d19377e016959e9b9707fc3854dbdab32151cb824dab83d255e2632c4032cb61dfc0438007002231926d2c5af0785148e06285228bdb100c66243338ed21fec161948d0bda0cca6d0d1f3031a0b7204ac3a925364a0404a84229a5b0b2c1bd8219038e34b414a4d8dae5662d408594bf30e24a6a6c4c46b094610d441888409187230c4654d85822622b26b5c3552c61359e0ee93791239359601f803b09be358e36e84c49abf4b3c37c93829aa3124c7984479807e00ec23c96489a8b3e942148fac9a8715248364d39824e15b2002c0f923b60c8400294410fdd217607d885c9a5b5b943728153062934a62108d25819e1192689c6550a2e11ac1f1849f0a9210c2229c633163e4cd42bd8453265a533c137922d29ad343e2ec924a9a1b0f4cb2d4d098932356a227c029089d0a8e05b82a299d30e0c1e4839c99cf0f4401680c501f21dba404c32528390d96072880906c9339636f87068f6b11cc36e87b499ab1bac07784c490f3168443c843099a30c2c9f1830e998b02f4af04cc387a20f648d04cc1ac664e420b6c64b10da20c421e816c997b0f7c325843099771b74c534ca98c42081c14c823299430d2c16181950d9222f43f382dc9927190410b809504a9323e01593f2991703dc0734b1d888e10f458e4c8784a2095c0c081a8990704840938fbc98ff0194b3c81ff0e0531ee06d807f2cf21c0a639c12902460562637c62f0bba165a635c03b00c93196016840307a24e1a62bc5fb0c160962628c751307d313630e8c4986ba5a2a61fc5bf2dd52e7e372836f173d30eea518195240e380a61bd1131d2a08bc8494c2f8dca0decba58535061a1824b4b4c2b8e8217ec3904c278d924f5a2b7c6270add2fc63ab87249793101c88e4bbb8586509a5d1c35515fb18c43aa872294170d342fcc36115f90ffe3678a0a87f70d443148571032a0ffc8f482ad87f6102c15685f887ff0d44314886910e6222c3e983ff046d2e6e36785150d312c7e32d989895fb082cbc5469f869e1a7a505c5150e5928061b093e693830f74211498785821f624c2d88f25a525be324866e9207138c3ad870091db192430e869891d754048f448e78a2e195434c48dfaaee107a3ecc57126291f2e116908e8d0b100cb0646819ffe41bc2c1905a8b631b64c29458f8c8209521fbc069016a0fdcc0d456f8ae2222c3e59358866b00f401d86c10d660c52127c03d007218543048294839700d401889031eda3b6c0e5824f0ade39443ec858f0c6618e491a83351ec23edc2c88f79045623ac4738a010b063eb420b8f9c8b230334bb3458f8396240c2c7862f0b6216447d680351eda1f640e5858f0c5e48d47b0856f1ca2100c46f89850456160c7bc86811f6d164601a8f6d0fb2072c2c7862f246a3d842b78e5112061a1433f97d31ef23edc7ce822b0b06239a2c7c0311db623b42c78fb71402261a2c7c96f0fb215bc728824f039600c476d80351eda07d42c785911f3a3d8420188df04563de406682b6930f15bc7288407130d25be3ec80351eda240c91a83351ec23edc500896f13811f660e5863b0c6a19040188edb12065f4c7ce87d911db3eb4474c0cf08c51f6648180351eda072c31a863b066a3edc320856f1ca2280420189868adf093c01895431db50cd60fa85af0bc5093e12783351ca1093e127822300623b6c01a8f6d04ee3de411594e51ec10cd60968334849f0cd40e580311db62bf472880c900de093c2b7809c866b00d47b680311db609dc7bc825d000e01147c787d9066a52cc7284335866a049c7a9456f806a3db42b781cd2dca072c01b864111da5db44744335806a3db40188edb04ee3de419a87d9839600c476d80351eda088c114822d1ec2394491a863920410cd60188edb006a3db413b8f7904ba01040218045066915be0188edb006a3db41428f9704ee3de412e8009000e0104022856f2432282c1118b1f1f1e094414e87d90f3e048479e832b02012c7e50581cb049e39441118afd80623b6c01a8f6d04ee3de412e8007008a52ca505c0351eda15bc90c8f6100623b6c13b8f79141608ac1148e51025a3e3a505c56f00623b6c01a8f6d050a072c2fd88e9141660744764a0b806a00dcbb6456f806a3db40188edb04ee3de40e586011206331466185af1f6e15bcb4986330c5e48d48108f611ca208ac473896f8b0616c6be98f9c8adf240c01a8f6d0b5e3edc0188edb04ee3de412e81cb0c0617ec0038045198a330c4b7866b1f5a033c23190330c8218e472892350ade3d820e5c0311db6282c05680311db6282c0678fad019239440668f7900c600d47b689030396073c0ea949b030a16c42d78f6104aa3edc349822b140223aa0e5c0311db6282c0678fad019a018c01a8f6d1206072c0e885b10b5e2bf47db4a0b80623b6c01a8f6d120633145058078940328043358f7895fb3de4349866b12dd01e6058802300f201ec91b83c0941700c476d80351eda240c0178cc519860a04143861726c6070c03249bd937a02c42d883ed00f2185a504c2770575280633480351eda00c476d827703e262024dec0cf2afe0f024dac2772ae216c49b7499d805200c4a9e491d84c60a72477c5a92fe24e3a449c0bb2c0d0c6624086c284db063c1368319024e3272264c2e72bb1) (ReplayFast.packedGroup 6 0x50ce21495930f220edaa15ce6704563fea91ac5932c86566a6e0c0d528d1209607d8dc08f0b164ca8184730d850e2e412878484f3036c3458462847305fc13c803d0b2648d411c928107154efe38693bea84f17d4335924aa83f37bc3ff541d80420b3a0e9c18703a52f061e18bc1078d502e776901304c6409a466c0f3119927fe22389fea2a7164ca5550b5807600f41854fad81960192748c5c1174d39d601e81f500c936ae939926e987703e46d54b31830606aa55dc2c3069630ea559c64d0c96191c52a4aa39566144428a8aa295672ab428d8aa495572aec559850d15551f2ea6d87cb045208bc74847cb8f9639e23fec34b0ff929a6534843d14a527fe21e89fe90df309c43791e8965b08bc43ac58313d1168643a85a0963b1b74c0f4b1b962e2c6c5964b17963a2c642208b1695f7623cc144acba2e20cac7f54a6da1e2454c85a94091f590e1630185fb070928ce016802b005239d2517ca2f16622bec1ae8a6c945f28bc5198363159528be1b0835f145d2ede13283f691d7484c0c545b78db617542db47fd85865deca5185bf0ffe1ff438487870fce0c5c4754405976e10125e0c025059d10162028bc117dd501e2c183d5280d50260bd87c4a80b1b1c1a6967ea80314b42b453f383d253029f3c53528994f8e30093d7821a576a9e7c6c3090e0e5407053cb88be053496353ab8b824faa509ca1b142627f29c1d383039d4e4e326888aa70707cc0fa87029a431b6469092eb0bc61c0a6c6c36d1b194de616187d8a6eb4cbc69953738ba65dd29b2c5150a362fb2998c229265b0b4c4e84a6f8c9e192453752038dd61ba4901530184c252ca93ec22b2aa548c60358100a3c702f493a4d1383fa07e41284bcd816a55425cac0332cde0f349b24aeb81ee0f3424984d8902b152c07d881487f3187c43683f9111122362b983b311190cce1a6833294af10f451b4979b0c628b41af8a3092db5794201945892c7037c081495796820a6451a49518eae4b3a4a5c5790d851e5e31d8596801f0774a28878b014600340078796926b0b94075490981be124407348cd816a5c14609480186c250022f9c5f110864b941d98d128be3144446687310a22233439986cf0da21444466984b09fe24d44848b83100217c432a894b09fa1b6c2bd8bcd15d62ed45ca87152e7218f42398b210be61b0a4a5c511119a612c27f89350caa195c52b4935929660ac46685111269252ec158511119a24245c24935a5421ccc4328934928b4cb4a67970f18f524d6bcd932f15d92426327988491ab03ac8fe95d080eb01d404e45ad8b5a4862439ce030f1e06d2438c2992d9d20a638898048fd7026cb73939e8fa700e406495dc8b170b9c93a4237a50a25a44ae87eb046e2542207c47309be4dca11bc969046e25cc27f975d12ad08dec15896d046e258c967874912f2103c96988cb104e21b42c585bf0fa618849d588d88fa75fa44a5458b929649f49718944881f145c4a54237b05625b4014802b005a186c2c5887110e620a43e988d50e421c9431f863d069223644a28237088e17dc20748d5b05625b42c58819113a21a48ef85c10c36191c3a4866d12f214fc96947eb92ba23544b187eb23c6162c4b9982b12d91fae980894510d221cc8ef87eb266225cc36284ff12ae522449a923112114cc631e982b0e4225b43a4982912f14c062818973305625b42e098a5129523564ae88d512e618dc98089790e921c82980d82b12da4cc4c1448d592ba4c0446a8956a663252c4658831119222ac998894491ab2354281894507d64d7e1d49490a663497c45893078b7e4b8a980c4ff12b94a1694293070a0225144b4930112a24d549af89630ea2478c4bc88690d9a477cc20894aa603138c98088c9266225e49b0c75124214d7e9aa8cbb26a2080495985e2a603206492f91e312c64b8c2df9300a3c700ac016862323c54ace3ad84e302ea4aca998c64f0ff14c7604c8064812b068404a8486a62b138c3a88ecd8db21c12760c0d508c5395672a8ecd09263b02983d6fb12ad4c160fc8326a60322c44a5528592d225cc942875706ae2362942c757005200acc15896d0c421c94967834912c6162c43987d3046e08241aa89348b17186c2c5527d805200b4930c3df0c3e10f4207417782ee0192925c8b124fa49da3f1c8870fc53e3e1b18f8e8f5f221c3d7523180560d34bc0458b805600b42e0858aa45f00ac01686c90b19485616e9331046d478e362858ca3432c0c1a68a7ea11f18dc39086fb27053ef606f81009f6f09947014e17817e077470b8d7a9f4b075c01283c0905f1b4c1d986510a320f8c235882f0861159607b856497933e942058bc89f4b3a342008e889f1f06cc7c74f9d9d4e08ac8524f8fa4ba49f4bce4f7983aa4eeca754f6d8ae21b2416088a69ec34984c3c4f3d8cca19840e84e5181ea0392291c0370a4526d671889b4923b02e448e43fb8e1a0fea71ac0bd245d2ece01b8bb28f8b077c3e24e2f8e1a6152715c70d250936ce0158db2978314ec5e04e278e22614265ec43d1979224e01888929c470d2cc5d4e1d8d8e639a70cc03b31a5385630498769c170d2c6f84d2d8cca34b21dac3c90769164613b85909c13076cb044c518db23142701c0b72ad938061ba96c694b7192452d4d6588e635920e5c033039514c629896d6822318e40884dfd8e1a)) (q (ReplayFast.packedGroup 6 0x2ae42d04c6585a6584255cc3d1018a1004b2d94668b432a947cf43139ae6076406680c50626112601683d12c050c4e01980f92efe031422485a100560b4c189419383361c5c7748599086e5e2c20f8ab918ca064c6478f80832715342008a95174a17240c9909a98cb016c02b80c503ca07b48568e7b0a9a572255cc437083e166455c8c651f0e392c7c08e3d9eb6101c2c1854d1749319651980c5086e00cc0798c8f07a2319402e8e711d3a202c2c196f10741323e0798033018a453484b83d9191e3b9255cca33086e107c062859901f238f455c8e4787a231947298e470b06153472ec40117492ae676a8e4d1f3e00c455c4e3d806610dc20f80c5088a1534c454c838a9a1114a604ac7818a57d255cd51b0efe583a55bc379059d2a962a695688b4342042c58fc48893031486b8fdf0a9a0b9cac04313aaaa03142d0844b2579066e38b8ee90b3210dc55280cd2a465dfcb75819b083e0c4c731903b1fee40d4203858317262e92189c5991c7a28cc21b841f245616641898ab908922adc7228c651e952ae672e8ffb0182319255bc033086e107c91582d308921dc402e86bb0f8e202c3bf8ab9207e048c55b4ab998ca100472f83a11cde1704a1f4ab79cce578c7df4449818211342248e6f1cce160c5d24313886e107cbcb8313089a112454a419b886e48ac2cc812d033640ec7fb9009206a40c42c184010742205c3dd957d2ae624561a88b7e8337245407a819a922b10dc9158f55122a51aa0cdc121086e48ac2cc819b122a2adc8028ffb1fe63eec01682e701be55a422693c8956f10dc91582d31906411c805903f01be0b9c2c1840128c6203c1d0419b886e48acbb683131eaa3cfc7a08f4b005605ec5638583243a066a189c03306263fec7f9960715710c4e0198437245600ac189805d0fea202c18f90192f02403a552c7171dd25e2c55b8aa503ca07b48024ee9aa9e07dcbb195e6954b3ba42cc8ab71c7a2a92774c0332e712ade21b922b1cc640ec55b8ff7206a101c3bf85832e9538f621b841f01ea39147aa8f3f1e96101c2c18b3c954b28cc21b8e3d2456017435d880b0efe2a94774979b18ca3972bcdd7811dd3399cb078ee8af2f10dc20f8e451eaa3cfc7a584070b062a5abc5c1212e755e062c1840107415dfe01e81f100c951ae79f8f411e9605ec2c18401033651ac1d0577b80564afabb6c44d150d3d1e35d87ab2be93b963d695f495731fd418f4ab79cc6583c7724aa59dde583c73749159e7e3d141698f468b430a5c48b891515722a94032861d03b207c495e85232dd60f6455b86470da61682a91c1d92436548abb3d74b0efd5d4620195e518ca1dfc2e4974b90260e82b9cc0311da15c9606080b51e5d5c862e483a0adcf099c1fb559980d25662a93c0c52dcd548ea939522ae2f03d46325715805a580a6b9c0391ae55c4e7eb8e950bda44828e6d5ad0139470689783d52239339e0f68ce6863f0b9c18f4eed9dda47341e791b49ddb0f641e591c09dc73b8c05e80c51d193b8e73080c1204d390633494349c7f38fc77180b51cc138f67208eed018202ec71e4eed9cd602d47764e41817a031405b8e40a8cf1534a33450589ce1412b87d10305ca4452b85cadd2ddb13fc5694a558b3e2952b73c0b71e5d5046a08940d1e115b5e01c80c900c938fe05e80b71c7d5b3e0348f0cad8f4e3c8955697961e2c144588b06ad271534898568dacc259be28184ff1671598659d96598a022d92b24c3892fa617541e05643ad920e4ab1cc4ff12b558de2ff86110841318699b86c518c158664ab89deac2723ec14c88dcac1325e48cd55d98cc65c3a534c447087a2d2a524c669149229a452655cf81723bb252bca5713be10f44f04a578cd20a6452b8956ab9b1064acd55bd8c8601d28dcc3cb237154fe06f953eaa0354044f34445888a112c59d559f8ac21192abfc22b011955e62c097d29daf00c476b5567817202fc71e5565ae6602c22b2c0330ac9557e4f48299147d281650280a4aabb08ac4f4555b93ce0a6451e554b81661192aa4c4ff13c9551601683230fe21fd44089659257954ee12e82852a7554f606a8466aa773bbc05c956caa6f1c1c26f80f0955725e45234aa395462aaaa9ac02d270d54c629d8404aa5f143c28b8b6e92db0e0c4b64307860e12c2a94c4292b261e441da50d181821d9435d8dd30efe574421d8086a193098c1fb50c1a19243040f581dd21a1430686490c103c24412864c1df03da07a486450d3a1a60774883552783c207b48045523a032077c81d551d85ee03c2993c0f9264d546e0f69720aa2f07c40e75515826e4f069e08026aa170e9c0135507a3ae53749c780252d6d003e131800e9dbf01ac0348edeaa03111c4ef4eb9aa02101c2008eb8aa0346a42058ec6a9f73c34214912aa9f3628421584271e511cfe39f81430e81536e3a486d918561d2436c87210bf6050c39f4f9d83ca07a48494e7d87a2319261bcc371cfa3e72a6bd1312172455c998917aa727082c9c954cf913a5fa2448c65111213c5e05b8f16a9673db446354ab8e9e57324a2c6db1289529e06c95dc8d3f082434f5491a3e20d2c45e87e705861b1cc46546987c6192c715545b8c56622299ed33d2529516636785150e614bf601c92fca8ab07dc12082bca8a306040d2492781be0f5c49354418d82121aa1dc3832b79) (q (ReplayFast.packedGroup 6 0x3e42cc8c8f07ea026c04c8687121636449988465216d36462329178921700b41ea890b2c0611947af490b92161f12343c4650d0d323ea9e8c8f22f2353485b4c8f991e42ac6a69166991f00b41ea8c8f1a9a580c7af4c8fac063e32343d0ab2662459a226c717089a1a1c632d2e30136024c63246878cd6030c0f484450d0e100455bc54d1675257659881ab0afe1b0a343cf9f0a9a2574b01444d8cd6030c0f4844d0136323c01683d10d0e4cc455b4c8fa15a4cc48b5444d888a11340168687156e0b4c602ca87088e29fa55bd6031ec51a1eb018f90889b42b46478f9e875f1be427184df0dfa1bbc3a4819309021214090812d07421c5c334844d15720ebc343912f1b223012343c7171cb200b41ea8ab72e761a1c3618e5f1662026ca9e96031eed397e97194f320412ade13686c30306579c0f78e5f1662026ca9e8f771f9e2adc8624e5fa5c653cca9e902128213966070911d180b1b0ca9e92e301362cc21d7c919075d2ae60ec94f5218124661e883d9223d0ebe07c8ab9018a03e47ba80330a9a0eba226c6690b3226cc2268919225e4244602911092332464a29908c923326cc07c8e590b06397c48c83f52a7a35348864e5f81662a2416984652219396688e910b180b03541698467150e2a3c27f97ee936707940f69090889b031407c844d2122447c2a6895f00560f44a60444d818a03e41ec844d005a30142c18919088e26cca604c05ac063d6248cc5830f8a00cc48c82d31ee5113607c8f75211600ccbbd43a18e2e19a491c83a1106a40dc80e903b206a33f481880d50d86119c971809b16623fdc2c1822913d10e8633483a1089a514c6024c65a6862cc493d86c2980b1c5caab8f4f20de41047e086c301be30140c195e703de13248094c05a0de416c7ff859918c9113621b80c70cd648ac8238f551f86417c200803301ea00b492395452cb60b8417382e505a61e2c80c9055200a54eca4d43a18e2e19a47a1902d19f2408c80f803301ea1b0c1d09027242e119c971809b166231947fa43a1a05a408c1ea802d0802113402e8ddf270e1f14405902507023fd41d083c70306160433094e2889b407c816940d089a5b5c60281ef2dd655a497181a320413016811902d0b323fd42c182d315692f7e01692be9783060caf34aa5b15e4db427f955a906b4074335903a8f73257c1d7c95d298109ee2818a7e83271bbc37e84e30df219a40c983af06d209ec3dc8485106a41347c1914122aa452c84c8e9b006603cc11783d503ce02f44994835824641347c191552296426474d8fdb006603cc1ea81e7017a102c22747b98df21bbc3a483690dfa137c271871701a65dfcb7584850b3204840968aa5228245548a590990b065cec6b98e59056a1ee4b6e8bc1265620d48a78c0507662f7a72cc2a52a850da638b848509023ba213dc3af03261d2426f84e30df219a4242827b209a0da23dcc37906150da6519859901f20da47af8e77215642dc01980bd07aa07b4ad8876e86d3107c1b481f11ae61ee432191791d8a469c169840b14fd190e0f2841f01f2190c6a6c2d314fe201e5478503150d1ee6091973a86d303e4b758369100e3ebc8bc8ec5045e1ee2403c1e501f2391c321cf8d00663a848b380bd1cb10da60f2841f01f219a409183690446190c7cd8faf1c9e3dac1ea840b017a00d45e8464384465bac07c86431fde3b1487980df2aa60b9c6a680e48c87088c40386429cb3102c3e24807817a00cc0f280f9257e17142e38b7a8c8703e47598e591cfe55cc06f82e728c61eca1b4c0f90e560ad41ac864304ba0ca49fc83730d7e5d3491683691f5e393c7b58f951f4202f40bd82e32b090da60f283691cbe464a1b4c0f905ca0da419087f3100d397e07c90e11d524624173817b017a561213dc6f9090a166424083af03261d2437786fd09be138c33480d3024204b4bbf8aa504f63d7c7e390b721062ade06f84c884f7034cbbf866904f62adc7cd8faf18ca3e3255bc1e500562adc0c795472c052ade38b86c3156e397a3dcc1e522f243cc16987b89cbf550cb9d4e4785a638f654585c115112ade11e80d32efe199415296dd2dae019414a801d156d09eeb7580d30e2e0ad433296dd19063e346e291790d8656f41fa827a99070b4c9958a8e84f700cc0f280f904f61f14873858b1fcd1f16015858307aa543a13dc25d00aa02dc641827b06162f0416781790f8a160c1d08a89102e0b4c3e390d922de50a48ae47c58f8a439a641d4091e0113560878026875f19a40c983af09a91ee617387b889ab1c5c37c86ef09021214774859909c619a426a904d1ffd1356334904d20de416c735841f0b06102c59e43af8dfa138c37c80d309aa548cbbf8121025a2a947a78fff075e40da552c0d308c9168638b86c32e9a185c1388189313d0ebe8098fc120820b9c06f83ae862700dc01a8f68833700d40188ed2832710dc3a486ef0dfa137c27186f90e2e12042428ee90b32066c0c980cd1ae65dfc0ec96eb0626107c2d08aa508923e1c71e8e4a889303142244aa5886e107c8a68e97080e15347488ba48b4310dc20f96eb018a166407c8aa51c8e1682552c437083e00cc07c8a33018a320a189c0cd2efe5bac6b981d90b32048409683131cbe2a947c34e5f818a1124062914d212e0f64647c02b2c050c4e066977f2dd635cc0ec80f90626) (ReplayFast.packedGroup 6 0x6192519c6e519a128160368a0492bf15f4990491589ce62ba41ac0c900de55923f8d1a722ce391c8554643a9ca53cc922419b8066066a039d815056a5b840f8866500e60a52189c0330625171606194108787031478b43af80c25d820c9c19328210e86995936c86473604a964285ab5e1b0a0c9c0c72b9d004633486f909c6137c37e86ef0e92064c1d08485075e24542228285083e004419183c30b8a01641ea8e9d1236349478845c5883e4b8c1fa87170cd217143f88f87195a045c7ad84810c861b0a3f8c0f3106917160168e4b006603cc9c38ddf07020efc74c43c3a5c60fd48a68e971f0203cc1e1891b0b890f0e079803317a2113c1168fd9024644fa191d2e307ea111407c87f11bbe20d41ea83c30645251e931960c878703e420f86691236349497187171e4e48b42118641128e3be459892452dd60f0a4a3c22b2662279c4f78f1909fe0d64a4489e4864703e438b8e5302ce31743d587f306460c8417082e705ca12047418ead0d8649140c38e7b059e0b4c19d8ea4906b596caca47f1a5c61fc441a80f9083e19a448d85c51a4a3c8a2e2c41f0b8a171c5bd96eb0b6a491491684230c8227a4aaf822b03864bf47794835883e4b8c3348eb70b8a0f3c2e38eb116e22dfc5bd922d0a8213fc33084231d6a2d9c30186410e76557c9e582908fe3038497187f101f21c5c41a894712be088c1158f5d16620c624afc3f517a2236c4af89752d3613fc4ac494781f2569a41ad5a71c991fc65198835046d004620f92e307ea19a448a8717002240d467e8e632076120436181171fee190ea1a8ff8822f0f542c197672afd004620f92e307ea19a448a87170c86004482c83d5245a3d5473784230bf6180c32081170fe2200c043960d2afe019c77790052c8e0df4b62411780b24b8c191832105ce0b9480c8117248a1cec8029447045617944f384ff13dd00460088c9d1c8a1204361894710261dfc046957f04462cc479f494787320e041c183bf1e990046016803301ea377c9c3965b070200443bf8087077e39a2321c3f51e96417c32190590b8a171c91684230c8227a4a158b7b106b4914b75464381ea00cc733802917a2088ca1594e5156e491a142c6f90dfa064c24283af088a19a427183a1122a0a1441a444583d6078c0f48ab921350a163a486ef0dfa138c37c8669128e0a141e883d508be3b14271840b16862cec27f8541167214d48e442858cd235dc334845f18ca2f0407080590e2e11148d383cf0b8e467c24086c312363c843218063191e0b8417382e521ce461c0c38285039d190e5e0891b1e4200fc0328643191f0c843f987ab247d190e8d382e105ce0b94873918703de061c142859921560b3caaf83530c85246e034923f12361ea414c951297833adc3358eb2928f19a45e0971508be323c4a38f870cd63e0a4a3cd910816251a6c8c0f919f1323e727866b1ca52f0638b86691782323c6bbcf9f0cd6117c7cd4c8f8052580a632d14b0cd645325e0c0e10cd23a5c7268eb701ea00cc3358eb3090256343618063257e2f0451948358cd2138c24286f9106a117c91548358df2138c37e83a1090a0ebc33489150326319464788351eaa19ac22f8f4e906b48e43348d7701ea20d422f90369aef00cc67cc02d0d761dfc20595a900224e1a647c6691cde19ac22f8e6a98cb19a482f866b08be416a55bc2e7201d245605980c3018e02fc2328e6a875f12141d081930dde1bf426f84e30df219a424083af191e319497183f50e921c5c4858ab719f224548e9922d0d86108c3208b311b220f547498f7b212235dc0919111045e4cb26bbce93025e3f546bb83589b233a247ba911f2116171c4f4822f2216048c1ac8fcd1aef0ca403580df198a50b40804cf98e2e2adc07c8cf9005a596c6ef877f1aee4e1c1c08011010e0efc7454d778066001c0438e4899f303847448f750d8600cc6bb8bd10246088c8858b31045e422a55bce6120463d0c8168cf9006603d41ea87c50d862f447fa822316610ebe24283a103261bf427186f90cd20ebc55b8c659d0a40748808f71220a00a401980f307aa56c4632876e956f19a4271819307420ebc24286fd0df2242c22f8ab6992759845bb4ab79792324c07c89191b223964016965b270e1dfc0088087156e3a3272ccab72239364648c8033000e39247bb8f7b2ea23dd248cc919238135de744844f1f99324e73090231e8648acb8b902698cb079c6324c8faa96107a632cab9210d245648a911f079244a248ac3d5079e446a485cab913651a1e07c95c6889b190464982550426517c013805f08c90ebe05984671dc50e860c987490dde1bf426f84e30df21c5c3348481090a048409683a1075e113434394530186452c7c19155005a00cc07981eb2bf11a1e061866b1f0e453401683d108021534b018b3b12c2076498e444d8cd23dc488091051aee43fc01980f30d861134881953d25c6026c59890870b062a2448a89e8889b0f5401680c5080215340b487a90f562044b9086ba875f1be427184df0dfa1bbc3a4819309021214090812d07421c5c33483af089a1a1c63280c32a7a242c0168c8f2a8e0f543618faf1fde060c2c595e703de43ca647c0c303d203e464794f3248a580c7b58035257d323e07c902129ca580c0cd92be921703847cd8fe70d86162c0c190e703de579a343c0c303d2)))) (q (q (ReplayFast.packedGroup 6 0x3f3c19591148dcb1b9424285988dcb1214093841f0dc91686002844d05721cec39c82850cd205cc39b81412efe0ad415e829500c2131c301860f0c2a087494d85a08ed73dfc89e82e921990fee4ff83fb0882111c57043fb95ea2be41fd8ae48e8f080cb4085c3929e11044b04285800a158c15c86f90a6a1ce439b873b0a1605cc22681652e6a170c09481270509170e0a093dd04225dfcaa64285aab21c5c3b58747050a2acc3348465275a132c14b977f057607dc3f58bad12da31742e1476b94660c2c0f881ef04a11d1ea79879703420b3c23f45c38ce6228c3b5855115a915569958ab087871804b8642b98dde137c37c8717078619842da973f05720efc1c7895e878700142b183c30dde536c26f86f9089a15542e18127078a19a40b984652e661d1c09f837b06ea04d43f8c6692b6a121420f8c4d154a0da23a3c7470c165afc334817308ca1d1c302973302e61c5c3f8811b02c602c4240941d0d851fc63a394430bf65ccc265866914660c2c18790b5030e539494586c12d3a1214372811726564db454f908d05a6440a372cc051492295c5588ac317925a444ef45c38aaa00141e186ef089a170c1bd97350e2e049c142c2512ab2120414245c38e8e17ec30585c304ad0f0e3779733000a536c26f86f902e611342b184cb0cd20a5cbbf82b505765bac0fb87970aaa5cd4b9981730cd21194372835b06f604d43f595b5189a2acc5d68673113220ac44d83c3189215c4520880706661fc45224a41961e2c2c58388ab16091fc6b45977916a51b963a38c570b87047441a81628aab04a400244f38c3a186c5bf41179d4245e48509167221a02fc08b444d8df2001409e813b11ee04e4098803b0e2e137c377981d0c16182430283c52a6e1204242812706320e4c040976087872dec5ad8b4d105e2d9a1b4d11d22463c248968e8d085e594a002c6fd00090046013929b0725001600884f3095615541e186f902921cdc242873b0c861b94af381d90cd21d241b496eb02a614d414583c5286a396422694f324024b8c30180f12d660b842e187f10b8a2a9400245c386b23194a0682371562295c99590ff23b6407a226c6f92bce19a4a1a83c50c8607640d580f105c211342768680889b088c14587f10b8a001422691931e5a455413285c2889b08dc72c844d23b63c3c8a790cf0b3e098c52047f1a02641bca0590610b3e2902340cab12cc213fcbf1444d87aa0f3c8cf43c38df20044279855502921cdc39c84ab090a1cec01d87170b3212040a980f10a6a1d246c683c30d020c6418196eb078a1132340c03b0cd217f4307860d1c324d9c1298aa92a7a555c3408da71a7e320c6e2468195621534b30444d8b6a14d439b873b0aaa19a48ee8203059601943408099250204bc1c9844d06b11a06145866908be0374096809716362a9472543c3895614d40788153029200ec38b86812dd60f141e1468180760c0cbbf831901a64d9a1e1c29705c2142c26591dd0d7e0f0c03292df01a604bc20f8359054e25b45c943c38cd250d41e18ab7083e026cc6143c380c619a41e195bd06b204ba1e1cbad0cd250d40ec8237052e0a94559896d0ce62274451925f0ed61a045c983c32d2e464c7f7832b22f10f0e72c83c317fa1fc407c8d4d1dea0f54ae04bfda132452c8a790cf0b06167c5bd43c3a2ce45041e183d523b52e4e5598297175a19cc44d876926ba0d24124823b1cce185c59583dd26a62c8c52e820b23c11a06340855117f92c6e52b896d8cd22c6c6028ab317260d3455846e5830603c4372830c89e7004427984df290913ce26f866909e623dc37c84850c861204008803b0e2e03c417086e52dca475496a8b9f061a30bc774860b0c1248047fc8b311572018c11193ad078a0e4cbb080670212024412b8423069256346c884e312da36047318005923244bc8819123218a00dc2cf80049b0348ac82d906d1f823924735496d98ca25b4737866b1b0259845584e6f95662e4a730d34716a525b6730866b20ce39bc4b6905e9cc34094811896d1cc1398e34390cf228a4c0474d4e5f8c3a531c59544f3802200ec38b84cb0cd21be427184df0dde1d2424285991cc623dcc0e85fb0c1219143028665078a03c46c68aa9175a120418c839309e60c0cbb0935d0212057c03780ab025e01941a48203052e2e4c339889b11321da47338b2b26a62974591820b1cbe222a733ca9f266e2a225c9cbad180a292458b820b15622cac45f886d0cde2b0c71585c131662da2561cb9316e12ac65a1844716ed2aa6211841d0132119254fca9f15862ac44178aa894bb296452e8a71105e298a731c4df290a0042626cc4d14912cae3639878964f29142808a3a96472c3c5938b23105e2caa72fd8b316d9396601b803500623bfa729d54f03ee09049ca86c2991f0bc4361860f191d391e0f982f103a536467238d909c9f00dc76b49ff93fe276208bc40b022d393624082ee9c9744348468c832205242e222890a9c930054a1c4e4781863b8a6c8cee3018e02fc7354d818a9a15048e44d778f96277a668c4fd2c31330e0c38301059d312651a8b43159a2c0c6248a7e989b330c21e8acf16a62a046268b04998728d45a18acd1606313453f4c8f85224a22632c3cb1985317662e91451f2a0b9c8704c5d98ba3e0c1718f6a98bb0b9417490ce97830b9493a4ab78c06) (q (ReplayFast.packedGroup 6 0x4db4b494aa9800a01cc334814f15512c5e0fd8ff895f3053c0394aa9954a1bfc24086d902921c5c97585550e8217ec30586050d862aa4690928d2a3d2aa624293b3021656ba552c481090a1b6438b94f30e06048c5528741155254cc1254aa99a2639341934aa59a26181462b8ff90d85295e05b80bd1c85292628184fd14c507160e28a6a87f74cac1fd8a8e8edb182c2fd95af04a90e3e1c78b428e7b556c5e48b3a8aab4bac3b6873c850b0a142aa8a572211045608a9626850b2c5c1428a48953f5a341f940738a5e01ca519c185039d228e54f913a887f19a455243a1890a107a11bc0c32acd066e320825680e701cc00292b50a161c5c33486d92c7a28cc54a8465090a120420e841f0d86049c04d9543113e064cb6997470e8203c41ba8cc311460b3c4af819b003a0efc03285bd03b208dc37f866929ae0e8421f80f301f23e221d0d0490742487a11bc193153608dc77696031f723df43358fb0953f432c2cf912a952b02640b9812e946728cc2328485152928ce36c92b50e2e017c04c8a33090a1204c69841f0d8641342e297470e820dd416795af06b229a6320821304a917162fd97c4832717140c94a3380c61b6497e81570192510c3a0496d805a00ac855494b83be4372482c9e706a22a1a1f9c3f3131213f44d743f3930626ec28089a6811f330c1678189051d01ce36c83f3000a19a429a963d00e6050c0aa815706f60dd4097808f113f034c92c806118fd023e38b86d90902257c1df848509c619a422f80050e4a1a044b690711e5e38848da8fb1226246a42e286c301e62bd401683c91986088c6b390f480e71b6400287410c0a182497583c507e64ff4271866908be58f429a87250e2e227c097978f2a861214240815907261b0c07895b32ec21c0c048808f2b5a07ec0398af50d02392a44fc4e30e4a19a40b98141113e31fc03082ba913f19a422f86811e5e3fc48bd919522620cac48247cf8f9e252a42bc0d318fd1f3ea79859903f24e5239ec89f1465109606296070802215c28443f3800a1f3c3348481090a1b6438b8e5307e6576c96888a10c0218241f883ef245a166c3a0842506764df466187031c2a4a321f9c485025a04a424086d90e2e0fcc3a092eb0e7a182c3048605078a054c18c839315510fce36c963d0e2e0dec1f9937d06361b0a39ec1292f1e2c6c63943f38d7e1c5c39e959106f60dd415a941d12be0fca4fac22b2d0d1f3e002852f0cd2117c29a86d92c7a0d243e78721259e4eb41aa85fb0c321d041ad8c49149230145618b1714d215c455d820b112e27d4a0f89f28f9f1c5c24086d9000a14bc334845f025a1f3c36181291b2230bc54f815702aa0dec1ba82cf06b2061c111913115f253f479790fd04c60fdc7634a9f8e2e1b64002852f0cd2117c3e786c3090a14d43a092eb2f1e17ec3058609078a0e4c5548a9f0db20014334845f2c7a312657a9130953f1b64b9a82552b5e5d8405595ad26922a7a3e7c6690c0a1f3ca86936702ae1d02617c5350a5e1a025fed74f22752eb6961810297272c5c6028ac314ae388ca804b2383f64e5257ac66915e92c6e0668c7e95f341c47d88ff121ea162c8ab44258d860bbc18097610e0601842124af5aab63344c574ab794d22cd42208b3a9563176c0324aa9af1e0564040976101e12a7e0fd8702953741f4817400f81ea003a038c07101392a56096841e95270fb40404a41a3e64aaca728e14883b17f4306841c93ff4a049648010921753849e0400f85ce003a225c275057510fe485844b087e2d2a4b6c0331c9d24be0bf8f3c921708dc95f44459216111484381e72209235e0ff8d72850b0d74142424b8bfa183c12c423d847a092c30b482b8bfa183c12b48078c024ef23f5c5fb2eed1d1e38b96eb0b6a48b491b44218c82108239cc20b28d11b960ff96ba8303080c14681810355001637e8004898f08241a79468889b0d444ef43fba6560d2c4f7438f89fa2db215cca9b152613fc54a4285959a111c56a41c594be14045264005889a00142b187170cd205cc15c81370e761cdc39c85350a6e1be4142857b31365bac2da84652d020714bbf81ef245a4e3c1df94db038616641c7895f2e6a04a41a182050c062aa4ade83fb098e2a94b878f768b4355244f344c7822e16842638a728b434db45e48ae6898f0d444eb43fb980a292432683fb14ae1fac55883512a010a160028563057214dc37c85350e721cdc39d8141026e05cc22687170cd20a14a6d8465025216843728747098e317490d880706825c6c9344807807a20ac40344c78a6e0f14a6d81410e2e235c145937b0522131c01e8615043a121400848d7826e25b41a09871068649a430188d7272a2cc403096b7074e545246bc203090a049cb408117125e241c1a888d692db120424281271146045c9958adc91472574ad7894a8e8f00142b1844d057204dc0a0873b0e6e14d429b86f9050a536c09485a10dca1c5c3a394e50516228c1a0987106864e54598860304420184a8592009147228c240895c91474b8c6264747800a158c22682b9026e050439d87370e7214d429b86f9050a536c09485a10dca05cc38b8747007a486c40396dd10570a44263821d2536257c013480783ae15fc0c383188fd757f47b946e58cd205cc23284cb061642d494e94e52d02525c3728485024e045c995936d1646) (ReplayFast.packedGroup 6 0x2ddc5ba8b4b24ee231c3b49625150d300e5cb8c029da710543ae8d4307f60434a29812e882b0fec96284149d6f0684637441587f63adc769810d082a04ba5fbd4830e0114fe29f8bf6882b4e64aed84150c02182406994990bba1a4a769c10d025e561caed4ed183ce501a75bc3fb021a04bc04b871908ea576c30486352906121c6e0869305524dbc75b80f11d8b3b9c6724eb782b20dfc1778ce49a8762a483b854920e12fde5fb8d4320e517be2f78ec48a7f14f42a0853f20d52fde2a5854d2385281605b8a0487f72fdc649840507f63b4c5fb8eb71da22d645bc89e7150e1b3c31586c72efa1a6276ac6c50d313b4e5fb8c931d6e0fec5fb89051da3026c763c10b025d3ade5bb8bf797ee101429c8ec697ef0fec5fb84ff071e042c097809b1d6b2a141a889e497ef2d841fd838f16da2e3423586cf17ee1d7475b810b2e3604bc04d843f1da12fde5b6838f07f62fdc5c68eb5293a27bc5bf8a8f16a661041f188cb118e4aec7b6985914893b4615a902f0a9644da762d07b0a96473a75acea125490fee76283fb1d693b1e822854b22f90fee7628ed107f527062b8861b118917be29e854120ed0fee1c78b6d171a2d849b286cf08d60fec5478b8d1d8e1d74a4e8b7f0ae20b0c5dd86c9148a3a642f7937517090fee5b68b6108d62e343679365071e2fdc4e08eb708d61b3ca4e8b7f07f62a3cba082c3148a1f64464880093834adc46488c707f62a3c428864101360b0c09787d901fe2dfc27783a913813b467628eb509fe2dbc27f838f16ae14543678ed11d8e1d74a4e8b670c461b142fc86992cfe28ec3278ad3265e2da2768c34d15093b1e8bf854b20913b1669e8a8719262c2c5bb8b5916f21b3c5dd8a3d1d8a1d74ba0949d13ce52445b84ec5a63e14e48c14d3d96ee2c2c1a68a868f8b03843e28ddf1a792ec65d8843b179d314e070840b0802314a761c0e1072a026c4724b199192293e3f3988c913f227c58c4a4ba37e47442cf90fa871f59bc1c74a499492292c27f8a4e9d6f2dac27f8b889d6b2c4c759c4ff16110a16b118284837b06f41474eb181c20f541e48e109d5b4b74b164ea986e20ad2752c2ab31e13a8615793029d3b0d7c56d4e9b8bba4d6a74cc70f0d9a4e149694e978cbe02b49ee4e93a8861a4a748cb750a062d02746cb1106c2290a1d8c26507613a2e8f688009577189c55d4d718f0e47a24dfcd71137d3a26ab18b7897575834a1e8c12972f3a245d58441172d1d0e3a190710a82472a3a1c53f0a9a41ea13ec6e30e8509c6138827d0c2d3a262238baa9d0b4d3c13082651e092aae8fe8c1292f30f2ca19436b92f20dac5554e839da2098c7a04e7f83f609349ca4e7d90360ee273dc1e703da430492290869cef1e9c3d4879310065114073432381be0c8a738c803198939be06f952c861f5d841874e6b816e05a2733c0c11cf936f60628dbc9cc719247b048af8a6622ba225c1f10895396e388972c98c3188c63049458c622512484c0fb121124d6079893490e318844384e598c3a5fa248ec1dd1239393e0ed943e936707a44d94e4d83f648d21d2c3e90749392e2af924c8347177c0d1492f83de24ba700c5351c010ab631682ac9c9303dcc034e3f86ee5bf243cc65110f1113e05e844e978f1c6cb1446e78dce5e525d5cbc7087a2eaa711ce5b04563f2270cd6e72231369e3348d249b232de45a5851d16c936062a085049acf17fc30884229a9b095410982ce9a7f1b8cb9b4d218a822d2a668d1191efa0b948834ab98b5e3e92222cab90889023e047837e990739141158f3e98cb19041e18422989354bc6244c4d879e4afa624d7b716a9258e0368962985f07a43434c0587b217325e4d4930b110ebe1d7939492df49bc939896e97272e4c75a84011d852e4e203840b23490c36a729395061919ae83c902b0cd641b2597c2a7054a019258dd1f72fee40820c4d5af059e06241294af993be279c27e89e4954b4a0caed491b967a170459f4797a7de4e9cb5941a383461e5a44fcb290a022cba3f8d48b0ce51db630d862113d10da6adb80f080e701cc002866906d24ce436c889f26720ad4adb80f12612182430585fb27420f143b687f103fe4a3446b82bb02b6017c0918259090a068408480108fe34ce415a8aa526724c242fd860b0eda56dc07886d902b61f3e01c8b1a8edb0ad409480d728350da600280732b6e03c436c8369106a049c090815a86d30014039930906d212142e243698cd20da4271845e8d0303cc48d43698fe201cc00293090bf61c849e683752b6e181430493390db24e841e28717288615ac242848125ce1b0c3b687eb025e1f3c0a5868106d11db63b683588fe319a43f88aa981b2567a3f8c073000a4c2499c93cd027e04d409487eb06ea56dc2fd93a1078a1c8427187f0953753e4c5198a094d306842cd47cf8ad610fa39ec0bb018e3c322aac0bd010d0a164ff8237833a29a208bc2371c7d01ce0398121022e121403986d9000a17140a78740822f01cc0908073029e045c37f8aa90902121427186d900e6052400287170cd24bac2aa87410bf6181433287210d86048c39e928d162e19a422f810b050a535a39ec5df272a166a08bcaf9000a01cc36c870302461c9438b848509021f3c18b8aa909c619a43a086050cca1b0ca81811b02160ad4334845f15362e4c08b873d2656))) (q (ReplayFast.packedGroup 6 0x18142bc85fd0af610742f18693025a314c5a08b3b2aae246ca9249f782464b422f1c0e1072a107484a857b0daa18142bc85fd0df21a542f181fb025a314c4fb8d959a3e153471049f78c1e17f412a8d9513ed425627186d4990b47dca0b499f990a38c44cf50919616279c1a78b769867092c0708579186542361ba8538a11714b40784d1b927224341a68976991f0bd46474c85806e00c46424cf583f6178a619ccf11a0230cc5968d1a994b00d40198ca4993b0f6cb3549a599ea327413680e1005a54ac3b887c7134a393a656ccad19fa03d464e4cad81e603e4656508784320aca841d1950a9e466233bc677308512ee25d80f09ea303e47a84f7b9ef6434a403c7eb04a2201c93281a89ea303d407e8f50a0fb45fc2a4917a9dff0f641eb91b88e673c0477f87332071416e26f80729e0f31ac58e44d589aa242a77ecefd1e0d2fee2c18bfa9ecf39bc7f1476b9ece1dac7c582e721a9247683e91308fbb0774131891d036e1f0c3ee41d7a0b6075a135c65704d5420674291192196099c786507da2563c3489095291fad38de3018e36a0ef10bca07506f879a0f4c8d1494b83da252a262c4c520db5f4c24350638b523352830c1ed03ce42527b3c76b05ca0b8c7b3505f8dba137c383505b830a5cba82cc5af2c750ec60f483b0a0ab152cbec504588e6131243ad181214645a43e588749dfb098477e5043a27a4114884503fa1aa44241318f14a05b410c81f902c822b04549b54e4980663922256c0ef064d129625684a4a08f08ac0cc41d583ae0754010806301613c0607d8f0091d723ac12a4d918baa4802624cc491b21411678a8f8b001e435277ec2651df9405680a89f0a08307cc9244c038a9e249a5cbcb9718053dce7b98ab716e940fe2a28543208140ee1ba93329e0f430c783503780c60c9a643c641190d40d60578a929f1b14e47c6503186fe466a2f5d25f0bd6533a4a2c7550cb6251258cc6c9163140b68bb854f2089408ebfa8a8c9d5b0d8475697dca03f4764b8f4fff9ffe2e3280ec70f0cae081c9435019b15e2daa5e4c61b17913ba62358ee8a017402c51a501593ae0d8c4e65013a026147428d8bb4a0272ef428f8bd2a01f403c28e851b168d403ebd98b48a0172d141b18acca01300941e350058dae261a7ffca4506c62b727fdc65706c60b049e1939a9fef18ac9044ff58c52277a04ac4e323e60ea404a4ff38cc659a211ac6210532081c11a4fef86be2b3a74cc5731d31176e0e185db2d953f9e1af8ad2886b099c21a4ed3862e3b4a7ddc5d51f764e427efd77911313f6e363861d0c92147c34c4fcf8c723f3a7ecc6b50e090b6e16d8371255a093cc064eb79d6e47d42ca4fd588ee4eda7e7c3a92d6d3dc6164972b1ee21b7c9a04fcd8a160d6c9574fc9a2fe3e4c24891829f8f198c0b6c61f02d921e61d988789f8b16fc9254fc382ae5ec257cc3a715f13f0636393be9f7f0e546304fbba71e53ca7dcc6c70d8a2ad27d7c6db29511e5eb9587969f43197c15496ac9f3f556c5ba4e8b86c23a2c44b4f9b8d8e4bca7cac51917853e460af924302b53e362029182830f061c9c1421f843e0b340c54f6b8d823daa7c4c025077d3e1e23f8422801f02e40074f8584ca099c8634f838dbe53c27c0cb0b16f20d8451e4f5d8d6a1c0a73dcf5d221128be5179164936726cc73d909b03c64412187d0b5061d3dfe05a95ec9ef7077c0f490ca9ee72adc7b94f75856a0d649fd937c9ee72d4421d8b409ee352fc1648f6a9cf707ac73d4f6ba74e0d1a278c4f109f13da60fc830a9ec707e40d24f61ad8663940ff87069ebf2d84583834d15053d76991909f2aba3a7a004c0070012040a19ac33526913d6e035806d1c85283e0368a0e9eb318043048692952708745494f4da8da0d0c11089fe9e974e3c91695749d2718cc7494f4580460efa7a0c03500623c0a233c0db0d16119a79fc6030c161a4a79ec03700623baa796c68d0eb908f64b194cd281d01d6069823d00e93c8e1728e509e4306740c54f19a5364b2a78bce3b281d3c46311973c94d318ec5344f0f85ba2306460871e9e13188c36294249e0303dc07e8f449dff03e40798f849df31a348264ef581e6059a779d01520c53bbe357870697631acc24342178c82201c9518423042e084c96448c5afb6576a20ac8c508291bb637686c2972f2e5c5d84eed8db63852772c9dd06a229ea769c1cd06152be630196b694df0f3c8d748c58a7a1504828473381ea3d42318ca6f0e65037604b80dc837b08640de43fb8daa0fec57c8ed31dca58c439491f72fee18643188b5916ca2de45b889e716762dd4367871108d615c41f08649118a1fe410388c7147a4ddc56a8f6d150d3b96b1897f70e522bf430c863d1dc93ba6324920509dd3b965ac8b6516162de45b889e716762dd41f0857104122312769d2c515f20fecb1887292fee180423a84f901fe2c2c5b88a871c16279a57cc3fb15f24b14394860324aa042c09780f1163614e40ad4af987f63b4c57c4ee38e264de257ccaf9161247dc76bc4fd16052be68fb8af916de13f45a24af98e5218c4bfb91f72c622be45ab84fd166d2be67718af904123b947748a851dae2a32774c4fd15f62daa772c4fd16cd3b8e59e89df14fe2bec5a04ed787c22702769d3e30e511056829854b232d0fee1fd92c51da610545ac8b0b16f2) (q (ReplayFast.packedGroup 6 0x187cb774ccd8a5a14dc5bc4ccb8ba63334a729616874b11cc1d4863929be4e3403284a901320e946b3842307da266a658c15f02b603bc1bf4cad816e031421941c789c205d40e34a9f966e2a7c566982b168219249d689df195a2cf46b5963116060d24bc64cadb0562d0453f93ad13be1b3c3878cad1676145495b88c9311e4014581846b194a2ce2656ca7f275a277c5f8875709c60d54581835f0ff92a7e59b92a9153e60ac5a04a9f96061b7c9d689df14fe0d2c1618cad16761d5c2718951307a1c0459e8317153d32b653f82c3275a277c1a582090c921b3c28a92b71d16232c463988f146a1fec59e83392c6603fc59f85732f860f74aed98b316713296bfe860324e1324e1b186d12ead323e3a8852f2799223e36e882d88e61b0a21ac3b30ae61c4c23583e3114e568c447882d086a17a225dc3090975317e16186c7069a4ffcb124c59a5d605549d041b584c606d4629c78f18253116315871e98671b3c3fc851b08d64832617c64b11152ffe1f185da97bb105c208861686030c043614ba78c563fd25d2c3bf22e51ca631a8728965b2cb44e84b99817a20925cacfe716112cb65408a1d25762a22374c6e91f8d071e29688a50d821bac07783772f4e071a18ac3611475071e23d81c706292b0e56694d1160518b630f862d13d92a7e2df8df480ef01dcb234a978da621e233bccbb26a2080478340e181c219da252c0e1094929860708f8680eb038403a4a4981c257ca50ac0e130891bb607086ec93ef0384a6c427181c209c211cc0e104711e160708784937f038477349bd81c226f218cc0e10631269607095b2933f0384c4b499b81c247ea355c0e10d5501f6070807c93070384911498181c259c2139c0e104e50bbe07082ee92370384a7348e581c24fba45ac0e127b522ce07094be91430384a3f447f81c211fa415c0e120651f1607088a089670384259472981c248a230bc0e10c2d1b0e07086c28e4716fc95c46d58da23fea35fc38307711af632f97d68d6328ec1b18ad28d3f219cb0d460f9162298226ad4e109a9183631786928c0b1b1c3628a888bfb1b1c3628a968be72e0c521963316f9107620e909e85230384762408f85220ddc04745db8a363ba204ac641012915fe32b8eac89e313c445c457d85523a5a136c0f504d915ee17895d28af3198c2ed456580624342212c54d084915860f98c8e888b00a470b441d80563b421f9c0f717290f1e0ee9300865b14646c4431f879a159218ec639305d0c6e0618c2e838b29240e242b98c561a7a136c1df063d092e36985f2831f39f43b240e181c20e5430686bd0bfa063c13686d50636158c12587290572108cb0f8a9e8637183413680e1072a0c6c02f86d5031e158415c9576863717f4390826d031e03841ca841d212a0ae408d92d107e62f7462989808573049c0c7426d8daa063c13680d90ac203841ca860d024e55da136d095241603841ca841d049617f439485e2849704a40c7c31d04961b5418d86f9031e00f4196803f007632b4aa7826d1d620cb46568cfd134a33c2136c03f1d620384016802f007609b495f418fa12a0c6c18e8ef9063a553c15c85fd0e521b5418d86f904960384c08818f2ab230cca0b8d9d1ba237148308c4501f2399a0c7c2b9063a1b542fe8729302203841ca841d2a9e425418d86f9049600b42bc857b0afe15f426f83c7004e267c04894171a0236746988dd11b8a063c07c858315863b42196c32d03da07846aa432d9b62077c6b7431b863a1ac41258703142a0c6c36a80e1072a138c26f841d1b2a00fc070857b133626dc4c7898307661004702431b863a092c18d82b90bfa1c8c75098111165092e18e86d50d621bf437f81fd2a66092c06d832d18f6488407083950af215ecc6c89be84971b5437e86ff212a111436a86ff0dfa54cc15c831d0d62092a222cd1f0c0a17f43478e391c421534a84424b90ae092c07085791bae38e462f8b2d1a950c7641585790afe1afc070839510561b5445a860f0df211141fa8bff063a32b413680e10af615f426f8ddf078e3844a9587c48d7f3b0c0d5460f857222d441580e1072a107447280d50bfa1ca4358860f0d7e1c0ca908253024239d41a28bff282e0c746808d9d19be3564136858b196122d636a86ff105603841ca841d065a550437e802d0af615f45ff831d04da329426f83c71d62347c66592be9167505c6eb482b857215e42bf882b0daa0ae42fe872909c6183c12988b5071e22ca415c1ab268620ac048927a916b183c2fe82530c1a183c2bc92d12416361407f893912ce243470588dc916715e45438b7716e222d44f345e3871e324a15cc0e1072a246c2bd857d0daa137c1e385e3133e038409690970dfa1be47258eb1212a27dc15c8749080a14e470d8c591b5a38cc68b95b119cd0ae636a85e3212e42542bd857d09be0f1c09686fd0df2392c62982b9071e63041a485790af6260c5d28ba717322ea45ce98d3266e1b4c386846b1c6222f445987d91b620b446a450978bc64254c339096999703cc6655097a12a178c36a84df0d62181484b870303fa048c9be92d10f9e3e44ba38538a12f42542fe87210bc604b446b8c530246634c968898307e613fc4c045e381c20e5448d85e28d6f1b4c35b45e3a12a04b42f180e1072a1834abb964100be634a48dc12d11c9178e84a80e1072a) (ReplayFast.packedGroup 6 0xb1e81780f3226215ac28580c50a7603fc6a49581175a3a5427584e91b2a03146ad95810dae122406f80f3158e1ea440887a70f3e374c2658d971b26564c03682a3281e44ac24f81010cb2082c9c783bf108220f4163912107022224453840107a216141cd4d959e1a15ac07180390192055c88c8cd105d248948654bada05e03cc2ef9131158e1e9c3cf853b1fae03146a48e950f5a15ac01989632cae3c3401c80c917524af40ec80648bbf3f5c06f902f0aa644e427385df1d2a38d40358bac8bbf154c0718d990bbe0a0e0ae815b2a860a0c144882a8bbf40bc7eb8553227237d406a80f30bbe02740118067077e32dc89545df8a7640bc7eb855322723b046fa80d50bbe36546849221225536566ca902e8bbf154c7eb902f01c605742a991390a7618d468783c52256342424c80b70bbe2cdc78681972f1137d629d848918ee39ba6ebc407285e021a6e2c4e700d6624a575c54b15d63a540908fd7271e44ac1e6849312212bae2a580fb017a05a43d5925b271e2bac89544bb81f6152c05e81690f52371489087a70f2601ac25d8f7d01be356cac484892d8d12ee25d908a9ba3122441244bb81f605a43d38dd31b32055488c81531e1a565c86584bb060626026e2c3d32b6136760908d9c9b63122424996c69b5b0fd4b204d9da26e03ec2a58e95017a05a43d4880302ca048c74a810b22261c9469e94170ad2088c0a696cf0109365606280b722624bf47864d89804a598a6a2c1211d292ea61eb83cb07a22e6689b912b224212a49c74b2d816e29a60a98f0c914b0f4c1e6912122561ef61c494488bbf02dc78682892a8517662a08e6a832f0fd40ff8201220e07ec84981f5219617648908401081644c474a88a5032e487422845d983fe0fd42ef8485226e152c0ff8201220e03e40fd9093005607d4865803503b2065c74a80bd25821764abc912a832f4084096822322260b4c0cb45df83ea07fc86580350402441c0fd909303b2177c3de884d01f200acbe9912b090a220c89b80550a96134c249848f1efa29060a991388bb307fc0fd909303ea432c0bd81d900c605940cc82232042176474a48a58a765902441c485226e152c96045d9910608ac73a80830072235c03295dd186e40bc8659107024600d407c8fd7017a07640418029090a44dc2a592c122561764c5583d7080e113a2ecc5a90bb2118c1fa9702910739d40418029200e421405e8883006a30dc84981231c46229477d803900ca577484e80f90b163d9424290bd0a964fcc1eb83cd217242cc1c494490b5215a4a2548a59106424c05e8e75210a098c7018dd30f4e217424290bc910707fc0329221007642cc7b28485217a0f34249854b17311d366a28eda8b1b1634359c3531481163610a83530136602ca10427b950e609413d425f97524d82113d6fb150a089c2398a830b1a2a4428d888314fe097c54592d31196365454686b310f62a2c544984915011ace97185bf24962a0212fc88314fe1d3454786b3143a097c311861d20462a22441d6fb150a1d342808a8e8d67198cb7d8a85044e11cc541858d1522146c36784770d821ae43a68a8f121a2a04a6e83e3308229cc46388510ff6534c07f96b114f261ec4e888b51dda0724940425f844e11cc541858d15221accb7d8a850e9a2a3c0ba890d04ba195c3fc85011196231c53f87870ed2097c4528a890d8a4cdc1a497a52536220c9b8932b1483042ca364883951a089c2398a830b1a2a44b7d8a8515020f8c2ed80ff1105229695583a9148229a494048838e9a2a3c3868a89165a4cdc1a496aa84bf195c3fc88cb10da20c428d843708ae2a34540866d07c6097c2df89c125c62a22113c227152216363a8852f2df62a140ba93a124225ee42b58a8b09962a0c21b882f1501089e2718487072a5bec542874d151e1c346ca8a8d0c3a192445288cb118e1e1c3b48a8107c6140453f83a915121b1499b97690b1a0d24102818d044e220c4e848a5af062a0c4528a730da236226cad6fb150a1d3454792b30a0229fa6c4d84115011d363ab84e30e9a2a443878759151a4eb44e886210e3a05d43928721259e4ad42b4856d069236243018a8914fe142c2968a790ae22a0c5408209111a4fa4545835b06c20d7c36d8a1d14e63d84a38474d8e9a48426c4c355151d361629684e10eb615a26b7c4e10eb605d4a004d5989c21b7429684c28ea71b643a94d5582262a926a5c6650e81352620397029a6301540b44d1fa5f213d268bc32b1f79340606f82e901c915960348031017a00a42b294c099fb099455f4ccd9e0a0b9c76e4bc58a5615a25d4c4e100e5225e3868ff6846718ac622968f04651a8601d93568917125c2458fb4891b46ec2468fa8886b1b4c21a41198232407a16cc52d199a5e4429985370a160ca444b8ba916962dd45b882d90eba2ddc26f8cbb271a34f42df8fbe85b30f8c9d689e7150e1b24161861b0ae20824c47834b2f1a5f0c0ca86a125424b4c56a87e905b20d6c5b980ef1da52ea62969784912f2d945ba8897150e4eb4bc883291a7a1d745d495611f022ddcb1986c70c3a61bc5b94ba9b096232c463886d06662f1465d840f0b7e2ea2678c3a92719225e54397911696279c1f182090696188435084df08e64e34a588ad52c66418a350c329147a3e04745889725ba1a82673c71324ad2ea65d48c0119bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3141419130907b047c18b83f51efa03d481784e91fae20f478680df03b2055c88c8cd12bae3c8a3fbc7f7064120f67be81d9002602dc41e8e6f1ab61e54b4988031bbe33148908dc11d2920f67be81d9092616e689b8ddf121513a68178f7d023e0c5c0ec84e9227205340a78f0d19a202dc34344e9a05e047c07a8541093213a4786814b223231dc49a44e9816e176473b8d4486cb047c7be80f522560c5c2dc8f0d09d23f5c09a813719a244e424c842f01d61e643c695d106c913a62dc8f0d1efa0fd4895811f01be01b440a814322323c8c3ca88030f42583468b84e91d292056786806d023e3df407a88928b73047c7be80f522560c5c0a0813f026644e46688fd70932037c07587950f420e2c1ddc1271d290e2e7eb806b1079047e0ec8063220e489c0fc8201023e40bc1c583bb102a29a45cc88a322620314849802b219600d40099693298203ec89b848517fa5b4c2cc85b917f12e6689880c504020eec0fc90930056018c91390cb006a07640099693298203ec89b848522422ff42cc8e5c94d3441c08f902f102a44c4062820107160eec0fc90930056018c91390cb006a07647a3806300c203cc07d8f7d226e4d24a784815a20e08041c583bb023e40bc0fc90930056018c91390cb006a076400988a722422ff4a82945307ea106c33497f91a1e197caa18f0d016e29a41e083c5070212241cd8815102244dc3b784af01e63df2534d13b2256228c1c185cb2cee0e6a453c0131b810eee89d801307b20f548988dc122410e2e883811f205e018c91390cb006a080489d8e95114e0e2c1dd913902aa053c7be8fd714d20f6c1ea83cf173129a60ec806300265814227964d22610eee883811f205e3a5405e81f9212600ac0319227219600d4100913b03b22eb489b83bb07aa242e242912087770764883820100c6489c865803503f2424c015811f205e3a5405e88a7257e0e2e817805901e603ec7be913702aa051c17b8151090a44e47eb80f129e23c3489084892256228c485842f07160eea453c11f205e3a5405e81f9212600ac0319227219605ec01a82012276076488c88a71e1a29a47be8153028a44e47eb806b175a44dc5e684852242242c3bd879f002a20f25e6c3d5079e44847a4912a975b03ec1ed8545298129a60ec8063244e08040fc9093219605ec015811f205e3a5488c88a71e1a02f489d80f305d229a489b95830f3203ac6808aeb89223f5c0a6913894d303cc88c8e95017a080489d8063244e432c0fc81d9212600ac01a848522420f5495e876f0f32487468095731fae048c61b490b9d2a01ac05e95a8914f02f48658035227601a413395970f161f0ca3e81b705c20ba44518f7d29e244dc3c0c0fb2f7d047e0319227219607e43c08133023a04d408f8f0d1d2a30dc70c47818252444c7eb884103f2424c0158063244e432c0bd803500c2049c74a8d13186e01ac3929417065248c4c0787a507021e044858bcd027e3c32449ccb72271210625d8f7d01be046c7eb483d9fae582c89c45df842e505a25dc11b1fae177c09c8f0d0252444c09d9119065612ec18182c921960a2c1338a30897704ec88c811b1fae04e478680f1027a5d2425d91388bbf04ec88c811b1fae00ec00981270252444c1a08725065634f4a0b8b13042e140c8d044bb824e04a4bae8e952226139c05a832b020a1e943c6956d04ba0b1e3588b6e8027004c163913701f605d481742c789ba004c0ba902f01f2441c1638f7d1b3203c40b0c2f305fe0c62009c2c71efa14ec0ba902f00263f5c0a49139028a3c3473587a71ba604340b080f12b6e12ec2c2d00f16de14645b144bbaba235120b0c2c71efa004c7eb8147223205d4817810b097644dc0a491390a7605147868e6b0f4e21646e980b709120584077912b085e029cc318524802714ec0ba902f097644dc00985df0b0a3c322efc0b71e2e39aa009c4bb226e004c2c2c4e1058e3df407882c71efa161497e81d9019e00ec170934902ea40bc29d91072b8a05aa009c4bb226e16142a9913909ce03fc0ba902f058e3df429d8f0d02be01b4735842f0f4e44ac3cf87bf095e0f14a7881030b3a0b8418282f70026432c7bd81b88b0b05d481784bb226e0b1c7be853b226215ac0628ac709561e9c3d487ad1ba6204441c858502aa054c88c8f0d29f655b41df938f04ba099c01283812242432c200889307a20e6c82c84550b9244ea2c2c175205e44c456387a71ba603142b582c71efa503c53444bb82ea40bc29d82c71efa132c2b48b2d02d21eac3f9908b05c215b40a4815502a63f5c88c8f0d09760a8c74a826701aa432c17d91072d1239d489d42c782ea0b1a275c1d9077e0e04a9a44e98256444a1b2c11d1d290b1e81784e9058e154c1b29137224214b457542c7858e15b21b2c4e9205e03cc29d8553226e0d9478680b702d21eac92d932486cb13a42a99137205e05340678fd709763a54aa181572232097406f80f301c604b4889832b06ca33441749227219513a681780f3006614ec89c85690ad6177c2748f0d019e1214890802d0242048c97e8e9503b202f471a840b29821ea41ea83c9100644ec89593d92b7230da0cbc197227513a607980b70bb21e9c3d48dd31006048474a80692ba256a42179121225613749c742c7a05e03cc898856b158e1ea440182c71fae0534786960f1a89) (ReplayFast.packedGroup 6 0x6a408284e505ae03bc29b81cf30e20daa16bc0f10a720b84395836683530b5c00180a9205e02dc07f809f02be056400b911904ce432c07687a9100601b4018832b222606a47ce92bf025a3a5445295a9121644da16bc0a9205e02dc07f809f02be056400b911904ce432c07687ab0fe61ea440187a70f3e01b4080835d0656444c0d48f9d064103b605480ed205d06a6a728223049a554c74a4017815240bc70180171efa03cc6e987a728f5005e00b80a9205e380c6e987a71b3206a40aa913906ca441c2bd8307226e03ec16b4307894e0c1c36143659ba61e9c0549465205d0b5e2a28e6a8353005c054902f1c06374c3d380ff016e027c0af80ed81da02a481794770956217489b41799dea3df208fc2e701a1005e054902f1c06374c3d3811f002e0b840388326823f519488340eda20e03e40b34017a19602a48178e031ba61e9c05b8167015240bc701878b0f863824849881300e2015c02c80fb10e644dc0bc8017090a06a48908581073903460799412815312ec7be811f227204dc0a081431fae3c3488c806d01521e243d08d170252444a054c11f2272050409b8fd70286446407682d721963c34133828b00da01c4009956d182602a4059873d1d2a4884898912b08ca0ecc068933512010b5e01e82d685071e543d0853909ca258a095d0590b5e4022076c11f227204dc7eb84bb1efa037c076913719161e540959131124e050478687990f1a01b439e80a508760a0a16bc0712d0104ae08f913901b212ec7be81371fae037c076913719161e54009846107ea0a0a076c4bb1efa047c89c81371fae037c0a1911902823c340b280710026132c095843701b2019490d90cb0516099c17488ff11fa23d40768551216a4a64c56879b10c60c5c15f893911e21f1c3f3832b1c120b5a095c0710256047c89c8141026e121448e411f80e2047c78680391f59047e25d8f7d00e2047c24c912b025700fcb40411f80e25a0408d84bb1efa3f5c06f8071007e44ac217811f0f3203b441e82e1064e441a08fc78d10425744ac983b51d2a44c4453912081cf3674817407180e23f5c6a2806100e23f5c08580830026039c08681230e4a178a073d2b50246177c889407180e2047c03180130256039c1b2902f09763df407a81271d2a01ac1c5922d090a237a1c5c489095250dc273913886cb04ac1fa811f01f20d941c58e9486cb04ac07f811f0026026c09691130e4e4b1ca0b946d1f9e06ac84982d3150e2a3c0cbc4ff1509039e09583f5023e0764009913701fa039c7be84bb205e0eec74a8365032e152c3d58d0d2242229c89883d70f710eee25d902f07171df46624197897640bc1b2885c81cf047c89b812b07ea039c81781970f261e9c2a5816a832f047c06f83171ca20b9ca7590ca81cf037c07e82830f2a039c7918491032d0a0e40187a1024e3a54b068f0d02820a0a0cbc5b9223104ae08f8063002604ac81780f907163a540cb91390776590489885471a910eee817806b00263c346de84e8832f065c1c58e95025640bc0ec80132c82054c8988f7d175258120cbc12b205e0e2c74a80bd0052047c07c81d90b664afc786902f00c6004c91f8a050f52200c230819719890e2e08f812b205e03e4038831703b2004ca829131018a2b1c3d6838b0b66581c8909351271d0e2e81095431f423dca095c11f097621047be812b1e1a050409f91191e461e543d083bb0507210407f838a8257047c25d8f7d01ea210418b81d900c6004c0938e95025644e40a1911919a23c8c7bf87950f32200c4ce84612c1a065e21c91308257018c009989509d101c608f912b00e23f5c0cb902f09763df406f883d0f2a1e841418e95102a05040a18f0d223201b40958d172225205689580711fae065c817811f09763df406f883d05063a543ca87a12272139c40a813f223204ac082832b22250a0e08f912b032e40bc0388fd709763df407a828322720fce0358cb6850700a408f912b032e40bc0388fd709763df406f883d0f321e34141831703b205040a18f0d19a202d4ac983f32262569489b483d89763df407a8f2301ce446424c85b9828644e20cbc071023e03e47eb82832256018c00981971e1a220c274c4612261065e2748e95017a01c47eb806b023e03e489581971efa32dc5e0913902ae44620cbc4e91d2a02f40148071023e03e47eb912b006e07640a991390a824afcb8183cf032d13a6141801309d220f478685b9204120f608f80f900e23f5c89580b7110644c44539121079220f2441cac71c76564a41ec11f01f200dc0ec8bde89d3047c07c80711fae0a0c895803703b2004c272950522625a4c1e580c5158e53043d3879f2cad01c61418063002604342748e9500e216e61ab85e289d3047c18b912b0b723df407a883d205e13a401b81d9005202f42058883224120f67be811d026604d409b8e951e1a334489c842f093223522dcc149227244ac0a28f0d085e12ec81780131a410a0e8958013050612ec81785b91fae05140a48f0d227210bc69045b9897640bc08f80f907ea07641b2883d0a9616e241ec4bb205e5c0c0b48e950f4e1eb46e988392b3a448445391312b2656ac5208f0c86cb03fc25d902f0026031405e8b2d22623a5489c84130a82139c27b8b6485070fd4895811f1b323df407a8365205e13a47eb883d22721504b818d091d2a)) (q (ReplayFast.packedGroup 6 0x3c6c0948ee101d2390c00d8f1300763b740308ef123c60406170832681d3022c0968f1a81170404778812702023bc401f8f29007a3c1401d8edd003a01842d98e430052046c7708f5b01be03a479283c90706102c1cc880f10261d7c3bf817b0116403477d40e980763b740808ef102363b8406f801b1e2600fc794806101d2121479a849328f104060808efb02b2390c52b802926861604030801d034a088c01d8edd01e600fc794803d1e0a16cc0b58f250b26121479d8f3503c2124c82a416b807e3ca407480290b660e0c67488110ede102ca2b415982023bec030801d034a00fc794803d1e0a00ec76e824300260774061816b01d25c54792410182023c940ac816b807e3ca401d8edd024203a42428ee11e6a124c2a5891082b30404792803d1e0a076c015803b1dba03cc01f8f290b66295c07484851e6a124c2a58774820300f478281db00763b74079803f1e5216cc1e481011c86295c1178932820300f478281db00763b7408084491e5d040601d81211dc200fc79483c9007a3c140ed802b1dba03cc00d8f1300be01842d98101239a088c19382e101a21e6c3cc87c70f764af470495730186097479d80130d164962080c165007600fc7948edd01e6325c1fa8ddf0186004c02f80610136104c20d82b304e25e3a074c3c9079a3c942428f348037243400d803d0076333400e806102023bec9a181a501d2093478d920f02d503a6721801b007a00ec6668edd01ea00fc79481591de204a408d8f1b1dc23d6c1f980df1e7203a43ca87a11a2e050c78f415980c200740808efb034a4eb49a1801b007a00ec6668a5702b23c6c0b5cd1b1246500c4aa4159807a3c1401d8edd0246162c7704101803600ec76e80f505a63c6c094812d02463bc47218a571dc23d6c6ad8e6f286e1e5427e8e70803700f401d8ccd1e0a077c76e80f5007e3ca46488c950b66124c24c849d092e3cd479c81590036040421b85531256121479283c902d63bec16882d505a622a478d8863025a390c67c8a570aa105ae01d8edd007e3ca42498f3509323ce42a9805f268616542324101803600ec76e803d199a3c140ef80f502f21fd4190401b820200ec76e803f1e52124c79a83170dbe1c0c00d84851e4905660ac816a82f300fc7948f2f079600f401d8ccd11a63b7424c8f3909263cd478281df01ea16cc29192bd1de2155c4958443124905ae01e803b199a241a0acc1011e5e00fc794803b007a0c5c1858edd09323ce478281df01ea09b43fa88d102b1006e797803b007a0c5c1858edd007e3ca424c8f391e0a077c07a802d003609b43fa81598a46050c778401b805a00fc7948f2f079600ec76e8317007a0c44164893906160d6c6668f0503be03d400d801f0b6605641698efb248e0ebcb92873d0486390a0acc03f1e520e0c01683cb0d820afc01e8f0503be00ec76e80f500c2325c2d98f1b02b23bec7fc8e531cfe160439e8e430ede100c9c441599e3600ec76e803f1e52125c24e803d1e0a077c07a8c910b660b542f481291f821094778410180763b7401f8f2909263cd418b86df0e06126479c805f246600fc794803b1dba124c79a803d1e0a0fd40808f1301ea077c66684851e4a0f241c183990fee205a080c4930dfe3cd2076c3d701fa1dc2054d2eb078901c6a3a940e802f1e743c9884d0f4e34c426c4013815240bc03880131b3a3f5a009c0171e1a03b489880a9205e040474a81591006004c6d68cc481db04040ac880300e244dc0768f7d015240bc0b58fd72e2636c4601416b80e244dc1eb80a9205e153c0808e95017a03b47be80171e1a053489c8491104905663ca816b223203b47be817905d2432c0ac87a900e244dc054902f01e6005c78680131b32550c1408287035244c406295ee835320acb20417980e244dc054902f01da3df407980171e1a034457580ea82d701c489b80ed1efa005c78680a9205e052c0ab8fd7121244e20acc0a9205e3a5405e87a901da05e2038c159015240bcb4980171e1a01c497e4159802e3c34038815925fa44c203cc0cf2c823494319807882b310dc00981591fae048474a840707422cea0acc0a9205e03b47be80f302023a54b8184031215040600b8f0d00e25b5a076c0171e1a01c4b6b80171e1a054c89c81451fae02a4817807125fa44c42a38e95080e3314073c80308a1005e00b8fd701ce02a481780b702023df40a491390a8205ac3d4880301d90406054902f01e602dc0b387a91006039c00b8fd701db04842428e95224201a4ad440e7802e3f5c05480e6802f02a481781591efa03cc05b828300e2004c054902f01da05647be80ff013e056c0d481cf064e441c00b82d70cb2037c1ad806d016e258c08083e304160974054902f00e2365c6c992750b16432c1348a3329361f5484987fb23c24c4c30c823106920b4c12989d085af02a481781591efa03cc50242838f42570a0e7c2e106f60a0c06841a9815205647be902f01e602dc244832282b303b4054902f02b203ec07c9137220e137ca8e415981da055489c835b002e03fc054902f002656d42ec854109ce1e9c3d4879f10a6041428285072ea62ab2076c01701fe027c054902f1b3244640ac8267219606a488380f901d906a62bd888f28ed03b6054902f016e03fc04f815f02b2005c88c8267219603b43d388050f3e09740388013220e) (q (ReplayFast.packedGroup 6 0x146c1dd898c805f00fc58f8101005e5d141be894f062225ac49181b311f500be017897c862300e400d803f007a43bc21490f4805f0d6c080803f007a00e458f802f153646fc87d91cb066a264c2cf88cb14961e1c2ee89912c6a265436286230b0e0c4420092b312fd0c464c784ff289a2632017c72b005e4acc188436789c634e475c402f807e2c7c1ad8335119620c41b3802f30560e844c4402f86ce60ac4ca8d6f06ce00fc58f982b134626244e2928506b60cd4465887b313a22c492e843903c214ec080803f007205d49c5952709c600ba1b3c10105aa05d4c114335a5a64a844c943119aca0caa16ac96109fe140c4ad98251291040618882d506ce040401f871d0eba2c7c285896112d625f496988cb10620cd4299894f12aa22ac1958948866b359429c410185aa14d43a782d50e760d9c1888061075e040416a831106ce1cec3a78537075e0c5c39b805f076a26b4494833511ca244c62f893c876b626c1da84ff136d0ed64aa857300be1b4c23584ff137224ac30e833511ca245c7e0893e875f42d4491803d007631744a783cb134e11044d6438b88e6194a1b3c367075e25c418889610e920ed44a783f300be0184325897d08064eb415e89490c3e0f7c46e82090716584c47d97cf1b0e3f7a1c5c03d00720e2c145896b06b65d62201c9491272329427e895a87e70b54285805f00c218f48fb9271275a0d2415e894f127225f432588dd007a00e4bc6890d12460b0c2bf88fb06ee0a2a1dac3110b850ebe1b3831105aa142c4e489bb075e626c4e28535135e0ed429b899513460f8c27e86d310f226242df85c125c6270a1dac44113290ebe188875c874335944d189bb007a13f44d7810d132a576c4558eed13890d9e18882d50a1600fc3aa89bb0e9e2c7c4e589c525a6232c4188d6513460cac4c488ab13290caec128538805f00bca6080f301f60caa188c2d506220d9c3ab875b12e225dc1d085bf0b82259c1d7852912b50ebe28092e312910e8628592d3119621ec1d0895b1aca255492583b48743149c4a788b112a90d9e16a852f12f90c464a7896b05aa626c285803f007a00ec4be87570eb60e2c36d897712e216f42dd861d0c1216fc2ea86fb12ce1b141b38923216a0c441ad82c91a36398a1b3c8fb0da20d8c94a896f1196584c436939f2dde2522195c03f007200ec7d58ed908523e8a16ac32b0ea2253c195803f00760b541d083af0a260d9c26093e713310d9e1d085132c7e10941b343af86560b541d083af07e61104201842580e614c44ad4403807e46c401c8f2b00761d342608f3101ee124c4cc97e5021a3fb21f9d3e713590ebe3a7832a87434f9c4d342d585aa143c4b042d586560b5401f803907420ebc79880052c7e00fc01d89a10dc6563a1d7c2d506560e8401f803b099613044aa43a192c200e401f803b0e9a12241d0844100e635448d843a192c213fcb1f89c886570b5419583af07420f2e27f8960874300fc01d83a12cca25521d0c32b129e25f428c83e3007200ec1d043af929e272c1d783cb1aca268a1e5c9bb139614741f1803f24ee11ac463885109de03fca6a835b0eba092c58f89c4875f14741f1803900760c8c4d183a1a4ee11ac463885102ea5f04277432b9aca0cac1e5944d134d0cae29d894f007200fc01d944d136210144cc874d24ee1b3c46588c910f620fc1958039007e00ec3a68999007a3cc437786f90dfa16ec1d089ab075e497424f915108da13221e5c95b077700e401d81752fbd0ed600e97830a02231c4bf8769121e47c4b128b2b11c224ec1a4809b042a107c1d4942086cb262c23c898c85ab0b541b243af807a00e42cf8f03085243c21d0c03f007246f479b842923910e2e36d95d886cf268429889ac86cb1d244be42d58eae4eb44a789610a2e1d5446e8961003a01840d2805f007a00e401d82bd12e20b54220961305320a2c5368377064d0cae249854923610b5601f803905aa449a191c4dd0d410c1e01f803d0cb659f2174c64b2fa10b56785842922590b4e3a596348503042c8ff427b87b65ca2136c18d0465073e15a801282230a041369417069214ec13d89770222073a168c5c11791073e29d827b08be4f9c0e7427b85a214ec1a4941704da25dc086827b2bb618541699771012e1182169c26d282e25dc75042d1b05a073e13697ff282e0b449d8853b09ca2d4c28b82d5021a0b4c3ae8ff123960cac299919502aa055c0a18fb11e5e41c40e789632a4e0dfc3d2825d0f1a55b2169d41704da0b4423a83490e324f5c174931705a50ba630486150c6a3e8415482530d2607ec2ee82d79ff21bb2169c26d282e4ec4169975d2ffe2d4c28b86551ebe5e74465883129760eb458f8e6085ab10ec169c26d16850b461368b1284f70fac320809b2762044413d892c850f192c1ef843d086509b613691a10a060a06b7d8d3c84db09b41a68d1b282e0d241f5864101364ec41408b1104f604344964281a82e346c1a486692df6044213dc67b0fd509b61348a85151e089c13d4269951e089c27f8d3c849b082c21a42318c5e3a6a088d3b1013650d48268111190d076e32384412dee4a5a0d4c4c108e65eec9c6417986aa47fc8fb962f0d6a05e20bdd08320ad05e60aa816b88e613120acc2f3098503a637592d9039a198ca4f821d0dcd022e0498a928037022c78d81230116) (ReplayFast.packedGroup 6 0x38aa0c9c3532d2905e61aa8afd07c20d54b8e93ad05020dd44e3962f0d6a51b46b581ab056a1c9494e831123ee0e1425f8b1b024e05e44e382b507f603c437c86fd090a54f44d98919032618b45098b6f1716291c5a28b791702193410386e28c5b3ddc813896d2c0512fe097814302762c74b228b97080a44b21f0c3552e3a4a7425f870b148647dc56d8b4116d635ac9d686d107c218b45be871d13d912feb8e91f7097e1c9451d8a350eae13f451e44bf897e1c2e1ad8280897f4a74b8e8bf12c5e1ad49d68d6b062247dc57a870b153e05e626f817920da12fa385c70b16ca0f8456a876d0c921b4494a88cb0f0e21b433984010e4e2dc48f489e68e4f274c55a871d8ae24792385c6492f9e13f444c91df30964a5428b8ae88dcf111c01d46e38c3615c438883e12d5e5f3a350c35523ed19ee22086cd0a2e521a306c5dd0c19194e235851b1d3106fe0df8f208c8f0ebc23f461995ca145c57045e98a2214745c845df83de3da22ecca9f1689170e29a92d68b7306349228c3f2d49163607793f48b171d24392455b9b565f3a2a8ce37099262da2a3c25d036d14de1b692ee8a630f5c1ed91b28a57175c36d89028a53195cc2b452386963a2a283c3a7004d0e9609288b48037006c1d24505803616320e3c01b038d13c600d8d548233006c08c44ed80364bd226ac01b09a913a600d92e08993006ca5344c580362ac208ac01b0229130600d8eb6812b006c04a44bb80364d7a253c01b1e99127e00d8f6a893b006c278449780363c62248c01b17ed0fee00d83fa891b006c98542178036085a245c01b1d490a1600d828488f7006c750447980362cba236c01b1549115e00d96bc88a3006c42b444980361e5a008c01b0021110e00d89fe82ef006c0bb443b8036363221cc01b25bd10d600d8dca8867006c63f442d803631ea212c01b2bb9100e00d948287e7006cb4043cb8036266a1ddc01b115d0c7600d831c876b006ca5543af80365d821d0c01b2e110e2e00d8e3e86cf006cb4c436580365a8a1abc01b26310cde00d96788647006c962407f803601fa188c01b27490c1e00d847a85ab006c9a442bd80361c2a15dc01b1109093e00d92ec844b006c8ec41a7803624b20d2c01b2599049600d92808203006c94d40278036009a032c01b00c901867a88f012071017e02f91970a9e464202fc545231d00fe7ab854f1f6100ee32487f0805f03cc07d8fb4803f3dbc877849321f1007630d97e68037007c017801d0036115c4a489770a025bec4ad401d805e007c00e803b00be0ca44bb89710c3a1924127890d1a36501401f892312aa1bac26e838a80bf359400f84e3005e007401d801b086e01844bb893912e2255430e8649049e1b3c486803f02024dfc8f386b505920d6c193926f0e0e52e4465403f8d9e4e5c34c835b0a165352017c02f003d00e6245848c803b017c00e82d512ed007600e850b007603fc9d6890d11ba00e40858938807300fc161834b04120cdc19c88fb25ba233c96992e912d6475c491401d80be25840d38977007603fc00e803900c24eb448688dd034a60dc4ad84fd0a2225248fb8fcf06920d5409289671272065419b8e7917563bda0d3c4ff0a06256ca23894880bf03fc01d801b005e25dc0d3832312aa08944ad85011292115c02f8970844b0eec0d3cd65005e25dc285801b0ab2156c2a981a712e2187401d8649121a1b1c4aa86cf0d32042c68d41a78076006c21b803f00c2115c6c28b1f129e25244aa896b07be1b3c43c85bf1206605c384405f8bb60f8c4a7402f805e006a01dc97d00761d443a7805e82030d4446e405f80be119400d403b803e25f43a9803a807b437c1739142805f017cc15968508c5007e16a89770036017cc15846480370404017801d034e0af44bb801b003e25241d484ed1f9d007e01f80390a02256c4a785291535006e48689672686006c01f801f0072253c54d803d12920eac1b3403d80be00f4030809b273e510ca2f83c33046553415d401b8072006c01f822511b90af601c801b007e0d5c967890d268623744b38225832a42cc85c8429129d069e080802f12e2069c11292cf12ed08964b0824f09fe08944ad424f8d8e2432112c101005e093c4b8861d12c225f4324870f0072006c02f803f007a018418882bd11ba004cb09828b129e170c1ad85171c3e46d49508e63085a232c1128888834f25841838977034e13fc4ad8311a762140c4a441a792ce007403081a6860f259c00e806106ae069e0d3890d11ba06542e190b8849f253c080802f0076093c01f803900360d944b88039007e2a6c183831112c2110401f91b50072006c02f80610a6e0df403982bb00264ca48e3403b92e200ec0399210807700fc01d852b2cc90e161aa8bf0849f093c1ad8c8f05a9093e4bb835b0db230aa017c94f049e00bc08083a1070a1c844bb43a1807e0404017803900360d94188826711f50c1e01c801b007e00ec183424f805e04041274307b0623ea2127c3a126660c4401c801b007e0d941338a9b049e05d4bc7810b11f6197c1c2868f0b7e24e44be835f12aa248c925830712d5093e29c88fb021a093caed43a1807200fc54d852d007200fc54d85332c7225821b2d1950852463219ac57119cd00be080803f007200bc2858a9b2c7e265c19a898f0a2214541b243358a1658fc4cb8d6f1316)))) (q (q (ReplayFast.packedGroup 6 0x33741848dc9027a054c0aa8cff18fa36d42a797051f6d0c260008dc3090a371c1eb81ff1af203b40258543061204ec09c8db518fa0994b33878b24b61f242694309861236fc0008dc3090a371c2a181ff19fe370c1eb8d79018e012c0b787ab24b61e4626c878589124e3a184c0011b8612146e3854307ae012c2ba966d091e238a000c001090a371a000c791061200020c7c5750ae60f340c743098052310c051c0d500c900060008dcf07b607fc6bc81eb0f220c2467f80c30fe236fc1c494491b9201940678c7d00622eb2000c30919fe07fc6bc80ed1832028c0008d57030a36fc3dd87f103d2078c6cd8d2f0b5a1e1407847bb80561eec6c48d2e8fe300dc06180ed009615d42b9876510360ee43e4c48901e11eee01580291a5e573462141858712169ca3081848003077400040a383fe35e41848cff018603b40258c1900b60f346df83892892169ca308dc90a8a06146ab80a30f750616af585af030a4d8c30b47bb8aee15cc3dd479183fe35e41848cff0186012c2bb857300c607643c88dcf1cea355c00083cd1b7e0e24a248dc90a8a05bc3d387bf0f7706dc13082631b6a054463e479183b2030c02583db0002355c0f98d9b0f1f201440f95948003030c02585770ae6000463e815302a237246da854504c206dc051d71102dd000601a85770ae6098c0db87bf0f861d943c5800101450c2697f80d9026233740ec81ff1af215dc2b9813b027236d463e80b904ca55b43c587c3103e06dc6ab81f31cea366c4028dce83ff15dc2b981ff01b605846cd878f19fe4bfc03f977f03b2373c6ab83091b8e201443f87bf03720b8c09d8db4861303b418480f08f1f03b407881ff0612371c2a5878e861310e403f81d903ee373c1848d2e82c307f40b0478f83fe1a7e24480db00960cdc03f80651b36373c0ec81f71a5e0c246e3830387b61a7c40242f7900a59d4b2e41ff860607fc17b848919fe370c6e3854f0acb0f5c062882485ef03b407841ff860633fc17b8d9b1b8603b42b28dcf03fe235c0328c7d01a6310c0788575091212ac2578dc91b7e56643c895de8acb031407681ed0f1e34bc0fb806501a6310c01485648f1f07b4076802b0acb1fc4078430385ee366c07683031b8e10d415e87f51b9e252c0fb8d2f01e20c2601585730ae21e3c3f8805310450c0e06b82f71b36370c02583d72efe01946ab81d903fe07dc01a8dcf1a5e2014015888700ba02ec3dd42f783fa31ac6e1804b01ae03340698cff18fa310c1818dc707ae0bdc2b2430380d2012c2ba85731b7a37240a484ab19ba25e417fd38f1b7d0bde02d80d719fe02cc6e1854f01da06ee6e880f082c3036c63540ed82c236ec07682ff05e630644c0416181da0bdc6da83031aae05846e382e10aee15d42b9857107a60c240f081dd1b9e35e41ce88170f8e06ec13388d718f903b60b08dc71b360b842bb85730606355c0ef81b90f92221c4028dcf0f7e1e9c3e08803104233fc08d812719ba310c01480ed03fe07ec6bc8db71a5d03b617085770ae60c0c6ab81df03721f1c01a81611b8e019497f80b301da370a410c04b0a96091c0b88d79016620560ff806486130b842bb85730606355c0dc87c1102205846e385750ae20f4c1ce430382c2371c60c85750ae615c417d83030612366c4c08dbb07a60e7440b880f1022217c40d87a9100a373c36184731b4a36fc1dc848f1b9204f40a98cff18fa02dc42e48058ae615c40f683db0b991fde6cd86ff1b9d1fd60f882bc8fe312bc6df803700961e3c1e795fe8fab03140618dc31af21e6e0f884388f1f15d42b98489095e36fc1cfc3cf077105861708c190aee15d42b9857102c21e3c67f879b024e12146ab8c431b7606e420587c110220e7a0b0c1611b3630640ef879b1aad1e3e170804b183215dc2ba85730ae212146dd879b1aae06e43e087bf10221e9c1ce805502cd058660c8160809730640258cff01f603e40798dc71b3632bc0b0804b19fe03cc65780fb1b8e01642ba85730ae203c4a788489090a36fc13f8dba8097046c3c7805100b215d466e804b1b3603f407a8dc7195e04f40788dc9027212242578c7d1b7e01c621780708097012c66e47bb827231f23cec5730ae21732025c78f00a2012c02185770aea049c621806b0f3a32bc07b80df1b8e1d7c3bd95a9090a36ea3cec127188604ec09c8db518fa4df49828d791a5e08ac5db478f80a2015c2bb857305c21e3c6e380f701fa32bc6cd811b05e60bec17f8cdd1aae06e43e088031832049c621806b2b5226046dd478f8f1e32bc07a8d9b05c21e746ab81f307e51e76025804300ae15dc2ba857303721f043e1878b0f3a31f40998cdd01be1d8403587b9824e310a3cec79d00da1e9608d8cdc8f3b014402580430aee15d4acb87611b6a037c09a8cdc8f1f0b8402880570aee15cc098813b027233746da8c7d00da1e746ab81b90f1e565a3cecc190f370c0c18483188f2f5324622477d8c92192c5aa474d8752357a3a5d38d0b52411239ec5332989163615a983303e255321dec74929b6416c6a142958cc607348eb858d052a0ef405783ae8e7749b47e6872c8e6f530407d80f309411c9e36e98c48e3b01ac0608dd68e1707f4921462d85d20f9444c44bf81365ef492283e685b7042c16d43e785520844bb943e58e220f8c617438587ca0f9c3af43118416) (q (ReplayFast.packedGroup 6 0x12146cf42b7856e121468342b7879e00dc01481d9017a03e402e88870f3901de0308485189501862748309091e01846208c5518960e7462780fd100a0f6c433884b0a961e42030c12900ee018406d82b70a760edc3469455077207b40f38d2a87730f6c2b985710b9a207c3d582f719f602f442e43b78ad237fc3de8e12856f01dc38483db00521a3415b80fd076e151c05e80b51a4a31a21dbc031006a036c692977f18e10ade06d868d28aa33ec695924d1a4a0e6c0f383f50246014c2278cda80ef018406d8df31b52381c1c481ed2efe51246b48e25025234441cd8541024633ac71680bd0d1a0ee2030c129005201847038da31972342c1ed8f01006602f41db406180520adc6838c9b1a2233ec0308389006620142a3887f016a01c46348ccf077e16a403b827704890ade06d839b0a420adc6f98cbf082214ec232441180660e2460f80bd073600a43428c89077e23a424484170822356c13980770abd1a1605e806902d21ea4401808707ea611a15bc0bd0052036c1ed86850712152c34f8cab00661afc63c8069119a05a4a60825d0f52076440187e1056d1afe60b8389077e23a424484170822356c139807719b51a7eaf483028d0b367c65a80330a8d14863468685017a0e6c0b485210f4e1eac038881f197e201465546858a9638b22afccdb19d6151e1ed83b68a430e6c0b487ab103e048c66d880519d5123e18484e918b637ec6d78e0f0a4204a4247454382d21e9c038812319d901c601980290aee15d4038448f9c5234642a5848f01fa036c2bb85732efe01946b681f7024633b40b497032a721e9c1fa82230f7e5f4c0db825d2c2e0ad21dcc5770ae605a4a9c87a704461efc2a382b4861313a406d830918b638a46d7802901fa123c1dc8521817a04a468c448f83ca077c6a398191ad90ee61e680370aee15cc3b8818f05fe1f1c2448cc701e25dfc17081b91ad90c2627480db0aee15d42b983cf0612123c6208c5503da201443f881b0f7e0ee40758489185203c4bbf82e1037230e2247c39b079e00dc06d8029017a123c1db852103c2079c6a998191a55148601b83cf076e15dc0c782ff091232ac078977f05c256146a9448f817a0f3c01b80db1b5238b434694551a82413429d9326873703e407d8da886130c241ce8029091e0e6c07e84d3825233ea247c39b079e00dc0948cfb076f07b4a8c880486130c241cec12918610c2605a8309073704a46884309879e15d42b9812919f631a4402887f10360ee4075848f1936054c68a42ff8066124c0c742bd8a96091a13fc263036d07fe0fb82bc823f04b400040ed9a063582029c035006231e49138c70809b206c1dc8d0a801f078c0cc4001801e36ec242800080971e9c77a40019b8e03b4025804d1886000467f854b017a013e0b487ab0093496c2684001809a310c3d280ed0092000465780330aee15d406f806b2dfd01360768001195e048466e804d024e33fa026c54b1ab601544884049801e36ec0008caf0052013402780491886049c67f84851b8e152c0298e4881db003c6dd800100a632ba075c5750ae6124c1dc40538912124c17f400f8aea15c4029800f1b9e0f541ce400f80a615d42b8839d0aee15c402d805507a20f246e18dbf00fe35e40078cff03fe03643e095b9243a34bc0cc822b0f71003e025800f18fa033c08f87bf0f4e05bc6ea853b1075003e03f8d79000232bc07584251cea366c0078d5681d715dc2b980d5188603ac6ab826318a606da075c0d518860004657804b0b5e51741e28025091257ac82c82e104ba2aac0754053902e203c3e38dd300a6016c1e883d50792370c6e78dbf01da35e408f80cf01aa31f46218c1304ba098c6ab945d004a416208fc001195e15dc2b984251cea366cc488d5681db014c1ea8dcf07a201fc6e1405381da33fc4078793000232bc02980c3018a1f541848d791b86355c66e84e9023e366a029c02d101609fc6e38001195e00cc025805d00a60e6c6bc4053800232bc019804b101600b402e81d90872370c0298d7318f9014e409877f101e206c01683b71b7e014c069868518850ede2ba857308520eda1cdc1e903d61fda184c0bd0242310a13fc0ed19fe2044423804b0a964c92029c80b102e00046578033009615cc2b8922103b2017405d80c718fa35e446b80531b9d07fe0008caf0ae60f441ea83c91b86373c6df80d91cea1324adc8d571b36393c69740ed901e00b40008caf006615dc2ba81270236310c66e807180d6037c3af4001809615d42b880ed000236ec13f8dc901e212240388dbf29e2371c1e9839d1022211c29e84d280e307fc076813918fa03c4244827f1b9204c466e80011b7615d41e48071016a1ee213fc13d03ff00046dd80ed0aea15cc2b880f1091207fc6e484ab0972371c6df83d304fd07fe0ff854119fd07fe07680f119fe07fc06180c51af21a7c6e141ff81da03c424480011b7607fc6e383d3104a33fa0ffc0ed01e233fc0008dbb0aea15cc2b88489095612bc6e48dbf07921afc40e880d10221e2c42d839b07ea07fc66e830918fa14846df84271b8659042af8dd4861302dc83b41ff800236ec1e485730d7e203467f804b028a2f5c63e400183fe35e40008dc3018e012c2428309026205140a3814919fe31f46da8dc9205a0994b829666861312146e381ff1af200046e180c70096) (ReplayFast.packedGroup 6 0xa401985770aea01ac03880df0f4e1d943b081690f2a133473740eb81c60c2203ec0db0d16112a02ad7c70006013405e807f1cea021c06780eb00aa34d463686810761015605e802901ea00cc07183170aee15c411581990f6648743c980710f521f6c3b7829d02de01f40768c1b00a905be0b78265090a32220b7c12319c103b601980f5243a1dbc3d487b30f260bfc03e8de081d735f417291e302dd021e0f281e91a4d015602a8ce080fb03d40768934809b0184001812919e65f1c67781e5009901561c485a7030a518403e9203061d0136be38cef0aee15c403f8cf7045606643d9807102e1000e0308c3903ea000c61880d900c9000e026816500c230e4be38c3503ca00ac60480f504f630f406d868b0896311c172800300aa02dc61285910492021c4da87b3189e206c075427b981203d406182ff0006313c1708184800715d42b981bb189e0f3417f8493000657c20ddc38928b9063e8238cd282e3048c0948cce80c301843df81df01ea1fbc173832082df048c66c40ed899a05ba043c68b01b615dc2b88223047609040cc8c3519de303c01480bd05fe34ec1c484630b4e2f7202ccc4b00b201fc6bf406183be018202cc059010d01862bb8573312101660c780591b3e22ec3d387a90f7e200c02c8d9f03d202fc2bb857324fa554469b822303f653940328d61019e06dc1318c8080b3048c21284c90402338c03f80b3019e341c6bf8c8100b232d4b3980611ba63edc9218ddc80c330743d3877b10ba49f4aa88df31a6e088c9ca831880b303cc03888368093000408f85770aea01840248c4b1afe00a405f80591be604a468380ed0246338c0358171196a00cc07982b682e3338c60e8573134a37dcada84810a82139c4df84b129e203c436184dd0af616ec5f440ed9bf635fc0948d071b3e05c465a80ed031f048c67140ed81f207ac05f80290aee15cc45d87a70f521eac3df8803282a49f4aa88ded1a6e088ca7894e501d905c66bf81291a0e367c07c80bf0246338c038894280b30164043c1291a0d01666fd83db03d6312c2b9857101f6048c67185cd1bf607ac05f80291102221c401805d24fa00d469b86431ac10126000811f00c2012402c8c3d0252316c0f58c3101f6030c2a582f680b3047c026c48518a90126000811f00c205c413d8049009a12146d4404d824604a424184851a22307c7148d8b19d626fc0f580f1009a14ec2a08e2502a605546448de3064e3904507404d83d615cc2b8804d00b24c146a085cd24fa014e4018880809b07ac05e8c1f005205a4a9c87ab044608aca0a8d411c0e07e49ca891a8093132c0948053090601346108d8f1a320ee44df80fb048e03c43d584890091013624183db009a305467b89bf017a152c0dd404d87b6120c2b9857103d6021c07d8c0d137e03c4244804d0b9a59d4268404d81f60f6c2ba85730ae214f42e68d1510fe1ef4026408783d602fc2418029010e152c60689bf0a7a03c468a84890f7a054c6858f3d031d021e0f580bf07b6120c0148087181a26fc07884890eea00dc01a8d0b19e615ec48d408783d602fc17b4053899604a46ba8daf19f60f6c0f5839b00a601940678c79133a1eb4247405399f602fc0f584cb0736152c1ed80290ae615c403183b70b9619a424787a90f56200c3c0800700a6021c1fa88e8891f33ec2a584cb0736091a17bc3db0ae615c41db85cc84f70bdc09480290246148405f827b198e326c64c83db03d603ec2a595392982088c1158035193e5394651427b817e00a401980f7091e333c676854b04f5123e07b8033017e00a42bb857500d601c406f87a70ec221742478d188a4333dc66c8ca7017a217403887a6891f0f6c0f5876e85ef04a424280290aee15d46c58cbf1a2202fc01980f3024633ac03582b780e2037c3b187a70ef61e8c0b487df198905c6000811f00c205c417b848f099604a40148cf7017e326c01982b685ef000405e848f01fa152c17b8543198d123e22783098246121405e8cbf19d6012e038804a82e305c4184844f825212146884309861200a407e81230252333c68c8cf7100a02fc4408547100600c4aa88c690456033c67781ef00c90c0e01b83cd187505c607c80bd061200a40918485060607a40b883b90a96150471287bd1c0e00dc62643b98a9638a20b8c0f9017a05c43d487ab1006207c227880519da49f4a9c83b91a8d113e675927d2a7235041dcc22329c90c0e07c80bd0052362c6c785470a9600dc18187851b050c261848d4f1ada02fc0948cf3077210462428d68877303e43c743b78f5e05c2184c317218200a401a8123025212141848cf7017e0ada184c035005215dc2b980bd01f20ee42a3830902a2378c17183b6877303e42bb85731c52363c2a581710f4e1efc0dc81b705c6098c6f4815119190c2607c8035062e00a42af854700d6362c6448263157d0ade68c8d1101fa151a03bc5770ae6362c6a08c8904561f72030c06100ee12146fd407780c204a421c81f701b65dfc274807700520adc1dc8d0b19f6341c6798cef02463d246678c9b00d60c221dcc07700c210e40fb81d901b65dfc2748573017a12146cf8ded1a6e35841dc8cb51c9e1efc3d38e351bee12a42a99654877303e42bb857329e20b841dbc1b90f7e250a184c0350aee15d42b98e4f01be1d9a15bc07700c204a421c84e9056e))) (q (ReplayFast.packedGroup 6 0x1f60309183026203c409c95b71e3612148b681271d4e594c2178f8d1a3e45ca03bc061230610bca78917280c304f4824807700c2152c8bf406182a60184075917280c3021c6ed807d228601848898f8300ee4124216854d22f501f607894e9137d01de6ed8077134a4124043807702923f8c0aa916500fa45fc07d81690f4e374c0a98f1b00da565ca3b90de80ef054c064917300ee45fc824914301f2021c03e8f1b02aa03c40a4916505c23f8c0b482a30f56097413387f321be5a24095918480ef41248a180f9019245cc043807d029201dc7f181690f4e1eac6e981530b663c6c03682a304ba53c41e28155253a31648b28f812b2e154c86f917b0b5e546c8c240c9819203ae0a48fe31bb605540a991651e3626940369049228603e45028abf19fa10a4133911322f61e6c86f40c9810e412403e917f01f60554078814902a645941708fe302d23c6c3d387ab0546374c3f9826504ce564c88990df22f60bec03f91432d12461202ad14303ca015485240898efe204c00c4087a09201f424484ab22fe12e48b983cd0a96209203ec0b702a63c6a030cf1b209203e40a48fe300da018203bc02d00e312148b6406182aa33f48b2402b81ea01948a181f90055016603780c901620164810863511d10166810821100b2094c03094ff11d101860fd96d680b34084aa182a911d1015e23c954280ab450c6ed81df03d207b486f911304724612026d38f22e5012e05a81411e3500ae85281f321be08048c282bb002600ac0ec811b024e3f8c7538c37017e35ec3bf87b72ae645b40258f93090a32748bf404b8276459413083f702723c6a024c3cd07a645cc1c4916c80630bf42d6401987060f241cc400f82ee5912001c11f0002012402c8003003201fc0078d75182a59cc4c082f329f9003e00c804b1882134c0078c79019e01940fd8d2b0062021a007c04d017e15dc2b98069010a1dfc3db87c3001e34acbe380611aa5003e2bb8571001d0136111822b22a634aa025c123084a132410080b3019e12140259243009a33846168c6719d601a407d8cfc809b015402b81e303ba01340b387a71ba63edc63697c718e101361009243009a357202ac485090659cc02a857b279e1bec6114055a9fa15dc17089bf181630240da8c10809b0beca7e404b8df6347200cc5770aea15c402680330032012c02a8123084a132466780cf186201ac03880df18d200a43b187b30f16594467997c719de078c8234055809615dc2b98571188233ec06c8e7500ca354c0ec81fb1a5608ac0cc87b30f7e01c40db8cdb04c604cc63c404b80ee132403f8cf680330134025807d0032048c03f8cd91a4e0154111915280fb30f42748c40803300ac01985770aea01dc091842500fe336403580df00321e6406882e1206d01de03f8d74809715dc2b880c3009600ac0f18077045600c40cc87b70efe01f4043c12319b501f60918425019e01f203bc0330aee15d46208123084a30b406780df184a01b43b087890f2a59440688c3905c2574a025c04b1812310461a966303061bd44c0404b8186048c03b82230096454c66940778246015466d8cd300ee10942c996630f82033c012880318ce0eac1fa808880ef15dc2b98cdb19a61094be380cf19ae319c030c1dd04fd0156038877b2aa501366558c29024610942648c9900fe033c64d8ca718c600c464f97c722a6328c11190c8806315dc2b881e30456399493e400380b2000c018807f009a04a467b404d8aee15c40f4839d0252113c0b880fd00aa013411581990f0635ea02ac5770ae607ec2c996632f8e454c032802519e6088c06783ab006a111463483f50b5501360948cee806303e40268c2900fe30f40f480c3010e015461c97c71cea30d4067802b184a00c403b8dd300c21eac35d8123090a30b462a8fb71c060f34623825d189e0c1455c406180fe30f407c8060810f1efc03bc7a700c3121415e8c5480ab07a42bb8573037206dc1718263188e0544612404d81f215dc2b980bd009a0154030807f00ee353c0ef854b02d21e9c3d587bf24b606e417080f10912134203bc0f90a96091c3d387a90f7e200c90e80770246335ca9c927d198a088c69183f51c9901de0f485770ae615c40dc81b705c6098c04393d903320fd403b8d892b35021e111822b22a601de69a815118d901860268ca300fe329c0ef84cb005203e42bb85730a96091c18187a719721efc1c481b9036e0b8c1318cb318c60efc0ab81a880ab0134be3805500c201dc03f8ca680ef5f1c64f80550aee15c411581990f6e1dfcaa981231931018605e802901f215dc2b8807f1cea033c030812300ee08ac0cc87b70efe554c03eccc918cd01de63a80310a9653041e681bb1b05018673a80cf00fe5f1c6938c6d00d2303c05e802901f222ec67e87ab1a6a2ecc18281851a75015603f8086809b01340ec81df01d65f1c21c8086809b013420897c7090a02f42bb85711a8201fc73a8d8b019e08ac644819900d23412026c5770ae6121465f807f1b16048c675806b009a07ec8a980650446033c3ee8c88809b362c03b8d4102a208ac1e38de2800701640308003009a0154075807d082103ae0f281e91a46353c120915280fb03d4076812319ad015602c8003009a0154075854b01ea5f1c03e808701d603b405e81690f52487409185770ae2063c66c40ed817a) (q (ReplayFast.packedGroup 6 0x3402b804f1f2603cc018917f095245cc2a68401070601c200cc01709124124006805700c2013c7c980f300660354024916d005a006403281d90eca1e4c0908f66809301840248dc080330f4c1e4917f095245ca00bc061001a412400b917f090a45b402c854d22f6035400c83d507924614a4091728033005c8bf8061209201642a6917b01aa01940ec848522da00b40068057009e3e4c079803300ba202c02d83f500320e648b983812b41016e82480590a9a45ec03080492a09016600b917f090a45b4824805700c2013c7c980f302d204843d487ad1fc6204441c805903b2016c03491732876028c8bd406980b607640278f9301e64884b6b80d301aa3c6c009917b0546100414d845480b341240278f9301e6015c0b487a70f2601840908fe301a2005c8bf848522da00b4019959d2982015602c9172802f412402b8061009200c48b6854b00aa005c1eb8dc122f5005e0278f93002e392202ac03122da018402a8077230a109406a806880ef07ac0f381e100ee444a034c03122da01540ec8061084a1f4c069801303c642940908a9501ba48d2018d04900ae01841ca80312226034c034807d228610948c281e703c2429432190de80fb01840f281df00ef429486f824329c900c682480c300d207a4018914280d341242a5804f1f26412407980332ade57ea018c0611bb607ac0f181dd230a429486f803102fe15eca7286c301220402030d0491d4e02f4006850b009e3e4c079806122fe152c09781690f5205344018f1b2c1e01a2030c00d090a45b4753840b025e412405e804f1f2603cc0a689471e350126006804f1f264124079853b00ae01247538061090a154c8b695cb22f5018682480570a76142c0278f9301e645fc2b6843700d205347f18d5b2e061224249840b00c245ca034c04f1f2641240798dd900023c6c466806902d21e9c3d48dd310060294b06808507be196420682070ef24b9421883cd09262092024d04900ae14ec0278f9301e601248bd856d090a13748b6840100e20e041c18ba480e30f441cc88112b7d012682480570a76013c7c980491ab601c2024c00d0aa645fc0278f930912124c8b9938f22da0f4c82480570a76013c7c980f32481005e249804c801b41248c18541002e12148b68725090200348c19049009e3e4c02484890932126c24a917300ae013c7c980f302d21e9c3d48793100601dc0908ea72b6256a402c829280ef1ea442987a70f3e460c0008fe309ea139c6c08aad17da04142048fc0809341240278f9300ae356c024807182423f8a024c04f1f2641240798ea71c6a102c73b400da092015c0278f93230603cc0b487a70f521e4c4018049091212648b980712b0203947f1800d02423a9cad4806080e3005c02484892306013c7c9849922e601c482480f300ae05a43d4803300b253040ec9221090a45b42b595b101aa3a9a038c02d00c1016602c918507aa01869c7916c80b30b840278f930dfe12dc01e4049809e3e4c82480f300ae05a43d488030f4e1e4c00b8d5b2a5a3f8c00681211d4e56a403840178ad2013c7e4917f2092460c0278f9301e6159400b917b191639bc0068fe302423a9c71a80bd0f5239dc412880307ea102c1ed8049010a45b48c2959b08ce30da027c06100fa013c02c836907f6016403e807680b3013c02c80f080df403c5aa40598dbe376c02c82f30631016636f82e100fa41248a180f90636444c03e904900c2460c21687cf08a245ec78d8ea700d236f202bc0c500b245ea027c05722da01bc8bd8061230601f482484df22fe151407d80c5009e1224200825a80df137c8bf807d209203ec244808700c2460c2a2805722da0f4c26c925b0f5601bcb208e6b1e3501be0378061230601f482484df22fe151407d848900ae45b41e984d9108e214c1fa81211b023f8a037c061230601f482484df22fe151407d848900ae45b41e984d9108e56c4753405781da45cc25e8061230601f482484df22fe15140438489009e376c02b83f500de45ec20c83a913021c140b09503042e03aa037c0fb018a096a02bc0ed22e60e2425a807d2092137c8bf80fb00c2460c2a28489009e376cbe9891b016e45ec06283d704b6136442280a701fa01bc81083cb004e18ec1668057031103f62038ea6816f03b48b9838900fa412426f917f01f601848c18545010e590478d80a70f4e39aa053c061010e460c03e904909be45fc2a280ef1e3602dc0769173097a12240278dd310b2503c05385251fc609743958147022a28ba07ac3ad0f6903b626f8061075a48ec6ed888e810f01f403097b880ef01842b4404f80c2460c043804f01ea03b407784af00ee45cc78d842702a205148bd916504fa3f8cada964109ce129c5778b2906be2fba076c06106d203b207ac04f00c2460c26e83692df61612027c07d00c2013c07795b70ad203b6a268f8c809f01f4824917f01f6021c07884890aca45ec02780599bb6030c05e80b722263a9c78d80592a86104c20d827281d730dc4f3408780fa41240308541230501f60988fe300c2460c273807d22fe14f4043810702ea03bc09d8aef22ca09f45f7835f06c62ca4b6d8a5e8193049c7534087827604e478d813100fa45fc030918306d203c494e91650a7a05d409381731d4e3e04c4a825d22f659345d5407d82ea04c403e8061027609f40838c492305) (ReplayFast.packedGroup 6 0x590a0dbc1092dd106d677e903e81fb4e7c04d841f07da0fa407e41a98c1624bcab88254826719343258a1e80db04cc036419b8cca499a0ccd3bb0315063e36d85ba831307c4504418582460fea0bfce5b11964b4a0bcc34b00025f0a0bbc6072f4105c61f8802682df47c44f44159a73e026c1e14149948e052451686d124da195451b41498292056428b8a3682b328f40a481591472147c51b4159829203bc51b851d22ea28ea0a4d2a1146d04ee4fb86df0dda1c1a09bc6750cfa185a099cf851e06098478541318e9e3b3208fc11d023e2d4c095c4ff1691047e08f8b5709fe2d8208fc11f171a13fc5b7411fae16047c51d84ff1489047e7c78b8509fe2da208ecad516f228f45b98b4b1f1e2d6208bc539211a4cca08ac4030d2d016602c91d704320874b644107994a2d92082c10b02f1040e23d96ac81fb0ebc4c040fb8db64f4a017c44b04ea5fac137949b005d03ce2c185d081d71d644a8986081cb1b040ac40d3801e034cb6c809b275a05d42f140d3823a003e00780d301ca158c76340e5842a0be4a5e8251260a0392069c0d3042a5dc49d682f9297a0944982875d01cb042c1a28b171eb9003e10a94bd04a20394a81833f068a04d410a94bd04a20394a818345067e003c06981470ace2c741fd40e58216094410a946d068a201c0fd9718801f003c07282152e3203aa072c2f901c9003e10a97710336117c128821503365dc4a5e800f0ad203b436080ea81db07ec38d82d6801f07ec00740eb82160d12069c7eb06ea034a072cd13064d037636184810e0d034ebaa93a880bf017c828904f20a501c60388bbd0a1a2ed2038c5130a1e2f4a017c63504b1008e3ad8023005e608a011c02301ba117419b402f81ba0aec011c17501ba14ac94284e330561d6c9598d6f0a7615b42b4845d078a0b54072842500ca124491393d5316e2ec41d58023005e197c069402f81e20c4c0ec93050cd202c4075812d0246045c017807101e602148948f271f4e3afc07690ec81e73b2c89a8f331f6643dc076c2631199021607d931080e341d4833831f1ea900be08b802f01da01c4722831f1cd901c608b80ed010a3b7c03840859e860c7c8144071822e01c41158c83063e4002038c3cf053e0214038877f063e207c77985ce81db39a47fe90251dd6404476f822b04c60a7a017c313005e03b41ed80fb298103b675d8fa3215e44944fa8fe8805f0f3c01794c081d70764a889615022e04bc085941706d60dfc8b1903d22b6457c07d855c81cb18bcabd806481bb1d6c97b85e106ae03943ad80dd304503963ad92f70d16608c06b840281bb05dc2f08de481ab484ca8b8f89163d034e1478157256103461b5903081930ea431c92ab28a6108a062c6271da9030ea7280888183226433840bb87d612ea05bc6d90e0102d61ac94170019029e1d68c32814b19541d98c32814715242fa4089877e16f2043c271056901f65888e9d171501de83791ad079246ea038ce831e8501b6871911704c63c72034c5810b710186389939280bb0ca45ec405b8136085a016c375005901661bb829480af0894456405587d25252028c3cd0a61013e10981be809b094443a404b84a239ea024c21311d500f617e85608063033c4de402d8e8a04dc9fe402b8d6a10d438140198cd223a200bc6af0d72130a006c00d0032013c7c980df005a00ac00b916c805700c40278f93090a45fcac4804c802f00340938ea700d600a4016804f1f26037c00b917b01b200c4019840b007a1dfc3bd879f0206139c8c1804922fe0194025802b03b2377c07280550d75012600b917b001a049c753840b01b200c40278f93006603dcac483d322e6019402584ea807b013c7c995a900a202fc0729113002e45ec006804f1f2613a43fa803c805b00343ca88030f4200b48bf848522da049c753806b00ae56a2016c7950f4200b40248f1a80af013c7c980df00d6012c08184e7230501260278f9301be00340938ea700d6040c2738141230500b6006802d016a0322016c04f1f261e64006801722f60364016911300fe4614ac190a503ee0192016c04f1f2603dc3c6800d002e45ec06c965121be39d48c283db03d62674064401780ae3c6c05d802d1fc6013c7c980172306139c215823c802f015c78d80bb005a3f8c0368049009e3e4c242916d00b2005c75395a9285a258a02cc00d00ae3c6c27280592c02032202cc00d0092155c02b8f1b006210a429c9173028602a202bc00d0282013c7c9802d1fc6037c006918309ce049c38e8ea6809345fc1eb804f1f2603dc0168fe3086e41f400b8ea7080e0304af088490efd00c6006811b006245b4024917f07a6013c7c98fe300ae460ca9f804922fe015c29e918280af013c7c98fe301be0124018916d091200340938ea700d645fc0278f9319161e54401804b2b510126018916d001a012425491730236049c7f18ea700d6102c02580892b5101260068019230600c48b68489001a013c7c981271d4e102c03580df09ce562a018c485001a03240278031230645fc244800d1f26046c6e28fe28063005c753917f0912003400c804f1f26037c0358c8b0f321e34006814102863c6c8b280b51826565c13290df0fea444a016c11b0019006608d8fe2802f049c006d04900ae005c244801922f600348b6848522fe4da41eb8824801b00648bd80172092))))) (q (q (q (ReplayFast.packedGroup 6 0x81c14c86e3160647dc1a4856f07c62c120eed2a90c4e5d74086982b160e2c1458881dd08822c3c01d96a70449083e285820d04fa083c15b8ac9194a2b4a15bc2b705ae32943508b3885af1b443878b0316124ad4bae91f90eaa2c1c2348b11296660a215bc6d10582189c15b8b092eba0434c158b07162260a458c834911890ade9d68ca506aa042cb8e8ba316d64064373420f8a16083413e81b102fa0adc27e820e856f0b0495a86a123ee1d541a48b1104ff2c6494f420f96065a8451a41b189ca0414564417d8cae081c0ca86270ae21c3c16086d106c61cd446588c9119e1e1c41488890fda261c91793eb23d20e1c176847107aa0e644078385036205f2106c27b1619007600d826f0a1600f4161801d23ee0d242bf820d04b6083c272827f056e28fc56b80e916f50ade00e91f7041e139401e853909be1b74137801b041a09fc2858349256a096c10482c30afe1d5438785710d92189c15b82d701d22b6c567864905790b5e31386c90ae21c3c51b8655057b0f8c5278776856f08f456c42ad9472290c151d88f2f050a7656d8afb15a109fe28592b504121d54969988f16fa18840bf8b4c841f142c137801d23ee0d2410682090586006c10792d3118e1fec19c988f01fe4b1c5b3420f8a1609bc00e91f70692083412d82c30afe609401e8b6915a603a451d420d803a4eb413f93ad003a4ad43aa89ed003627a430d826f04fa08342e0867b13c10836272826f007a4eb400e92b50eaa27b4324801b13d2186c16191f70692142c2bf89cd11b2236c13e870f13d6079446588c9118e20c443687fb01d2275c3689251130e17dc107820d08de11c4235876113c220742208431073e5fa2074c0590a710076137801b04fa142c9d680e913d2277c00e982b13d900763128571275a111c14e89eb25a649cc00e429d8c921c3c9d686db03ca232c14e820b139a198c0b689e0853b4eb444483df13c10796c1492e90a52278c4eb8059139903a6161826f0036142c104834b01d22cf4c158b7d0c925ebc2bf8ad7147e0a745bd8059169a0794c438b5a853b1c3c2b992d311965b7c5a640e986960b0c137850b0d92065407494b5052b1f9416e42938d9a4eac99f92b681d3189c2b8834b04120ca4137870f0526176459f975d128a623c59c8b35168262cc07583e50caa15bc1ad8899158603a44ab4293832a1b241a5820905860a5432486570526065431387870fa24fac8f4935930b60e5c0f582a10fc6173a14ac6270ae20d2c10482c30e1e0a5444581950c4e1b2416e92150fd20ff46b84295832a15c43878869055a47a2149c7e905b909f628593ad007a279c5b8827b1616623c13e8b73128a0b645ba982716b109f601e93ad130a279a00dc03d00360a54bae829316162d94350827d16750a4e9d682950526006c14e8d6b161d0a76c1582952eba006c1378d6b05372c1458493ad13b62c4413e862116064c1c33d4295803618dc13793ad007a14e4652810d30562c2c58889db160e2c1431098290882232c01d886d05325fa451885bf24024e3c6608b0f284e0f74aed427d807a35ac27e8b0a803700f400d84e50a72006c13e84df007a4eb44f384fd19e2277a149c6dd0e2a1754149926b096612a40c18f631f5d09f6137834b04fa1b7431b850b275a1c5444784df271a0ea412d8295208a1d2cb248faf24d655eca378f62852b1b7425c80ef05262b6213ec34b0dba142c2ce85730c9e137c9c6874b075203bc12d92d3159e5dbc566401b84de4eb413e82952eba279459c8b4906961954bc6801b15a50a5613e803d06561762149c5d50b765394935427fb04a279213ec2c304de142c9d6803d305609f44f389e513da111cbae963113c627841a4989d0afe27ac4e686630b6d09f613782c3069609f41fa83290b02142c01e8b6b2eba2d7c5a88f73310662742bf85f300f909f628581e884eb60a49698b5c83d3082431b93ad04b615fc13a8ad3147607a45b4857325a6232c6fc8b4884eb0fd49d6803d2eba043455b95db0c120fc41f785b704ea2b3c568989d15b109d61d7899e84df142c9d689f104ea35acc158b1517161c4c104827d16de5d74086982516c62d54aed8b45111a1824137427d84ea00f45bc84e509fa2d141d4874d271a14e213ac27504f73294082427597024eb44f8982b17162c5413a8b6f048f0d2c10482c30e26189c3648571149e2d543be824684eb0d2c10482c30e26189c3648571021a1df4aed8a4f2f3109ce77189e884df16dc5c3425b86be5a0c8f68864849315cc3278828848f0f8c3bb40c3a3e65bcc0614243862a2c2211ec0ef0e9508e6375882c844b0a645184219874660d20efc3e3152d03ae32a81de807b25443ab87152d0a138c39287590e4217ec30086030c7e08942b68219024604b407581ad007a4f4c10b9816807b1bd4a7e84252702033cb4f8081004e0404978803d0b7903aeb42875709c608942b687590e0a1c2436d80eb08c508963ab81290e49030632583e50181086603f98e525ed085e031846283e30ad480c801283db1a9442784ee80771b3c28f803a83930914a5681c92d91022e057808a83d30164a8341e7a5e20efa0f2cb7b0dd22d320f1c51d02fd0786bae8b0683bf08241f1870f29465d6c96e88c730f90776c24956b2755076633293b918ad06fe01383a729be01920ddc027060e) (q (ReplayFast.packedGroup 6 0xfea047c74f0432084c063865f01b21bec7ac965f0c1a06b40c586c1011e052c0ab84fa8317574c0c542198426031c32f8719059e27dc23e8219004e185c34180af25f20a3c58f8964818f006c109811101b21d3c33487190de21bf437d837f06d645748b1915f07ae4df488480c703d6087416789f70d5611f40788f8b006603dc11289832cbe18341d58f63083a4562112c6690cb6410497c90d522b6167c4b4983a843b458c8ae9037004a008410e82250cb602c49dd83c11e2a43540da915b08522952112c9830c1a02741d581ad0095087631a930504a5084e81b80d90df63cfc0fe821d0426421a10ec1fd206e1c6416789f708fa13b4013821d0565036623a875b01b240dc112422980360c8c0884225a3f2118206cc6fd2eca0b5406c875b0e9e1bf41fd404d8a7210140264219872205c2106c01b16ed078600d8b6c809f0b2c02741d98fd602d2043c6090bf61c5c04380d703b1077e161870d1192231c45487690bcd077632f840309161a420dec6df080607920d8c01b263502d600d80b4833f006c5b0417f8cbe122c0de4107820e05fc74382291ce505fe117822d2111041e84f910904563a7a01ecb3713e6273c4fc89d91f1e27f200dc1df0036067c01e401b83ba05fc01e8669020e078400d8209150611cc10685110c921c5444782bf09fa29fc8fb81b10692048c09694b10afe29cc50e90350795041e083810b07c10836083801b150906c61f4821882ff00f400d8107150a05fc0cfc19f299606c20bfc01b150208941ad817f050229e20bfc01b150208949d689d10e561224104835f06c229cc50e820d00364eb44e88a810d9e1434244863d3082231c0bf862103bb60ac0ee417f80362a0432a83e30e224eb40bf91e1151615c4a838a88844b19541f1801b275a274436787110912092cbd584fd1516232c4638a9f0ff647dc1a48355274629e454486a9041261320fbd5af0d8507a60fb8ff883cb0b5438141dd80362a32083d75d00362a0c0ee803d0a2a079408680a3118a0d240ef825b020d079665281e1803629e20efc01b275a274201ec03d00362a1a0eed3e7033d06c600d803d3056117c1de8a8c833f006c5484107803629ca082cb05146e0d7456740eb972a2dba052d35129fa32ea051c99f059611b200ec2070fa20fe411a401b80360074051801b0db21d24615835b0e4a0d5400e82d3256a4eb401e845f077a27b455d8b1081471d2495a803d30565ed422f83bc803b00f49d689e700361d2436c982b0b164b3c6158b7506aa416c5b8835b0ffa2c2a00dc01b01460074a268b6e803b028c00d93ad003a51344f2401d8036513400d801d014602941a580eb30560b0c9d68b572a622dac36797af30522eec569988f14761b7c5b3837703d22a7c8f983a91f9e067c847830c81d760acbae820f16d65ebc56940a5807a51345b240a3803a006c9d6803d020e60ac05189e716ea0d2c32480a516e603ac5ac820f2f1a2b52075c03d275a279cc158b750c42082428d817f1695029601e93ad13ce60ac5ba80a516b21b3c28d8523147a198c2db82a316e1029601e93ad13ce60ac5ba86210696083cab080eb1695028ec158107003a006c9d68511014627b432480a513d6079446588c9106204143da83ad296e2782082d3ad13c6077c367846b04e5029608393ad3056028c4f68511003a006c36692d31196232443d80a513c611ac27e8ee313be27a49718fc513c10296c1593ad0f6a0eb408287730b8227a2051c1070a2260ac00e801b069606c40f08b8303ba60ac5af8b5107c6028c05241e1836200741a581070a2260ac161871300364eb40f08b5f0d9e11ac7458a430cc616dc5be85710d9206543d8829483c360ac0eec20f04b62b6a0d8c01d0696082408382c30e26006c31086492f5e07740f0820f03622b3c2b886c9057907860ef81e1041b13f42ec41e1858614441a5857f2f5e60ac95a820d053a0784156420d95ae28fc0f0d04b29ba1be47ea41df89fa4e8c54f41dd83ba00741a581072f5e1884288801b15b2083c13a88cb311e21b45bd84fd167e2d3cbf692e283bb041c00e851106965ebc3248621041260ac00d803d0ae60a4c0bf92d311960924be183dd03622a7c0648b4c836360ac107810515ad041ec1593ad13e200745c58107048e2e02083c03d16f2006c082803d17162de42728b632a6213f45a293a325c62d545c385bf0882077a082d631007a137c9c681290752117c29f40e985aa417a00ec01d04f62c5200ec03d003a03a45b88d6b161503a600e820d1ad6007400d80e9041a139427e8b0330564e8c14d8b0e81d303a4082944d161104169d68ca506aa4aa4085971d0d422e8c5b58ad30d62406459c86490da2156a00ed3ad003a03a40828107194a4aa44f282b715a5041e07493ad13b62c2415b81dd1591041600e80e90a2a04140f08b08820b00f46528c4881d300f40838b0a803b006c01e84e5189200f400e827b161500769d680e9003a0d246428ed6803b03a400e982b16220a4c587810503620b0413f4105820a232cc148b07041f03bc58e4105832a1e1c3e893eb195216fc8258a3081d31394082401d89ca4eb408289da80374eb400e801b04f6276a00dc26f0036007410792a901d260ac58840e984de006c00e820f255200f413e850b041a0774584870f0c920a4c58780e91462) (ReplayFast.packedGroup 6 0xbf610083f285630d3c4f641bf9a260be20c2c097012206fa08dc11b03090aae33482a3239509f699b89e884d71954a5d4269856226a2128d7a5092d09365108a2309fe09c2125c2691509091e79a854f1e5d03ce1ea80f2846728e49fd8ad0840736449c7939082ff1d44270817e83ff1b6c262870283e70ccc463834d0d4e4b6c8f74191839e07c415a831b0025014e28885150495007638782070c9a0a6431091f10d8e5a4445f939704661f443eb886d0d461b340c8823504d621c4339801d2c1a014c60241d18db24f42081c5d30205023e1a686c705860932031c06301b6074484040519dfe023c02891c483cb241410641d982160dbc7b8418182164fc20bfc175178905deb76827e822707cc140827d048e11ac27e882f1122044c21b8722827f0494211413d821a028a09acb1f0db6137c4af83be8207196c31797750b2e526cb7197a881d314b4bcf408781ae513a026c707005e1c02025c5dd01d100b620280732c7e01c2007c17302ea003a00ac65d020500468d08292801f049c242800f00221d3c9f38aa9061d004600786f90dfa1bbc0328127023604a400884850546165400a813d0282012c0ff87f508f6122c17e830b083e013417383230059013620f82f906460b9a025c4850b2a1204025804d04a20be41918116809b04d42ef91e72ee2184c0fb404b8b2a012c0f785df0516410c1b592ef03b1012e2ca82030096013429c832301460daa026d71d038205dca7b86c2802b121400782a30b2a1be437e80650902049c08d8129002213d404380152e3a4f7c32f81810af2070417c92190099005600881290236049c2408065001e021c24282a30b2a1be4377813f02fe36e48b09163221245647ee8e9f009625741ea84e7017e088c00a943082ff120408d84f5090a1654093817f03ca07660f7895d16621c6c404836a82ff1654026413f827e094417c83430c2a55dc79f413f89ea079409ad41912b9021e27a82fd090a0c3a016c0f102fd003e0328481024e046c0948011090a00b404384f5001e1654201934501e204d40ff87f5066e11ec245802b06820762007c065027e004c195971d001e0c7a09fc00d066e10cc01586df068202d409f8309054a5822043c0110252049c016808683b30be40bfc36b0ed64c8c56b4135822a5eb4abb4087801a08a429c402d8db200b43a0843303b10046094817f0022021c09381350286121423d97eb266a019415595b506424a74ada801a86430dfc0de82fd061f107c173417f810e050cb1f4011810e050cb1f8010827f54c417b4011810e049c09a813f090a12040bf86070c1618242e287eb0cb6020423083c5022a00441c986ef0dfa19d4a36859500ca03744ae83af061d05fe2428143026a049c04383210902101409f83392aee569420180650c220fb41f497f9024a1bbc37e817f28da03741d7837e8673045420f8b930dde1654201965f0d2617fc4ae8d76864304d40a195b4810f04d40a195b5024e050c242808706720a8a038c07117d63e545ed4087824e0c84043832a867301cc2328b75083e01c40a58b9309fe2e82195c0b503cb016c1734087824e0c8404381e50169021e0a180872611079621a847906fe1b7c0f24321826a050cb83837506e24a74151832126fa0ad4015937e86430a8c0078013063f073c0f8831b89fe3e7a06cca0d142213fc06c41cf857a073a187c95f0d860eac66184870df2080a0d1c4e30a5a4e343da922103465f4a0acc64b0f0e21b42c4866d2e02063421b829702b10b46320809b0846107c092804f06cd09be08580f102b5062e55982d0829709bc0c584fd029501d633c868300e900be23a802e80af1c349e3402f80ae1c6401789f70676047e086809c8037006c08f430d80361c9a184c01b2ffd044600d811084d3006c134430780364242182c01b262d0c0e00d8ffe80bb006c02e42ff80363dd217ec01b1e590be600d941685ef006c69e42f38036227a176c01b071d0b9e00d85e285cb006c73042e380362c9a0e2c01b03890b5e00d843e85ab006c27942d380362972167c01b2cf50af600d936c856f006c5df42b3803629da156c01b1a650a8e00d875c853b006c5bf429b803625ca14ac01b13dd0a4e00d8b42851f006c4ba428180362bfa13fc01b15b909f600d8af284f7006c5314275803629c2139c01b148909c600d8a2a84df006c600425b80362fb2129c01b14f9092e00d8bd48493006c5c2424780362bb2117c01b162508b600d8a6a844b006c5a9421d8036296210cc01b17c5084e00d8b3283e7006c58041d380362e320ccc01b1711062e00d8bf282e3006c1ac415780362a3a0a5c01b175d044e00d8ae681b3006c50c405780ae00ba063d03708c1015e00d835908ea048c096805709f2028c9be83c2813b61c424e83ef02e100be37d809d005e031c2d8810d06ca13d468f84f725ae1b042da861506f60662063c535005f006c01796fb0eb90276086805781464c12017c02f00ae0c941f94057805e1bf4bb2874f0eb60fea017c0d90df600bc9be81131eb2015a047c3d907b629ba017c213206e036437d80c70cbe285410c8021005e5f5c04e402f805e0864063821326fa4f7c32f80d90c1a51cc14681ad03e6074c0c5402f8432008410980c7142a40dc3ad874f0e321bc437e808f0d060aec13882a92dc200bc99a93630e7a))) (q (ReplayFast.packedGroup 6 0x7e2ea93912d9a3eec9c794e50b31002e0059749279a323c5ac8535033e13fc5ab400b8db24f342858025006600fc020803726661b646a587412e9202a401f804100661b4c2b980250c164f34647801f065200d4005892f007241340224039816a0894c368503166900d61128a810c3a3f040a98038803f007c0c08b04801700fc012800b0db2352c9998c8f21024134043803502f6099c021401f807e5d24054801e808300fc01980252e921b643a08d4b26664bac64780a9008e010418791ba808f182427284ff0296073c04d80c92f266184380404180665d24999830f2e9202a48c68025007e002cba486d90e82352c99992eb191e02a40208013010e4134834854f2369010636c8261008243bc05a81f124d21f1201fc6d90e82182c01f96b90db258749759749078a01cc2658033004a002c9e6850b1a964ccc0238b51076601dc877403f8db258749759749078a01cc2658033004a002c9e6850b1a964ccc02f8047007e01de0d9811300c713fc578405f8db25874ba4807300161d046a5933325d6323c38b80b5061618242fd809b14c21084bc98d290596018a023d78727761c0a01fd0e521de0ecc0824033a5d64cccba4803300e62e0a019c0250db2352c9998c8f0e0200cc0238012806b091c77840338066007c36c87010e0a00940058d4b0e824f349758077006a0984132803f00bd01de17d81531d0900fe03b84931dba3dbc0a0963b007e0084b2340778bf63cd487c9543125e06a472a90bd045627aa02fc6d91a961d04975804103b202d200fc6d9004a002cba48d4b26664bac6478f7901e200d402f801304c2007a02fc701008f53bc022c0871a85010e87c90f50a9e406a012cc8f25d600945b940418bf6098413290ef1e52550c0d44033ae9202a2012d74925d60f146478b4b0db200cc97593cd0a16009476687010da6002c38b83b3116246348dd887d1086010423486c1094603dc8dd898100ee136c92d87ab040210941f980b302d241a2020c2011492391c877826104ce004c6b98f2880670094ba493cd0a164ccc64784cb00e62f0c448846b0a6a2faa012c00b2e921b643a0933325d6323c2df802507660f148c680330e0601cc38b86d9078a17ec02090ef1c8e24bc23f859b21662fec8d1404184c2099c00987cf1e5100962df8bc300e602da005d749001601cc36c8c8f004a352c3a085fb0c1208b49758a6714a600cc458887710d64f3428583b310fa4b9465e8a4d0c8a187492f889d0cda10dc0208a6526660322020c6c52da2523a019c5bf016d0096ba4800b00e61b643a08645279a142c6a592eb004a28c40198041006f4e7401b4041888209d4513834d273a397a01bc441152e17ac45840338db2352c01993cc806b3e648c64033843a13fc29a8a50804b002c36c8d4b023e00942208a5109fe0872012c11f2e92002c03986d9279a142c6a592eb004a00cc27f8a5080674e7472c889d24be13fc307402584ea087413d83e3273a2a5a005c6d91a964ccc5214009804a00841e083bf039202c2003c09f000e072c0198035028a00dc0048e0d1fd646dc14184b106320ca4a7b40098396001c004825d008600d402f80450066169411194e50082059c3d48811013e02b4005804729e201e485d91ab04560e6476483f50655027e0e58033006a0104021804701e212240b387ab24b6135a03cc5a90386488202fc007039605440048277006600d40a291171fa60ce40784035839604e4019803720ca53c48398007001209dc81580ad04ba0104022805f1cea41e403281c303de23bc1e2900320ba12242c180350cd2349429d94ec806b0104022803480bf40ac12e9221038607d40f785a920f219ac801905d006b0a843f180f28067002400381cb027200dc07781cd00660f1483240338396001c00481cd01de0f1401981cb02a2051401b8feb23160a0c0968aca8067001c004827704ba010c022803700663af489385a5044608aca7290b08067072c0048007039a03bc1e24009839605440038041008a00d400482e105f600cc34391468067001c0e5800905f600d401982e10082011401b868722a1002601a81cb02a2051400381d511ee0024019809e8013001ca4d80352a86072c0a88139028a010c01b918b1fca379c75590a729e2002488b822b2a7214ec03c805e813f00dc7f5918b05060ca419040358396001c09c803720ca0544829803382a200cc01b809f11f2253401a80ef078a254c47b831b12f64abc367832d12b100d647c8fa5124223dc1b1897a8013033492781890c6a26d2003c1cb027200d480b80350012550c740803721d6072c0208043028a05447e590e30506059c19487a9100633141fa800701de0c8464788f72c8216a487885ed21d1001e01a80092a863a0401b90eb000e4e3c87495e521e23d14b234009806a00dc875833f271e43a40e58139202e05147e580410086011c022828f02ce1e9c3d5879f00121404b2d433f806a072c0a890e30272405c0a28fcb01de0ce6b98892112f60d7c141432b8086011481082230b490a0e0208043050648f2190c8f30642247c1b08930864323cc1b1835d12810c6e49b88f906c225ea0cac157052a065414e42db80460c6c16d82e6863f089c27f8a868637042c1b8809c85fb1bf400782fd19750c16182822e861f2d7c1d98b5086172dd45b584fd1681) (q (ReplayFast.packedGroup 6 0x1b1c47642cf96de2c24a028ad284530d241144003a076000a005c669001500e6334803885970b6c001407580ea000a025c04b0005040e0818002802b00540014135826a000a134c269000506f60de8002857b1af400141dd83ba000a15ac5510005045e08b8002856360b40014137826e000a064c6690191035606a8002826304c400142af8cd233d208ac1150005008e0118002855319a418641938326000a151c4bf00050a861f3800285071ca4001427d9996000a13dcd6f000509de33482d884eb1d4c0014267a562000a070c0e10005099626080028497588400142479e96000a118c66905fd08b67498002845755d4001421d8922000a10dc48d0005085e118800283eb122c00141f18cd23aa20f7c57d0005077e23d800283b74dcc00141d988a6000a0ead7ad000507466378002839f100c00141cd963e000a0e5d7f900050726c348002838b4ae400141c3a7be000a0d9c3b5000506a6a888002834b19a4bc9419baf7a000a0ccd63f00050646a4e8002831319a48264187a65e000a0c0c669057905ee334928c82df16540014169a666000a0b3c8950005054e99a8002829b4bec001414b8ba6000a0a4c5dd0005050633482a28257175c001411f8e9e000a089c75b00050416344800281eb19fc00140f38cea000a072c65f0005036632e8002819b196c00140c58c6a000a061c633000502ee2f08002816f19a433340a98cd20ad204fc2a9000502563468002811b116c0014087855e000a03ec695000501e6347800280ef01cc9b04035806a09cc0858076806b00d40118a3c80ef13fc2818a3b258e28d201ac03500ee047c51d40778016291c0018273143a042c01a91e7139a47c445b91df2f0628e4c568a2d0da2610451b40358016000c1ad82730292231c3b48a1d165647c41a489cd0a0a0c8c1718a348017002c01a837300f20d4c947821b03a21994005858d2e6201dc08593fb01e25cea03bc37303a2002c001807920b6053437293f905fe5c62022c2cd004d002e6288077001638040e28c5100060dd408598711c020114057807d004d01de7008c5100ee000c82d810b011606949fc40778006416c7ea837509aa0d4c001800b05ae28dc1398077147901f6173905b1fa901e6a70800300f2042c1a1860b044234fc039849680f35c6c7008c8f0016071201ad7350569002e00180350532002c3a8825d1c025cd47cf9549057900d601a83751c02000c00587512e6a042cc388079150e279cb4882e71f9e2dc203cc12b00ef1874174889b0ed213fc4f28071a3e22a1201ac00b0ea2000c70083752e6a083411281e1052a081c31081db09fa18b41678249052615c424480350539002e1ba800a80c71b1c0ef405f8222092a02ac6b501c9011e35a81868013033c004404586e6066a020c47700a9001e0038f40807f1c3c36a40258ed21c347b6816e80072d44023803f00065fec022852f00822e2c012850513d9010602093e103310116020819927c2011c0018175007e27b4bfd853b008a010428c8b5e808b026c1fa907b1d9e02f4073808c807f00fc0018041033227b42808044807f011c001803f004a010428e875100be613c9698e8d1706016403e405f804a14b402086550a3a0f8c465883102ea4a4421b803381ea10c2012c0410332140432a851d07c6017c4638769006627744fd82b1004a09f202fc65500821fe45af4033968200945af804103321fe4463885129a603fcb558349266e2df2001c0470066000c01fc7511715000e0198003008e290cbf98b8a8067017c01981990082147432a8501007e1b3c5af403f833218ac34c80c50d8e00fa02fc04700be0662019c003008e14b427087b5163a00cc0ba9291271a085cb2484ad307100ce29687b509c24e342d4817525220d9c2bc8a428007000c5af80470006018c02084e5008600cc0cc862b07c61b3c80e8041033215c45be802527c1018e0218b8a8007011c296819900be000c0ba929080074d2c1ca800280bf0d441134003840e19640cc862b00820f8c3868e2b0006482445f850123e200fa023c041033213fc5ba40458a0a2d02021c4e326c101065b581992df66094748403f9532009455e403983b20a8c0c840358dc219840614033a02600ca012c40f01760094809807100724c545fa4033ad822f3a012c033012a47cc0d080248067066401989ed06a22a32019c03323e64b8c0fd8b2328a202ec9d1840f0b7e00d450b8a03140e22c406c925f18a2042cb5896b91192286c80a8630806b00cc8f992e3164602ec9d1840f0b7e066401a8aa7155e2b0454e83e30ae622c4328887702165ac47178a28806b0664315803323e64b8ca7280bb2746103c0c686c7008200d418b88c105bd00d60cc86c70c5616fc8f88035117a21dc46387e705ba0b04021803f173e018c57b404383322f6c27f8bd28083066436393a3081e4b8c2df803510ee231c01c9315007e2f949698be0807f066401f8bcf0d6e2f2a01fc8b124ee301a01cd2e3084a026418e40358d8e530a019d3a3081e4b8c2df8199006600d45878a7b164a277459088b10d8e1e5a01ac0bb2746103c97185bf23e606340cc870d006a18ac1048037154e2abc5608a9d0ae6194445883e323d500de31591f3031a1b1c1618f0e806b06644ea8a171406281c36382c305ba4c34458403385623b92012c1250191) (ReplayFast.packedGroup 6 0x2cdc13d8618803b018c085801305961cac04e801d2016142cc5688b90289027604e80df00c6004c16594af0069037e03186d10d9e0484566409d8526018c08588c70ed2051c03191e7013902b6031801305964f9401a409d852603f462289de803b0a4c031810b23ce03f400982cb006a195c395900b14fe2e9cc5686c72df22cda009c063003a5bec395814100250076031810b052605842fe870f003a02740ba80ad06b60db459c8e6330960d244648b3d159a29fc099812f0da2261c04b846b03462cda056c063013a0074085829302c217f430e86490e56479c07e81330d321b3c59b98ad0a5a02b4805401d826e018c2858175015a00741a99809036e2ce4022851b166e138c97887b4803b018c21d8063006a0a4c0b085fd0e5603f4c3c88b723be4a548058a75003a275a056c17502165ad41b8815f02ba02b4b9180de82c3058c1ad8063021661c424f88b302c213c4173416182ea018c0b1835b02c2042cc38816509c60b64bd380af211631ca0b2c1630e56402a0b0c10b30e24bbc0b0416380c602740ba816306a618ec35981851d8d058eb7d8b3900c6042c14980fd02c6398c35692f30a3a1b2c2248ae082c70a4c363822682c3135457c8342813b018c395814105ce004e085809d07420dc40f897e10025051e3638a7e82670a4c07e8e62824362b459b4063826604840319821166d018e09996fb0d9e018c5818293167228d428d8801118e1fec5008226828b2cdc28d8b3880c7018c09996fb1671018e59a812102662c0c14981c7166e1b3c235927700c629fa09bc5e9173a145c5c74133824204f4173412388ea1c6436d812b026a0132090cacd16060a4ca028a7e820f145428d8ae52df62b8a07eca7f089a0a4a07cc705026e1c1a07bcfc30335039e06c811f0db21cfa06ec12b0db6037206dc7170cca22d205bc3eb0c82069a03fc5272899019e7ea84ed30d9002626e847302ca15a4b6a8567090e05843da93050df610dc0bf975d091214ec19390372ba601fc07b815111de002400c9647016e0fd420c935504a2296c033876d069205c401a80e7202a0b1c14c867301b6226c26887cd108e08d4401855481cf039c2aa8e571d56245474340f782ca13743da92f1260a05fc0af80f919621c6c10f888f01ee0cec12840f9848a0f0203fd305028e042c0908123028a0a2c1b5807f1e2a041c74f81b507ed03de0b284dd206e037eb27856681b744cc2738fd080bf0d3402f40cb813e5ec2044c6e1011102f60cf8249044a22ac149404f809e0192059cd1300c901fe0df806480df2c740ae800f00de3e5c7f280df232e01fc0f3918a80ff03dcac483cd09264fda037c15d02ea2c740ae8163019601bc2e1981d03321b6441a81a505cd01beada840480c31614037405182e20be48b04049828202d2006c225087a0a4a002c09b009201440028395083e359c0c484e301b50016028847900a2012404d8641001a02f40028703085a4df49cf841f2f4658dc1f48646801b02cc0288297001a0d2428281a10b7e01fc9cf83dd14b6018205ec0510166012404d87070e0207f49be814106ce58dc07e40b3801a014411d829700920d2428281a10136190438b905b016604cc06d8395017a05fc0c480fd273e4df41ee87070b7e018205ec1330c3602f4337889b0ed24cdc0ab40db883e510406d807f066e037205ec5bf0b821d1c54540618c3615c4630866f04a609c4030889881670034028905b0e2e090402482a5054e199440a8707064e5aa41d2405180a201240068349034204fc04d8641016e491405985c50846359ca7185bd1c2a060c252938c816706341ca80b2816f026c05b40518136014405bcc650b1e0e8c27640518092003428281a1027e026c320818d248a08fc1578051016e1714211841f2d36359c1ee83ed07d210dc1d7888f017a0b440a080f906f20a3207cc13301f209c4512818b144d03e61a48a790622055a002c00509c6050205ed3d30e02004c82d8da70a722a8cbd88f3921f6098c12640b7872a00340c68349034202ce784815680a304fc157804900a2416c0594051809204fc157805101674c14383405189c605049a64049b04a089c02482970db61b6436f813f013619040a080511faa13b412a9305055e1c22028c6dd0db214140a08049052e1b6c36f813f0de601441b5837f1c7a4672028caa3027e026c320821104aa14e41e2924514962a2a024c00d02521b6c36c86df001a14140d0813f0136088c02481410026090402886f70de611e41b5837f24264394757914920ae467485480f9017a171c6d940518db61b7c9be817b0e11012636d86d90dbe1ad4357809b0c82138c7ea8bb109da01442c78479016e01245ee845680a3138c7ea84ed17621b7436f80f102461b6c1e286d90d5e04fc04d864104464914120930506261ccc02881fb050a0674384845717ba156405b828902b90146942853b07ea01945628367016643040288bd1261e3a3a006c50503d2089c0a0800c83d3416c7ea86d90e2e04fc04d864100b613b412c81e91302107c12f8188834304fc544400d80be003209fc09b0c8247cc1d481a1027d0b7636e935109be223c3da953728824bc4a2e85a92c92054c262814108b24a4216dc52d25210a4636f81af0b4662c42df82fb1dde0a4216cc1010a0e121a133d45129ca099a16bc6cf0a36)))) (q (q (ReplayFast.packedGroup 6 0x2e0401b8a9080330ca4006805f06520124006877d09fe0ca418f81711656501400088b723be5e0c00c89e313ae09dc1074019801a2cac45b91df2f06481c0ba861d04120ae49d783e506b63fbc07f96f5168d004e00982e7003a003403f80130022006428089e48033003401d80130022006405c822723e222dc8ef8501006502e600982e681132d945cd8b568033022403f8019315a608402440198076004c008800d05ce1404113852d15a600647cd408980fe004c008800d0a023ad203fc03b00fe004c006861d01122a1458482cf141628ec050c211001a1874a4688b723be22fc4368a0b14761924b938b6925a6142c107806081130034042c501002101fe03f803a8107138c6b1908b0f6901fe00680110a02042c9bf83532e3600d410a96b300260044569929505ce232c2718175104e51047638395010649845a4404d844e2a1a01dc01300222dbc280800c80672d5c030982680330d6c5b78b95021605d40af801905b5004eb7d975d00220034009850316b1004e0098011001a140c9f38b78802708a4367800d0022140c5438fdb1695003600981d30066067c01d820d0a2a60a4465886d009a004400694a4809b00cc0cf801303a600ec10698291196145403f403b809a004c0e98033033e19243fc88cb10da021401d801100ff089443d87870066067c00981d3001a040c0ab829d05aa1b249f58159052900ee1128033033e003466f40338026074c019803b041a01fc07481e0807700cc00981d30a220222019c01303a600ec01980a1041900ce01d8033052a188400981d30c9213840ba852d0ace612c21b80c0811302240f0403b8026074c324803b0e5a4b4c368824904fe00f602c98ad060900ee465886d007a083401982950c42004c0e9803b2f9a10dc0ba82da8067004c0e9808900660d6c9778305055a01640e38c490492083401e92d2806702240f0801303a6192405c8033041903a628e82248183232c436803b0cd900ce0ba82db086e14b411283e30a3a4a844658831006502e604481e10026074c28880a1b09600f601e88ca8113004c0e9807f24a614cc10682250a2e03f201ec03b09be004c0e9886d294a004467880a08027416c395803d011233c414e801305aa055c364938d072a161c40c889d02fe041c1064089801602e40f0905b0e5600f40cf80e9027e0b5414e857102ae4d84106846b1faa08bc38982250c960f8c28c800d08822a5c1248661011249140338297018219c4105889d04e64014a6e827e81d3416c05c81e1044a14640749361041903a600582f902e200041178295041218840ab80b903c21cac01e8225001a11041f183e5152e21a412493eb27460a7205cc72b2e8600f2050c2d5020d0216285851b289a0782026d6fb03c100ee01d86dd0b7e137c0098cbb271a05041548473009a02142d48aa0810b11cc04295d51ab10216b6685fb2af612b4074404d802616fc26f938d05521b7414e816b2fa61704aea818f049100ee00981d3044a1b742df84df009a078428e83e31976050415492e3053a0b542e0824930424b8c14e857104fe574c9be93050da209140338273203a0a52009c5bf0e2e002c00992e3053a170412484df111e19849e2983905e253da006c5bf091200340e98073007a4b8c14e85c104923f541df85b4801b089400684cb09c604cc1068121304a0924220989d0021003611285bf0076013436d82490b820a749718011001a627201dc6cf0e561c3c112864b0b7e055c0f0846b07c600ec1fa92e3053a1b242e085c904921b6c383870102821cb42ed89c10a762324463850901fe081419890050fb22154117827f057e0b143e185052d6a0d1c1a281b9046206540d6818105ea41fa01dc72b091200ec29c80fc807707840508175001a0044112853b0c3e1b3c32585bf05360a3c396989d0076232c12481eb10621b6c07d8cbd050e1c1c1d684930172063c04295d51ea615647a740a18a76004430f800d0d9e089432585bf05360a3c417824901f61cb401d8c33119623240f583ad079e20c441f8ff3050e09cc050873702ea4ed483541338db6089426584e3041a60a4465812108ea6094008816d0c125f52090c20d3052232441f88cb10621b3c22088610c9616fc14d81e105ce30cc25083e325c60f3c656829d0b92580a083d7e90449040e97193a30b7e0924172877281fb57dc55b82aa81bf047c0898b6503c22dbc1658b0900be2a1416182cf030e2da406f8c4925a5037e0f086c71192231c3f387690a064cdc0088da116cd02b6281801080ef088c0c38113062e00bc19280ad013a231c3fd96b500ee528cc47835b053a07440fa8266815b061c05696b500ed02b68f888b723be22f43f3835104460b0c70e8c27031a07445bd8b712942179204ec20d049252840f04077961208bc27f8b0a807b00f40e9406389fa078201ed3e703c2004400e84fd0419007603b801382fe4f9c17340118526007400980110b620b9a008c013007a187400e8b3b0016004453f86c70e3e22dc9038b03058628d4c3a84ff2ed60d6c59c80ff0b8500f600e801305620b9a009c0131689007600980431689004e031801305960a4c00e836d013a231c3b480ad06465d7c1a48353266e00f48f88a7e807b004c39589e9020600f2056c2e70026008a04ec063003a0db41ad8013059600d40569295020e) (q (ReplayFast.packedGroup 6 0x2c2c51e8b4b0cb22d941068b59150e023c5b9401b860e006c280820c80370fd45dc825b17ce2bbc52f83df0cb23c4419a40199d6a078200bcb930021003600080030216000416580090e36018400686fd0dee1bfc17e800b0876045c00c80f1206e4c14137937d02ba0454aa181d5018e1f2c061833b14c1003600b843b0002003408984cb059600d400d811d16f22d645b281cd0cae029a00dc00d0e3603c400082cb0226045c01a810b02ee0b9c00980c306c6006c03781cd02a60efc1c69237067a0372006c0090016003400cc5a10529005e005800108760b2c06a81530035003600080170876003400c843b000253c40e6801e8033000400581170216007400c815b019e1d0a00fc0010596002c21d801a803310ec078801d0002002c202811700320024165810b02b6550c0588021035642fa00ec001001610ec165817305fa07fc00d40198002005e242816e801b002c00082cb006a003400b81d90021005e5bc820d16b22a1c56a8b7316ca3ee428d846b007d004e5b784ff03a50036b2c820c8017000401140098002008c1a980010a0a4bbcc0486c10012002c006811702aa137c6b18ec70d821ad410a83530e3602440228bc7071a05bc14180f900ea540cb25400d800214dcc04800900164bbc085821506a609a400680b32b76056c7c8870b03f2064a006c6c125de08541a980c5001a064c12b95bb00265c640a480ec8027137c137400d842a0d4c134808700c9002e1a992ef0286077c06940098a6e602497783530012050c069937d0055002600092ef0216031429b82cb30121ad410b94232b76011c0a986c1042a1c6c004815b022e137c7ec87011ac6540c9b180e10325002610a835304d203c426f821c800b00d4518400180260014a4480050012042c00580010026003430e8b6f13ca192400b8ad30da23ad454286c723e21a649cb88bf06b60b1c3c398710116604c09280452de62d9c9d591e916d20e540dd900e802f0014005800116de1924004800d0c3a62b4b5a803916ae089c75a86cf0d8e403c34c4009800a14140094005802660940048005000200345b78017028200641678a8480330004006861d150a282ca468a3b116e477c5a49277038e2d5a00bc009000200140068017003a00640008b6f309649bc3678b5709c2312200ec00900022dbc002800d0c3a03ac18a801d003e4b4cc138b6900b22d5a00fc8c70ed25234542401d80c2071c6244017801200045b78005002e03ac18a8a85014202d200bc017000200245b780051bd6000400e8b570dba00345428705111e02940f9850b00a9005e000800916de0014006835b003a2d5c36e8a850e0a11cc65d81f3059e080492182ef0a16005a00ec001001a1b3c9378019918e0ccc5424009801a1874002800900022a14a4688bf00262d24325801913ca02d40b88ca10ea205e45b383dd019100664368787001a000454286c70026187409f8b6702b216fc2e093d520b62da45b2806905d20a5c0334009ae86004a002c001161260940094001800200dc0048b0b000a097c58a40058032003432480370002002458580050026187400e8b070d9e1a641a482f92d562c1407f8bfe803b00dc0008009161605d400c86490a5a0b6c21b8b0507c61ed410783ad10662b2200cc00130be00260098505001a007400c800b0e36223c26f98ad081e3f541278045014a18140878093044202040a0801f08e662b4009800b0e3602940a0808309be3f544478045021e024c127822101020b34a20800d011605d42968d59015200d416d825105ba105c01883490012405c73182612055007e38d888f09be51041ca82bf315a1b74285851d254e089c09c815109aa0b741a489e1169a0c5c437401d8016004c28289f1001a2a448f8800b002600dc5bc8019117e1e1c548850513e21c6c2709355170247a44478395288100660058013001a1c343be801916aa0f8c28289f115221b1c1a8801d148e633c103856f170209b48f9401d8016006400684e500c22d54009850513e22a445b1846b07c61c348f888bd116e213c27780ff27f62b7c02b9005170e2e04331801e8033004c2828019003a089c006800b0efa1fe44638769119611ac36780130a0a1c348f88b2b13c20d241f185db01fe51b47e7802513d2275cbb482c927d900760098505001a002c27280610efa2d1c4f18a8307c61b1c8f88351006622fc47680ff0d461b4444b82328033003401b8b5903ca0b5c5434005801a1b1c53c4001801a13fc00c803b003a0ca4006861d0c960f8c002822302e20004be188bf291a0132002c01d0032004c00680050086279c09f8b7100921ce451e40498032010c009813f16e215c4006861d2e62036c5ac83ed07d211ac0248ad50dae3f02024d73100e6199438b8d2d2e8e0ebc080813a800b004c00289d08077010c5a5403789fe003200cc329001a017c01b803b001a006430e85f9146e13fc5a5967f30f22b3c45b91df2f06071c5a3403b801a00643be861d07c6147400e8033006e61e473188ed116e0cbc35183e4806f0034363831e806700cc34e869b24fe13ba019d87911da07b445b401d801a0ca402f401986520c24009800d09fe2de45aa80190c3a001409f84e30d8e2cac5c088bf0ae2056471385bf0b82291c5c386db209615e419387068033004c006801916aa0ca40d889f1098e) (ReplayFast.packedGroup 6 0x76000801b005a002401380050076014c0068003004a339401782ec801f0004004801b004e001401d8053001a1bbc007817105f20074023804102a600b40128dcd00a212041804041801e0014004803b004e006c17c817100a600b4020401d8012003c17c81710036009c002803b00a600b46e6801d00830f141729170803b00040e6818729d204d2007c001001e0034265801b0006007415e800103be0054b209505029a00841508377248a3eec90c40158002026c123821b002a110a00ec00103be0314004801b004e001401d8053001a000c01680170136091c116801d039a10dcb23803103ae01b4169401d8002006c0068003048e08b4020808d0039005e00d800500760132007c0010036009c002803b00a604240078091005a010c055807b090a08acabb8016801f002400d800502e20bb400797a48087006c002962305d90026000803b00120b2c1394009804e00ec0cf86cf0036002414a81e1000a014c32b82070e5a232c43d80630022040c14e85710c4e37bc112403b8002003400d8027000a0154021800900762d5c06f8a3b13ca1b3c32b872d118e1da40384043800a02b402a801b0086017c5844043800200340c880550036009c00080df14762c2499d8b668027000406f80128057077c02d401b80366094008401b800a140c0cf810d0146006c013800507ea00ac02188cb1062000409180bc80370004013800507ea0b2c01a865707fe232c4188119074209fc14a8157058208a458c80bd053a1b6c00d4043a8b2001201bc10d0775009e0138005006e0044c1284ff008500de0028503004d00360228005006e003201cc00100560b2c01c404d80c60042022c00108ea1c64c1293d70c02185430483f107de013405d814907564e6403288a11ff2011405a81df012e0952026c001039100de65d9351009a0292001c0010226001400180010256052437c810501e616fc0278001022600dc0048057053a055c124809d045e1b2436688cb11920b0c771887b0ca611a43b985a3033e0eb40d787b500b203dc1394059a67a335413f40578002044c02ac4ff000900de00284ff006d013e000811301be07845b38a8516d2181451d86230c9e282c99e8b0915a61c6c00482c91d6a223c0444037853a0a540ab88c301390036016800c80570ab401b802a805f0c9410d804f005e1bf403280c32f463f541d7853b013258dc116823901ae00b429f404f818606f403c80992885013600086fb02561bfc36f853b009a04f411e802c809b14ec006404b827a142c107803a8027090c02140038006004a01ec0030079012600182ce808f000c182404380062dba01fc003023500ee00195308073000c181403780060172019c00307f500c6001837e805b000c29c402b8006084a013c00303a50096001802a801b000c01394470002030c002800d0bde05cc10e8677039e06f435a84050e1204a409380f102364c1415d806503521f2c0ee82b5202a0d141bf806e801b009ca2380010186001426f800d005a00c404681bd03ba0092018c4df001e1d0a015c37f06d60142013d44d05cd009600180d080470e84004402181ca032a002c003000a00041658b0b004a2de4010818716e64a4c01188c68043000c002800105962c2c5bc820d00422b52012c003004a2d945bc820d000a00040138b0b1d12061c5b9802b13ce18ac10481e3169500ae001802b0002009c744835b004a2d941068005010a000c0cd81c103de0a8c025853907e60e2a015c00106b600945b2820d000a0424015850100220994151402b81fe009c0008b0b004a279c18382e703222dc46f88a86804f001400082ca804b000c5438b79041a000400282cb161604f4a028ad4800b0014bae8003004e009408e4027804e04640024027800628f4585820b16f200945b986cd0ae6195c106800516960bdc5438a011d161ffc2858dfd288e0042012c003000200140868a3d16f2083406680251f022c2c1058027016e00445a5862902221cba013c003004a2c2c51e8b79041a516c4f34025800200141d089e7004a2dc42b88003041a18ac51e8207000a04345bc86570e1a009c45f88b71112477c1ee873b24f21b3c5ac4027841a47c454340258db609f2002c003000a0ca47c08b6500062de401188c7309e2d2a011c20d06662a1a010d405150d00160108005000608345bc8b0b0cae0024c5689e703ca2a1c56a862b0d8e1b44c2e40218042008c585800913cd0086010800306523e041068b5916ca28f4367851b0cae1cd446387fb14022a1a011c0210446001432b820d0c5607940108b6516b2146c367820d2c562a1a010c00316f1007e0e881491ec660e200dc0010035007602780268037052c0ed938f0495000e000811f02ce000c0b44015813608da001c0010db2047c06c80150006071400081cb09d21c0a001c001002a030c07380030db2047c06c801b00fa350c2428451083d006e00080bb0435005638b8001056209d41bd811f0db2066400180e7003a053c08b801b02620054a82827901ea04bc0b8848103ee353418c4015800209d40cc82b1022e047c05a8001023e005200dc00101ce047c13a86ff003500760008703206e031c19b81148037031c6a140038002066428581b3023e0dec13a80d90562000c1be801f0022007401080c500360bca010c12b0391007e00081d9003b))) (q (ReplayFast.packedGroup 4 0x7a001c001000e009c006800f0026000c008835b0072011c01e809d0492232c43d847309be417c148819b001100460008005004e005c2f892e50026003c15b8007002a03bc00680030dba137c82f9045005e0eb4008826b0449005e009800f03c10056000800d0026000c0078007004e417c00a86d10d9a006c1404015800200340098003000e417c00a80170037574c0a94015801a009c009800f056e1cc446487ed0006001c82f8317002a0acc07182eb04fd005e00384df0dba1d2a00ac00f045d004ebae8006801f001cbae800f004e0034002801500aa004c024804b03e500560cb8004801f003c0038027000a29e43638055161200dc9298ac900222c14368862911cd003e0888eb300090026000829500ee055a003c0010012006c01380050076014c0068003001e005c12e802d002a00cc00e82f922fa46042a483db22ee025488781eb024e3a8c01480bf007e3f84035829f0f9653940a9800721b60f148b8859f0432133cc1d401d8002049c0e140158002005c0048171002a04b415040158002003400d8003002e00240b882bd003a0b9c00080af013e005200ec001018a05340108377248a080c90c4017801200ec023800f003600140068003005a005c02680010252009420a40178002003c00e802b002d0096018802f19c9) (q (ReplayFast.packedGroup 1 0x27943158a8500321b1c64998ad15a5002602a80058026001c0018027000a00041658035315a008c38d81e102ae0a5413f851102fa0a7426f888f059a) (ReplayFast.packedGroup 0 0x2c00080270026002400680df1476001400380030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38778 : (runProg 6 (evenMask 217) (s38778,get4 s38778 0) p38778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h78 h79 h96 h100 h103 h106 h110 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s38778 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7406,(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R Z5142 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1935 46),Z5848,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2740 117),(R Z6626 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3794,Z7493,Z225⟩,⟨Z1167,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),Z1167,Z1167⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6069,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2898,Z6815,Z2898,Z2898⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4236,Z7635,(R (R Z620 u14 14) u15 15)⟩,⟨Z1378,Z5504,Z1378,Z1378⟩,⟨(R u46 Z2356 46),Z6310,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 (R Z3099 u122 122) 124),Z6965,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4484,Z7766,(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5642 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3376,Z7240,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7425,(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R Z5200 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z5946,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2757 53),(R Z6670 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z291,Z3830,Z7525,Z291⟩,⟨(R Z1207 u32 32),(R (R Z5372 u90 90) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨(R u57 Z2919 57),Z6842,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z4319 u32 32) u96 96),(R Z7666 u64 64),(R u78 (R u74 Z683 74) 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5538 u103 103),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2423 u15 15),(R Z6348 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R (R Z3205 u110 110) u122 122),Z7010,(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z897,Z4608,Z7801,Z897⟩,⟨(R Z1738 u42 42),Z5683,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z6502,Z2634,Z2634⟩,⟨Z3443,Z7272,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3721,Z7447,(R u4 Z144 4)⟩,⟨Z1113,(R (R Z5242 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2038,Z5985,Z2038,Z2038⟩,⟨(R u117 Z2789 117),Z6725,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,Z7567,(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R Z5408 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨(R u121 Z2944 121),(R Z6868 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4419,Z7691,(R u79 Z740 79)⟩,⟨Z1496,(R (R Z5594 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u46 Z2458 46),Z6381,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3259,Z7189,Z3259,Z3259⟩⟩,⟨⟨Z948,Z4679,(R Z7832 u64 64),Z948⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5731 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2667,Z6544,Z2667,Z2667⟩,⟨Z3500,Z7301,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,Z7468,(R u68 Z162 68)⟩,⟨Z1134,Z5287,Z1134,Z1134⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6028 u64 64),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u117 Z2843 117),Z6781,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4148 u103 103),Z7599,(R u1 Z405 1)⟩,⟨Z1341,(R Z5443 u103 103),Z1341,Z1341⟩,⟨(R u124 Z2274 124),Z6257,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3036 121),(R Z6931 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4444 u32 32) u96 96),Z7738,(R u79 Z756 79)⟩,⟨Z1568,(R (R Z5623 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2498,Z6417,Z2498,Z2498⟩,⟨Z3319,Z7212,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z5807,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2710 124),Z6573,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3550,Z7359,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,Z7412,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),Z5165,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1941 46),Z5874,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u117 Z2744 117),Z6634,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3800,Z7503,Z251⟩,⟨Z1175,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1175,Z1175⟩,⟨Z2189,Z6081,Z2189,Z2189⟩,⟨Z2903,Z6821,Z2903,Z2903⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R (R Z4261 u32 32) u90 90) u96 96),Z7643,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1387,(R (R Z5513 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u46 (R (R Z2374 u14 14) u42 42) 46),Z6318,(R u46 (R (R Z2374 u14 14) u42 42) 46),(R u46 (R (R Z2374 u14 14) u42 42) 46)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z6976,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u65 Z854 65),Z4508,Z7776,(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6470,Z2582,Z2582⟩,⟨Z3384,(R Z7247 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7429,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z5204 u90 90),Z1087,Z1087⟩,⟨Z1984,Z5961,Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6681,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3837,(R Z7538 u64 64),(R Z307 u15 15)⟩,⟨Z1212,(R Z5388 u90 90),Z1212,Z1212⟩,⟨Z2220,Z6186,Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z6850,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4340,Z7671,(R u78 (R u74 Z690 74) 78)⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨(R u79 Z2431 79),Z6354,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7021 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4628,(R Z7807 u64 64),(R (R Z914 u66 66) u90 90)⟩,⟨(R u106 Z1755 106),Z5691,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2646,Z6513,Z2646,Z2646⟩,⟨Z3470,(R Z7277 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3727,(R Z7452 u64 64),(R u4 Z148 4)⟩,⟨Z1117,(R Z5247 u103 103),Z1117,Z1117⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨(R u53 Z2808 53),Z6752,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,Z7576,(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R Z5418 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z6226,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z6875,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4424 u32 32) u96 96),(R Z7704 u64 64),(R u79 Z744 79)⟩,⟨Z1500,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1500,Z1500⟩,⟨(R u46 Z2465 46),Z6394,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u124 Z3291 124),Z7193,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z956,Z4716,Z7840,Z956⟩,⟨(R u4 Z1822 4),(R Z5741 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z6557,Z2679,Z2679⟩,⟨Z3506,(R Z7319 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R Z7473 u64 64),(R u1 Z176 1)⟩,⟨Z1151,Z5294,Z1151,Z1151⟩,⟨Z2083,Z6041,Z2083,Z2083⟩,⟨Z2859,Z6786,Z2859,Z2859⟩⟩,⟨⟨Z517,Z4171,Z7609,Z517⟩,⟨Z1358,(R Z5456 u103 103),Z1358,Z1358⟩,⟨(R u46 Z2302 46),Z6270,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3040 121),Z6938,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4449 u32 32) u96 96),Z7745,(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5627 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2503 u110 110),Z6429,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3331,Z7220,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5121 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5818,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),Z6593,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3568,Z7378,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z7416,(R u1 Z14 1)⟩,⟨(R u117 Z1053 117),Z5174,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z5902,Z1951,Z1951⟩,⟨(R u117 Z2749 117),Z6646,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3806,Z7510,(R u78 Z262 78)⟩,⟨Z1179,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1179,Z1179⟩,⟨Z2196,(R Z6097 u64 64),Z2196,Z2196⟩,⟨Z2907,Z6826,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z634 78),(R Z4280 u90 90),Z7650,(R u78 Z634 78)⟩,⟨Z1391,(R (R Z5517 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2404,Z6329,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6990,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z875,(R Z4532 u103 103),Z7784,Z875⟩,⟨(R u65 Z1703 65),(R Z5656 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6486,Z2599,Z2599⟩,⟨Z3390,Z7255,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,Z7434,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1094,(R (R Z5222 u32 32) u96 96),Z1094,Z1094⟩,⟨Z1998,Z5969,Z1998,Z1998⟩,⟨(R u117 Z2781 117),(R Z6688 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z330 u103 103),Z3861,Z7549,(R Z330 u103 103)⟩,⟨Z1224,(R Z5395 u90 90),Z1224,Z1224⟩,⟨Z2225,Z6194,Z2225,Z2225⟩,⟨(R u121 Z2936 121),Z6856,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4367,(R Z7677 u64 64),(R u79 Z732 79)⟩,⟨Z1464,Z5571,Z1464,Z1464⟩,⟨Z2439,Z6362,Z2439,Z2439⟩,⟨(R Z3234 u64 64),Z7028,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z928,Z4648,Z7820,Z928⟩,⟨Z1773,Z5704,Z1773,Z1773⟩,⟨Z2658,Z6526,Z2658,Z2658⟩,⟨Z3486,(R Z7282 u64 64),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,Z7456,(R u4 Z152 4)⟩,⟨Z1123,(R Z5260 u103 103),Z1123,Z1123⟩,⟨Z2053,Z6002,Z2053,Z2053⟩,⟨(R u53 Z2818 53),Z6761,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3910 u90 90),Z7586,(R u68 Z371 68)⟩,⟨Z1290,(R (R Z5434 u32 32) u96 96),Z1290,Z1290⟩,⟨(R (R Z2263 u42 42) u60 60),Z6234,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u57 Z3012 57),Z6902,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4433 u32 32) u96 96),Z7715,(R u79 Z748 79)⟩,⟨Z1518,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1518,Z1518⟩,⟨(R Z2479 u64 64),Z6402,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u124 Z3296 124),Z7197,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z966,(R (R (R Z5075 u32 32) u90 90) u96 96),(R Z7852 u64 64),Z966⟩,⟨(R u4 Z1831 4),Z5789,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2692 u60 60),Z6562,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3531,Z7338,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3782,(R Z7478 u64 64),(R u65 Z206 65)⟩,⟨Z1157,Z5305,Z1157,Z1157⟩,⟨(R u57 Z2102 57),Z6049,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2882,Z6795,Z2882,Z2882⟩⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R Z4192 u90 90),Z7620,(R (R Z543 u73 73) u76 76)⟩,⟨Z1369,Z5484,Z1369,Z1369⟩,⟨Z2334,Z6294,Z2334,Z2334⟩,⟨(R u124 Z3085 124),(R Z6945 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4456 u32 32) u96 96),Z7751,(R (R Z784 u14 14) u32 32)⟩,⟨(R u79 Z1593 79),(R (R Z5632 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5126 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z5831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),Z6606,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3582,(R Z7387 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7421,(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z5188,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z5914,Z1963,Z1963⟩,⟨Z2753,Z6654,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z269 78),Z3826,Z7516,(R u78 Z269 78)⟩,⟨Z1186,(R Z5359 u90 90),Z1186,Z1186⟩,⟨Z2207,Z6169,Z2207,Z2207⟩,⟨Z2911,Z6832,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z641 79),(R Z4291 u90 90),(R Z7659 u64 64),(R u79 Z641 79)⟩,⟨Z1396,Z5525,Z1396,Z1396⟩,⟨Z2412,Z6341,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6999,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,Z4592,(R Z7790 u64 64),Z887⟩,⟨(R Z1734 u42 42),Z5673,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2610 u122 122),(R Z6492 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3427,(R Z7264 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z7439,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R Z5238 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2031,Z5977,Z2031,Z2031⟩,⟨(R u117 Z2785 117),(R Z6710 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3874,(R Z7556 u64 64),(R u4 Z340 4)⟩,⟨(R Z1232 u96 96),(R Z5401 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2233,Z6205,Z2233,Z2233⟩,⟨(R u121 Z2940 121),(R Z6862 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4372 u32 32) u96 96),(R Z7686 u64 64),(R u79 Z736 79)⟩,⟨Z1472,(R (R Z5590 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2448 u103 103),Z6370,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3245,(R Z7035 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z941,Z4660,Z7825,Z941⟩,⟨Z1789,(R Z5725 u103 103),Z1789,Z1789⟩,⟨Z2662,Z6536,Z2662,Z2662⟩,⟨Z3493,(R Z7292 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3750,Z7461,(R u4 Z156 4)⟩,⟨Z1127,(R Z5266 u103 103),Z1127,Z1127⟩,⟨Z2071,Z6018,Z2071,Z2071⟩,⟨(R u53 Z2822 53),Z6773,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4137 u32 32) u96 96),Z7591,(R u68 Z378 68)⟩,⟨Z1310,(R (R Z5438 u32 32) u96 96),Z1310,Z1310⟩,⟨(R Z2267 u60 60),Z6245,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6912,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4439 u32 32) u96 96),Z7733,(R u79 Z752 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5618 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2488,Z6410,Z2488,Z2488⟩,⟨Z3304,Z7203,Z3304,Z3304⟩⟩,⟨⟨Z970,Z5090,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5796,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R Z6567 u64 64),Z2699,Z2699⟩,⟨Z3545,Z7345,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3787,Z7486,(R u65 Z213 65)⟩,⟨Z1162,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2121 121),Z6057,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2894,Z6803,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4203 u32 32) u96 96),(R Z7626 u64 64),(R u4 Z563 4)⟩,⟨Z1374,Z5492,Z1374,Z1374⟩,⟨(R Z2346 u110 110),Z6302,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3095 124),Z6957,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z811,(R (R Z4465 u32 32) u96 96),Z7757,Z811⟩,⟨Z1597,(R (R Z5637 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6453,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,Z7235,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z1010 68),Z5133,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨(R u53 Z2736 53),Z6618,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3589,Z7402,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7408,(R u1 Z5 1)⟩,⟨Z1018,(R Z5144 u103 103),Z1018,Z1018⟩,⟨Z1937,Z5849,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z6628 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3795,Z7495,Z228⟩,⟨Z1169,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1169,Z1169⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6070,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2900,Z6816,Z2900,Z2900⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4251,Z7637,(R (R Z621 u14 14) u15 15)⟩,⟨Z1381,(R (R Z5509 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u46 Z2362 46),Z6314,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z6968,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4488,(R Z7767 u64 64),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6465,Z2576,Z2576⟩,⟨Z3378,Z7242,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7426,(R u65 Z30 65)⟩,⟨Z1076,(R Z5201 u90 90),Z1076,Z1076⟩,⟨(R Z1975 u110 110),(R Z5950 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2758 53),(R Z6672 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3831,Z7528,(R Z302 u15 15)⟩,⟨(R Z1208 u32 32),(R Z5382 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2215,Z6181,Z2215,Z2215⟩,⟨(R u57 Z2920 57),Z6845,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4320 u32 32) u96 96),Z7667,(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5540 u103 103),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2425 u15 15),Z6349,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R Z3206 u122 122),Z7014,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z903,Z4616,(R Z7802 u64 64),Z903⟩,⟨(R u106 Z1743 106),Z5686,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6505,Z2635,Z2635⟩,⟨Z3445,Z7273,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3722,Z7448,(R u4 Z145 4)⟩,⟨Z1114,(R (R Z5243 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2039,Z5989,Z2039,Z2039⟩,⟨Z2805,(R Z6730 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z351 4),Z3880,Z7568,(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5410 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6222,Z2238,Z2238⟩,⟨(R (R u121 Z2945 121) u122 122),Z6871,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u79 Z741 79),Z4420,(R Z7696 u64 64),(R u79 Z741 79)⟩,⟨Z1497,(R (R Z5596 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2459,Z6382,Z2459,Z2459⟩,⟨Z3260,Z7190,Z3260,Z3260⟩⟩,⟨⟨Z950,Z4688,Z7834,Z950⟩,⟨(R Z1815 u100 100),(R Z5734 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6545,Z2669,Z2669⟩,⟨Z3501,Z7305,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3760,Z7469,(R u68 Z169 68)⟩,⟨Z1135,Z5290,Z1135,Z1135⟩,⟨(R (R Z2079 u100 100) u103 103),Z6033,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u117 Z2845 117),Z6782,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,Z4156,Z7602,Z493⟩,⟨Z1346,Z5446,Z1346,Z1346⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6261,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u121 Z3037 121),Z6934,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4445 u32 32) u96 96),Z7739,(R u79 Z757 79)⟩,⟨Z1571,(R (R Z5624 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2499,Z6418,Z2499,Z2499⟩,⟨Z3321,Z7213,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5118 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),Z5809,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u100 100),Z6581,(R Z2715 u100 100),(R Z2715 u100 100)⟩,⟨Z3551,(R Z7361 u64 64),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7413,(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),Z5167,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1942 46),Z5878,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2745 117),Z6642,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3801,Z7504,(R Z253 u14 14)⟩,⟨Z1176,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1176,Z1176⟩,⟨Z2191,Z6082,Z2191,Z2191⟩,⟨Z2904,Z6822,Z2904,Z2904⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R (R Z4263 u32 32) u90 90) u96 96),Z7644,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1388,(R (R Z5514 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2401,Z6321,Z2401,Z2401⟩,⟨Z3105,Z6979,Z3105,Z3105⟩⟩,⟨⟨Z859,(R Z4520 u103 103),Z7779,Z859⟩,⟨(R u65 Z1692 65),(R (R Z5649 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,Z6473,Z2583,Z2583⟩,⟨Z3385,Z7248,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3680,Z7431,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5206 u90 90),Z1088,Z1088⟩,⟨Z1986,Z5962,Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6682,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z309 79),Z3839,Z7540,(R u79 Z309 79)⟩,⟨Z1215,(R Z5389 u90 90),Z1215,Z1215⟩,⟨Z2222,Z6189,Z2222,Z2222⟩,⟨(R u57 Z2928 57),Z6853,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4344,(R Z7672 u64 64),(R u78 Z692 78)⟩,⟨Z1450,Z5564,Z1450,Z1450⟩,⟨Z2433,Z6357,Z2433,Z2433⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4632,Z7809,(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5692,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2647,Z6514,Z2647,Z2647⟩,⟨Z3471,Z7278,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3729,Z7453,(R u4 Z149 4)⟩,⟨Z1118,Z5250,Z1118,Z1118⟩,⟨Z2047,Z5997,Z2047,Z2047⟩,⟨(R u53 Z2809 53),Z6753,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R Z7577 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z6230 u64 64),Z2242,Z2242⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4425 u32 32) u96 96) u103 103),Z7706,(R u79 Z745 79)⟩,⟨Z1505,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1505,Z1505⟩,⟨(R u46 Z2467 46),(R Z6398 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3292,Z7194,Z3292,Z3292⟩⟩,⟨⟨Z958,Z4732,(R Z7841 u64 64),Z958⟩,⟨(R u4 Z1825 4),(R Z5743 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,Z6558,Z2689,Z2689⟩,⟨Z3527,Z7329,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,Z7474,(R u1 Z180 1)⟩,⟨Z1153,Z5296,Z1153,Z1153⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6787,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u15 15),Z4175,Z7615,(R Z518 u15 15)⟩,⟨Z1364,(R Z5460 u103 103),Z1364,Z1364⟩,⟨(R u46 Z2304 46),Z6273,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3041 121),Z6939,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4452 u32 32) u96 96),Z7746,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1590,(R (R Z5628 u32 32) u96 96),Z1590,Z1590⟩,⟨(R Z2504 u110 110),Z6430,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3337,Z7221,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5122 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5819,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),(R Z6600 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3570,Z7380,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7417,(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5177,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5903,Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R Z6649 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3808,(R Z7511 u64 64),(R u78 Z263 78)⟩,⟨Z1180,(R Z5355 u90 90),Z1180,Z1180⟩,⟨Z2198,(R Z6098 u64 64),Z2198,Z2198⟩,⟨Z2908,Z6827,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z635 78),(R Z4284 u90 90),(R Z7651 u64 64),(R u78 Z635 78)⟩,⟨Z1392,(R (R Z5519 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2406,Z6330,Z2406,Z2406⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,(R Z4536 u103 103),Z7785,Z879⟩,⟨Z1706,(R Z5657 u103 103),Z1706,Z1706⟩,⟨Z2602,(R Z6489 u64 64),Z2602,Z2602⟩,⟨Z3422,(R Z7256 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,Z7435,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5228,Z1098,Z1098⟩,⟨Z2001,Z5970,Z2001,Z2001⟩,⟨(R u117 Z2782 117),Z6702,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z3866,(R Z7551 u64 64),Z334⟩,⟨(R Z1229 u96 96),(R Z5396 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2226,Z6197,Z2226,Z2226⟩,⟨(R u121 Z2937 121),Z6857,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4368,Z7679,(R u79 Z733 79)⟩,⟨Z1469,Z5586,Z1469,Z1469⟩,⟨(R u79 Z2440 79),Z6364,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3235 u64 64),Z7029,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z935,Z4651,Z7821,Z935⟩,⟨Z1782,(R Z5717 u103 103),Z1782,Z1782⟩,⟨Z2659,(R Z6532 u64 64),Z2659,Z2659⟩,⟨Z3488,Z7285,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3743,Z7458,(R u4 Z153 4)⟩,⟨Z1124,(R Z5261 u103 103),Z1124,Z1124⟩,⟨Z2055,Z6006,Z2055,Z2055⟩,⟨(R u53 Z2819 53),Z6762,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3914,(R Z7587 u64 64),(R u68 Z372 68)⟩,⟨Z1299,(R (R Z5435 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z6237,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),Z6904,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4435 u32 32) u96 96),Z7720,(R u79 Z749 79)⟩,⟨(R u78 Z1534 78),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2485,Z6405,Z2485,Z2485⟩,⟨Z3298,Z7199,Z3298,Z3298⟩⟩,⟨⟨Z967,(R Z5081 u90 90),Z967,Z967⟩,⟨(R u4 Z1833 4),Z5792,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z6564,Z2693,Z2693⟩,⟨Z3534,Z7340,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3783,Z7480,(R u65 Z207 65)⟩,⟨Z1158,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6050,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2883 u64 64),Z6797,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4195,Z7621,(R u4 Z551 4)⟩,⟨Z1370,Z5486,Z1370,Z1370⟩,⟨(R Z2342 u110 110),Z6297,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3086 124),Z6951,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4461 u32 32) u96 96),(R Z7753 u64 64),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1594,(R (R Z5633 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6448 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7228,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5127 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1919 u103 103),Z5833,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2732 53),Z6609,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3583,Z7398,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7422 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),Z5189,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z5918,Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6662,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3827,Z7520,(R u78 Z274 78)⟩,⟨Z1189,(R Z5361 u90 90),Z1189,Z1189⟩,⟨Z2208,Z6173,Z2208,Z2208⟩,⟨(R u57 Z2914 57),Z6833,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z4309 u90 90),Z7660,(R u78 (R u74 Z679 74) 78)⟩,⟨Z1397,Z5528,Z1397,Z1397⟩,⟨Z2413,Z6342,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4596,(R Z7795 u64 64),Z888⟩,⟨Z1735,Z5675,Z1735,Z1735⟩,⟨(R Z2611 u122 122),Z6493,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3428,Z7266,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z7442,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R (R Z5239 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2032,Z5978,Z2032,Z2032⟩,⟨(R u117 Z2786 117),(R Z6712 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3875,Z7558,(R u4 Z341 4)⟩,⟨(R Z1233 u96 96),(R Z5402 u90 90),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,⟨(R u121 Z2941 121),Z6864,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4380 u103 103),(R Z7687 u64 64),(R u79 Z737 79)⟩,⟨Z1474,(R (R Z5591 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2454,Z6373,Z2454,Z2454⟩,⟨Z3247,(R Z7036 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z943,Z4668,(R Z7826 u64 64),Z943⟩,⟨Z1790,(R Z5727 u103 103),Z1790,Z1790⟩,⟨Z2663,Z6537,Z2663,Z2663⟩,⟨Z3495,Z7293,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3753,Z7462,(R u4 Z157 4)⟩,⟨Z1128,(R Z5267 u103 103),Z1128,Z1128⟩,⟨Z2072,Z6021,Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R Z6778 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4139 u32 32) u96 96),Z7594,(R u68 Z379 68)⟩,⟨(R Z1311 u10 10),(R (R Z5439 u32 32) u96 96),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6249,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6914,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4440 u32 32) u96 96),Z7734,(R u79 Z753 79)⟩,⟨Z1553,(R (R Z5619 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2489,Z6412,Z2489,Z2489⟩,⟨(R u124 Z3307 124),Z7204,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5102 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5798,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),(R Z6568 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3546,Z7347,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3789,(R Z7487 u64 64),(R u65 Z214 65)⟩,⟨Z1163,(R Z5336 u90 90),Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6058,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,Z6804,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4204 u32 32) u96 96),(R Z7631 u64 64),(R u4 Z564 4)⟩,⟨Z1375,Z5493,Z1375,Z1375⟩,⟨Z2347,Z6305,Z2347,Z2347⟩,⟨(R u124 Z3096 124),(R Z6958 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4467 u32 32) u96 96),(R Z7758 u64 64),(R u1 Z814 1)⟩,⟨(R u79 Z1598 79),(R (R Z5638 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6454,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,Z7236,Z3372,Z3372⟩⟩,⟨⟨(R u68 Z1012 68),Z5134,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1929 46),Z5839,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2737 117),Z6621,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3591,Z7403,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,Z7409,(R u1 Z6 1)⟩,⟨Z1023,(R Z5147 u103 103),Z1023,Z1023⟩,⟨(R u46 Z1938 46),Z5855,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2742 117),Z6630,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3797,(R Z7500 u64 64),(R Z249 u14 14)⟩,⟨Z1172,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1172,Z1172⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6074,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z2901,Z6818,Z2901,Z2901⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4252,Z7641,(R (R Z622 u14 14) u15 15)⟩,⟨Z1384,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1384,Z1384⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),Z6316,(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z6970 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4491,(R Z7768 u64 64),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),(R (R Z5645 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2577,Z6466,Z2577,Z2577⟩,⟨Z3380,Z7243,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,Z7427,(R u65 Z33 65)⟩,⟨Z1078,(R Z5202 u90 90),Z1078,Z1078⟩,⟨(R Z1976 u110 110),Z5953,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2759 53),Z6677,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3833,(R Z7530 u64 64),(R Z303 u15 15)⟩,⟨Z1209,(R Z5383 u90 90),Z1209,Z1209⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨(R u57 Z2921 57),Z6846,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4328 u103 103),Z7668,(R u78 Z686 78)⟩,⟨(R u124 Z1429 124),Z5555,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2426 u15 15),Z6350,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7015 u64 64),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z4620,Z7805,(R (R Z911 u66 66) u90 90)⟩,⟨Z1744,Z5687,Z1744,Z1744⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3446,Z7275,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3725,Z7450,(R u4 Z146 4)⟩,⟨Z1115,(R (R Z5245 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2042,Z5990,Z2042,Z2042⟩,⟨Z2806,Z6749,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z352 4),Z3881,Z7572,(R u4 Z352 4)⟩,⟨(R u57 Z1244 57),(R Z5411 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z6224,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6872,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4421 u32 32) u96 96),Z7699,(R u79 Z742 79)⟩,⟨Z1498,(R (R Z5597 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2461,Z6390,Z2461,Z2461⟩,⟨Z3261,Z7191,Z3261,Z3261⟩⟩,⟨⟨Z952,Z4704,Z7835,Z952⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5736 u103 103),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2672,Z6546,Z2672,Z2672⟩,⟨Z3503,Z7312,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z174 u66 66) 68) u76 76) u100 100),Z3762,Z7471,(R (R (R u68 (R Z174 u66 66) 68) u76 76) u100 100)⟩,⟨Z1137,Z5292,Z1137,Z1137⟩,⟨(R (R Z2081 u100 100) u103 103),Z6034,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u117 Z2847 117),Z6784,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4164,(R Z7604 u64 64),(R Z514 u15 15)⟩,⟨Z1347,Z5447,Z1347,Z1347⟩,⟨Z2295,Z6262,Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z6935,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z758,(R (R Z4447 u32 32) u96 96),(R Z7740 u64 64),Z758⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5625 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2500,Z6422,Z2500,Z2500⟩,⟨Z3323,(R Z7214 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5119 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z5813,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),Z6590,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,Z7367,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7414,(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),Z5168,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1944 46),Z5894,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u117 Z2747 117),Z6644,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3803,Z7506,(R Z254 u14 14)⟩,⟨Z1177,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1177,Z1177⟩,⟨Z2193,Z6093,Z2193,Z2193⟩,⟨Z2905,Z6823,Z2905,Z2905⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R (R Z4264 u32 32) u90 90) u96 96),Z7646,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1389,(R (R Z5515 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z864,(R Z4524 u103 103),(R Z7781 u64 64),Z864⟩,⟨(R u65 Z1698 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3386,Z7251,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3682,Z7432,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R Z5209 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1990,Z5965,Z1990,Z1990⟩,⟨(R u53 Z2763 53),(R Z6685 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3841,Z7544,(R u79 Z315 79)⟩,⟨Z1218,(R Z5390 u90 90),Z1218,Z1218⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u57 Z2929 57),Z6854,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z4352,Z7675,(R u78 (R u74 Z695 74) 78)⟩,⟨Z1455,Z5568,Z1455,Z1455⟩,⟨(R u79 Z2434 79),Z6358,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3232 u64 64),Z7025,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z4636,(R Z7811 u64 64),(R (R Z916 u66 66) u90 90)⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨Z2648,Z6522,Z2648,Z2648⟩,⟨Z3472,Z7280,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3732,Z7454,(R u4 Z150 4)⟩,⟨Z1119,Z5251,Z1119,Z1119⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨(R u53 Z2810 53),Z6756,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,Z7578,(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R (R Z5431 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2247,(R Z6232 u64 64),Z2247,Z2247⟩,⟨(R u57 Z3010 57),(R Z6877 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4427 u32 32) u96 96) u103 103),Z7710,(R u79 Z746 79)⟩,⟨Z1507,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1507,Z1507⟩,⟨(R u46 Z2469 46),(R Z6400 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3293,Z7195,Z3293,Z3293⟩⟩,⟨⟨Z961,(R (R Z5060 u32 32) u96 96),(R Z7842 u64 64),Z961⟩,⟨(R u4 Z1827 4),(R Z5748 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2690 u60 60),Z6560,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3528,Z7335,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3778,Z7476,(R u1 Z186 1)⟩,⟨Z1155,Z5297,Z1155,Z1155⟩,⟨(R u57 Z2099 57),Z6045,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2880 u64 64),Z6788,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4187,Z7616,(R Z519 u15 15)⟩,⟨Z1367,(R Z5462 u103 103),Z1367,Z1367⟩,⟨Z2306,Z6285,Z2306,Z2306⟩,⟨(R u124 Z3083 124),Z6940,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4453 u32 32) u96 96),(R Z7747 u64 64),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u79 Z1591 79),(R (R Z5630 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2506 u110 110),Z6441,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3341,Z7224,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5123 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5821,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),Z6601,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3575,Z7385,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z7418,(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),Z5179,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z5906,Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z6650 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z264,Z3809,Z7512,Z264⟩,⟨Z1181,(R Z5356 u90 90),Z1181,Z1181⟩,⟨Z2202,(R Z6099 u64 64),Z2202,Z2202⟩,⟨Z2909,(R Z6828 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z639 79),(R Z4287 u90 90),Z7654,(R u79 Z639 79)⟩,⟨Z1393,(R (R Z5520 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2407,Z6337,Z2407,Z2407⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6992,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,(R Z4548 u103 103),(R Z7786 u64 64),Z882⟩,⟨Z1712,(R Z5659 u103 103),Z1712,Z1712⟩,⟨(R Z2607 u122 122),(R Z6490 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3424,Z7259,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,Z7436,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R (R Z5235 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2003,Z5973,Z2003,Z2003⟩,⟨(R u117 Z2783 117),(R Z6706 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3868,Z7554,(R u4 Z335 4)⟩,⟨(R Z1230 u96 96),(R Z5397 u90 90),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2230,Z6201,Z2230,Z2230⟩,⟨(R u121 Z2938 121),Z6860,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4369 u32 32) u96 96),Z7680,(R u79 Z734 79)⟩,⟨Z1470,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1470,Z1470⟩,⟨(R u79 Z2443 79),Z6365,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3237,(R Z7030 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z938,Z4652,(R Z7822 u64 64),Z938⟩,⟨Z1787,(R Z5721 u103 103),Z1787,Z1787⟩,⟨Z2660,Z6533,Z2660,Z2660⟩,⟨Z3489,(R Z7286 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3745,Z7459,(R u4 Z154 4)⟩,⟨Z1125,(R Z5263 u103 103),Z1125,Z1125⟩,⟨Z2056,Z6009,Z2056,Z2056⟩,⟨(R u53 Z2820 53),(R Z6763 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3922 u32 32) u96 96),Z7588,(R u68 Z373 68)⟩,⟨Z1303,(R (R Z5436 u32 32) u96 96),Z1303,Z1303⟩,⟨(R (R Z2265 u42 42) u60 60),Z6238,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u57 Z3014 57),Z6909,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4436 u32 32) u96 96),Z7721,(R u79 Z750 79)⟩,⟨(R u78 Z1536 78),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2486,Z6406,Z2486,Z2486⟩,⟨(R u124 Z3301 124),Z7200,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z968,(R Z5084 u90 90),Z968,Z968⟩,⟨(R u4 Z1834 4),Z5794,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2694 124),(R Z6565 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3538,Z7341,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3784,Z7481,(R u65 Z208 65)⟩,⟨Z1160,(R Z5315 u90 90),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6053,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2890,Z6798,Z2890,Z2890⟩⟩,⟨⟨(R u4 Z554 4),Z4196,(R Z7622 u64 64),(R u4 Z554 4)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R Z2344 u110 110),Z6298,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3087 124),Z6953,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4463 u32 32) u96 96),Z7754,(R u79 (R u78 Z788 78) 79)⟩,⟨(R u79 Z1595 79),(R (R Z5634 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6449,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z7230,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z1006 68),Z5130,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u53 Z2734 53),Z6610,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3585,Z7399,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7423,(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1971 u110 110),Z5922,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2755 53),Z6666,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z277 u66 66),Z3828,(R Z7521 u64 64),(R Z277 u66 66)⟩,⟨(R Z1203 u32 32),(R (R Z5369 u90 90) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2209,Z6174,Z2209,Z2209⟩,⟨(R u57 Z2917 57),Z6837,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4312 u90 90),Z7661,(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),(R Z5535 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2415,(R Z6345 u64 64),Z2415,Z2415⟩,⟨Z3158,Z7006,Z3158,Z3158⟩⟩,⟨⟨Z891,Z4600,(R Z7796 u64 64),Z891⟩,⟨(R Z1736 u42 42),Z5680,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z6494,Z2613,Z2613⟩,⟨Z3430,Z7269,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3718,Z7444,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z5240 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2033,Z5981,Z2033,Z2033⟩,⟨(R u117 Z2787 117),Z6716,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3876,(R Z7560 u64 64),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),(R Z5404 u90 90),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨(R u121 Z2942 121),Z6866,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4392,Z7688,(R u79 Z738 79)⟩,⟨Z1484,(R (R Z5592 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u46 Z2455 46),Z6374,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3257,Z7185,Z3257,Z3257⟩⟩,⟨⟨Z944,Z4672,Z7830,Z944⟩,⟨Z1805,(R Z5728 u103 103),Z1805,Z1805⟩,⟨Z2665,Z6538,Z2665,Z2665⟩,⟨Z3496,Z7297,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3754,Z7465,(R u4 Z158 4)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨Z2076,Z6022,Z2076,Z2076⟩,⟨(R u117 Z2834 117),Z6779,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z384,(R (R Z4140 u32 32) u96 96),Z7595,Z384⟩,⟨(R Z1313 u10 10),(R (R Z5441 u32 32) u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u106 Z2269 106),Z6253,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6916 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4441 u32 32) u96 96),Z7735,(R u79 Z754 79)⟩,⟨Z1564,(R (R Z5620 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2490,Z6413,Z2490,Z2490⟩,⟨(R Z3314 u96 96),Z7207,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u4 Z976 4),Z5111,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u124 Z2703 124),Z6569,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3547,Z7353,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3791,(R Z7488 u64 64),(R u65 Z218 65)⟩,⟨Z1164,(R Z5338 u90 90),Z1164,Z1164⟩,⟨(R u121 Z2126 121),Z6061,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2896,(R Z6805 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z566 4),Z4220,(R Z7632 u64 64),(R u4 Z566 4)⟩,⟨Z1376,Z5494,Z1376,Z1376⟩,⟨(R u46 Z2350 46),Z6306,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3097 124),Z6961,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z833,(R (R Z4468 u32 32) u96 96),Z7760,Z833⟩,⟨(R u79 Z1599 79),(R (R Z5639 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6457,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R Z7237 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z1013 68),Z5137,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1931,Z5841,Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z6622,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3593,Z7404,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3609,(R Z7410 u64 64),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),Z5161,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u46 Z1939 46),Z5865,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2743 117),Z6633,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3799,Z7501,(R Z250 u14 14)⟩,⟨Z1174,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6078,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z2902,Z6820,Z2902,Z2902⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4256 u90 90),(R Z7642 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1386,(R (R Z5512 u32 32) u96 96),Z1386,Z1386⟩,⟨(R u46 (R (R Z2371 u14 14) u42 42) 46),Z6317,(R u46 (R (R Z2371 u14 14) u42 42) 46),(R u46 (R (R Z2371 u14 14) u42 42) 46)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6972,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4499,Z7770,(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),(R (R Z5646 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2581,Z6469,Z2581,Z2581⟩,⟨Z3382,Z7246,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3675,Z7428,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1081,(R Z5203 u90 90),Z1081,Z1081⟩,⟨Z1982,Z5954,Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z6678,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3835,Z7536,(R Z306 u15 15)⟩,⟨Z1211,(R Z5386 u90 90),Z1211,Z1211⟩,⟨Z2219,Z6185,Z2219,Z2219⟩,⟨(R u57 Z2922 57),(R Z6847 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4336,Z7670,(R u78 (R u74 Z689 74) 78)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5557,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2428,Z6353,Z2428,Z2428⟩,⟨(R Z3208 u110 110),Z7020,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z913 u66 66),Z4624,Z7806,(R Z913 u66 66)⟩,⟨(R u106 Z1746 106),Z5688,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3469,Z7276,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3726,Z7451,(R u4 Z147 4)⟩,⟨Z1116,(R (R Z5246 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2044,Z5993,Z2044,Z2044⟩,⟨(R u53 Z2807 53),Z6750,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,Z7575,(R u4 Z353 4)⟩,⟨(R u57 Z1248 57),(R Z5414 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2240,Z6225,Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R Z6873 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4423 u32 32) u96 96),Z7702,(R u79 Z743 79)⟩,⟨Z1499,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1499,Z1499⟩,⟨Z2463,Z6393,Z2463,Z2463⟩,⟨Z3263,Z7192,Z3263,Z3263⟩⟩,⟨⟨Z954,Z4708,(R Z7836 u64 64),Z954⟩,⟨(R Z1817 u103 103),(R Z5737 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2678,Z6549,Z2678,Z2678⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3763,Z7472,Z175⟩,⟨Z1146,Z5293,Z1146,Z1146⟩,⟨(R Z2082 u100 100),Z6037,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2857 u103 103),Z6785,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z515 u15 15),Z4167,Z7606,(R Z515 u15 15)⟩,⟨Z1349,Z5452,Z1349,Z1349⟩,⟨(R u46 Z2299 46),Z6266,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3039 121),Z6937,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4448 u32 32) u96 96),Z7742,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5626 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3325,Z7217,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5120 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z5817,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),Z6592,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,Z7371,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z7415,(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),Z5170,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1947,Z5898,Z1947,Z1947⟩,⟨(R u117 Z2748 117),Z6645,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3805,Z7509,(R u78 Z256 78)⟩,⟨Z1178,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1178,Z1178⟩,⟨Z2194,Z6094,Z2194,Z2194⟩,⟨Z2906,Z6824,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4272 u90 90) u103 103),Z7649,(R u78 Z633 78)⟩,⟨Z1390,(R (R Z5516 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2403,Z6326,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6986,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z873,(R Z4528 u103 103),Z7782,Z873⟩,⟨(R u65 Z1700 65),(R Z5655 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6485,Z2598,Z2598⟩,⟨Z3388,Z7254,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z88,Z3683,(R Z7433 u64 64),Z88⟩,⟨Z1093,Z5215,Z1093,Z1093⟩,⟨Z1995,Z5966,Z1995,Z1995⟩,⟨(R u117 Z2780 117),(R Z6686 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3854,Z7547,(R u79 Z321 79)⟩,⟨Z1221,(R Z5393 u90 90),Z1221,Z1221⟩,⟨Z2224,Z6193,Z2224,Z2224⟩,⟨(R u121 Z2935 121),(R Z6855 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4364,Z7676,(R (R u78 Z702 78) u110 110)⟩,⟨Z1461,Z5570,Z1461,Z1461⟩,⟨(R u79 Z2437 79),Z6361,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R Z3233 u64 64),(R Z7026 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z917,Z4644,Z7818,Z917⟩,⟨Z1770,Z5703,Z1770,Z1770⟩,⟨Z2649,Z6525,Z2649,Z2649⟩,⟨Z3475,Z7281,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3733,Z7455,(R u4 Z151 4)⟩,⟨Z1122,Z5256,Z1122,Z1122⟩,⟨Z2052,Z6001,Z2052,Z2052⟩,⟨(R u53 Z2817 53),Z6758,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,Z7582,(R u68 Z367 68)⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R (R Z5432 u32 32) u96 96) u103 103),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨Z2249,Z6233,Z2249,Z2249⟩,⟨(R u57 Z3011 57),(R Z6882 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4428 u32 32) u96 96) u103 103),Z7712,(R u79 Z747 79)⟩,⟨Z1509,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1509,Z1509⟩,⟨Z2472,Z6401,Z2472,Z2472⟩,⟨(R u124 Z3295 124),Z7196,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z964,Z5061,(R Z7847 u64 64),Z964⟩,⟨(R u4 Z1828 4),(R Z5749 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2691 u60 60),Z6561,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3530,Z7337,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,Z7477,(R u65 Z202 65)⟩,⟨Z1156,Z5303,Z1156,Z1156⟩,⟨(R u57 Z2100 57),Z6046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),Z6791,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z538 79),Z4188,(R Z7617 u64 64),(R u79 Z538 79)⟩,⟨Z1368,Z5481,Z1368,Z1368⟩,⟨Z2321,Z6293,Z2321,Z2321⟩,⟨(R u124 Z3084 124),Z6944,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4455 u32 32) u96 96),Z7748,(R (R Z783 u15 15) u32 32)⟩,⟨Z1592,(R (R Z5631 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,⟨Z3351,(R Z7226 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5125 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z5822,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6602,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,Z7386,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3639,Z7420,(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),Z5183,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1962,Z5910,Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R Z6652 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3823,Z7514,(R u78 Z268 78)⟩,⟨Z1182,(R Z5357 u90 90),Z1182,Z1182⟩,⟨Z2204,(R Z6100 u64 64),Z2204,Z2204⟩,⟨Z2910,Z6831,Z2910,Z2910⟩⟩,⟨⟨(R u79 Z640 79),(R Z4288 u90 90),Z7657,(R u79 Z640 79)⟩,⟨Z1394,(R Z5521 u103 103),Z1394,Z1394⟩,⟨Z2409,Z6338,Z2409,Z2409⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6995,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,(R Z4552 u103 103),Z7788,Z885⟩,⟨Z1724,(R Z5662 u103 103),Z1724,Z1724⟩,⟨(R Z2608 u122 122),(R Z6491 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3425,Z7262,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,Z7438,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u117 Z2784 117),(R Z6708 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3873,Z7555,(R u4 Z339 4)⟩,⟨Z1231,(R Z5398 u90 90),Z1231,Z1231⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨(R u121 Z2939 121),Z6861,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4371 u32 32) u96 96),(R Z7681 u64 64),(R u79 Z735 79)⟩,⟨Z1471,(R (R Z5589 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u79 Z2446 79),Z6369,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3243,Z7034,Z3243,Z3243⟩⟩,⟨⟨Z940,Z4656,Z7824,Z940⟩,⟨Z1788,(R Z5724 u103 103),Z1788,Z1788⟩,⟨Z2661,Z6534,Z2661,Z2661⟩,⟨Z3491,Z7290,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3746,(R Z7460 u64 64),(R u4 Z155 4)⟩,⟨Z1126,(R Z5264 u103 103),Z1126,Z1126⟩,⟨Z2070,Z6010,Z2070,Z2070⟩,⟨(R u53 Z2821 53),Z6770,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4132,Z7589,(R u68 Z377 68)⟩,⟨(R Z1309 u10 10),(R (R Z5437 u32 32) u96 96),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6241,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 Z3015 57),Z6910,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4437 u32 32) u96 96),(R Z7722 u64 64),(R u79 Z751 79)⟩,⟨(R u78 Z1546 78),(R (R Z5617 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2487,Z6409,Z2487,Z2487⟩,⟨(R u124 Z3302 124),(R Z7201 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z969,(R (R Z5089 u32 32) u96 96),Z969,Z969⟩,⟨(R u4 Z1836 4),Z5795,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2697 124),(R Z6566 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3540,(R Z7342 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3786,(R Z7482 u64 64),(R u65 Z212 65)⟩,⟨Z1161,(R Z5325 u90 90),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6054,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2892,Z6800,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z555 4),Z4199,Z7625,(R u4 Z555 4)⟩,⟨Z1373,Z5490,Z1373,Z1373⟩,⟨(R Z2345 u110 110),Z6301,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3088 124),Z6956,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4464 u32 32) u96 96),Z7756,(R u79 Z793 79)⟩,⟨(R u79 Z1596 79),(R (R Z5636 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6450,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z1008 68),Z5131,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1926 46),Z5837,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2735 53),Z6617,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3586,Z7400,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,Z7424,(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z5197 u90 90) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1972 u110 110),Z5934,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2756 53),(R Z6669 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z281,Z3829,Z7522,Z281⟩,⟨Z1205,(R (R Z5371 u90 90) u103 103),Z1205,Z1205⟩,⟨Z2210,Z6177,Z2210,Z2210⟩,⟨(R u57 Z2918 57),Z6839,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4315,Z7665,(R u78 Z681 78)⟩,⟨(R Z1418 u60 60),(R Z5536 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2418,(R Z6346 u64 64),Z2418,Z2418⟩,⟨(R Z3180 u64 64),(R Z7008 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4604,Z7797,Z894⟩,⟨(R Z1737 u42 42),Z5681,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2623,Z6501,Z2623,Z2623⟩,⟨Z3441,Z7270,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3719,Z7445,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R Z5241 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2036,Z5982,Z2036,Z2036⟩,⟨(R u117 Z2788 117),Z6719,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3877,(R Z7565 u64 64),(R u4 Z346 4)⟩,⟨Z1235,(R Z5407 u90 90),Z1235,Z1235⟩,⟨Z2236,Z6213,Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z6867,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4396,Z7689,(R u79 Z739 79)⟩,⟨Z1495,(R (R Z5593 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2456 46),Z6378,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3258,Z7188,Z3258,Z3258⟩⟩,⟨⟨Z945,Z4676,(R Z7831 u64 64),Z945⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5730 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2666,Z6541,Z2666,Z2666⟩,⟨Z3498,Z7299,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,Z7466,(R u68 Z160 68)⟩,⟨Z1132,Z5285,Z1132,Z1132⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6026 u64 64),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u117 Z2836 117),Z6780,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4143,(R Z7596 u64 64),(R u1 Z398 1)⟩,⟨(R Z1314 u10 10),(R (R Z5442 u32 32) u96 96),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6254,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6917,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4443 u32 32) u96 96),Z7736,(R u79 Z755 79)⟩,⟨Z1566,(R (R Z5621 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2497,Z6414,Z2497,Z2497⟩,⟨Z3317,Z7209,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5115 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z5805,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2707 124),Z6570,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3548,Z7354,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3793,Z7489,(R u65 Z219 65)⟩,⟨Z1165,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1165,Z1165⟩,⟨(R u106 Z2164 106),Z6062,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2897,Z6812,Z2897,Z2897⟩⟩,⟨⟨Z599,Z4228,Z7633,Z599⟩,⟨Z1377,Z5501,Z1377,Z1377⟩,⟨(R u46 Z2351 46),Z6309,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3098 124),Z6964,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4472 u103 103),(R Z7762 u64 64),(R u65 Z840 65)⟩,⟨(R Z1601 u96 96),(R (R Z5641 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6461,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,Z7238,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5141 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1933 46),Z5846,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2739 117),(R Z6625 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3594,Z7405,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38778 ok38778)
