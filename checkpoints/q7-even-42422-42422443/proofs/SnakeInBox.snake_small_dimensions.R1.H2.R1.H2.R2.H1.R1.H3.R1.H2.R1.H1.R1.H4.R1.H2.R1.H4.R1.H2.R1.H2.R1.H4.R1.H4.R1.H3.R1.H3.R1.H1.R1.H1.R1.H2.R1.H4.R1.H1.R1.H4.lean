import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s32907 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 1026919682631073957) (lf 98966650126366) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 11953832472922519257092) (lf 1135024762163822678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980484325) (lf 7305649321597894688782) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217805837) (lf 229381) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150620983040286703660) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758518798) (lf 124804636803094) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 111830139851395718072385586) (lf 6936696432321592819738) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253523) (lf 16643981319) (lf 1253523) (lf 1253523)) (node (lf 1080961229026328744) (lf 12482723894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 50033349713947) (lf 1022421580829409328) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089207) (lf 7305766425083811184672) (lf 2089207) (lf 2089207))) (node (node (lf 10551681742394114621454) (lf 102261024309276) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 94905178115550791936065562) (lf 125358016593996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66528037642341) (lf 693631314334793740) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 8560226102284798001212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 126454441230366) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 1022395190134030348) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449731119) (lf 8560145012202737745934) (lf 7449731119) (lf 7449731119))) (node (node (lf 81604190059559036492267526) (lf 837756401169678366) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 117659421818926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 6936804518712649908250) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 1144046255808168048) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 112156629106742) (lf 33538930286643) (lf 33538930286643)) (node (lf 139652339712158) (lf 138001326309436) (lf 139652339712158) (lf 139652339712158)) (node (lf 16913465584) (lf 6936804524210208047140) (lf 16913465584) (lf 16913465584))) (node (node (lf 12819095703) (lf 927853678659469340) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 14362083414) (lf 1548349) (lf 1548349)) (node (lf 136904835899593) (lf 747674509863337996) (lf 136904835899593) (lf 136904835899593)) (lf 3522869))) (node (node (node (lf 139269) (lf 3441009) (lf 139269) (lf 139269)) (node (lf 12416524453) (lf 98967589650476) (lf 12416524453) (lf 12416524453)) (node (lf 127557309112518) (lf 1022399588314824718) (lf 127557309112518) (lf 127557309112518)) (node (lf 13577312605488510992464) (lf 6936696430122569564182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1187857) (lf 11677319175) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 9372062977818008420398) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595473) (lf 137999447261216) (lf 132505178595473) (lf 132505178595473)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 927836086473162780) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 1144050653250650166) (lf 34638441930775) (lf 34638441930775)) (node (lf 64328208785445) (lf 15234433092) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260685) (lf 936839987864404006) (lf 3260685) (lf 3260685))) (node (node (lf 10805821584) (lf 126450683035676) (lf 10805821584) (lf 10805821584)) (node (lf 139100905971885) (lf 16643981408) (lf 139100905971885) (lf 139100905971885)) (node (lf 811051) (lf 7674701295563557027852) (lf 811051) (lf 811051)) (lf 3195197))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 125355869110316) (lf 12550791339) (lf 12550791339)) (node (lf 12249124497688531386380) (lf 124804099932174) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057660081) (lf 6936804516513626652694) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456909) (lf 13825064965) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688745) (lf 138550545711156) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104419557713788998) (lf 1044959919126413348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056379) (lf 7674638256163890004000) (lf 2056379) (lf 2056379))) (node (node (lf 33537051025421) (lf 98962086723612) (lf 33537051025421) (lf 33537051025421)) (node (lf 11511308765289616048152) (lf 102261024571450) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 131407277777095) (lf 7010402336126691033100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 7674692312553558081592) (lf 3490077) (lf 3490077))) (node (node (lf 55528894341157) (lf 1080990361923141660) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216607263) (lf 139654620758136) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663147) (lf 6125012664882062114830) (lf 1663147) (lf 1663147)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 1035914782559354910) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 126450683084890) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484269) (lf 7010555459613533536270) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017453136398098436) (lf 113258757996572) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511141) (lf 837765192095285294) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 1130491477735243802) (lf 14027448519) (lf 14027448519)) (node (lf 2056419) (lf 6936714446720102334490) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 17046683655) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1135009369000722486) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 1044959919931719728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783983) (lf 891800691847757856) (lf 17114783983) (lf 17114783983))) (node (node (lf 105014166282395) (lf 1144016568389681180) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648939) (lf 138552156323916) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205353373736) (lf 6789122472035066576908) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 8560181067388035842110) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 139648580960286) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 1022407284762116108) (lf 5436416071) (lf 5436416071)) (node (lf 16175194287) (lf 5903651740395191353366) (lf 16175194287) (lf 16175194287))) (node (node (lf 87420906365067) (lf 927828393717252126) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189349391) (lf 126455514972206) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418185) (lf 1022407286104293408) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 7010609509406131847194) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 918821190502694940) (lf 3825475609) (lf 3825475609)) (node (lf 11363716797751741530148) (lf 1035945568885194806) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 193520556703776) (lf 124807186939964) (lf 193520556703776) (lf 193520556703776)) (node (lf 3416479) (lf 7674701308757696561188) (lf 3416479) (lf 3416479))) (node (node (lf 18144022470681) (lf 1080976068271767580) (lf 18144022470681) (lf 18144022470681)) (node (lf 33539064438813) (lf 138552827412566) (lf 33539064438813) (lf 33539064438813)) (node (lf 9150666052579048063144) (lf 7010555458514021908492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178809))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 94564442882092) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 1022405085873045518) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488242360368) (lf 720658409657204758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435957263) (lf 102263641554998) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904807) (lf 102266661453876) (lf 105015105904807) (lf 105015105904807)) (node (lf 941365585509941392) (lf 124805307891744) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466033208) (lf 8560027928508030550048) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 85232590831888008332066826) (lf 1035922479140667420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93696104730989123407855654) (lf 12482986042) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 107598678058756990325784612) (lf 1044959921408114758) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211535) (lf 8560118009296671146032) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 139646433181724) (lf 2885984291) (lf 2885984291)) (node (lf 1135011022429913260) (lf 131956697071716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1941731) (lf 1044912086343778316) (lf 1941731) (lf 1941731)) (lf 3350935))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 138550008840236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 1130488178931875862) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174948529) (lf 7010609507207108591638) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027202705) (lf 737285) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 8855364995867386429492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430036119) (lf 1130506871703568422) (lf 14430036119) (lf 14430036119)) (node (lf 1711436586065756220) (lf 7010591498306157215776) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1279055281669775372) (lf 102258474139676) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 136351858458792) (lf 1080966172667281466) (lf 136351858458792) (lf 136351858458792)) (node (lf 135805189808295) (lf 5903633720499123699724) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 8560226100085774745656) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414894044227608580) (lf 1135039055815114780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551768223) (lf 8412679180088710447180) (lf 140200551768223) (lf 140200551768223)) (node (lf 7584194637) (lf 7010456380421731205134) (lf 7584194637) (lf 7584194637)) (lf 3490127)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 8855274911780210950174) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393167559) (lf 1117019159478976602) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523751535) (lf 7010591488410552565774) (lf 8523751535) (lf 8523751535))) (node (node (lf 112711552868493) (lf 125351036682247) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 1144009971319881774) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027448463) (lf 1022418280818081818) (lf 14027448463) (lf 14027448463)) (node (lf 8389599349) (lf 7010510430214329516058) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546404981246148614) (lf 1144031962157006934) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 737334) (lf 3959873587) (lf 3959873587)) (node (lf 17114521807) (lf 124806918340664) (lf 17114521807) (lf 17114521807)) (node (lf 17114833137) (lf 8560181050895361425440) (lf 17114833137) (lf 17114833137))) (node (node (lf 105014166282383) (lf 737308) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276699) (lf 13825212494) (lf 105015911276699) (lf 105015911276699)) (node (lf 136905372803303) (lf 7305631306099873546252) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 108857557303364) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 86867861782558) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1022420478901846028) (lf 5973286981) (lf 5973286981)) (node (lf 17114718415) (lf 6936669408524805292054) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 1080950781048127518) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637770711055) (lf 139649654702126) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 1022413883174158368) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 855768596159643674) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805780631) (lf 1080950779503951900) (lf 10805780631) (lf 10805780631)) (node (lf 12685058227) (lf 131948912263222) (lf 12685058227) (lf 12685058227)) (node (lf 843875) (lf 1022425979815510078) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 6936804525309719674918) (lf 3178761) (lf 3178761))) (node (node (lf 53328528777233) (lf 1035941170838618140) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570810925) (lf 15435874394) (lf 68723570810925) (lf 68723570810925)) (node (lf 9150666052578913616040) (lf 6936804511016068513804) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3408249) (lf 1646727) (lf 1646727)) (node (lf 3154468899) (lf 837764095133827116) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 132507192074417) (lf 6936723451720333836310) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 12482723845) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 113261777895476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1022408385884373028) (lf 6107619411) (lf 6107619411)) (node (lf 16712016057) (lf 7010510433512864399392) (lf 16712016057) (lf 16712016057))) (node (node (lf 102815008776331) (lf 1144008871808172060) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (node (lf 1062977070778040484) (lf 1130531063778312272) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162391) (lf 7674692308155511570480) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 136347495694364) (lf 12013838499) (lf 12013838499)) (node (lf 34638576148511) (lf 131956831289446) (lf 34638576148511) (lf 34638576148511)) (node (lf 1958115) (lf 6493929531958414721038) (lf 1958115) (lf 1958115)) (lf 3227973))) (node (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 8855364991469339918380) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1022408384944848918) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 8560136009401529499670) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 786439) (lf 5570256915) (lf 5570256915)) (node (lf 97318524526761) (lf 1116991671688183860) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 1022431475763118118) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980484285) (lf 8560118000500578123808) (lf 16980484285) (lf 16980484285))) (node (node (lf 34636831121435) (lf 126450682740764) (lf 34636831121435) (lf 34636831121435)) (node (lf 1116994424494424216) (lf 9298239979323086733370) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076843046387410583718) (lf 7010438364923710062604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 855787289199493180) (lf 3195173) (lf 3195173))) (node (node (lf 125906229436579) (lf 1144052852273938460) (lf 125906229436579) (lf 125906229436579)) (node (lf 1144019321196232862) (lf 112156629221452) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7315693613) (lf 6493974567954688507918) (lf 7315693613) (lf 7315693613)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 1080990361923141728) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 846754801177296910) (lf 7449927759) (lf 7449927759))) (node (node (lf 112161729937549) (lf 136348502523932) (lf 112161729937549) (lf 112161729937549)) (node (lf 130304812884109) (lf 9150422825756193669166) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 1130507970409906202) (lf 16040714439) (lf 16040714439)) (node (lf 8389566517) (lf 7010555466210603302938) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 139647037456474) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 16107044918) (lf 12550824099) (lf 12550824099)) (node (lf 17047404750) (lf 124806918504504) (lf 17047404750) (lf 17047404750)) (node (lf 139654890193136) (lf 8560036937906308562980) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 105014032031887) (lf 16107044892) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 136353267253326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835915945) (lf 738667309266403340) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 127550328864836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 1144001175227203614) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 1974385) (lf 6051252714582900473878) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 810742494416699399) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524510375) (lf 1080959575597514798) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461164236816) (lf 1130506871300915232) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114783975) (lf 8560181047596826542106) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 94561624227868) (lf 12416458905) (lf 12416458905)) (node (lf 12416622757) (lf 1117019159478976566) (lf 12416622757) (lf 12416622757)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 7674692302657953431590) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164750401552) (lf 1144027563506122780) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11658900734476825231388) (lf 17046683738) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 909411) (lf 7010609501709550452748) (lf 909411) (lf 909411)) (lf 3440955))) (node (node (node (lf 1384601) (lf 3506553) (lf 1384601) (lf 1384601)) (node (lf 11611234467) (lf 113261241024556) (lf 11611234467) (lf 11611234467)) (node (lf 927853687049044106) (lf 124804099768334) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177961) (lf 6789194535126662774806) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715087) (lf 1080966174210916410) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 125356405981236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106587159) (lf 124805576163364) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007707) (lf 6789194540624220913696) (lf 1007707) (lf 1007707))) (node (node (lf 102265185853578) (lf 98959670804508) (lf 102265185853578) (lf 102265185853578)) (node (lf 11511025036863824265240) (lf 8855364999165921312826) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 57731273252903) (lf 5682236762817187397644) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 936845485422542896) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 1080989262411497500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705567) (lf 136355548954736) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787)) (lf 3260743))) (node (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 1080958476085837868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 1022421579084578838) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 936831191771381782) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 16107044869) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849681) (lf 9371972909123995729972) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210438467608) (lf 1044959919260631078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529086) (lf 7674692299359418548256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 17044242358287) (lf 139646432886812) (lf 17044242358287) (lf 17044242358287)) (node (lf 33539064487963) (lf 113263388508236) (lf 33539064487963) (lf 33539064487963)) (node (lf 66527500755045) (lf 6789095450437302304780) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162407) (lf 1044938474622844988) (lf 3162407) (lf 3162407))) (node (node (lf 810742502202319010) (lf 9150359766565317345310) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5570601027) (lf 9150611993433217990732) (lf 5570601027) (lf 5570601027)) (node (lf 16175177957) (lf 7305631307199385174030) (lf 16175177957) (lf 16175177957)) (lf 3227993))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 10603642910) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 8486529212276024311894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676941) (lf 6936723447322287325198) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 229383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 9298239971626505338924) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920480632667160590) (lf 137998776336406) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056439) (lf 7010483408616565243930) (lf 2056439) (lf 2056439))) (node (node (lf 1482899) (lf 16912449541) (lf 1482899) (lf 1482899)) (node (lf 1080961229026328720) (lf 963872580610506806) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558312547387064394) (lf 124806381469744) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783935) (lf 7674701306558673305632) (lf 17114783935) (lf 17114783935))) (node (node (lf 10551816850933027127318) (lf 1080966172666970140) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 94905178124557991190806554) (lf 126457528238156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 62129454227497) (lf 6051252709085342334988) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375405) (lf 936853181466968126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 131951999451166) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 891790796243107854) (lf 16175194343) (lf 16175194343))) (node (node (lf 81605370651179753903570950) (lf 10603446277) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 11677679662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 124804905238554) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147479) (lf 7010591495007622332442) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 1135043453861691397) (lf 2214797335) (lf 2214797335)) (node (lf 33538930286629) (lf 1080976068271767606) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287299617) (lf 1022425979681292348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 8560118002699601379364) (lf 3195139) (lf 3195139))) (node (node (lf 12819095695) (lf 112156629106716) (lf 12819095695) (lf 12819095695)) (node (lf 33539064504365) (lf 125358687682646) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803273) (lf 8560036924712169029644) (lf 136905372803273) (lf 136905372803273)) (lf 3408183))) (node (node (node (lf 204817) (lf 3457393) (lf 204817) (lf 204817)) (node (lf 15637749925) (lf 8855247897879028072492) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 1130485979371716622) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992432) (lf 7010483406417541988374) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1140973581) (lf 11678048302) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 837768490630168628) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 1022425977802244128) (lf 132505178579145) (lf 132505178579145)) (node (lf 66527500640313) (lf 6789140497428692369440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738740763) (lf 963864884028997660) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 112162668904506) (lf 31339772698647) (lf 31339772698647)) (node (lf 107598678076773038304280644) (lf 16845045828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293453) (lf 8560226090190170095654) (lf 3293453) (lf 3293453))) (node (node (lf 88521290481808) (lf 131948912263196) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 16912449632) (lf 103916332548268) (lf 103916332548268)) (node (lf 614443) (lf 855760900920426508) (lf 614443) (lf 614443)) (lf 3244349))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 126455380754476) (lf 11745452171) (lf 11745452171)) (node (lf 12249124496039062568972) (lf 137998239465486) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145169) (lf 7010591492808599076886) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 14362001413) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688721) (lf 139650057355316) (lf 62125695688721) (lf 62125695688721)) (node (lf 12618104419557713788950) (lf 1022413883576811558) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072701) (lf 792721501253402656) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 98962489376796) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614280873) (lf 1080966172667232314) (lf 136901614280873) (lf 136901614280873)) (node (lf 135805324288199) (lf 7674485122781442850828) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359007) (lf 846777890921480248) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 1117019159478976540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 139654889193596) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224444023323630321834) (lf 6493947546356924235790) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408207)))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1116979577059983390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 131948912312410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 7674638246268285353998) (lf 15906480301) (lf 15906480301))) (node (node (lf 95117487743115) (lf 117656804573212) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 11677384750) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 1022407285701640218) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 7010501423015074758682) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 17046757502) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691421747) (lf 13690830902) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388194831515674) (lf 1022420481854636088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783935) (lf 936836688792551456) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805829787) (lf 13690830876) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648923) (lf 139651667968076) (lf 103916399648923) (lf 103916399648923)) (node (lf 132506789404901) (lf 6936696424625011425292) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506479) (lf 936853182003937342) (lf 3506479) (lf 3506479)))) (node (node (node (lf 565253) (lf 3211625) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 7600977379558972555294) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022408384273760268) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 6125012669280108625942) (lf 17114718439) (lf 17114718439))) (node (node (lf 96216999387275) (lf 963857190736281630) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994343) (lf 131953073193006) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1130493677161185312) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 846761396904886298) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 86867861291036) (lf 5972959257) (lf 5972959257)) (node (lf 11363716799950764785700) (lf 1117010363385823286) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1585320401054597152) (lf 138001326473276) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795))) (node (node (lf 18144022470673) (lf 1135019264605519900) (lf 18144022470673) (lf 18144022470673)) (node (lf 68723570860077) (lf 139652339056726) (lf 68723570860077) (lf 68723570860077)) (node (lf 8855486620552901755048) (lf 792710504794947596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211577))) (node (node (node (lf 1187975) (lf 3506547) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1135001672419295276) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 1130491476929937422) (lf 6107553867) (lf 6107553867)) (node (lf 13577312604388730732592) (lf 8560009908611962896406) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731789) (lf 1105974) (lf 2214731789) (lf 2214731789)) (node (lf 96218744414351) (lf 837768493180338228) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080978823360118928) (lf 137999447425056) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130793) (lf 6494001599448057430048) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590957989897477251090) (lf 1080958476085461020) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 93696104730989123407855638) (lf 12483035194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 107598678076771388835266596) (lf 124808529117264) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 7010609521500759752752) (lf 3244303) (lf 3244303))) (node (node (lf 87650737709102135901454371) (lf 125351037239324) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 138551150149804) (lf 136354743648356) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056429) (lf 5682272792713718054926) (lf 2056429) (lf 2056429)) (lf 3547567))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 1022405086409916438) (lf 13758980237) (lf 13758980237)) (node (lf 8892402629997261095088) (lf 846759197881630742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 737287) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 91882494582086001678942224) (lf 8855401024664405458996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16577650839) (lf 1022421580158320678) (lf 16577650839) (lf 16577650839)) (node (lf 1711436586065690684) (lf 828750296930254880) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1302559) (lf 442396) (lf 1302559) (lf 1302559)) (node (lf 136351858458776) (lf 1135009369001033786) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076870068535266394310) (lf 6124994649384040972300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 855787287857315900) (lf 3277089) (lf 3277089))) (node (node (lf 99517145063587) (lf 1144046255204073500) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015844126878) (lf 8486466156383682871372) (lf 105015844126878) (lf 105015844126878)) (node (lf 7584194605) (lf 693632413846421518) (lf 7584194605) (lf 7584194605)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 9297996769550045495326) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 1035953265466703968) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211023) (lf 7305739393590442262542) (lf 7584211023) (lf 7584211023))) (node (node (lf 94567664820362) (lf 125353386082332) (lf 94567664820362) (lf 94567664820362)) (node (lf 130304007577741) (lf 102266258800686) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 1022420479841370138) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131109) (lf 8560036932408750424090) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546408279848181766) (lf 9060483162) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 786486) (lf 12550840499) (lf 12550840499)) (node (lf 14430101663) (lf 1022425979412856888) (lf 14430101663) (lf 14430101663)) (node (lf 17114800369) (lf 936836689329520672) (lf 17114800369) (lf 17114800369))) (node (node (lf 10805829775) (lf 786460) (lf 10805829775) (lf 10805829775)) (node (lf 105015911211163) (lf 125358150811726) (lf 105015911211163) (lf 105015911211163)) (node (lf 132506789404873) (lf 7674566187574735667212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244337) (lf 1044943972181000260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 1080950779504443422) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1130506869958737932) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 7010456384819777716246) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198697611) (lf 1116979578067157022) (lf 113811198697611) (lf 113811198697611)) (node (lf 91277957943850287122169894) (lf 9150503890549486485550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1130500274231050272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 7674701303260138422298) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393367) (lf 1116979577059786780) (lf 12416393367) (lf 12416393367)) (node (lf 12148170917) (lf 125351037239350) (lf 12148170917) (lf 12148170917)) (node (lf 1876195) (lf 1022431477373730878) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529))) (node (node (lf 10625473221738958618640) (lf 1080977167783411740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 16107044954) (lf 68723570810909) (lf 68723570810909)) (node (lf 909421) (lf 7010591487311040937996) (lf 909421) (lf 909421)) (lf 3326265))) (node (node (node (lf 1253521) (lf 3424633) (lf 1253521) (lf 1253521)) (node (lf 3959808043) (lf 8855274919476792344620) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1022418280012775438) (lf 13758980235) (lf 13758980235)) (node (lf 16175194321) (lf 7305658333195195957270) (lf 16175194321) (lf 16175194321))) (node (node (lf 5436088337) (lf 12483354682) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1022413883442593828) (lf 6107586627) (lf 6107586627)) (node (lf 136905708339384) (lf 7305658338692754096160) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 837756402512576650) (lf 810743593928343580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772813353) (lf 136351925076026) (lf 31339772813353) (lf 31339772813353)) (node (lf 127558718603428) (lf 127558583386200) (lf 127558718603428) (lf 127558718603428)) (node (lf 3211543) (lf 846773492874969136) (lf 3211543) (lf 3211543))) (node (node (lf 11476983971) (lf 138546787385372) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056431) (lf 6789077437138304417806) (lf 2056431) (lf 2056431)) (lf 3293509))) (node (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 8412679162496524402732) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 1130494776001740822) (lf 15906480269) (lf 15906480269)) (node (lf 958515) (lf 7674701301061115166742) (lf 958515) (lf 958515))) (node (node (lf 1237139) (lf 15301640197) (lf 1237139) (lf 1237139)) (node (lf 97318524526737) (lf 1080962874132398132) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348761) (lf 1130517866820010022) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072765) (lf 7010609512704666730528) (lf 2072765) (lf 2072765))) (node (node (lf 18144022421519) (lf 131948911968284) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 9076870067985174806694) (lf 675616915825278988) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227941) (lf 8560145037491505184828) (lf 3227941) (lf 3227941))) (node (node (lf 99517413531813) (lf 774706000950558750) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650795946142) (lf 1135019264605683788) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389501005) (lf 6789122473134578204686) (lf 8389501005) (lf 8389501005)) (lf 3424599)))) (node (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 10603937822) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 9150621013826612281444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 8560136005003482988558) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 774706006386376734) (lf 1171471) (lf 1171471)) (node (lf 6936768500368374268044) (lf 9371783754641110941742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893165199) (lf 124804905074714) (lf 13893165199) (lf 13893165199)) (node (lf 7852564533) (lf 792718201376342042) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 1117018059967332357) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 16643981366) (lf 12550824083) (lf 12550824083)) (node (lf 14362984606) (lf 1044959920468590648) (lf 14362984606) (lf 14362984606)) (node (lf 17047716088) (lf 6789194542823244169252) (lf 17047716088) (lf 17047716088))) (node (node (lf 10671579279) (lf 16643981340) (lf 10671579279) (lf 10671579279)) (node (lf 9224227824150619963546) (lf 138552290541646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803301) (lf 7674584201973245181964) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 1044949469739286608) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 9298185920734395400222) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 1022431474018287628) (lf 14027399367) (lf 14027399367)) (node (lf 62129856913457) (lf 6125039690877872898070) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7600842263877932630150) (lf 11543085061) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155307) (lf 1135002771931267118) (lf 105015240155307) (lf 105015240155307)) (node (lf 132505178595533) (lf 1022421579755667488) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783959) (lf 936833390794637338) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 837764092583575580) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 1135033558256894006) (lf 12685058213) (lf 12685058213)) (node (lf 1876069) (lf 124807857881156) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 846767995316830246) (lf 3326217) (lf 3326217))) (node (node (lf 88521290481808) (lf 1080981565829988380) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399665325) (lf 15301640288) (lf 103916399665325) (lf 103916399665325)) (node (lf 909387) (lf 7674692288364302270476) (lf 909387) (lf 909387)) (lf 3473723))) (node (node (node (lf 1646745) (lf 3539321) (lf 1646745) (lf 1646745)) (node (lf 12550774955) (lf 117659287601196) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 1022425976594284558) (lf 1679437) (lf 1679437)) (node (lf 132507057856721) (lf 6936768487716607623190) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 126455917625396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 1022425978070679588) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007675) (lf 6936768493214165762080) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 837768490630152220) (lf 102264984453258) (lf 102264984453258)) (node (lf 11511308765289750364184) (lf 963872581281824826) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 8560226095687728234544) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 1117018059967332380) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 138554572243056) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859755) (lf 7674521152677973508110) (lf 1859755) (lf 1859755)) (lf 3342663))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 1135001672419639340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 124804636639254) (lf 43435743043599) (lf 43435743043599)) (node (lf 811091) (lf 8560226081394077073430) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 16107044871) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833321) (lf 8855473082258443518004) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900403601495359512) (lf 1022418282294476848) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884832141374) (lf 846764696781946912) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 34636696870935) (lf 12482723868) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178124558541550665770) (lf 117661435084876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273498697) (lf 6936669403027247153164) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211559) (lf 7674737350748855124028) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284316102818) (lf 9371720695450234617886) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5570617411) (lf 9150621000632472748108) (lf 5570617411) (lf 5570617411)) (node (lf 16980517101) (lf 7674566188674247294990) (lf 16980517101) (lf 16980517101)) (lf 3277145))))) (node (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 30239724199971) (lf 963857187447685150) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953940561512800755716) (lf 9150611998930776129622) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676909) (lf 8560036925811680657422) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 1105948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1044959918186889238) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7674566195271317061658) (lf 2023651) (lf 2023651))) (node (node (lf 1482905) (lf 16912539772) (lf 1482905) (lf 1482905)) (node (lf 1080961229026295952) (lf 102261024309302) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547387064346) (lf 1022425978875985968) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089199) (lf 855771896036704288) (lf 2089199) (lf 2089199))) (node (node (lf 10551816850933027094542) (lf 1116994970222805020) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 105016045559979) (lf 131955086458956) (lf 105016045559979) (lf 105016045559979)) (node (lf 108807751456828358694338600) (lf 6125039685380314759180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440941) (lf 104459510775870) (lf 3440941) (lf 3440941)))) (node (node (node (lf 873787397950750854) (lf 3424615) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3288670247) (lf 136350046027806) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 891790797451083790) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370723237347941498886) (lf 10603446279) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 11677728814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434573) (lf 137999044771866) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 828746998395371546) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410071) (lf 1144052852877934716) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 1135020364117164086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 193520556769360) (lf 1022431477239513148) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260675) (lf 7010609514903689986084) (lf 3260675) (lf 3260675))) (node (node (lf 7010483411371519295630) (lf 1026932871938015260) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504349) (lf 131955757547606) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803241) (lf 6789194529629104635916) (lf 136905372803241) (lf 136905372803241)) (lf 3424567))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 837764092583657516) (lf 12416589993) (lf 12416589993)) (node (lf 5302231115) (lf 1022401787338113038) (lf 5302231115) (lf 5302231115)) (node (lf 111225344864161882050265136) (lf 720658408315027478) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214731791) (lf 12080021509) (lf 2214731791) (lf 2214731791)) (node (lf 131404458762415) (lf 12080037940) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579089) (lf 1022431475360464928) (lf 132505178579089) (lf 132505178579089)) (node (lf 13872496543863466164312) (lf 6936714450018637217824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738707979) (lf 94564040146972) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307680279) (lf 113262180548666) (lf 34638307680279) (lf 34638307680279)) (node (lf 107598678076773038304280612) (lf 127558583386180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 6936804530807277813808) (lf 3326221) (lf 3326221))) (node (node (lf 10805772432) (lf 136347495645212) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198964) (lf 17046683744) (lf 138551150198964) (lf 138551150198964)) (node (lf 109412288176133264657432618) (lf 8560145011103226118156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277117))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 131952938975276) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531337228) (lf 1044959917650018318) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175145137) (lf 7674674279463350894614) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879587985) (lf 14362001415) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 918833286473154612) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 1022418281623388198) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436586065756268) (lf 8560081971703559094304) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478020867438799962124) (lf 1035926877187244060) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 136901614280857) (lf 1135009369000984634) (lf 136901614280857) (lf 136901614280857)) (node (lf 135805324288167) (lf 639588118806249484) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522847) (lf 7674701319752812838968) (lf 3522847) (lf 3522847))) (node (node (lf 88255274378863047984037892) (lf 1135033558256893980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 7896134317226884448332) (lf 140200551866543) (lf 140200551866543)) (node (lf 7584194661) (lf 6789095451536813932558) (lf 7584194661) (lf 7584194661)) (lf 3440975)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 102265185058846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 138546787385434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 792711605648752654) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 6442680327) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 95663954509870) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1022408385213284378) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 6494001596149522546714) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 1026932871938015239) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 13825065014) (lf 3959857203) (lf 3959857203)) (node (lf 2072781) (lf 1130506872911527992) (lf 2072781) (lf 2072781)) (node (lf 17114718399) (lf 87966836359200) (lf 17114718399) (lf 17114718399))) (node (node (lf 105014166282391) (lf 13825064988) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399583387) (lf 117661569302606) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904835916005) (lf 7010483400919983849484) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522863) (lf 8560226103384309628990) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 8855355976573503766558) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022413881831981068) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 6493947550754970746902) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938927759) (lf 86870479028254) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395921) (lf 1022408385615937568) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798679) (lf 7674692296060883664922) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 1026907583170199580) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740197) (lf 1135024762163740726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859683) (lf 1044959920737026108) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 6936768496512700645414) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793629) (lf 1144026463994478620) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860061) (lf 786522) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150634525732254580904) (lf 7674638245168773726220) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227961))) (node (node (node (lf 1253511) (lf 3252619) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 102266124582956) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 1022407284896333838) (lf 5302214667) (lf 5302214667)) (node (lf 16175194345) (lf 6936714444521079078934) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288473613) (lf 9060433974) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904783) (lf 8855274923874838855732) (lf 105015105904783) (lf 105015105904783)) (node (lf 1080978823360086160) (lf 1044959918857977888) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130745) (lf 6789149504627947126816) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957989897477251082) (lf 1116987273641295900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104703966975552176150) (lf 125356808634426) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 130307766132901) (lf 138002668650576) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 846773491532791856) (lf 3260687) (lf 3260687))) (node (node (lf 11208532131) (lf 126450683084828) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 138553766936676) (lf 1564735) (lf 1564735)) (node (lf 1941707) (lf 5903633721598635327502) (lf 1941707) (lf 1941707)) (lf 3178821))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 918828888023990316) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906513101) (lf 1130491477466808342) (lf 15906513101) (lf 15906513101)) (node (lf 974965) (lf 7674692293861860409366) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 1106010) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795094032) (lf 98962489688116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135254360244374) (lf 124805710381094) (lf 135254360244374) (lf 135254360244374)) (node (lf 14020088513050675347516) (lf 7674674284960909033504) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022454295) (lf 113254932594716) (lf 18144022454295) (lf 18144022454295)) (node (lf 1116994424494424216) (lf 1144016568389992506) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076870068535266394278) (lf 6789077436038792790028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522851) (lf 7305766440476973973564) (lf 3522851) (lf 3522851))) (node (node (lf 99517413499043) (lf 1135043453861691420) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 8855401037858544992332) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389501029) (lf 8559982882616152113166) (lf 8389501029) (lf 8389501029)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 112160789856286) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 1080989262411497568) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584210991) (lf 7010609502809062080526) (lf 7584210991) (lf 7584210991))) (node (node (lf 112159850864778) (lf 126450682527751) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915460010125) (lf 7600896323561772761134) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 1130506870898262042) (lf 13893198023) (lf 13893198023)) (node (lf 8121131061) (lf 6789194537325686030362) (lf 8121131061) (lf 8121131061))) (node (node (lf 118208171548823) (lf 131950455947354) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 15301640246) (lf 12148170915) (lf 12148170915)) (node (lf 17114521759) (lf 1022431476971077688) (lf 17114521759) (lf 17114521759)) (node (lf 16980582641) (lf 8560226086891635212320) (lf 16980582641) (lf 16980582641))) (node (node (lf 12819112095) (lf 15301640220) (lf 12819112095) (lf 12819112095)) (node (lf 102816351084699) (lf 126457662455886) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789404841) (lf 720652912099065868) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 114355115524164) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 1026907583170740254) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022421578413490188) (lf 5973352521) (lf 5973352521)) (node (lf 16040714415) (lf 7674539171474529533974) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 1134993976576671774) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169870) (lf 9371873826633658515502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901283135817486237712) (lf 1022418281220735008) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 855768597501820954) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319065) (lf 1144001175226662940) (lf 1319065) (lf 1319065)) (node (lf 103916265447589) (lf 131948912312374) (lf 103916265447589) (lf 103916265447589)) (node (lf 1892579) (lf 1130517868430622782) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913))) (node (node (lf 87046200935750735069642768) (lf 1117005965339246620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570745373) (lf 16643981402) (lf 68723570745373) (lf 68723570745373)) (node (lf 893003) (lf 7674674273965792755724) (lf 893003) (lf 893003)) (lf 3359035))) (node (node (node (lf 1384593) (lf 3449251) (lf 1384593) (lf 1384593)) (node (lf 3959775243) (lf 9371783753541599313964) (lf 3959775243) (lf 3959775243)) (node (lf 13893198019) (lf 1022420479036063758) (lf 13893198019) (lf 13893198019)) (node (lf 16175194289) (lf 7674593214670058078230) (lf 16175194289) (lf 16175194289))) (node (node (lf 5436219409) (lf 927843783054671877) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 12080332852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 1022418281489170468) (lf 6107586579) (lf 6107586579)) (node (lf 1024123) (lf 747685504979615776) (lf 1024123) (lf 1024123))) (node (node (lf 86871821664394) (lf 11677319196) (lf 86871821664394) (lf 86871821664394)) (node (lf 31339772813337) (lf 138550948364346) (lf 31339772813337) (lf 31339772813337)) (node (lf 129757741858980) (lf 138004279394392) (lf 129757741858980) (lf 129757741858980)) (node (lf 3227927) (lf 8560136023695180660784) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 139646433230876) (lf 12013854883) (lf 12013854883)) (node (lf 34638576082975) (lf 138553901154406) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 6936651389728249266190) (lf 1958091) (lf 1958091)) (lf 3342661))) (node (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 8855401020266358947884) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697804) (lf 1022418280549646358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 855766398478565398) (lf 974947) (lf 974947))) (node (node (lf 1269907) (lf 15435874309) (lf 1269907) (lf 1269907)) (node (lf 132503030849709) (lf 1144013269855109172) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 124805710544934) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 846764695439769632) (lf 2089087) (lf 2089087))) (node (node (lf 34636831121431) (lf 136347495350300) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638710399019) (lf 9372062984415078187066) (lf 34638710399019) (lf 34638710399019)) (node (lf 1908841) (lf 5903651734897633214476) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 936852081955340348) (lf 3309861) (lf 3309861))) (node (node (lf 125906229469349) (lf 6862963501421172195358) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 8389500973) (lf 6936696425724523053070) (lf 8389500973) (lf 8389500973)) (lf 3490135)))) (node (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 1035923583082487942) (lf 10603986974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 9298194966416557129828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 7674701296663068655630) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863553039) (lf 783713205641134110) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 112161863598126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714383) (lf 1022425977399590938) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 7674638252865355120666) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 1117018059967332359) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 16912449590) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 17047404702) (lf 1022421581634715708) (lf 17047404702) (lf 17047404702)) (node (lf 17047716080) (lf 6936768495413189017636) (lf 17047716080) (lf 17047716080))) (node (node (lf 12819095707) (lf 16912449564) (lf 12819095707) (lf 12819095707)) (node (lf 9224218816401005428890) (lf 139651802185806) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 132506789388489) (lf 6789149493632830849036) (lf 132506789388489) (lf 132506789388489)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 9372026940224896368670) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 124803965714444) (lf 15638012103) (lf 15638012103)) (node (lf 62129856716849) (lf 6493974572352735019030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600842271574581174406) (lf 11543830572) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524510351) (lf 1144009971320225838) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1130507970812559392) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781975) (lf 8560226083593100328986) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437673631771) (lf 11543085084) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 1135039055815114806) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 57731139018789) (lf 124808529051716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 7674701309857208188966) (lf 3195149) (lf 3195149))) (node (node (lf 88521290481808) (lf 6443188252) (lf 88521290481808) (lf 88521290481808)) (node (lf 139100906021045) (lf 15435874400) (lf 139100906021045) (lf 139100906021045)) (node (lf 909355) (lf 846753701665669132) (lf 909355) (lf 909355)) (lf 3506491))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 11611234443) (lf 11543461932) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1022431474152505358) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 7010555464011580047382) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940559) (lf 1144016568994218042) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1022431475628900388) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 7010555469509138186272) (lf 2072827) (lf 2072827))) (node (node (lf 18143888236557) (lf 12080021532) (lf 18143888236557) (lf 18143888236557)) (node (lf 94300641405253634983526424) (lf 8855401027962940342330) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 7010609525898806263864) (lf 3277083) (lf 3277083))) (node (node (lf 55528894275619) (lf 1135032458745249820) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672815) (lf 139654083887216) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 8559964868217642598414) (lf 2056395) (lf 2056395)) (lf 3375437))) (node (node (node (lf 1155085) (lf 1105925) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 1144008871808598060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 1022425977131155478) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811059) (lf 6493974574551758274586) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 16107233392) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 9371981916323250487348) (lf 132503030833297) (lf 132503030833297)) (node (lf 103972048137830297584074776) (lf 1022420481317765168) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884832075838) (lf 8560136014899087638560) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636696870927) (lf 927843783054671900) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124558541550665754) (lf 13690945612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 7010456379322219577356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 8560181066288524214332) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682362613922) (lf 783713200205316126) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13624729795) (lf 8855401038958056620110) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 720654011610693646) (lf 16175177933) (lf 16175177933)) (lf 3293529))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 56628003266595) (lf 86867861487646) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 125351037239386) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 6936768483318561112078) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017446539126980612) (lf 112159246352412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 98967723868206) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 1022405086678351898) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 720660608680460314) (lf 2023603) (lf 2023603))) (node (node (lf 12080840850) (lf 17046683653) (lf 12080840850) (lf 12080840850)) (node (lf 1080961228892078224) (lf 1116994970222805046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1558312547386998810) (lf 1022431476434206768) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2089151) (lf 8560145022098342395936) (lf 2089151) (lf 2089151))) (node (node (lf 88521357615255) (lf 1135009369000722460) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 136353133035596) (lf 105016045559963) (lf 105016045559963)) (node (lf 108807751488355205487591464) (lf 6493974566855176880140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457325) (lf 891817185730150462) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 138549069316126) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022405085738827788) (lf 4899528773) (lf 4899528773)) (node (lf 16175194319) (lf 8560181040999756775438) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723245044590043142) (lf 10604306462) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 125356003328046) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1044959918455324698) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 7674674281662374150170) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 10603446300) (lf 5972893719) (lf 5972893719)) (node (lf 11363716799950966136882) (lf 117654187327542) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 193520556769312) (lf 1130517868296405052) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326211) (lf 7674692301558441803812) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1035940071326973980) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (node (lf 9150666052579048063176) (lf 6936768482219049484300) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522871))) (node (node (node (lf 598033) (lf 3359091) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 11543167020) (lf 15637815465) (lf 15637815465)) (node (lf 5167996995) (lf 1130488178395004942) (lf 5167996995) (lf 5167996995)) (node (lf 13577312605488510795824) (lf 7674566193072293806102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 1144013269854748677) (lf 3288473615) (lf 3288473615)) (node (lf 131403519221903) (lf 98962489393204) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360118984) (lf 1130517866417356832) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 13872496543863466164280) (lf 7010501426313609642016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85231410240267290920763402) (lf 94564442800156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 107598382910851810972958756) (lf 124807858028614) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162383) (lf 7674674293757002055728) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 138546787336220) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 126459138850916) (lf 138551150198956) (lf 138551150198956)) (node (lf 1958125) (lf 936825693676273676) (lf 1958125) (lf 1958125)) (lf 3309885))) (node (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 136350985551916) (lf 12550758539) (lf 12550758539)) (node (lf 14027432139) (lf 1022401787874983958) (lf 14027432139) (lf 14027432139)) (node (lf 132506789224625) (lf 828744800714293270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 14362402902) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 927840485727911988) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 1022420480646676518) (lf 16577650887) (lf 16577650887)) (node (lf 14020088513050675347516) (lf 6936804522011184791584) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279055281468424204) (lf 1080962874132037660) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 101716906541208) (lf 1026922976333529146) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108608413863) (lf 5682272791614206427148) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 855785090176237624) (lf 3178785) (lf 3178785))) (node (node (lf 88255274414891845003001860) (lf 1117024657037197340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 9150512914241415659596) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389533805) (lf 6936669404126758780942) (lf 8389533805) (lf 8389533805)) (lf 3457359)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 837756398552432670) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 1117018059967332442) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 6936804512115580141582) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 9060483100) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 1116988373153005614) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 1022413882771505178) (lf 16040730831) (lf 16040730831)) (node (lf 137455464104114) (lf 6789149501329412243482) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 84023517438318590189256710) (lf 1135024762902249558) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 14362001462) (lf 3557187619) (lf 3557187619)) (node (lf 2064588) (lf 1022421581366280248) (lf 2064588) (lf 2064588)) (node (lf 17114833145) (lf 1044923081460056096) (lf 17114833145) (lf 17114833145))) (node (node (lf 10805829783) (lf 14362001436) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276715) (lf 13825163342) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608659657) (lf 720652910756888588) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178801) (lf 936857579513495620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 8855364983772758523934) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 1022418279878557708) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 6789095455934860443670) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 1035914784774340638) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994319) (lf 138550143057966) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192777) (lf 1130494776672829472) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 846761398247063578) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253527) (lf 1035914782559158300) (lf 1253527) (lf 1253527)) (node (lf 12416622771) (lf 6443188278) (lf 12416622771) (lf 12416622771)) (node (lf 827491) (lf 124807320993854) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777241) (lf 113256140750876) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 15301640282) (lf 33538661785629) (lf 33538661785629)) (node (lf 9150666052579047833768) (lf 792710506137124876) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3375481) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 7527109346167288709164) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 1022408384407977998) (lf 13893214411) (lf 13893214411)) (node (lf 132507192074449) (lf 7010501420816051503126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 139647037456438) (lf 5435957261) (lf 5435957261)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 1080978823225868432) (lf 1130531060557086752) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905775456441) (lf 6936723457217891975200) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102815008776339) (lf 1135001672419213340) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 126456320278586) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 129757943210210) (lf 1044959922079203408) (lf 129757943210210) (lf 129757943210210)) (node (lf 3326223) (lf 7305757426680649449520) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 131948912312348) (lf 11476967587) (lf 11476967587)) (node (lf 34638576148527) (lf 139653278580836) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941675) (lf 6124994650483552600078) (lf 1941675) (lf 1941675)) (lf 3195205))) (node (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 8855355984270085161004) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432077) (lf 1022407285433204758) (lf 14027432077) (lf 14027432077)) (node (lf 958563) (lf 846759199223808022) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 786437) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914660876304) (lf 1080962874132348980) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348809) (lf 1022425978204897318) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072813) (lf 828750298272432160) (lf 2072813) (lf 2072813))) (node (node (lf 18144022454287) (lf 6040240156) (lf 18144022454287) (lf 18144022454287)) (node (lf 136351858360472) (lf 9150611983537613340730) (lf 136351858360472) (lf 136351858360472)) (node (lf 8781695141208057757862) (lf 6936651388628737638412) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178789) (lf 7674701321951836094524) (lf 3178789) (lf 3178789))) (node (node (lf 125905692565667) (lf 1144050653250650140) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044446) (lf 9371909871923351961676) (lf 139650796044446) (lf 139650796044446)) (node (lf 7315693645) (lf 6125039686479826386958) (lf 7315693645) (lf 7315693645)) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 113260301500446) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 1144039658134208608) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 7674692289463813898254) (lf 8523735143) (lf 8523735143))) (node (node (lf 112161729912970) (lf 126452897726492) (lf 112161729912970) (lf 112161729912970)) (node (lf 130303739076749) (lf 837765194645454894) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197967) (lf 1022421579353014298) (lf 13893197967) (lf 13893197967)) (node (lf 8389566565) (lf 6936768489915630878746) (lf 8389566565) (lf 8389566565))) (node (node (lf 711652314142883974) (lf 138547525812314) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 15435874358) (lf 12148170899) (lf 12148170899)) (node (lf 17114456223) (lf 101161714253880) (lf 17114456223) (lf 17114456223)) (node (lf 139654890193136) (lf 1044923081460219936) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 10671579287) (lf 15435874332) (lf 10671579287) (lf 10671579287)) (node (lf 9224227824150620029098) (lf 131955220676686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904835915977) (lf 8560009903114404757516) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 1044949469739221060) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 1080950779504492574) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 124803965550604) (lf 7047094345) (lf 7047094345)) (node (lf 9372026984762097385646) (lf 693636811892932630) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6420178585566483398790) (lf 1144001175831429150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 95663954804782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 101553901350691461298454544) (lf 1022420480244023328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130775) (lf 8560145018799807512602) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515673) (lf 810742494416699420) (lf 1515673) (lf 1515673)) (node (lf 12685090997) (lf 139646433230902) (lf 12685090997) (lf 12685090997)) (node (lf 1859779) (lf 124807321157694) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 7010609516003201613862) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884619280) (lf 1135020364117164060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11658900734477227950124) (lf 16912449626) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 892971) (lf 828739303156154380) (lf 892971) (lf 892971)) (lf 3391803))) (node (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 1022421578547707918) (lf 13893197963) (lf 13893197963)) (node (lf 132507191877809) (lf 8560036930209727168534) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956877) (lf 102261024309253) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 12080382004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 1022420480512458788) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 8560036935707285307424) (lf 1040507) (lf 1040507))) (node (node (lf 102265185853586) (lf 927837185984806940) (lf 102265185853586) (lf 102265185853586)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892455) (lf 5534662810227242549260) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 855780692129726512) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 1035953265466703900) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958059) (lf 7010438366023221690382) (lf 1958059) (lf 1958059)) (lf 3162439))) (node (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 94564443177004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1695823) (lf 1022420479572934678) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 8560145016600784257046) (lf 974931) (lf 974931))) (node (node (lf 1466515) (lf 15436144742) (lf 1466515) (lf 1466515)) (node (lf 132503030849705) (lf 9150611980239078457396) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769369) (lf 137999850078246) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884832141422) (lf 7305757417884556427296) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 34636831121423) (lf 138546787041308) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638710399003) (lf 9372080998813587701818) (lf 34638710399003) (lf 34638710399003)) (node (lf 62129454243941) (lf 6493947545257412608012) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326245) (lf 103359999148092) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 8855464088253328293964) (lf 4765294659) (lf 4765294659)) (node (lf 7315497005) (lf 7010483402019495477262) (lf 7315497005) (lf 7315497005)) (lf 3178841)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 125354929586206) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 124805710831654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 855762000432054286) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863667727) (lf 86870478733342) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 113261375242286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 936833391532834842) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 792718202718519322) (lf 8523817079) (lf 8523817079))) (node (node (lf 963857191810515078) (lf 1135039056553410672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 17046683702) (lf 1482805) (lf 1482805)) (node (lf 17047339166) (lf 124807186776124) (lf 17047339166) (lf 17047339166)) (node (lf 17047683312) (lf 8560081973902582349860) (lf 17047683312) (lf 17047683312))) (node (node (lf 10671546511) (lf 17046683676) (lf 10671546511) (lf 10671546511)) (node (lf 9224227823600260169882) (lf 14362034262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789388457) (lf 7010510422517748121612) (lf 132506789388457) (lf 132506789388457)) (lf 3506485))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 95669054717996) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 1044959917515800588) (lf 15638077641) (lf 15638077641)) (node (lf 62129454063665) (lf 6789122477532624715798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574514024582) (lf 11677319173) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015240155303) (lf 8855473078959908634670) (lf 105015240155303) (lf 105015240155303)) (node (lf 132505178595529) (lf 124805307727904) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144050661371723990) (lf 6125057710773940551712) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 50029859676187) (lf 918828887084204060) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638441930791) (lf 1135043453861691446) (lf 34638441930791) (lf 34638441930791)) (node (lf 59930162274341) (lf 138002668585028) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244301) (lf 855775194571587622) (lf 3244301) (lf 3244301))) (node (node (lf 10805821592) (lf 125351037190172) (lf 10805821592) (lf 10805821592)) (node (lf 139100906021037) (lf 16107044960) (lf 139100906021037) (lf 139100906021037)) (node (lf 811083) (lf 8560136003903971360780) (lf 811083) (lf 811083)) (lf 3522875))) (node (node (node (lf 900812294652559494) (lf 3219847) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 11745452195) (lf 11543511084) (lf 11745452195) (lf 11745452195)) (node (lf 12248998395249496195084) (lf 1130517865209397262) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177905) (lf 8560081966206000955414) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715085) (lf 13690830853) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 136351522422836) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 124805576327204) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 7305703374689027883040) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477275) (lf 918833285130780700) (lf 33537319477275) (lf 33537319477275)) (node (lf 11511308765289750265880) (lf 9298122885732774887482) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214782563297027211302) (lf 6789041407241773760524) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391773) (lf 846777889579302968) (lf 3391773) (lf 3391773))) (node (node (lf 55528894308389) (lf 1144039658134208540) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672799) (lf 138555109113976) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056363) (lf 5903651735997144842254) (lf 2056363) (lf 2056363)) (lf 3457357))) (node (node (node (lf 24740957921293) (lf 102258473926663) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 8855473077860397006892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 1022431474689376278) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 6789122479731647971354) (lf 679987) (lf 679987))) (node (node (lf 12147957907) (lf 16643981317) (lf 12147957907) (lf 12147957907)) (node (lf 797232803100295312) (lf 9298239976024551850036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900407449987383320) (lf 1130506872374657072) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902529086) (lf 855771894694527008) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636696838159) (lf 102260621656092) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 13690994764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 62129454243913) (lf 7674539165976971395084) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260711) (lf 936852082492309564) (lf 3260711) (lf 3260711))) (node (node (lf 1026919682631049378) (lf 95668115193886) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 124258371551427) (lf 1080977167783559246) (lf 124258371551427) (lf 124258371551427)) (node (lf 16175177901) (lf 8560009904213916385294) (lf 16175177901) (lf 16175177901)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p32907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43540f14c69903621544334c47857e0862621cc69188e13a40b68c4298d305cc0b784e918d132266448c4b09d205e463647f78fee1d4642e8750a1df43bc52683a7148143be1d583b1159143860248735109a1e4c1764ffd836a43843aa473d8e7a3ff417750ed886213fa875d0db0e6506e63b481b8a1d31eb43c947a590aa1e92873c4ed0a31439634d884990aa212434050e38ece1d1e42e8746a1c321343b450df83460fba86ec6a70c2e127c20386ff207e156a86dc85f0e79153e2cd854ea1b31b7c28c50d78092079486ac7710e65434e413879c8f473eac3d150d181ce0712867c4ff0e6f012439b87fa8ff3433c39a44b9886a04ac29184ff09721fe4867c84d0fd50bf617e805e901300dc16d47738e9621343b941598d5213442828809102e1ef443c837f0b7a1bfa0abc1590032055a866cbcd0bea2982865c2f5219318a416b450b86fe430428550c7835a14a2862c31b0632418a861c6d90622050c7db850521831efc3e5880aa17f1b6c1e990849f8f14a47e38800a17b03940e147f390aa1fca85dc8170fd13f6636d81411fb142e63e587be904f211441350378db60f4c81b50b7883215aa437c86f0f6a1be636b86f90cf20dea85acfcd10c142ce2688502a1631b6c0a18506a15f017418350ad831606fa855c865102140f6298903ca1531a9c30b86f6a14f036c05c50a58812156a846c8152119428e2fb80811f8942861228370a13f12ec24f509d8ed6426e39b80488f5b21343d647fd8ffa1ec640687b0a133134427150978ace16b2397c72f0f05425681c86f6a127184437b4837906e1712394c72910c540e636c886f10e61cbc3948861100640e42da86eaa09b1b6422485f32099424613085e2a11f21c4400508d8db2141c28285bb20b51bf636b86fca117015c02d81bca113204429450878c3a1bf2842c6ab0df5205636a886f10e61cbc394886110064212395c72b1029408e024902306c1421628385050b6a19c437250738c221aac37b43038bea41cc37b43018606015418050838c3e1b5c35583dd0df1420631385e2a0ff115c22a8024a0fb1b5c372907b8f1a41e636b86a70c2e1be22afc5310abd41de29a862d08321af42b95075889e4142839c78d0dd541c611e82370aa141be29a853904311f7623090330fba19ec419c72f10661712376c6ed20db17144308871106541ae3958808a0d31b5c83386e51f732184397880110de3ee2833c44b0c3a1b5c33686710dee132c281506590ca200a831c45308a20092265c4cb100541860108154a0bf0efc304829ca0bb15dc2ae503fa07e21d282dc6770ded416629b85390049415e35486f68fbf21143ef505590c6219441f50539f3e20f2828c60b2015413e22486d7209b21cc394880310de1cbc43086e50ce2140a825c6d70df1412630185e2a08f14cc3008550a08b02d413083e305ad410e13082d6a083128404d849e8f1b40ac437472d8e5a1e3281fc85510490ace12982b286d70dac2e2503d8812157a814c6ff20520aca81dc5c5100e211441b4fbf9f7e1bfa81cc6d90a0619c4374503786220dea154c5b70b86191c154847ea06b094c18883828def1b5c37b50338a061184818c80110e21f72817cedd1cba05b474c502d900240ae43888608f1321143c450298f12211443b5027842e18bc10d50258076085c3178fe286bf0d7c02490238f5e1cde41d8736a04308dc0e681fca03f03940e2501d8d9a0dba0a6c28f0125052e0a680070295406e06581b2a03303dc347501786260e5a78bd0171e2e10dc7895017887210d478a5015826e017a7fcc567087a3fe2809c1cd03f5404611c823705393c267848f11084e3c3a784c42d08663c22807c49507fa106a806c1d304d1402e370825b0bc54026316844f0bc5401e75f8ed704463b2275fc229045e3afa7fcc03b1ff1401607a8106a00708c41ac500181ea3ffe09b81069ffb217c3c84ffb80ae01540258ff98436008c20f4ff789ce1a3a7fac43b091213327f9c663099d3fc601e843d00bd3fbe14783069fdb1b841f74feb8a6a1b7c35c868e9fd3024c04a860b05393f9e21f86d10cc616ba3b8c85f0ee13f8e11b8fe29fcb04e40e14fe38076073410d4fe181be03946d24fdf857e3f7601d823904391f5e42e87d69fb71b543da87bd0e5e1cac43088090a0a141c33885b50dd93f661c0867f0a113f5e12d82a3053a0e740358fd581c202527e9c6d70d560f7c37f4fd1887e017a7e7c84910aa1ee27e6c8710f693f2e36b83110d560e0c7d686f89f933ed42924fc790e2203a265c72910e5131e263805709953f16251844508c13f0e7b58db908ba3dba7e0c4a30a511ede36b87b70f7a1ca4395887310121bdc2dd85069f5317dc7d44fbf9f5a0dfa7dec5330a9d3eee3aa884d0e953ee636b861d08961bdc33b85029f6f050c1c14fb59f3e203a0c1c10b03053ece0fb85558a6615527d8c6990bea0ec43734faf8dae1bec37e866d0b661b9a7d6c8731f5721943db4fa9810209f27d3c30d06f53e9636b880110061cbc394886110e61b942d986f69f471b5c37d88730e52200c22485f7106a19ec28148358dae187c12686f90b8a21cc1b5c86510690da61b5805906d13e8618883809f3f21c443741c18e5621e20b2c08102c906fe0df805303813e76222840908f916a60298059060d169e2d3805d0b51) (ReplayFast.packedGroup 6 0x44568a084a3222a21aa8bcc22b21c102ae13180ab05ad45de11e8216a2eb21ac3725173a0d621e48545171a0ca140a8b7c3b30dcd45b620087c9009145ae7ce849ea2d3098416d516786a20cf2340d06b0d0145963008fbca2c701c405b51618e522142376c4450dd9457e34985790d8d45764068804a2b709141b3515985ae0b6412f821aa2af13848aac7f31009454e3cb8732a2a300847ff514f84c20e5a8a6c53322974064083514983ee0cf28a3d02d0dcd45163a88726a28701c405c4165835a05928a0c5f30dc944fe3018fbca27b40b437448538946214a89dc691227317cc8899137a05a1b9289ac0dd017944ce3f38806a263039c0de512d82de14a288ac72b0a49444e26891018892140a376c6d504a60eb437650ff8fce444a87ac23f0401437612385aaa187112c28150b3827e42962248506a10b1ccc3cb82eea09f036402f503589e21b12819c253070540ae06d80bca0530dac4114fefa0d6140a7ecc6d721b91f7636c87dc9faf06740aa4fcb804e43fa285c6db0a150aa631082a89f6f1b5c8144fa78db240ca7d0c6e11fad3e7601b912c991314cc88a4c4398863222181c6d50605311e2248fd890e30f4486141598db6056225cc0d30971219635690a490bf179c827485d8db63eda42ac3d31f95214e30c8f9c8fd3119c3f446ff8a621bfa426c6e12201212e36d8fa6908f14c487a48458076311a421c6d7205520ee35b84ec90731b648594837879e40d2418c6d7210920b60708fee86ff1b6c1bf45438a5e150a2adc5310ab5079601481e483cf00a40f341e38052078a200c02b0801100e0158402810f009c0434083804e020a042c027010902260138088822300c4088410f8062043a089c03102250436018810c814300bc05040a5805e0292051c02f0145029e01780a6841b00cc106420b8066082a202c02b080907a601481e8841f00cc10748218db63e82206c0350819103e01a840e881700d420546fb8dae1bea2aec5310ab91d7e432875e9033219440c473990e21ce240bc87110411d8e43887628e4b20ec392477f90761dfa3a0c83b0e811e5641d87948e9b20ec3a647ed90761fb23ecc83b0fb11f46426882c8f9721343e8477d909a1df23aac84d0ea9072e3e581ca8f4f1f2c3d347a18f961e823b2c7cb0ec91fd640b87f48fc3205c3f04761902e1d82417c845106d206e4228842901b2154429479b90aa1e6a3eac85510351f263e487d48fff1f2441847f18f921ffa3edc7c90fe11f3e3e487da8f8f203441747c1901a1f1a3cbc80d0f2d1e0640687808eeb20343ba472390be1c8a3bcc85f0f9d1db642f87c08e7721743bc468190961a0239cc8470d01171641c85c483971db40e540498e760122399c73900911cc639980488e4f1cc402440118e4e0042392c72500211c8e39180109f7f0f5c30f86d70282094c7df47bf8f7e1f2c43d904aa0bb183c298905c90070f640a1837d0cfe1b5c1bf85c30cf216f4825887310ca200c28450878dae421a1bdc6db06f50e0e36d838286fb1b6c1be43818db60e02372c6d50dc91bae36a86ea8a0f1b6428345038db2140a282c6d90a09142636c85088a8b14bc2a245498a5e15222a3c52f0a8d152e297854aa23b00f488e511b806e446a853c037214d209629a8824a197095c8655025846e4092813c03b204d0536070814ca0e314cc838505f84b6417a822c635208944be30e9056a02f1b8480b500f807a403a809c23720253fe611e8ff89fcf09247f342178076085a10cc03b0431086e01d821a843f00ec10f441f807a107a211c03d0845107601e841c883700f420d4421807a108210ec03b04390e7e370839e83b314e40ec43ff8a6e0ffa05dc037017502fe01b80be8ae714d42b941198072046208dc0390235047e01c811e823b00e408e40bd806e02f205bc037016d02e601b80b8822f00e408b45518a6615422a9c5330aa515c629a85708adf14d42b7456d8a6a15b22b5c5350ad50e5e370839687331b841cc439b8dc20e6a1cec6e107393ec636a8fb0890f00dc243454f8bf2153a837c03b20dd44b605b8073225701d42f1512997b62abc16f8a68a24f107c29b868ea24b176c34751238bb6176403d9058a2433cb47a283431cb5447e010801908b11fa624284c88dff185c2ae41c18dae187423f86ff03821fa2243c0dd090e446a88ec3fd0839446e03a80b8a23300dc01d82d4a22f17c40f08278a16f1adc31385350b2242da88ac5390bb607f414f5113888a128c23f511197aa10245d4510f802600540aa50ab944e2f0c0d6899c90df14c430d86af10dd218e855886290df08242ae47b58daa21ba397c72f0f69443634b85ed0dcf1b54373510b8a6a442a3c3c8450f0d1ba636a86e89f4f094c7d3510b8b221ad4412502b89a21412437c6e7205621ba7b9d10b1ee51f9e42287e6a21714f47b5507b8daa41ec3735109863a1a3a883c6db04a60f3c1bd481d864a2074422879c8f0b206c42a87849f9f3f3c340510583c2335a881c22319f143ae8758048a2030af4161839ea1ff01248758088904b188c2b64801900221c440785248a9f14cc2a747e5904a21543f250fd908a207287dc6df0dc20b0c1f850f9941a43de1ef8b00a1eb185c2ad50f38dbe1b8416183ec896f12dc0db87ed10761daa39ac84d0e6a0122878c4b70ff31fe402450d58092)) (q (ReplayFast.packedGroup 6 0xf419684d708ea104492186c10e261b442a7866b245e49342f1851d21e6312e0b58477034206740ca8c4b18c632946a68d4319ee320c6658d55005e032403380a3005610bc11481232385312e22d8c4a98bf470c0534c4b81c2091480a842518960a2c19c8200989704dc37086c106ce0fb418f82a718be12e48038c6d195e33046558c4b199e00c4093802b0a7a071c0f380c90eea1cca62fccc719e6317c69f8d51025600cc11480c5014e00ac8e1524d889e155c26b8475245e091422d85370a72107c91c842509361474925c47703420654925924f198a33c469e8cdd1a9e31740958033045200ac29e80c52499493e25c8cad197e333475f8ca918d63124019802b0a7a049c064924d8e661f1c2c4524b98c2352c6a08cf51aa63204664802f019200ac11481230ff1490e20885fd089e155c19684d70c4e1c1c38d86dd0bc61474919923d80b601741b744118bfa12ec22784750c4e177c2ed806d0e0e104491e92430126491e02a9246a4871c1c2ed905104ae0fb291ec6d106c619ac070923e882317f425d844f08ea189c91e836908221b4415d866aa47b015402980e106e21b4433544118bfa12ec22784750c4e0da4368866b048a48f2196c5570bfa12ec313841124860cb4335524982660dba196c43d04920cb42d6507d8d4e41e481f8846865b14cc22787070e361b742f1836924921afc2aa832d20f949262898ff7071e0fba923c05306dd491602d836ea48709142089241826e0dba91fc5e305760fb480582fea47b0a0c17f523b838e078a91cc28b03f548de1d4895ca24f449c1d183a51279449e52683af12f541f636e803d224d104638a87130da21b342084a738586036c17f44118976189c2fe866b0aae0f341c282f505f248dc89f8411175229cc5d58ba30d2e41f2539c5ed0bea29ca91bc245007a405291acd291a4a12e465b5231876624f21c2c44f07da0fcc37092312466178c1c783850726479a919c5370a26107a918c245007a015c02d82ff06ce11d4805825b07760c4c047905901ea0e72917c2bf236548b635591e89f6b1bf47da8528a4572e142518b96a4530c4c8cec39d233a0e62913c3b5244b17d4375522384b60e6a827d04f05ad488606f8098a43f18b42f1521d80d6055290dc07102a9486630f904a9bef05e46fb521789462fb290ac22f213506060c08bb2a4271a443745211892a13b2907c05306094836130839e88c711242315209a136482255cc61f1571482e34f86faa4131fec27d5207a24a0e5a902c6a90df5480e2f986eaa40303e408c51fd8cee16ec28151f186160d2a04fc24d013d42ce33686e4830347f4859906b10f206048f88bdca16714345c290b3133147f65ed818123fa2f728ffc69f23d147f64cc813f102a47c28aac80b20d642e443c9154a3e347c458c4fb78c3e3eda8fdc13b04960e728fcc62d0d7a10642b551f383c21a6c2a251f187be20c28aac3d90dfa1bec2de86790705212e1d3884a83032c640c08b5102860f445df816b02ae47c40df8fc18e0e3a0a0c0c1811f822e5c2888ba509a247cc2824fc1889647cc283418183022c64847880f0e1e2efc5ec8fc1172e14445d2850d22aa2e127e0c50d170a47c47e041818dea05ac0c08bdaa3ef095c15050cd84ae0b5a820c2570bc51d960a1838089cb0784192418183022f720c1c313224a405a0c0cb190e021c14383850f03060f6c5558bbf133209848f8813f219a146c5d2844f02161ac42688505100a202c84787f30eca203c27281810a52101c82050cd8dc214445cb844b0a0e41ac43582b515ba0c4c80b868f07420eec29986eb221a43320c1d1f323ee141428386710b6a112c37288610ec62e5c2888182a3ef06fc835886b23ed060e5df8ba523e2060a8fbc6e1177e26648f882b51976467c56e51f587161a3a8f9c13f133147c60d689989fa70c441e88fd2a3df112485851ed8996141a8f5d07f0bc51e4e3c987ad06c147a6372878d0df546e61d681412371479e892839ca3cb16fc28151e380d200928f0c5f50dc92afe30f8abe82b305040ac516f8d3245ba8a3c5f3228d477e34c91dd9f4a42328edc12f022d3f4e405906b217221e442e85bd1fa547660fb8550a3af40fc43751d58d7a15b28e9c5310d5e21228e8c31307312dce1e88b72a39f205437d51558d4a042c26884f122aa444a8e6c267073545568aa84e2a3970f4418881430706170c85842b587661a64374409f813e188415a51c982da05c473a51c78b6e1b928e2c73910c1427684e81b2a3871cd43a551c18d2245028dfc5e1054146f6225809f0c4211fa8ddc31106f946e67ed837ca36f037c23a4affa36e2bfc1d28b70a36f0ecc1d68acca36b113c28d51b3847608728d8c7030d1d46be09c836ea35b014c26751ab827a0df28d4c38702ad469e0988116a34b07dc3028554a34718d42f151a184b60e5a8cfc3130d1d467613083f28ff31fe425a519ba0d621e437d51998d3e1a448c551978bda1a5c372519580e602fa8c9c25b202d46460368092a31f07b414e45718d6a15c28c6c58d227d462e7d285030b6a16ec372878d0ded46262788526a30f3e7c28185bb0ded461600d831c82cb04fc0b251838aea101c2b545718b1a15c28bdd06b0a0915c62b585710b8e18bc838917b042d46063c686e6a2ff18bc2b5517d83a207e28bdc1cd0aa1) (ReplayFast.packedGroup 6 0x2f4a992c57d0b02275a4f3d005009a4b9a4f0c9e113cd4c8e29e8af6a64304bc966531f8e8e028298ec7670ea2043298dc35712d549b62f2926c983314cc29c8206982b14cc29a89cd0af2272a609cc151826160460c4c158af215f460a531980320252128cb4b04a22f1298bc53d197d278629a89e10afa265a98ac123021d4c4e05d931187da0692987c035006231f2986c0d121094c2e04a8019020d4c2609993078d0a14d429b84ed09121072982c9970af226524f0c5330a6a27842bc89d8a607017c0459058a60314d429c821aa5ff1c1c38f52fd8b86142297dc5330a72090c0fe52f98492405297bc4d10a094bd609a81c4a5e706740ab52f1868631aa4f3c5330a6a278e4ed89e70aee278a977c0490f921012976cfab06f94bae299853500a2013c2d552e999aa14f468852cb939a15dc4e7524d81c649328a9c73525950c3e8a982e884a314d45de8aa516260f5c1048cea840f09040fe41dd85ea0fb20e5c251040e077418781caa5cf03d4972c06b20b14b8e299853525c3016c02c85aaa5bf01540e252dd901642e41be52db8896141a96cc43f0cce03a42665097887a425a39bc73709f14b5e39987b120054b562e385cf05ad4b4e0ea831ca5a3408496292cf8c0a3ef2966c0f3020d425e11e9096923b1b0c29e891ca5971da40db52c98476086a963c0f3025e046a962c1cd03f14b0e0708092a5830ac4796438589a20e1295fc31904ca0e5a95ec135020d4aee2b991770ad54ae62aa82431f794ade07080e908e94ad6366868ea36f039c8db52b38d56412a958c19d0a3d4abe1ce92ad833a0fca955c5350d7a1a3a954c6a909a2462a953d06b10f244ba8a3d14722254a9626892a090cb14c443252a384ca07ea950c6e5205a430a94fc6a309e21b948b086c48e730c2c3588738a25b129c22586130bce1b94434886110d61f9c847872b08fe44b4283529da0d6179c8ba529b902e218294cc8691036190294bc053022d06e639a81b8a52b18141505293888a11f2948c5810d894a3e035839aa01314d48044791819a0ba404190db0f214a3682585bd06f54a2e4068840a5131f8440f528786161ce2942d0c3250741ac43586eaa503076c2aa527f8c2217a42558640a4fb093c1bd527b84920dba7d9c60b1f6549e643b887522cf43f440685450d8e076c8b352778d0e0cf293ac5e70dd549b69368876a4e707dc302829c8823104443a527190322142937c3ad0dd549b640d8642a4d7179c37252698d320e9c3735053a0a61bda933c5e70d321b92932c15f0a4d476630291d883071b840c1482990de082441487a7069d498e2d2805ea4c303140b781b2a4bf046c07dc0fb0d1d497603480d70126025466580b724b7113c31a90d6a4b31f3c3a75257842a18bc169525588e611ac2f15253863209941ce47d38eea1f4a928c5590419196e3a8873b021a082c0b582a7016d193e32d864f0bc51d6e3e7875a8f2f014c04a42eb8e661e5c175474588021f243a2524f81d2133a926c46f099d483e02c920ea4970434006820a8e93019c3a48586a49304e40e25243887a108291fc0570389435e30590408aff00a42bf857721ad48ce02e8055099948be072830500b2071290fc05d060943ee2e685e1053911c623484710bc543ce11680290062049484d4fed8d6a1a3a77fc0fd0d1d35563478d5183a207f26a6c237042d350e39f8086999f333c77f47498e92021a69fc06b012933de03b81548e93436c3a44cf380c60292667c4311e09332e03480d701711be636d8ccb105e1eec43b86f8999719d433e8cc7a09633067d6837a995f01b40718094994b08fc0fe4c83a0fe487a639c1730246161c077874b0eaa043a631c4350a46034c8784c4b806600c463947f995c229a41d18b548823203436343858d4613c427042cd8cf20dea020c0410bfa12ec31382cd0cd60e140d18410870b12ec31385fd059a19ac3838041089e18e424f87f90d9a318c1c286e107de48bc227849f007a3ef46258474870b113c2f182bb0709318e122910b057e085c1f681d30dc2178a3fcc4bb0c4e17f4166866b048a1c1c020844f06de014c91f87ef8dba1c6a166c70705991f4606380c51dc11f1e09b833706e1161e03380a2865b034c0648df0859b1b44636420f844a083a020c44f0976189c29a85330d0a010436882490b5a10f424f81a318c5010616684bb0bfa189c31c866b0082068c31c8627097617f4166866b008214d491782450a6614e4227849f2466016c23a9239065a1b041b7432d8976113c313849f0a6a48cc212845b0c72492a020c44f08ea11dc29a922f065a126c3838c83048a14cc29c845b01c248e465586c10fde00cc7f2804118ca33346a78ce1019204ac21a80290ff1010601984390452161c3e887c70fd601046628cdd18ba04ac01480c50e65010625a8043008232923f7ccd119e233e4627822f086a03242c384b50f8e1fba3fcc2230ff132ae1229240994b1fe406480d31891320e22d8d4b19ea354c114843718c2032425a87eb0fa2161c3608c6d8a1a1c6a196c44f093e0b0c38383f2859b12ec2fe844f0c4e0cb424f870703460b343428c630cd60b0c1f94c638e0e1b44124924909da1472166c4bb089e189c196849f03461c1c2fe8fed03461c1c2f182cd07e5104606d82c321f63e72196c557097617f422786270c72))) (q (q (ReplayFast.packedGroup 6 0x13742768beb17de2fa45f6860f24da42a264ec339196a04b4664408988ba033c0444c2f8afa2f1a60ac81b100d2fee2bb8bfa96df4d346a2842f1a9d2ace9a8910319c10fe600681e286f319942d3435d86f230541ae83f8912b035c03480b690530c7c99043f98c12176c379829d07f207cc3e1c50d020a040c99f930287f314cc29c81fd00aa01649ae435d982a1a342ed86f306ba0e7429983f915664d1414587c310fe22546968c9319ae347c694853d0d862dbc0a08c0e8f871a343799345182a0a2c19e835d07f232743e182fb13c220a46964c1586ba0fe455993450c121bcc2ed82a3054208fc60a87c326cd305644a874199260574618435d8de6176c304835d0e820a8c11f82a08e830d7402a934886bb0d7400a80130de6176c346910f02b606741cb435d8a66182437983f915664d142ed853904d64d7c1ae80db01c20a8c0fe831f01ea416403087410f8a04a44e88d2d1a5210e49b1435d86f2017c9a481210c121bcc9a2935f0a660fe455985db0a6a14e413582a303fa0c7c07a812f20b2018403887410f8a27446968d1f186234a462a8c77087208d401580cb0d8600bc0b9872721361d1c3d780a106ba0a9c1a1821919cd27460b18c3f186e30f46108439046a408a3e2cd0b02c630ba3a0d3670e8234b469489e10d8619a49aa89d086f30fe455993450c121bcc2ed85330a7209ac028805d084a0de49af936525ce0a8c0fe831f01ea416403087411a5a278460a866926a91d0637183b90f8a1d049828c3f0196020a9b3cd1b1a32278460a86690a4634529b2d3651a5a342c9739363825208d42ed85330a720a8c61881fd01ea009c065831f20b201c49b153658bb614cc29c816325ce0a8c61f8c2f03fa03d411a8129063e41640388c37187a3084811c02b0d8600bc0629022a6bf176c97382a086f3109402e805707f22acc9a286090de6176c299853904d60de443f812926be0a8414e81fd063e4d940af8ca7191e326c11a80d10056143404a8069188a00bc9b08ca2a6cb04a4212805700a234b467e8d1f046a03440159365012a416423780f31a4a31dc31f803121094d9611a842500d24d8e62a802f1a524d8684d86c30f5e0d829afc6f315660de402d805707f24d14346889519260574618828b067a4d760838af78032143404a489590fe1a34299816302be3094653828b067a322c64d83230a7a328c3618af690ff342c0af8c9086f301741fc934506f232743e1c6f307f22acc9a2826b0dc64c1429985391a5a329c3e181fd10533384191895c8f8734b434685330a720c7c19e83b924721f1461f87410f5b032c3cac06501050de634685db0de60e74212805d07f22acc9a286090a6614d429c826b0dc60a740ed81fd063e3274094837913c234b46a28d09194e00ac11880d107721f0c3e287ad0e6a1e541b09003006221fc44a82e90d420c441bb882886f31b8c3888379260a34b21bcc68d0bb60e7429685330a6a4c141bc8ca6993b4c1468d43f995664d1430486f30bb614cc29a826b0dc615d42d386630c721c4433282a1053a076c97d82430b5a0144212843d25ce0fe42a4cd0b1a323454648852302be264a1fcc68d0bb60e7429685330a6a32741fc8379191e08c4441935e87f34d544c94379863e0ee44cd899512f6265c4cf87c30d421a4c36d837706f241e43e5887710ea49e487e88490bde15241fc8400993b327401a935d046233f40af8c8e993b348c0af8c9ca6bb04a49af815f19fa4d7468f535f8252323c64d935d80564c32652c5330a72329291fc05b247d2a2634685db072e34a467a8d371512328a994c68d0bb60e5c6968d091a7233e46538a8985560cfc54443b7825a4cdc1b087ab0f5e1ecc3b687f109f6135c08d9329076e0004077909b191e031c6224a8986ee2a22994c12d06c21ea43d587510eda0edc0868341068633aa1dbcc7718ce31e41bb83b695674d1430486f30bb61a34299853504d61434994863926b632d46648cbf025a00ac2188ab305420a74658933f04624b9c1ce8c8726ba333412185ad0cc610f46628cc301aa00d4842535d8d864c145da814116a52ace33282fb0cd20bd4559535ba6b204d480f82a0a653176c994935b26b20a82994c5350a66169c65a8cc9199a1b0c99452f581ca4bd29adc5d10bb648bc0df871f05e20fa4980932383260b6a78bc34318f52ace29c8535043217642998cb5199232fc6668cc51e2e32b4096802b046a1b0c0199323247207f46138475063e033c22e909b17f62acc3d7820906b94c8e65b8cb50d1a14cc654833d06464c8a9acc13526af037c0e253559a4a148c69452458a6a14cc12492450b594d4e2378094a6a308bc1148cd0a69f00ac0148cd8a69b10dc2198d3ca1ab071c86a534b99ae34946738d29005208bc06984370066071c09590d4a60b14cc29a930513354d262868d3ea68f032c0698c3a982b30544e853458c121bcc2ed933d19560a729a1c4dd18e54d060d7930ca67f004c0258094a67b0ce460c533b848a0dba99ccd4f0a46354a984c53302be326c645853d1775493601e85db0a6a14dc21d841f249a0a8c150824101d24c2402f5337806600bc627533580d202ea999d01104354cc69988d09044a33e2998c2330452338a997c05500a60dc2996c2ad18c94cae2bb8bd88fef043c3fb84f8a6532f645e593278aee) (ReplayFast.packedGroup 6 0x396c06c8e0702f2019401380c100620db47dd8f4f22061d2c39a9201824e3d4a7ddc0f51d2e03cc72d8179004e00c41b680ed00423d4c09387270e8e1d447aac587021e3cb623b84d708351f5e7a9842500ae1f347a8813501e6396c01880f51d2e0db400c801f0042049c3eb8f4f1e9a00ac7aa8fbb09ae4d4c3938747037a064c0ca8e071e961f0c153821700ce48047964fbb805603cc72d812700620db4076810f0eae4db484d4f5582d605e49b347d78f9a3d447a680f31cb61374093842500ae03b400c83f71eaa1f5c3a88fbb08153d5601580f31cb6049c018836d26da1c9a3e6c13501e6396c00a80e71ea6017c7a68425087e10ec7aa8f4f09ba0fdc9b287cd26f54d9600f87d726c94dee00f84030a7614f478e810303f94d969b2840ea6f3124405c53778876123420d5353a6a610ec7a880d3019e032476d8da71c0e126c0c98ccaa6eb3d2c1a08f44a6cb155c2ac9364a6db33f467f80cf0192369c703819324b94d4e20d848919463d440648e06a387470c2c3474581c64d4a152c45d0e8a4d8a14dc29b0b9e0a927ddc27f08ee11e47dd5367a6da381a7ddc16b26cd0db61b68f45046a3d541138f2d0442007c67e8cff26ea40623cbcfbb02190db61b68f55045e3c7400f8221020607e40fe860504523cb410b8257054244fc00c879706cd0db61108cfd19fe040c1b653758aca086a1b6c13720321b3c1b653738ace086a9b8c5231ea210ec244841aa6df10f420f536d893602e29b5c1f9259e07f298ed31d03654da606f8094a6cf02e4703536584363cb29b1c0cf08ba02129afc06501093ff6091816d1ffa043a9aec24900bd28d629e8a34a6b71ec43ac535180c6030c051534d80d2035c04a534b84863fc208dc0f3023522de45b805ea68b005402f534383a20c72984c01300bd4c16018816d21394c0e01a83f722d93fce21f8ff2a59716a412b920ea58b09242d6526d866e3ffa928c33720014936036806f0bc51ff627f87fd06c1480615880a0a2a708dc962510388f2028a87cc2ad0141439e0bc8586881b0fdc2ac840c833306648b1507d80c61174043502381ae024a163c0df00bd0af615e82c70bc53f560cb920084ff1374087427784ee16dc13f4fd1887a159c88e4d4f8e661ec41ac4d43892e446a69bc6f30e35329e116834106b1328e24d841a83cf088c0e381e699170924120855098e703448a94beb80e60af405d49d781d23f42411c02b0862426a3e1c0670141094630486f304a2006428681030f851d063a0816302be309240cc29d1faa0a8a3e1c5db0a6614e41db809500aa03840fe829c8f67137464247739032208a2bfcc3b0a4630f2258cd370a4634ca1aeca8902be4d52128c50d04a10d6e038905884a312c430486f306ba1c3c38a85db0ba21a3429a853904d61b8c128835b073a15245f590591ffe018418f83630672086c14e82a3156603843e18069060a0a9c16d83ef02d615fc263843b08ee06843b98c730f66031462a8c4502be275a639cc8d18e2313c67a84dd15ef031463949d78a6a1ecc0628c650ab2265a3d9c7b3191631bc626934319bd1ece91d81c70ede1d1c39d80a124a231923b9cc5b19de336c06280a10ee648ea2bfc3cd266e2acc29985350882101c3d9935526720684544815f13ae337469e8cf118ba352c29e81c7018a04ac2bf49d78a6614d4069852319be350467a8c810a7a071c091857f93b215fc4eb4a899946148c65047b38a6614d43d989d526124d2a4eacd2d02be329a3d9c9d513962734965907c8a931a1436943b78bb62bda1adc6850bb62fac369900125ce0ce415142518d82176c2e885d90a6614d436892eb25c641646a781071fc6090c18f85ab00ae109421e843f04a20a2c1828d4300e2127c95882da84a3176c82c85d10bb21a3413582a126be01a41ce854905aa127c1f6825106b6147c0b583b719c60cfc68043b78bb6174416a8a8904620eda128c3ed26aa09423b6c47917210d6e094835b0f561ecc3b687f10772057c64d8ca31942148c8764d4f8d0a1a3419e86d325c6041a5f5c03917d5350e34285330a6a1b4c86e92eb00ae448c82c8305015e02cc28f4c9d993a2d5c58f83d11451327687c83d307b2280a5f7cb4b17db0f4c5894beb8d0a17442ec8051006e00f402584cf093e439a5f4c0c518b912c630486f30bb64d6c2584af78546329415044b1997e2fa4654826b0de618242ed835d0e2a0a7415180e109623334117870f0d1a14d429c853d08662fac1228305054e2bdc18f81e92692086c3b78777073a32b43a3873b0f92071c9288cc3249a33145f6809508b610125f6c2a70ba2176c030806918920b6c06480a102d60fba57bcaf71ffd2fae6668ca90a7a32dc3468533196a0cf41918ad8896332a40148cb70d821a3429985350da2437497182471fe232d419e8425087e33246618323045a3314096803506c22b7456b87af0962426a5f4c35d0e2a1b04299853517d20a2c6588cbf00562fac66686d125f6090c65a831f193a16ac1188361084a10f421f87af1986331401a80d521352fae1ae86850aea4cf43694be98de618242ed82a1194a0ce430485db0de60a8416e8c2706ba1c3c38a86850bb214cc29a826b19921b4c2ba90dd25d610f421f8425198632fc662847507ee11740678be918d603cc82c840100c21f2c6a14be98212)) (q (ReplayFast.packedGroup 6 0x9ee04085f704f5503602c805305fd502e2fb882ea813096c18983bb0739464e1dd9192a80f0f94a02c261073548361f2920ca807493404a5401903201ac15153ff81c202629fec6150c854fee2c693f98d6a15b29f9d3f31db5418600e9060a7ef0f8c9e853f59cfa05846c353f39b4e057474b4417807a105c01253f181c6215241ed01305a60b6c11f93de902f205c41e516b8bae176c2f0916aa7df091c18353ed9dfe0552857c057215d4fae150934d05a14fa6150934d21994f9e21e93e281d303a418350a785a6429c16d53e586324eec1cf53e3a57216bc7de53e1a0e208629efc0db060d4f762aa92b903f14f6e17a9044a7b309841f1839e8b8b11242e2882f2172201c62353d7a0ae45c6268917110e54f568358506a7a701ac04b518f84b2463a9e8c261202d4f3e097811ca79b17b434b8544a797490419e53c9804a00f49d653c78bfe4f1612d829c906717bc29781e1049a0ebc41987831f514f0e2bc886ea783095c2ff85e2a77f050c37e86fb0b7a16ec33b850aa77b10f420d53bb8036007c0aa53b98036096440c528f812e01b49475181a302412a9dbc57710dd49f618683a324f94ed61ab86a50d8d1ff609687fca4c7168c9314c838a6a320a8f3c6e123cd481e37092069fb314c47ec47dd88921f72981c42726053fb629a8fec98c704ac63151258dc244927d3c4491f4d4ec635593b085b305e416c4ca78246329a3a4c0c30e9149860949260a3b703cc8ed4c898b9232229d7c311275d4eb631593aca56718449594111824e0442881c0c922051036219840ca0fb032483e539d8316070a0e5c52f039548de1d19236a4630ec4918515f8d42457a9c8c0e127394e1e2489390a6e710f49c344fd88a613f298fc23d26e548ee111923a876f17241db47ad82ba1eb2432c61910c933ce0618cf2a47308fc91c47d181921f42196c0d506591bfe35386fe908f1a9c42348458472211241bc6db106d20b6122882c8f1f031c176931f0f1d408e034902297d7036c5f5533581ae4cd2812c1cd20494ece31a80b505b54ec61e987bf206d4ebe12783d306f54eb635c92baa75716342c5871ea6cf0c5c9b353a985ea47da9d3c1410a0d4e968608380a747141c9d0c4cb20954e7e2d985b7198d4e7611f828b060d4e6e11f81f8a733091c2d85397886a0354393539581c602623e9c4330a7a0254049845b04d610143e9938aa72710ec2448420822313740778110a723067c89a538f8062049c39a538d9f7a07ea9c5c2290a7a071c0f2538981b602ec5f5912aa70f159c20e538581ba12448a1c19b22854e0e31a849e8f9704b439a44018bfe19aa002c02b0f961cd40028400a703038442a4e6b9cd610c4737537f81c611bc69f537d82de1f0a9bdc5c70bae0a729bbc0dd0175275e12389d6a6e301e403b85e2a6db01e422c5367862a00926a6c1cd1a994d96248935381ba1322982c627089e4b7e2fe85e2a33f1b848cf5201862a0c5c83f50e7857a3ff606d8f9c9f7741543234f55a2de0c2c8e24797887610720ddc13503750b6687380ef0f2d0b4616c85d705a13d3e4398fab23753d361d589809e3b21a487e854a90ab01ac04948238bce49a227ec08f08e7097403d446984a621521b6c6230ad509fe84d87fb09f9042608480f31cb504269008f5308e611a426e8f4f004209fc02e84d7083612247a884351946381c23b9353006204241b680ed02f2161c3a587550e6a04340148f1d048208dc890446988d2208c76d4cff8c061552411c27f0ef3016496f4753850a178a234c46908e703d474b446988e6381c3a98f5108d2124406587791b4d1f3623880948ef309fc02a805d08de13223a9c031024603b40b693150eae1d4c0698ffd0a463d4a3a9c27f00aa0db400c815d1b4e02547a6846f00563d440699365213511ce062846981da05b498a8757024600c41b687531ea509fe7a984730f9a3b6c2348e07018a03cc72d812301ea3a5c0b6803106da03b4010827f1e9e3d34015843110461c9c3ab87471ea909fe3e68edb08d2381c06280f31cb6048c07a8e9702da00c41b680ed04fd1d4e4118f4c88e71f3476d84691c0e03142398f5101e6396c09180f51d2e05b4018836d01da10ec7a78f5304ff3d3413f88230ead11a62398f5119fa33fc7a68f531f76369c98287530ef211a47a783f7269a10c422d840088d3037400c8021087612349a6841d266a11a431790d701254c162398f511ea603cc72d87cd1db6048c07a8e9702da03b4010810f04fe135c9bb8f4e9f773d4c7a680f31cb61f3476d812301ea3a5c0b6803106da03b401080cb02ba3eec0da88230eae043c13f84d726e23d3a7ddcf4d01e6396c3e68edb024600c41b6876b10463d4a239d30500424d943e68edb01a603cc72d812301ea3a5c0b6803106da03b400f87270e8e1d44086810f09ae4d9c7a784731c0e161c3e18477054e106c10b805b2242040c1b3447381da0db407a8e9701e6396c3e68edb00424d947dd8da701ae048c01880d30e4e4d9c7a7816d0ea2043c26b801919fa33fc24d80950126108c99a847304ae11ac31785e2a6cf03cc72d80ed0f9a3b6c09180f51d2e05b43a89366a207019c881536784fe3d4a982c02b1e993eee0ae802701a61f5e09193048f9b005409a87cd1ea21f5c9a282c71b4e3eec9b2c4351ea53eee07a8e9701e6) (q (ReplayFast.packedGroup 6 0xc441e988750f021a94406826b0a1a1b0437a871f028a46945d786db0a5e21245be8991175a17bc3ba8b8f0c4e0c9c43c872b09e21b14293929302be0bd42348aa2869723b443b88270d4a4f0c2bc8aa324f248049e04327901a1e94352834b06921b24363915f09b2080c2ba8bb123aa2e7a0a2c3d30d4a0c440a2869512ba53bc56a414587a61a94188814513220c9c56a4145a9de262c4398fab20ca21d440687a50f360f4c3528311222653bc88091cb2746257426984d502891e06a83878129f60eb449e95070f020e9c1d688730e520f4c352895d23d254268cb8994a3d31a447d991e91315541e4ce8bb706221a941e994eea5fb3eac83292fc83cb0bd43354145828a0792991c19526455416313849eaa0719ec8805501894e191aa7fc4ab0bd2191aa05c6110c814ed630e940a8eeb21dc3ef8fc5094621e439588731f561dd4294816306f94a4e2ba86c32a0210023acd34d0c5219ac16a80e31fc6025429a924c840b128c94941e58d4a53fc1ab93b506960d243648127021e08a43ac8329005208140f254618c465182a80c4a10a4947ae31391ea8fef049c3fb54ff806600c41a754fd8ee220aa8f4c5f323d153ee1d58780a9f31b6c30f8253105d53de349831106ae078493e83a329861ee2a7ac695276953ce0f693b8864f21d43cd831106ae1a541d28326840b1a941a4834b0d9208140938724a9e31b6c12785eb105d53be0a087b7274528ce09e8a32a98b06b42558528a5231a4c94854ab8dba5312a36c61d230251b4a558876a8db51b48c053a3870616f42e193a2a95719eca5553e984ae4fa2a76c57529cf1a4c2f78544a8d718d4a35450b87420f4c3c0850b217e21cc7d591bb29ce26723bac4a30ee953ae31a90cc83cb071c0f254e989e214923bac7751f894efe21c87349007200c7d693bea9cf05045db54e584ae18a417a82d2a9c742e443d87bd20d6134482585bb0a11538631482d4a5db178416a47818d4a1a4481b450ba5da19c41d086a529c21e041e083d3127a538c2de85bb0a162972a71c3d3209621cc7d591bb028229723c0d2ed0d2a1e02a35c0b505a94bb61d083d306221a94a35879b25da537e1ab8326a5db0e841e986a5062253843c083c1127a29740a094de8f030e841e9831115aa42fc4ae887302824bb23bac15d0a5107963c08775041a457c0f254e18742536ea6d93aea9bf1edc1be54dd8cf61422a6dd0b910f642faa6cc5bd2095534e12794d2a3031874825503786220f4c9cf86e7206e4602a6bcdb11dce057475054d584ae0b52a69c611276153469a682d485030a0414685e2a99f188c2b754cd904e21ba234c61f08d1532e203847c813f0b7c04f529584b64a528f8c35723e1532612d82fea98f1c1c38d5181a73e460281bc8610b7a3f3481b54c58c6a4102518c141146115ae31186bd0b1615aaa61c79b0649530620b8572a437066c90d51c58a5e47148cb54bf88260ffa5ffc6110c3a2ffaa5ec039006e0692a5dc3a9275d52e612793b0a3071114320918308f952de02a80ad22b1479643388611092423c8f254b581f6047aa59c7bf070552c67f1829ca95f0b4411e9158a4e7095c93954ad82824bf697e8382a8e342fca3888750b722122a55c6db049e502e222940a8abb08242ae4fcf8b8616fc7e7885ca8230f441888143282145ce8b98842a9531a7c84954a79086132c82b54a58c22415aa51d37102b551c636c86f710ea51c443947858f0a445a663c3d70c3e094c66354a18c3e1bdaa4fc4cb0a09527630f93d6a93721244028502a933178416b549782de4272a12c44b284952562eb82a0a92717e47de54918bfe0a7aa47c61d0ded52362ff82a0a917185c2af54898b7a0e02a43c25307014b5e11892d6a90b14445c854838bca20baa40c53320260cf2573cae715c940963798f6095e70bd48124ae795e61294573547f8d761a3aa3ecd29287236f295dc4190d7a18b495d4e099dba39740b98e08a8f7182482f86650aa151e635e91e6a8ef037c924547584ae17fc17a93e8a8e708242af5471909241948f2546f8c4e12ec335546d8996430aa35c7b910ea4a32a34c62921214f0631493c0a8cf08e417f54658dbe18cc848521f80ae487a285c1410a1550dea1b839ea8c70e342f154618b1619aaa2fc4bb28bb113c23a545b8e0e0692a2cd2470389511e1de9446a8334dc4a0c5457a48e4922a2ac41725754fb69b893eca8a70f948a752878d4a4a1aa28c62b0ad5410630482512081513e3798f7e8e4b1c94087544d9036204aa25c6010aa951261ba882ea88f0f949e8544580960092a21cd8b1df2117477a544184ae43348538ccb039a0a7aa1fc5310c32112c417543d8f4221b2a1dc62907e550e69268096a86f096c1e55435873e0e6c18983caa867180c23a54318f621d0aa17c26107c60e6aa16c31327b150ae35a856aa8531a1c3695427866a0f12376c5f30c421bb2a12c621105d1dfe01d803d0ae5082e105877f0ead1a8622484608433073410c455d8c1e15f4350855ca84716ec230531980a64c62884c02100464422392c7250ead50863118400a83f097c22c85e2a83b008c9ee541b80d6056aa0cceff02b5505e02d80590b6150562f285810c81504e2d4933aa04b095c9f593e9204a0a72a08c6db100a202c42490b90b820e0aa07c5cd0bc20a8a412c6bd1049) (ReplayFast.packedGroup 6 0x43523aac7550efa492a3cec28f27011e6614491528eb3047408b86b701f51b1e07083068a17144c5ce41659772207c5f1834b16ae1b0436c850b179e14cc300816515c60ef42868b8b08921c7c8d28a6b0bee040c8b28575275619345eb85310d8e2ac4126861b205221ba363c3130dc209849fb839d26e205522c9c09727a6099c1ce4165903e2f8c286816517890ca600c828b80a6041a0b2cb8b0d820c7c1b4869506ae0c2c352875902ca2eac2788d170d0105965c5899f0d820c7c1b483570616207c5f1850b179e18041a58b5702ca29ac1df825b28f6076c2c9832905160a849a68fbd0d2a0d5c35285750b1619343638bd71fc60b5442b94cd15610a2e17a828b0cca2ac46a688251b3a17be1048bd68653112434a816106521e6484785068b27076c34a835706160c943d0885b29ea15d47de416597161a541ab830b133e0d2c5ab83af0102164c0ed83250f3a1e7c3ef87870ec2428c7d4827702ca2e7412682dd145241145584593903e2f8c285944b179d142e36c899f103e2f8c1a58b570d4a14bc349859328da2b8c1858bc50a1629ac1d781e10bde0c942ba85790f3a1e645eb87df250e13445d591f9173a428c2cac50d1715142e3ac86930a7614bc37082510a1a2e2c40e81db2042142c5eb86811756209435e85951aa91a0636c911309a21a0240ec25b04a20efc2fd86e120be206415187738caa49322f7c3af1039164e40f8be306962d5c1de850d171617bc224899f062614ec370890b0d4a1b043ac85fb2a1e04ec2c9833d1f4204149208a6b26760924040877317ae15e48b385068ee74aac3118bab0cd613442508fa68b271d641a58b570a76040c2c980550ee6096c95147738d820d2c5ab890b103e2f8c1de850d0bf6543c02a87731b4605540ce90169b47099c0a883f3202d1dce2fd83bd0dc218a49fb93bb02aa07ec12893708b270414360834b16ae242c40f8be30a760ef428685fb2a1e2f145c5899f269207142c9826700f2054480b8a2907e606b431494692082309c0408a6a8b27207c5f181050d820d2c5ab890b0a760ef428685fb2a1e4d2408181db178a2e2c18986e10d4a05549fb8ab11a9a368c02f859317ae15e49e1877329cd164e95586230b262eac2b7911309a213c420391569b47207c5f185fb1716267c485805d03e608fc12181eb14d600940408da317ae188c2b7866b082a13226d1c5790412368aa87c3130dc2494ca04839d0bae176c2f082670d1e543c0fd805d00aa08fc121866b02061324012950b07fd543e18986e1073a176c34782670bc2175c929833d020a040c9239241267600941ff805d049219aca86c4c92a17104c20a86bea2cf1a4c40391671009541e2fe93d90d1a4314a3454c39f620ec40f094c310cd468e13091a2a847508c32054fb87fa1162a7cc4d1218547569e68c69232d207e37187198d821c6a2a2c5f90aa90d2e1a586c10a8a1c623ddc5fd0a1d15160a2899f06962f8c1d686910dd221847e68775156246ac514908f062253e4410837d049e0f3453590cb016a2e743dc8bb8869705144cf854514d60ea4127850d17722e2c0a088210f7a41ac1a547b982824b6a2a2c145133e15143de906b0a1a2ee41a58b8a8a8b15143048145133e0c443ba8ab10a1a2ee40a0837d079a1d643798af28eb31b0438f45458c1209440a28bc50dba242c4cf83110db61a9436083a1074a1434571871f17162ee48d28141179e14bc34985ef0a8a2ac412988370f761ee4413942510924f0c5ce84d117ae47545d54545971617bc485825705ea4f04a68829d05423f8c0ed807d0eb215d42b285450d1e207c90087e11f8a2e72a7cc14117715346314825705ea534415040018fee000439b54ef889220baa76cccb053d200e1ec8802a9031a34a4054698dc251a2a0ec60328394f9613293e4a4c3057c93054618bf251828c0c6a92301522e353948aa8bf17f4a2f50418dba41028f9c5f123e546c637091b093a304a44e852798d2649e27aac6991ea952ee02a85b08a1715e4285915e903b17c48f981e1103952b62c5913ea8e30f3c4ff544185ea5102a36c35715c5514635c94508b8320144058849217217041c05415874e25729d1d06510714a4e1e883828e5f1cbc7d4529180a61322945c58125224a2c8835271902214928f4c515124d46ae18883d12355441e30984a70c8142ee30786408f1742ec3c547818aea45923bac311220d1b1630984a72829142e93894e6828b051485f450198d21b9226ac2f508010c9e16a83ec828b1e040a286a507a621cc7d590650a1a0c9c49e898b1322444ca3691cb131e26342898926864f0f4c18894bb29de29720a2c26b0a161e0428686c10dea1c7c0a288731f56419443b882707a60c4419386710d261354a569101131513565d791d90aea4eac3328bb124e621bc551434b82824292193c3270d4a142c3c0826b0a1a182436086f50e3e05148d286dd10e63eac43b90fd07a60c4436d94ef28e24e8c4c589950cf614042f794f912aa095c17a829d0542076ca768758864f1a942858875101a1e04135850d0d821bd438f8145234a094436e88790e560f4c18886db132223b45be8bad175e14bc2f788490eea2e3c313832706962ec48ea8b9f09e213543629293198e0bd455151d58c4e1b7435e92ab23f210642b9831524021654a55821689ab))))) (q (q (q (ReplayFast.packedGroup 6 0xd5615385352b020e1a0e5c53517ae1abc30d8907121214cc5e78539054e087c6468ceb07e605ac60f81e719ca0944a0495a117c62b8c434886710da1a5c18581cb06aa209c3d2834f23a6157c07784df07f61c921c3c53517ae560c29c82a7043e33ac1f9959f070e0e840f3868508f65684434882710de15d4369447b8a6a2f5c357861b2b0614cc5e782a70a72087c6718c1f0ba217245359557049a1c545f1910d20da21a43c48827056e21bc2af857508f619ac5ce84bb177211245c555a18a662f3c128940917c6267c57185ed22dd567e2ed868d0a7214dc1ce8151029e242c01247c5996a4b9c3e25599a5ce012c42a559784125592ac8c05b00ba0d9aaabd55717b949b69368cc2ab1314d45eb55858272407a936ccad0ab2333278ec5ed0d2e3c748cb41e783ce49b419a8c18a4db14cc9368bceaafb10cc21c8d40a4db079c9369543826e550a936d26d29fa559429a957d0b1215645eb557d8ba217249229591048a19ac02e81e70a6a14dc20f833726424c1aa7ec5350a724b222c4cd3b0a7a336a0f3d26d2b22176c34685330b92560c38a8137267a079c1b3824520020a741ce95851a3e562466b41e7a67a5644ac187150d8249b431c92450a6a14e418f836304362accabe8d1f19ae339c219853d03ce53f42c4557fa67619aa936d26d2b2e016caa1957eab2b561c9ec557fa4da56649228d2d24da565c02895950bb61a34299853903f633845358275187e4b9cabf526da48a176c2e48241048a3384684926d1a5a0a741378a6aa4db49b419b959d8de60f2a936c5d10b924914ac882450cd609042ed829f24da566e00c8744ab33565492285db0d1a172409b954306ce34b419c944912160a8c973839cab2f565492295910bb2176c34685c9026e550c6969449073a242c80a92e70a1e131423a5595ab221c549205591a67a5642ac9c24501d156465ee9559133e4914670868d2b1a34b438e82510a1a56441d4827516ae164c61f559184a229aaac7c163187d5636379871cab174c5c66655898a7a2f3aac3c14f02a24162ac2d0ef17c5560e0b28be0ab0317bc55852458da24912abfc39d28932d5ca248be2aafb176c2e48be32ae6267c15183b514d54abe2ed868d255e0fb25bbc19d073917be2f78b1e950b2d5c1e78b1e94ab2ddc5428951075a29525bbd57d16ee0ed44c4557d87562f8aabdc0e12af34c2404955778a6614e4aa95575996209bc65b55739216176c34692e7073a51245ab55719862347c22e8d24a2bf45848af54458a7214dca22556f855a32b2622cc67188a05cc643556d995232d41918cb6aad7015c02a8cc0aad308b41188cd2aacf1a1433186d2aacb334429e8ceca20b0ec48825317a62e32a2ab1d355196d2bf6299853515f215dc57e45018a02150a68bcd17107d55860f08a6a831b06340e1555f847a41baaaec5330a6a556e02b80550b5551ee29a853728f555662998535179e15dc5eb555795620b7c53555558a6614e41449553847e07eaaa8ccdb1a9214f469d435b81f20d6a827c5d10bb6413c837532da65a33e2aa7c44908962de2aa6c4ed080e522aaa5c5e720d1522e854903f2915552655182df14b950dea1b8398aa8f099c05d81a4aa8b1bcc7795543866e0d9aaa0c8530fca2192a9fc4d1233149c6526808112f54506251927120ca1ca488086712281427e313803d006e113c84f553d8c3a216aa9dc62b0d721dfaa15c591285554e61d9951ea77318140f793b8aa6f0d5c6d855358de61c82a99c2bd1f3954c604a80990bfe4932a97c231261954b61d5824f07ae54ae30f87b4aa53112ca7c91330905538e34c9138a2c702dc8b191cca5fb1344a7192fd070621cca6c46ffa0f240fc37f55278876107aa92c2dd05a140f6356903ca90714bca41552381b60c12836c52f0bda41b4886552190c21baa7f9d0b910da1baa54cc253153111960718ff288bf11942da845e998314d429985ac8f6b1ed4a90867319815486825866d0f694ace1e992b2aa3f179c373528d8d564a32a8ec3ab0bea093c3de886b02821b9c33983808aa707e49ee85530b9a17e42d7843d07fd546e6a6821704760cf2a8cc24303f5545e18c8265073d54566d9815d1dd1393e1388e4eaa27385477981731cd1544611d9240a07b186481e519ba336141a819c67f0cee0f5c3df9032aa1f16042bc8bd08efb00cc3be476582861d94a73c67f0a09533626881430a1140d63519034a8f710f420e53a98bfe4ea2a36c1cf04d1519e138930ca8930eb44cf53d381b60b04a33416582ca2c7a9e1c40728a146260d69188a7430f5c1ee8b00a30f423c8c344cb8996523a25bc12b01a612da54ac61d0c3e2a52525c3a914954d760a0908ca50f187c9434a9987aa0dfa547ca8f07a62a62166c6fd0df616f41664f739ee63c929a4c6ab16354a8ea248806a50f0f5c37e47918c221bf22c1c5830f2142ee2bb90baa06f1aac81b524b8bfa51a28e7d3a11085104634f841129512ad63098615156945d635b86d2a26f17cc33b866d226e44028b3c699225943560728306a147205484691cf0dfa41ac33685b322e93e8621f935c9b4718449eb4d9d8bee02047d34d55894e179c29288630dc9345e394919690b71a7c37b48578bc6075c18e481f8ce21b923d0c01b003e056a3cfc66b0bf61c6a15cc23903a60ae410b477d8446) (ReplayFast.packedGroup 6 0x1b446a08d11025a20a469e84351082340c86e843d247e34ec65f852311aa316424f876c91ab34f40698c9115fa26fc64d891302be08b468f955519b1210669e85430a6a14dc11880d511aa31644df8913006a00c469d884118f526fe013934f186e4bec034810320b1235669e80d5046217442ec85330a72026c0178913004e4d3c61b951926964bec9738d3b093e502464d847902822352489c73306be1ec41b08789063e33b49908f16905304b4971955d25d614cc29a843f1fea275c60f84cd0b5634ec6818491047a090c01a842b18b233b49a780c70e660d7c3d8834306c220a463d45439226143c6a089bf138232fc0958543035a06c42918d3d08de30dc013816302ba347c64d92511a2230245f8871d030a35046888c09183e3f7c62c802f0d0a14d431c86630cd212ecab38d451a06147c28c8c112afa438415681972a99302629985350d821b0c6a28c078cc6169a5f8c68517e2301c369843f2aba286c28b84cc980f14cc29a8bd90b4e304460785771a892fc63898bb48a87244c2998535180e302460686970bda465c434886121fa3e7c2a190a90af215dc0c28bc10e26302a4e0c913236e143a4dfc913138e14cc4df85ed0d2e14d44e0919710d2218487e8f9f0a8642a42bc8577030a271438989c29227244c4c84a6d8a6614e402a80e503f6340c1388cd8922709442e885330b9214e44898a77197e437c61b91b717e2015c02a80e701ca07ec69e8d0319b209c453684ab14f219ac38a8cc097e3094486f8c37026a4e7464d816120dd29de12891d3186e566485e491384a229dc4898c3701022fc48db8cbf23a7058c83751b78bb2172409a91b70389244e1288913197e437e28692209227244c97390bd9936057c837c6f31a3d41b665f9055826a43427efc03715f934e629a85372a4d338e86d8794992300cc0178c5919da323611c82c120dd319e2379394810701940668082988309d449b4c1f8a6614d41108235046235146818667087e16aa539c03329fa33b20dac0a3094606d20ccc1a3048a0b0c1b38a7307d60664a044841893613a42114191832242f20a6c06902991f5612386650b551d8e16d880905ad17be1e98a928647346c67083231a59137e06280d118a111ee2bc932a83cf1d8c0b6816f1881061623d8185079a1f540f38ab110822c7c2e885db0d1a0b4cac18a2907a22d5c60f839683cf1f5426f8185079a2ac42f781e68e4b00dc01d82da8bdf17442ed85351fc6329416941e79082137c2f78b1f030a176c29985c90a6a14e40f3833f18ce335c67393330e49319e26f8c6710820f120f3c84109be17bc63381e7078a342a633c7d503962ac23eacb1f030a0f342ed868d0fa9137e58f8185079a176c34684df0fab0f3c1ed8a2916ae242cac3839e89bf2ac44208185079a17442ed853509be3f8c169957705ea1c7226fc7d503ce1a3419e83a1108214cc5f18bcf0bda1a5c63382dd05ea2f7426f90552a3d319e58f8185079a1f548c98b5707a228a448585d10bb614e429b82d7015e040c01247d583ce1a3419e8841030a0f342e885db0faa00ec40482d715fa0e7c1e347d583ce1a3419e8841030a0f342e885db05a60b6c01b87d498ab0d1c63a484190821bcc0c283cd0bb61a341cb8b56908321040c28b1f079e09441e681e70ba2176c34685331562560c38a883d0de60cf2420c2510a6614e40ff8a6b15c61c941d186f319ad1f5657e884d078d06160c28b1e896319943ea4353896232ea0c2d583030a21041a98c1f8a662f3c5f185ed05ba0e840f38685221a21a440d84df17ba199436944df8a6a2f5caac84de95f317642e492b708ea4c240a648098a6a14e411c821a8397319c01d81ca86ab0d5465a41cb8ba2176c1f1880918cd06160e585d10bb6061416a847b8f1211ea0c2c1cb030a315486f8af8830b267c60f8533179e1a5c0e585db0ba244646338a2918aa2f140df81ad199a1e2416a809b0309319e346959498ab15d423d4c1f90822f8a3b1cc6b02f231220c2c1bf10820d4c1d081e714522f8c4cf8bc50bda06b43738cb5195a21841a1876303092bf629c853700e203d40124af98ba2176c16987891a71072e0e58ab0918f1c54ac148418de60d4a3ead55d27dd1e2629a85390abf08f410d4353839656242af83531a391c965719561179d0d4e1a98c770d5f06848ed457b8ece06ca1a9c35303ce342c34685330a6a14e40188343024a339c10d821f059e3f7c7f18221047a315467e833d1a5a031c4638af915fa15ec870435383ce342c29a8539063e0d4c3578ce70436087c1678fdf00b208f462a8cfd1a5a4b3463b8725200a324a392c06702f255643c746af83ce342c18f8343264231da2afc55f0bde09445718a6b075e267a2f7cae317c60ecc4cf455fab12072c0f385db0d1a14cc2e48539067a076c5588bcf08f615d4a8c825117c617b4ab993cd05424ea43ea82dd17ba210426fc60f0c8511ee342958303ce1b4a1fdcc71190a156463e4387991a319c1a18c9086ab4bc465641cb8a6a14e4153821f03960fb4ac08cea83970a9c2ed868d070e0e7c1f98355073a14d429c821f03ce1a142998bcf1216560c2f78c8d133e0fec65680e50322313c03381cb281a0c0493186d287f755540ae8c2b01c20a3cab2940d0602498c67c43878a6a14e4153821f121617bcac383f319d5)) (q (ReplayFast.packedGroup 6 0x4c469c82c3018214cc29a8c09032220241ad8c6b199233349368cc309ba300c99e931686b73f9412285d10bb619a499183048323070c60481311a72010c06182c31012064482a86850da632d429a8cc9199a49b43618b38832320243428c090da604c469c8355026a06441ad957704a2307a1adc6850da614cc29a840f190232141fd835b1835103e34286d30846103a0c8c80918a6064461b44238a660d0c6778cf92aca13743618c0482631a1409884ec881f34641a18cf48387010c06180cf0586030466281c318b90d6e072853d2aca4ba41a18c6e808f12449194043808630e41618c27008e064c61080c9187634e4098c43b260d011e0218c390a6a14dc0988d39008e108a098c04318720b0c61385350a6e422c20e9307008f126c61d80c91841010e611835b008630ec064875b1841010e1618c2701ca0fdc6118043008e1d6c61080c7185a302461f88f1184a03bc098810f0eae1f6420785591a751d6e1618c2709bf03040e1c13503850b0e02380e50196031426f882b268e30846048c8d187e30ac6a08c3907ee15641618c23270a3094077816d1226103c3ad93149227350461c835b89ba30f2161c0cb10560314610803706b620ac06584df018a30846468c2b268e302461f8d41187215642ed868d0a6a30944898c31073a2d3c1bb82c2922720ac06584df018a30846468c2b268e302461f8d411872156407285330a6a5554614853d178d0b0e61a82c3270d20ae4158be9006e01a4973876d01a620ac63f84df17d23234678814d1a4a03042ed868d19420e740af80b7122634ca05bc069016d196e021804501820d1c32d482b89be20240628d3d1a8a316c07284df1812319429c85332472313429e8047008a313c2ac8d531e2e161441586690ee2564c135938a9e2f091436092409aa7318463286850a6614d43698c5318371b0c60d4d4589121e5a6a0c48d0f2d16262c485592ac93246355831125f91e5e29a85370f2d302621f8c0888170fdc205420b8416043226fc0d101a6137c6488d071a7b01a43a24c078a6614d46034d3b901230aa05bc2c3016d34be2998539266248e45594d118e62436c6884d1f81b6450a688c15d26bd340ea7e8c7a99b314cc29a8cd9198133b6119822b0462338499e8d1a99b3559c2d54cbf89ba13e23b6c0390ed9326e0b79102992303440658c2c98f700d40198cee98b304ac8674c55825234625f4c0d317d102de0d180b68f67354c3d98d48986f339462a8d0e983f19a43904c1381de1fda3eac5330a6a1f52608c33b25f5150e2a18bc08387064c0e14c0f80c61e3a0c6c19723b504c6073817d02f230d4611813103193026299853518111f2e21587ca9813199c86e4bf187561b9a57ec5ed0d2e41ea53bc04d038929ce34b92a894db00e407c92e4949f037c0de49c18de6143a4dfd1db09d923c609a818b226120a63428039007a13b23f6c03723c51c6614f83ca8a031fc427d411b855e1e3a072c7ed20da23c43f687190a1e11bc61b80cb004e350409585010d0a03946a286d302364cf41178cd881cb039438987ed0a021b444148d108237350434285351a8a1b4c21c8a73026e426c3fd84fb09ae4e4c69d84dd023631ea478c7ed0e32143c2378c37004e350407285010a661c8433486631a063514119843912022f7c5e589c11e391fb669e85010bb2172438c850f08b611d46a084350a6614d49ac8cbf0a4604ac06984b909fe1fec3f684b30c2623bc4788bbb177a2f0c84d85e50aee3c7468b822b0c851c6628080e50e1e26fa280c0e50a6614d436087190aea169c33187111a7a35042808cbf13af04d4ab581c48a03148c5dd8bc30d2617b428047198d8203946a28d412afa1b0c6888a73267a33649a7822f0e3227044f0872120aa29dc65f49c18e0e34bc31c866920aa340c65f80d102564c34870826b04e20abc61b902318b11c666a28d410d86344409b86c10ba2172469e957f0d86344409b86c10a86148ca2c8cbe8a8714cc29a8c1281cb150c360871f0a861b0407287190e3614cc29c82512a323364360853506f21bcc6818d1f04de24f238cc71904a2176c3468a77197e1bcc09a91b721be42b40df8195038a347c1ce8c37193634bc536837724e2293a3b6c0f320b11c6638c854281cb35142a186c11a8255f43618d1114e604dc99e8cd9269e08bc63685430c72143c12880e513ae32fc09589c109ae146423b8c630ed9275e9ac81c514be29b461b49c182561cdc06080cb013230da072c63909ee039465f85230edb34f433493951a06519c61b40e5a6b2071461b80c114da03948428d028a87150c4e087150c7217642e4850f1a82116c3b68d3d08ea12e49ac8cbe93831c6c4dfc2510de6347c4cd8a77197e42b486f8c9b02c230da3b6c5350a6e130c25d846f0a3e146420e88d5260e00e407981972245150e38f85430eda0612489c377068e25a23b6c5330a6a264c4cb89951332185c85485e50aee21dc6a2881b2aba4b8c32081c51a82148c65f45438a861db42a489bf18b200dc57e8c9b122632fc0c981be937f26fc9288d1f0e3a42b41288cbf2b32058c61b49bf826e026c2ed868d193605044898cbf037e07140ca805700aa012c0728d2f209e0e7c1688d03055e2a4a489c15f2b1a347a46ac6850a3e1464420c19f09d91db6971955d25d617442ec85330a6a) (q (ReplayFast.packedGroup 6 0x14c0128d3f0ab711441ff4547820e007c0fc44638c061b842f1905104ce5074012416791ea23fc0b3890308c61c5447c446382ce240c477870f120e42a443b87df118a23420b3c54711c623bc0138029005623a42ad88f90bce3c74479846311be44fc2ba88810c0a1bac434886b10361d84883816711c204fc28988a288c7179c013846309561f7c434926b0ce23e9a2adc02900563c742a788f28a8f23bc2ad88f31176237c2a388f9239e1c5448145478a8e4a2446248bb805200ac2868f1d1205156e2ad890311761c3c48348d18a1a237a462c0270056471245dc6170a1a23a43bd88de8ab723a445d855b11be118c81891128ab71b7c356802b01ca180c302913f0a9e33fc2ba88f90c1e179c375872310d22384413881b089e18c42ad86410bc6101c250849f08ea01a406b8285012522ee26886ad120e185c9eb91870b6a218430286ea88c717cc231460591020e841d983ad076a231446888bb03ee3ecc12d8605280250228ecc59b23b1246e1b190148a97246c2f6854b2219151e2f28546a3a74bb49c1503f87ba40fa8e7c02900563c72231c0270056118a54cc3ad1531151e014802b0aee151a8e2c4ab08bd43ae33f838098d3181412d83bb281207dc7d994008a9731a4014802b0d2e152a39fc17b024a0d0439f935b2005020e066822521d6020a8dbc21d043e0174011841ca3571b840ab51698c3e45a281fc209207d468e139908485df04943c982ee9b3709cc1378d9aa30750c41b04b078c4a50ea547ca8f07ba0f5c58351818dbe51fa81fd03d207e46028b5d13d0a091cfe092810c810f018c061873f0e961fac04380a505be12d225bc435096d437e2ff90de989b04a462640ff81de03fa397c24f0e5d1f2e01a87ca8efb00a43be51698d52473a8a1c699298544c62ff94d0a18b1a5c86250918bbe4242632c4a518c9440637091a2829b0f840a64cd9887e33621fdc24f07f52fc62fa8bf0a1fb1a64a9c50338c3e40ca205c427081502ce22b80b2a1cb03149be4ab58c222ad286fc6292881433612b93ea9eab1b547aa4fd7a6e23f5a862c6d5238942f636c91e4a123173c8b54c738dae4ed23ccc6d928490216015930280170cec3cc4005846231ca001c45d000a1cfc0428003001630726a0cd41076a0ecc520508b8e523eac18692690b6e0dea83dc6b70d1d41be1d691aa953304f454c506d8d7a1dfa80dc17702fe391a41dc03d007220ea429d1132266214a7fec2f520453f961a58a248267127424b85e281f704cc08b811d09d603ea7c9d02b093a3ff278bc27302c2020a05cc487017a02e426684c900e618a496f4df784e227da688c0271a21354e0b6810e9a8348c44ae4d3d804e030c3934d3b8dc20c4c9554d3388120e1268cc05700aa16ba3f2c6a30c2610242be855b0fca11f2663c0b50c6a0f8c8b44c8d885e10dc7c94c858bca1a8c278928a98df184c40d87e7094a460a632c4450c2611f2629c4ab2226423c40794e88d370e8c18681e10d36219c3cd832a8d171a2c8629090989f0074010815a989b05740b7901a9877182c12e808f053d28e651c8a0707a6283a61bc029242930860ae8c20986b049c08740b384c602cc03d4c2b8f7a42e4835886d0a1216d43754c258c120a6c15081cf03f9308e6f98ecd055a3b622a8c5f90b361542610c02701961f5a60ec02b08ba10bc8b64c1b8b8e175c1514c059be20ac47654c039bfe0ab476b4be98bc211d2581c17702fe38f2561c5ff2015139634d84e48d031a8c34045c58db21712397c3a903c21cbc93e4a3ba20219dc7d14959861a331a478c3d711e1244e311942a91e3094ca9547b587561ed2425c3d710951d6e185875a9057424c3f6c78d24d51f6643b881b28151f4e30886428f9f0b74822478585ae409c168477b88924f5a3b7c1e123a91d9633b90928eb714bc872472389a24a1232dc4d10bce4a1226fd0b10b861d92211ce831bee390a207d2dd0a091036348929e87f747cc1d1878486b700ec01b85e10baa0b6a1aac14f06364f62106c17d0f85070e81390cd042d0666558814d87b22a4a07fc16d02464c7205bc6dd0dc20f1201fc283232100461618011007e31aa04ec2510a1d0116237850e80870a3c1e54011802200fe09a80c10389004602182c30182039434285db0d1a14cc29c81990386321c0778011198a032406a8c49196200dc0348c8d0322408c91c814d195a09ac6548cb7073a03fc664803f048a40543e98ccd016e10f465d8cc309da0ddc1a384dd160500fe65b956d06aa2b0c1d6895880230b0c0e18c8701de0044acd804280230b0c64380430a6614e40c88c49018e019c6589239181232a44048d4501ca0b0c66183f7199a00fc022802b195a49b40e380110e461f3c3bd840d013a08320e1c2c3038633149bf804283870b0c1ad4199858606640e18cc506b703247ef8c488387010c9bf819980860b0c299853903320d6c0c88c49018e32c491c8c092b16070c1288c66838730246a281c286b7010cacd81998586321c02180c10bb61a3466280c901aa31246588c8d204605346568251196e0e7405b8cbb068e0ddc58440ff858632a46468cad038e0304346831f067a03fc91d876f0cb6066465d41c3990e079c29985350a7228ec60e81a5108a49b20c8c5390a6e1fb2021c043032203340618c510586137c65841918386) (ReplayFast.packedGroup 6 0x4f9e06780c91ab54f566c980c31bf5358e06580d3018a358a9e6d01b1e051f4601b80d700bd0cb63e8832d1c15192e06580c51ab9192632585b30c914f26594904aa76b230c16f88bc8eff18bc3bf53b18dbe18ac9b893c8a257098c89582d48f2712945c842e98f260ba29d2c0c71bf54e862d7953b00bd12a625484af16fd4e761388a609bb300bc6ec526d84e249b29c5c0c7019a356a2bdc0a30e8e15ea73bc17302ee39da9c3ca5f05be2a929b0c43926c11cfe077873ea6fb17bc5585259805645b2152c3f70549440e2e485d908e9102e23c910324b2102a79acd9502c23a1a797c3330d1d3cae7978f2b0466089479a4f2b9e5e3cac1148f489e5f089c11a82311e5d438e11482351d99329e76b82271de11eae0d990e301410fe6236917a821b08b41a08ca70f521eac3a8877107f204328e6d1cd00494da630093e722c92f9e5ec84ab094e2f9a9afc6bd09d947b68f6885aa6b70d5c1049240a6a737d474081791c814d3e893895ca68f38cc74181731bd1375e6eb817d02e205ec6e64dd7884605bc0b68dd6800f0ab4003533392f6249c0a18990a657280456b81ad12b9000e2178002a63b05144f5480189e22004a7c4957936221bc4ab52a3931e444c4c8515d8a2a263a862d15d13321c44862896aa2bb1c544cc49ef92f20d2c4f750c5a62e0d2c4cd482f8bea093436a844b0c424314417880710d2430c33891e0a18b19ec33792a08d4b0c4c352897a8f1b1e348f046a5a63a0c24995851722ba1454999899d25461c4c4b5899b131e264435284d1227643149a3898aa5471b6c4c68999131e264430985e709a2112c9529285254653e2999d32b0e224ccc387899aa6674c74995851522ba145c360898d1332264c4c79333190a4d1e89f8994a54719bc9515345a7ce169a8aec33322b94cce4cc899b1326263c4c88c5313154cc68318474a2bb4c7499585750a2e4cc48ae898d1336266428a8991131e264c6428c53266626528aec5750a2e1c4428a898d1336264c4ce8991131e1a4422584d1206a4574281533399fe262a998c7130a2e26344cc8515132626444c7870f089613444ce85e7220e3054281532b92d60f4c4cf531da62e249c1e8896aa62f0c4c4bd515789a2455ca7c5315839644023c0c5e910361e043205309a0c641427d0c13901ce3e82983c51313191a2e346868a8f6b093c3da528d9f9a3e7c18883d325194c0e3179040a5fb17d4a9652f1849e0eac9d851d7a3ae420a976c0f524390dae36c84ab0892191c41f90652a060daa974c28525cb073c0fc4c13886a304a96fc5d90ba2127a96ec07100ee0b5a966cd4d047a3c7295bcde31cfa05cc716484382820e048608842a4fb006c93e41d583aa086a959c3cf12f14a7e0a0840e942305045084b298d561a9c3548b28a517069405a851896c312ac6ce44ff886a13fa518c0db00bd24ae4de892b1462283a4dec9bd130204fc5b049bd827a050c4de48d1849e2342944c6b72642452c276851328f549f600c831ca30b203c2934fad9f5a1e4259ed0eb10e642a2002c129000928ee43b879086ff05041d293d506fd254e3ef90650e562cf23f0c67920d61cac3f08a3b167a254a7e4cfc90f2107460e881fe9b373bfc347918502b536666cd8d98935f12ac25189b28ffb089c3fe49a3939e268c25289ae90bb0c44127885c957b0f744aa4a3994720f6455e427584ea49b629e8a609b333c9c1388dba8b8b0ea42e24abd966e0f445b647258b9e171c3924a97805600a40138d98951b2a345b68b37079e2af2546ca8d152e0f745824a8d87ae0f4c54652698282529a920c6ab069148ee0a0866ca4634c249a2815a8b8b093c2fb85c4a1d73eac8328141274e14142e190eaa42b21bc4a45205aa320cf28fec5b50ce2140a81bc699074e40da4acc3a512b147ce1ec814321452cf622485e909562cf428348638a52218c3754f4f9e9e4aca8f2c31b029e0e6230dc61b28e5478e07a8154a39f11242558fc7827e06b47e385069ddb36d40b18eeca38b0d5c35286c8a35b17ac36c824d0c2a0b7c323883f20ca53741b55071a0e2085a8bdc05b235945ae80990b31fc545162f99283222542ce2c59492a117122428c4abf8c2e184455f47ad84e21eb2818c0cb02ba03fa7d3c24504820a6a78ec33d062a085a3e6d24d0f99044601881110856451265fc127085632fa59fc39d24a61a3418d91ea967b14a40ae86a096770e9c8454b2d8a222a8246fc613094e237a592c5bb0b72526a2f7d3a10bde2a2a08cc5110a2e04623aac5cd0baa11ac92693688cdb45ec33c420b8cda19dc8b540098cf21bec37e906b23f9001e11287550e96028400380090415240e1eb92188dcb08fc19e448d887612349a94383862205041c1437f82820dfa33cc9030dca21e43c887150cf10dfe43c87bd06fa19fc1bf490390f2482c4188b1a8dcb21e4905890310d61bec37e88310cda16cc3728b3e920721e43c8886b164a2cb459d90870df61bf433685b30dca240c59e4b3b90f24812596c87910612c9643c883110f21bf443c886b0b662c9485986fa964b21e483c8b3a92072cb485b8b248cf320c458c437f881e0dfc33c94d891e704b46a748ef8dba188c2fd85e291c310fc26745658aca3f8a46fc525289a1902468d11302824e9245dc2df27f91d8636c94ee8c0b03d40359005009a)))) (q (q (ReplayFast.packedGroup 6 0x15ae810856b1fc52cce4bd899b028a25aa53ed58316922c440a28bb4935f305c5b38145166526a64d789a88e5f29f40a28b2114922b1c3978b329bc3560415582af1bc156066f482ad1d2153de30193dc8173037405c465d8cba178a8b0d161238929f65b68af514fa2cdca7b8c1684230b44314821504224562abec9f72afa28040f08a1eaaff039421984271a9155f65138a25143e2884ab9c57923a955be5a8834b16315306586835715a10bf617d82fca97f0f4c58c549996ea3b728fec6eb23fa1ba2a37c5fd28dd4a061e98b0ca0cf2c7c85c88209f73419c7dc86e8a2df18049404c0f855e303a2f6c5ed14c128be2db916e945b28b42518a2e941331145045471a2360af25f7cbef17895156383871ca87f0aec16285e2a6fb16a4a55920e9f77179c7dd92748b97172c2ee8474950b17bc542937c9e2337341568e3a88f311e47884d5381de354a001c0cf000512de29184b6a1bf006c86f51b3a36655baa11c6d9287d4e961e8947090bb0f4442e51f580f2056a45dc5eb1175354e0918d52a363179c8834a8f80e62a3a3b1c5d10ec534f61188d3c9e4703447914a4f826a293a3aac5dd0ea923be29a88eea01b1154a5f4391872246c20dac0c50369000609380009c1317a4a114c1d819e3072688c0cb1a2137c635e94549ba31af4a604b039c122c0c6e881751be1393e7278d7086fb0f641be4fada1ee2c7a1eacccb02ad066629a841c829b06640a683d516ad0df67d6837c9277253449d814512713c7e2b391b69d8318e438f4dc79e3e371a665c6e123e92fe628a871e87171b841c595870d1d2dd66c682711d8d07662f081d920fd2d0631a949927052b069d28ec1045a3b62547c2cb20192256547889516ea0f3c5a04895951e2b022c0c58117f1171e6658895269a408c22794aa85e7171c2e782d285e30bcc178805e9b0709bc1398d82aadf353410f8315067955ae9a1831d03ae0a72ab2c39107dd3cce52b8a5b222629723c9cf330f2543be2c393511ae9115e22b8472a0a7414c3234bfb931612ac4c947f9a1de1fe25fccbfb17f14e2e07a815a9c1703347054dbf9ef211746df495792ae25b2325d38b0c9537666c48d5b1ad237646c25561894a2632aacc3a9075a29a21d1d0ef07462b82064c0cf01aa03246ae4ebd8632009275cc5e70d324a926f6cebd1bda11e475c41d383a6085a622c1e718895536ab78c48a71703449c553fd8c160a82196c32d27f954e606380068f271e4c5bf5533820e03dc9ba552d892e54ca95bc24322f905e695b817902de05b46e841799be205e471e552b8b32017aa93d435078d547e23a850e9c8f3c0c723817b1d09540e76e817b1cf953f685a926ea9df04946ec4be98b9e2fa2a6ec45300f553661898592a9a32d0c1d48a56a5a34b4477e54c3a0c638b28e6d2bf23ca4732837c26700491d8e2ed87629fe724f416f89549e933fcc8374f1b8dbe3bfca0c83e702a937661a180069b9300c46ec4dab8056009c6d54dc79b8e372478d822f1e91526e4939495941a0eb4513547f941a06b45a5547394020e945064a31848e28c298dc99b263625726f7c2ab055e37baa33c3a507662d52a26c1032245510619d829e847308e40ea5375a00a50dc1e253278b92176c1514d939b260584742428385060a4c2f153258b92176c15052ef92aa25ec1e7896aa5a33b6c31f8ef8a37f17348df4bf58b8e52522c0c5810afa2fd24f1c63913c5268e36f9418934318e44d189af094e26824f1d32513c53e367c68a66839f073c0ff50f787b243da7c6ca47069629327b4c2d105ae00ec2f0825f04c638b273dce7b1f190e8e87783a314d139ee7b483411cf54a6658584ab16253bc69ba8e5a8ea739847ae83471e610a5e14b87529cbb2b442538ad69c5b0ffc0124dad8bce4a6434c951e994b329411f828922fa1a3a6a8d36b1aa24b42669cdad19a538760ba81731c39376601a8dd8985f30bc0b8816d1cb930be74c81751c592f2e9938c2f17952a062c08a809dd7088410e8f2a9d873bac7738ef11d8609d46c44dc79b924bba6d5cdc71b5550ee01980311c7536b60688dac99a736b406a80cd1b2530b6072829b185a33f4684827519a53cce25384ab16f139966ff8e4b02fe3c1a646c4291919395672a8f651ce60d0c79e4e559e66399419f8e549e670d041a38f329d9b0d041a38ecca68f225428b933488474d1c2115431a21210722bdc0670af550ae11882251d99442629b9108a64f1604993542582f63a02a05d153259e40829f7c03127dd406e5158a1c9bb7376c80d8e729ca700c4729432d81a20cb26ebc63322b1108e2118dd71bbe05fc7145401867e38ea9fecf23065937766ed863f1bb94e9611582311d853c8e06a93a49b9308cc11582311e3e3c8a6e3cdc90c7e371a977cf1f1a7907460e881ff25a314e43474f1f84424b447954d3d845a08d478f4029805214f421992ee99e734f43a38cf29ca700d40198e52a7df00cc0178dce9d9308b411a8ec8a7cf00c49f34dd39c2205d46e953eb832e13b29f3c02f1b99438e11a93609c6f38dc0ba8eb4994f438c6534a31806e28c29eac0c11ac600dc02f53479bae4d1c0bb81751b95382e06180cf1c154f361b186d29b5b4f3406580d31b594f366c380cf1dc1192e3258df10186361a6b1cd6327ce4f52515c4ab094e28aa6fdd3cd1bf5) (ReplayFast.packedGroup 6 0xf4c58845098cf619d433e850882b352fc0ac4817a55219cc42147e596fa46345d744d9a51a4e7ca90434d89b20d323e7c9930f271f3c40b87110f9e145c5938af3102e2f042868bad177e2e445d08bbd2a9e1e4c3f24b278f9e205c5d68ba10d7218ac5934b6dab92402c1fe936c964f2efc5c8850d29f22bb45bf4af38f9e1c3c40b4aed98de201a40bcbc30f9e2c9c1f38af30f9e205c3898bc10d22145c5764b278f9e145c3e788172b262c9c3488aed975a44f45764b278e262f02576cba129f22e4240bcbbf1786205c3e783e715da2bcead191932b012bb62f387cf0a2e2bb240bcbc30f9e564c28b8af3177d190640b864095e7179c576cba1175a1c8c5c84ae5998e085464145c18c5a4fe2284c5c10a111f3e3e7899295771ac47aa47cf8f9e2f120e5c1cb07c6492c1ad95069573112c81d94f8956f14c47aa47cf9576143455c8abb0bfa1f3c5938b6d06261b84572958115da072c13093d9260a2ada576caa50c3e5752572cb27232631a41e695d70df52aee3e78b6d0a1e0ef49fb8aba956f04ec5d08b91254e57623e7cab70a1a2db45728abb15ae2e8452f95c7175a2dfc35484d1075e16f430e918717221e0c3e74ae595722adc2fd8b6d077e2aec1f18af295772a9430f95c6956f2ae45b68abb0796143c55b81cb06aa0f8c92592bf06b6418a55bcbc32b462ada55dcabb15722db4ad18ae5156e2f0a572c5ff04b60f8c31482f522321a2ca1b813b29dd2ade5d086a9156e218437582b50b662bb255dcb6d2b462ae4aee8ae518022aec60686a90c3e2fca572cae524062182aeed3db0a31480e55b8ba095cb480c15a8ae4956f1aa47cf86f70c3e2adc2689186abb70d5c8a14ab995722efa3e7c7cf04f557665d684d10a12110c225931517212ae655c86110a1a571a55ccba1177e2ae4ac086a90c2257565d6909517852ae65b695d5232631a41e683e315722c9c82595d790e61ca45dd919717852fce84a8bf2abab2c9cad18bc3175a2efc81c909298df17a46374b6d96da2d2a421c141108616f4a5345c18db617025b6cbc517de2e845898b6d1759211e1ff9493080e15d442355d3840640f23f6c6910fda52a2ae8c4910349573e2868098a9930984a64446788ce1972424c6b106222122ae6cbeb03494e1e9c38bbeab972d2c1d48a5eab930efc91155c7975a2e843bd8b7e9573184455c4aeda12a2bb2ac9cbc3075a2d2aa87d0b910da49d299fd09f267d53be5d08bc5175a2f0c56b86a923bd538e35a821a99e700bc679543d818e53ba055d027015536fe6df8f809e2f3c5c7a553e18f262efa9ced07f1c590b669ba94412a4d030e06182d89ee7009c11882731ee548ae3c9922a89eb13d42778ba697972f2c5e4950f17b147269928f2f05353e9e5d28fa717b52e265c48bb722262ea28d1c05b00a613328b1c0e92b26391e12386d29c6b38d47234fa7970a2b74a718bb29203240427888e49d0f2ea45a383a715a528b6a029162945728ac5164c9199223a1c782817b1c910dc67d3829b06720dc27e5d0411f393dce06a8fcb0956421278bcf731e4a4e746dc473d8462468a2cfc0cd04621cf22cec59f0b3a017a0bec17d1be5198624386610cae439a39ec2730e7a3c5a810d021018e030c6bb50219bc603346ac45d5a7c240822e6c5cd0baa19aa7e5c0d504623f2a7c4c14d0bde28a27a6c42b08723e22367c6cf0d1d39ce5fa840091eb173c2eb866a8ab3009c2ac88f482fb39fc0be8ee89c6b38d40b8816d1ce538d675981751c6915ee0b7857a9c6f127406d865f2a5932468e48e3694f701ac9c54a39947229ec1da83ad14a129ee53d83a916d52fce3bd8bf296db05046484a3993a63d344a34a0f94722db450783df16094e56195943d0dcd3b560938ed488e3038c23893949287253427889429dab04b471f40d181a23b8c6fe8eef1c9253bc76a55c58252048c7334471a32211c207fc0d301fd15666c285591b2d570e34186d2ab8304ac84e556b930627a41d5894a935326844d44b73aad61a3a1ecc3d916e556fe2f385eb129d2bfe365868e92cf2bfc4b389e9074e260a3ecc7d90f2152ee02b94ba96e72c645b98a3cab7b294c1d88accab77148c6c14e0d9b6e35cc1a18da081a356ec06880c51c1956ee77180c71bf907360e682da8ab315646c850e3825a438a961c1251c912ca659486fa8ee71dcc96155b9a3fe2612a36d46d04d2075c19e55b788760ffaadac1eb067917b62fa85ecab67178c926946ca3ff1a448ff55b1882a38b2593c6a90d562c9a6d1c4491b4556be268866cab5b569c56e906b10f25292ad5c611294d56a6a698b0ea46f449c91b8a40a2ab45548f755a795aa444c56748e1aab623821eccb5107b2288aad2c3d312d5568e5e1899307662b5a534cd41133a29a41d78ae0aab3568caac8a4d076a2d52ad1c97b127a0eac4ce436586ca0d8c26255a1a8520cf2262c4c50986017a948c05b2521567e11f938cab3713c45a9559584b20092ac4d20f22b556065e18a5f076a264a2bdc0c50af524cea04819d232524beac08bc0925b24b44998579125d1976329865ca10317fc840402981ca00a40428cdaa9db176c2e485350a72087c7f194ed0ec530ee61d94c2a63b4c745ec558196260d2c5a5531d93064c744b94fe596a205045d94c17811e530a2b5d31f0ad52d9e5018fe51419)) (q (ReplayFast.packedGroup 6 0x201483585b90c2e1fcc33c8adb21322b14859834515b21a4c340427b8f9e056413b83030e36560c35486d70c7209ec1d184d1230e213c13e83af14ce509c34a86c906422c9213ec6a909a2461c40785270a4a12842fd86dd0c4e09f40ae92f70cda20141e687f309c2101c37986271a523abc9b8819b200a0404a82804d2a0e056a1d1c7cf02b209dc18186390e36560c13d862714ba0e8c1d7827d8bf61b74379947c84f713d427984f1120223fc5c38bb514ce444c2fb877b09a20ebc04088070b7a187c6ce878704f609f42569178874729740408b7c86ab449c91b8ac884f355245d9427786aa14341aa8277060605643e783a304f22dec5a38b9f174e2b4c224830d074a050434f87b7291247b213cc6a904f202d4a5590cb08860f3437d917114f909e613c8ad515922bcc5434279881e2a8c54983a504f1103e354861f12b22d0c3bd8b488747094436e85ff0c4e096c9ed83bf20162cac22183a3173e2e9c4738aa1167e187c09d91ec87470e8c2078ad5293a2a1a207c4f10d2a103c2dc861f15462a74545830b0d01103e34a86f727ae21d4588880d23890e8e5da949d15590d560ac871a8607056438f4277ab060566207815908be09dc1818355168e2e7c56987150746050429d8ba886ab116c38a835514822b545648ae12a3a41ac9ae435594d20d5415a869910c24aa47cf8a5d169242a434d87e517610c0e2fe844f262a1c541818b9f15a64e7c5d443038d5217f422793150e2a29a427e8a4115c20c0c54344fd8d521b5c27e8aaf176e187c268905710ea2c743ad854f179913f635482b50d3221849548f9f29422a8a13bc15908be103c38a84fd04ee2e7c5698b4717523a1c0a0853b8416477a13bc27715aa2b2457083ad102d09dea33827689fb17f425d909f0c4e1b8412d90752b0e440c27e8b3f01220a3c82c946f0202498a181c61f0605117e322815982b2111e38a850e84f3111c13c8a92888f1aa430f8fbf0ef62d0a201d46715920eb4570427784ee0d565db8b5504f30c3442142778d520ad434c886125523e7c5a486fb181a0f3405a90ca82b3103c3e78159173e2dec5d2824d20e62c3a126c87710e6254c43c4159881e1f3cad6824d02b2449c13b8b51176629944688b8484ef184462392691ea90566135827716a22ecc1d2815884ef1aa430894a5188e21dc43c895924d2206c39588e911d62df493f94ff095608cc292852909de13cc0d8830e849b103c29d95ad06aa09e45d98a65170a0ebc88980810892201c3c3824d1556411466382dd22a609dc0f0944b179109361d786d70c3e09344198fa922de2f2213cc7cf0c22529443b88730f0e206c8328f330bd60ebc20187d329fe15d45be93d70b8609e488b81db208e2e02201c2dd208a54821aac6dd04b6182420188fd29de187c30b8aab17a20d545724403877e094430487cf0d521844a52887510e61e948328403294e4f5c889813b0b86110c58595c9285e402c18583cd1b4618b45c1820923ae522c1a78fb709ba18fc7e44403a94a21e439588771036209c3ef8611077e096c304826b0d5223a44758b7d162212ac2f4927f29fe1494294857505ba08cc27784f30362411482f82a1061e01246a6807d0f921704230845f1762111c104905d0805234618688d08a77103c29d8b9f17522dec5d2885f90be44dc849453b881e56b47d394a510e6419439490fd1711103e2078bab1772242c38a84d10db229ac5718be31f62219c89e853b2715242e3e78bab177213442078a6b17ba2d845c586458a1a1c722cac5a1227d103e48587150b2a242c5ab8ae3061a0e9436d8bab0dba06143e78bdd177213440a0840f21d64bdc1e6883f100a202c85c8381290e16dc2de8ab1016a496ca758b8b05ba12ac3228575259e4e2a485c595121528be7ed838089fb02c427e490ba8922f8c5ab8ae317560c345dc814125ee3f6c835838110d628ba2cac7cf156e0efc38a8bab17ba2c7c5dc890b285e2ac430a859509a21b6435884ab2226201c40287812519242e1df890b1772134436c8b1f0d6218240c2813b029e4bdc4038805251a14345c593b9095641fc3c0860d20152ade55b92a717c52ade12d86e1030a2f8c5718bab17721a6426891471716182c982900917ba2ae42f38ab7163d0ca604b832901315486a908da2aa53006ca7b55218c3e54826dace0b019236d29fad3f502be058c6bb5521a9de552416f9426a9df2e94a778bb29d3735dc74d845d1d39541e95f907ea9df1dec5c24da395622aac5508aa31b462a72a13ca6b14b61dec52b53d995aa2c441ab8bb496571aa4595539f8d320ad4954939e956f2f5c55b8ae2a73f21847cf8b0f21062a829c5cb1f0d624a32953c3b315c54a36571875b179d492e1da8722a4071a6456f51bb963a1d6c5e644cb89964b6a89ec54f179d19f636c86190cf92bc690982b515e118be31782d6988f2d445a48da316851e0e127827b0f06423c7e68c46a23311242e283a90a1140ee1d48a5c9eab29741d494b9162131be16f8aa0981b2b544ac8aa2980355bc5ec44a5894a1e02595c69f0d562caa37cc25307ae1be2284c66f0a112fce7798db902ba4e2c7544bbd9d4205746d84b27a84e0a7a579c3d7028245a23d1c31123761e8c1a74ab98d521ab45eb467d881214c426890c32a522ae4403809b0496209cae982da8ceb) (q (ReplayFast.packedGroup 6 0x23447a9495988623dd22c6c58d1f79254e018802f1ba9165e2cb952a92172c748ea8b1486ff2b5c5f78bc517222eb41bf8b4a91ff2b5c1d28b4a91cf2b141d28b0091cb0e945a884a71689235621a842f1eed16165e08af5158e05145654553a80238fa15ecc951972057461941138e8232da069c2c109ae4d7c46a8e53057a116401183f50aa607f42c28379152e034c646909b0ed61d5c0db81130a4639ba340cf611cda3d443408e1689ef3d743a984fd112a13dc54648e38a4618da468cf631cde3864a1e8f3a90a305746de484fa0322dca421cdbb1d5a057477c48339d02148c75748139dce3a846d88e610ea640c23cbce151cd250f479b432d855e380a0ccc1590a26200438e871f0d6e0cb40cc813b032e1434276840715a22b5456e8acf25b644cc6324199865a0564400871f0d6e1c7437786f30dba144c0cc81a1032a1e5c2de84c7095a13b419482512032452c7ff805b00a61b4c04a9403003a158420e4199865a0564400871f0d6e1c7437986dd0a264c8428684ed0b7a131c0cc81a5269a12b62568d9302be058c6bf44ad9b763ab40ae84ac8f2f200432246379d0237d477a840b1ded0dfe225837e8c0b09442b845b9848607e21d7c79722050cb60ac88010e3e1adc38e86ef0de61b74289816b0a1a204c1e681a3034206740ca84ed0c0a0f8c8f3831b255e3ffc08386d300a604849078f1f0c6e500c2b8832d075e4fd413c8a5f14d6295c532824d00110cb6263871d065a44843e985b920491a06a1e8f388c0b0564400871f0d6e0684276871d0a1a1b74289910907da1814369928928f62bfc340810124fa1584a0f831c865b131c1968833000d18de2b086369067131c3e98ead1cda40c46dd40079bea390476780071db5204e0ac851310021c74379850d098e1c7c35b8813257e479499092bd1ffe041c27686d300a64c7c40b8151082e1f4c72a8b1f16322c445858b13162e09348544817a85e551c1cd481382b2200438f871d0a1a1adc37786dd0a26442499084ed03321814369928928f62bfc340937300a604046cd927d0ac23744a0f93128c0b1b447ff86050a6a40620ccd23f09b614dc0cc48018a2a05623ffcdf51de60ac476747e596a60d5c58047d3a4564f823dbc035005e384a3c3cb8706ae2c2a3adc4350e6d1a6ea608b988d0310f4a184605a2121b4cac8841c8b834afc3d045bda4562b9a2dccf391c2e50f473645859dea3be46c5943b1839103e188840e8ae3096c3048bf5237e178a29dd2c11c0d00fe070803f24a913f67078e61000e3cc2270d55b25c2071226dc135229512b63798ef8894b1bcc7734481a522434222fc62928e911360c581952b91110e0258a76881f134494f4303a2f6434213dd187230905660ac827b0e220c0a1b6c0570129056613d836d02b22e9c387830282b31f3c0ac827b081e1434263440f84f614341b68ba502b209ec3608b9f171a129c569851916f6103c5a383e70de64afc1b48b0f06ae3d841d786ef14b6572468a870516da42b43028eec881f184c1d287b921d6201c41f84a50d8a2e8a206c40d17ca12ac5fe440d894e485a1b6c30304f61c3c18187cf06da09ec0ac84430e2248ac2068b8717b22ed442994f9081e2f4a206c4f1081a1492221c50d04f5103e31586b915d91036409881120ca53e45da8bb316fa321430984a5175d0db613d87cf02b22e3c207840d17321c445cb8c5306d9103e206870f04f510360ac8ad10f9e2e743548b8f09a210345cc869509e2461c42794c10d9110360ac8b8f173a09ec38a8b970c221dec1b6c50d16f109ee13d8ad304f60db45704385894e20021b6c1590f9e0db413d8303070a2b6c35684090c322b54a7c844b22ae201c27887e715be11f472e871315b90e163e7836d04f60c0c56a94f9100e41ac3f3886b0896465c56c838515be1a4489d926b159e52b456e43858e26163456e94510c26129ca65436d82b209ec568434da06a103442885b5274509ee0ac827b171a2ea434c83b3069a2e9c909886710c21e6c8478b9f218619fca6f8b0e869b09ec5d481590f9e23944718303171a1b041a6871317490d361d986990c26179c2538d551f7636b44318439046606c40d7920884f709ec3e7840f06062edca7c8807100a423c3f387f3101a203c1a68bdf0d2a20046998385206a129c5ea84070aea2f6c35c836c869b2edc22584d10db21c4c5ed8613094e11f429284072222136c2b891ba84f7103c3e782b510c2423ca7c83b306060d345d98713176a13c413d434d856a219c430908f29f223ac474886b0e561e94434881b07661a640b586130bce129c8d88d5529d2218c7dd8575087213cc5da81b104661acc02487270da61ffc3a3835108860d343588b108887209c3f38409207a11f4240844d21f10d365da84390aea2ec42c2862b27f214bc588820315760c2c1a6440f82b22e6c0ac82b510c2423c5c784d1107216d42df8abb16190e8e22591ec868b0b7c7dd4321a15244bc5ca430382b2146213ec695238909ee34a8bb71622458457841598a2e056213bc69f064105660ac871b0a1a0c0c0ac82770e3617ec36e862704f62dec5698a5b01020ebc3798ad3174e0da4587827d06ae342ca1c4321875e093c18681410f6e0e0213ecad3174e0da4a9b8b0e84f71f3c0ac83032b061aa413d8ad515be2b3cad384f10ef6) (ReplayFast.packedGroup 6 0x1a6c843887320ca4b6c39b81c1086a4fcc53b85230009043e4008021033202843268659003a27040ac850f264206940648663095a1c541b485130c72135c0b5935f1b92043c929855f0b720d1c175885111c63a846098e6085d72a5c66993f5055a3cd4a158ad11b06308c56382ea868f00740ac850f0042028440081990c9a19644e09321034a0324289871506d2198c256810f24a616e454b935f0abe13b434e8dc919a618e426b816b06ce1cdc21a8ac703824fcc47180050c6d07069fa815f0b3e3762087c15909ae05ac1aa885111c60dfa064c3b7237e130a050c199003a056428787150bf61b744e08513004220040b5836901421de40c98195031e120473985cd11ea19ac47790c90736174410e8355257a136c34088d102121a7406481b709ed028600e81590a1e270428980210332200405081a3038212342e688f511de0e6c08741c18142068c0cc801d02b2143c2fd802113823ef4990871506d2144c400935f10821a1c34e8399021e4a449b2810700ba007c612821b06aa204c0dbd3d906ce05043f28ac8821f4c8438a83690bf639cc256866b06aa18a44288acb10260d54ac182770bde148c77940a1803a4c840ac850f0dba144c0e084e701424a44098914a814305640e084e70042192c00e850f03321c541b489c11b8e17ec7de93210dba144c0b58e730b9a23d4256866b086e074447785d10c522a5c8db914b27de048439a876901423b0c15681b70a462142050c01d0042270421b81590a1e1b740cc85fb1f7a07042738e7303a22a5c99085130cd618a447a85cd11de46dc9f7864b0e2a0da46e385d12296048484d87570e6a1d2c30684ad080e06941e6880109ae05ac9ec95830d361bf4225887710e61f9c832848321864b6c03380a101e21cdc0878c350eb6148c78841c1804200744e09321034a06640ac850f0bf63ef438a83690dba144c40084ed0d0e1a141a386532522041c88f865d0986073c0e08ec3177a0ab60af81631af107064008021003a2704990815926be06940b581990c72143c38a83691b8e372428985fb09da1a1c1a386850dba4a44083911f0cba194c2618fbd039e2a5c42a942f15e603b4250869d079a192c26b93d92b061a6c1b386fb089618740e088770fce11f439b8ac705591cde068815f10a10ab621587cb021e426c39b87690e961d5c7da90e51aa631341568d6a90ab192c99083ed06aa0a9c9f98851158e2b9c87043478b9a23d433580eb00f60e743149312804300744e08199003a143c38a8159004219643268513068d130e820900b07d90d1e36e832904a2500c02b805500a6452c08386bd223e177c2f14021a6b20082165ca9106962a6a143ce2f1d1e0d1c7514021a64205640cc801d0a1e17ec36e80210ca6038c0989402804300749a681a50332143c2fd880111ea19ac2e8862907da494c1ce8687004102de9ec95830d3619e4835872b24ca4b6a010c6dd0652452c40e805926d500760cc84c3016e007440081590a1a198c2fe871b0d6e16442d1851300424faa05bc15909860664326801d08d60b2c37980b707960f1414388292b0d0b2e0cc85fd09861934165801c89fb3d143a984fc859711ac8028a7b00a62b9442a401d8986007458c819902b22004286818f0cc617f458b82ca96334d6400e4af5950a1e5a00ec1990986198c2fe880102b200749908af50a1a2c5e38d86b709da144c7e8847495eb00740ac88010332130c28682ca94ef3b3c7208a7709492bc60b08e7e8597198c2fe871b0d6e442c2d184ed0a26008688e8474803b0664261880102b20074990846b0c9a17f43c48af10dba1c5437985e300420b2416581a495e31c6c35b85910abe13b42898aba803b143400e45dfa5d215142d640218a264cd40d283ed255e2b9492985e3249a024ca7b838f00ae0154a3c85ac803b0664261864d1002056438d86b72216153c2d285a310764c84276851328f62aec20e81fd003a0084083805301264c241e28fe90bbe4422261caf1098600ec0cc880102b2143438d86b70da608ec472813709892bc60cc85fd08de19ac578815895e7087c92983ec89874c840cc8af309860564412946f15ea1adc27686d322a2107257ac80118d92bce0ac81990bfa19ac578c8010a1a17442e9871b0d6e452c09b86d2865b0aac19647979eba1e5c7a54ae58dc22b949e247f19e6e3d2c1568e1489f70b44a729022821f043c09681271cb1043e02487270fe21d4427d810f1cbe1b0c72c4ac19582362c762827121092b9e21c84311ef1044608885231d3e05746d741119dbe361c76e8ed91dc638f473e8ecb004e0cfc1138ac702212b9697d82968853148c21784291f212b86370946295b718e47849085196632c432e48e58bfa173423a45bd855e438214cc8ff11ca16f2143c2870532178a353c6a716712b6634f934886cf4f64ac184cb0d35045608a8366905b0a3c4168e470d8d2b4e0eb9257017509de5e0858506ae29245978b3704ee2c1253bd43d1be910de21b8a771f3610cc7ca47b7806a00bc3db8e251c02388c48e8e2695a32b4478984311e152b4621a842f1e1910de21a84369597087c10e801b00aa02ea563c12b1da9214677d88511d5d2aee011801f083a016c0834ab99d6605846e04ab7968a2e641a58b0c886f10bc21b8f98951b10ac2188f8e94ef10c421c8f9691a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b422eac26b05420a6c9fa82590baa1cba103c00527521c441f884230b0a028409380310c721b7413586690cc61224242865d05364fd4325940b22ca09641038f2b1f123d3442a48ef8036004c00c825d23d5213e00283f11f122fca18ec817063a1c6c36f87210e0a1c042ff8043109d235e0a08a1a863b100c40b87f7000a06fc15e871b0e020c7242ac8a3210921466578108902f1bcc1e24813800a2872400c45d1d491fde0028156881b13c420647e59c4239dc78347cd9d0238c40b98de68f9705d40b88e30896f3dbc25b8ef28ec73bcc734816d1d51074e11e81d2884f109c2188d46885310a4568475b86863b4a3a9cac72b8a4b0c777473780a6452a397cad12856421401580271b1d173666993f30e5e2b0463185cc8e5f08c41158f208dff198c24494ce8d4f23d42b195048d37041c0268637ab6200922e6cdbb02ba3ab2145c1ad26a5025600d801f051602522ded01b146d16e602a80592615167e2ff913104ae52c22cecc170a1d161642885719e6a058c0af8d80863b0edc287860b20321a3c9a1831d03ae0a8a2afd45f0a1d152e31286270a3d14ee02d8546828b27d44fd89f3028a27e227ec60b097a5172100d2e52092080227ccbf5237e127a27bcdc502c23ada26dc41926bd132e00c8ffe894b44941cf448da39a0544012432d865a14ea088c1111bfd120e02d85ac87c72b64ac1437f8a1a2d0a1b3c0af29f50d1e843861d10ee21cc3f39065040a2df43dc8b4285ff0f8c13090c885d704ec156ca7d2b062adc56c84ca850f2ddc1cb427784b6464210ec2d11509077e10e87531cd20d0c79b41c1a346041a0dbce751c3e3d9c79f943d1ead06666b08d9f1ae250f46d941598a96248a08ac50d0651034e36e8251008703841434005800a06dc08a804302b20664002880101a6144c68f866503821bcc36e865f0caa401407a850d00b2013402981df05fe1d8ca518151257e453ca3480250d0e0ff49f541df8dba0edca5192bf26d62072069c00525ea4c840ac88010332001433281c10de61b7408a80430a26197c3348655095a069406d8beb102e077c9e98355022621449c485e3015e2fcc10e80af26422b1c00281990caa197c0ac8513022a200433281c10dba1bcc0ef93d30e2a19a4286916521ea11641fe80d3200e148c13b8dbf164109de11a822f1e41034e0cc80050cd20bdc05786550cbe0564289811503be20040b580d2843b1d4c1a0833f1ca1077e9d483b72711045602181590a26066400280e1043a077c1228115249240040d2421d9ffa4cd20efc1590332001432a880103be143436e80e127fe0944a9841df8cca07068ba871a81db1c5409b90a0814302840b1815f1acd02866b481611c51010e00281b7000a0664332815900861bcc0e04043808606840ce8005032a056428981990cbe199440081c10dba0284076942f255e452c2868059281a4b3c6a8881c81db0fb417a82bf06aa2094089914b287e016c88e84ec8143010c0ce81950332001433481590cca070425687150346358c0d084d702d61a1c35e84e71b92077ca179253073a096ca06939b020e03b464680a110a22b1c47184f90fee1fec7388c371c99028602181a3033a06540ac85131002135c0b580c9014205840af8d5b1b22102c6c741df834606840ac84e71b92010c0ce8195033200143348665038212b438a8d63079a200426b816b07da0bd417b835510a22b1c286949311c608045e08585135e09dc39788d70eb6077c79041c1a98e1adc0e04043800a010c0dbc13722b5010e00281b70de6010a0dbc199000a06dc070819d0cbe199432a880103821b7410e942f255e0a1e01f9402843b03841f682f52b9d070636994c6836f038432f86550d061a143b9828308d6500a084c5fb0dba0422088cd97181e3c1a087d1772842087a084c653016f038c3e6401d8b3a44fa002c19902b2007428787150bf61b744e08005031606740cd81970a2604ec400816b200a03d402d805900a604849488d3f016e193466094a326e215c495f904327ba37c42d640b799a60da42fd86390cd639cc8b284371b8e18a43118201043a2a5c9f780a11d8602dc0b184fc816f36cc6af85bd1b490286ac183670d3e1aac353402191aa2562002c159000a48fc0508199003a143c38a877919821b7401084e709b50086002818f032a064c0ac8779034e066400e850f0e2a0da44e0851301421934010880102d64d7c27694af0d0e1a7410e8399016e043c4688369257a04d40e280c109ee0422087c8e7021e0584143410f950a36ca05bd3d92b061a6c1b381410bde2a545a58fb509462d0a002c01d02b2143c36e89c10a2602849908005034602dc273843d28f63fdc80c914b00a6205c884927d063a2b4c20e40b7800a068c00e81590a1e008499081990142198c4e084ad19a61c541b485130cb215d4400935f10821a1c34e8399016e0d540878bbd0949043e40081b6816f4c8438a836905360a849d48d4d00e602dc40980c9855a2bc46c440b786d218e49ec958306ce05042f78b4f16962fcc37f8111016e148c473859f068635a2002c01d02b2143c01093210332028433189c1095a334c38a83690dba144c32c864d0c7220040b581a5079a032408784e728f63fdc8a58059024245f454b8545212e4fbc00282eb27e62ef453b4005a6424fbc1b493d92b06) (ReplayFast.packedGroup 6 0x3bac987957f0e6602143d88d311a26341463e834120051f2e2ed85c9078e143c23794408f5331142698d0f18f233ac680943d18ad1d8e2ed85c928811cee29a853929da087c24894ea8e6f17642e4951e864f17442ed81a3064d04a622d80288247048c65a812518d5048e091812918e91cbe15e8d4e8e1b1c04347441789ea4382131c2d10d7a18bc10a826326be1a3c18b84168d4f0fbc2118b668b731bcc38d85b9078e00842dec701233d15be09f813d1691155e385919e885328ac2de410d84e204321acc491098d0cfe27c8a0684d316b447a420f89d64b1a0d8c235044e08b478c40bb951e0af41e1855700e618e42eb81b1054e02ec13480570046328c54b833e836308c41ac87a90e760bb410780cd0362361219fc231057a0f0c31c856f1ca6198c669833f0bf24b5c1558429151a3d02210d393084210f447a469b886a2a3219fc33f025a17346678d4e8bf30f0c176c23105da43a41ac43c382520f0a2efc0c126f2334a2eac135058d16e601083c10e361c0436f83310d1d134e50193a51419102e07a86df0c4a17fca5143298a1e182c23a41d1893638b2084cff721150086010810904a204540e8402182121a340e880210e361c1c4f3943682130744010840b0652134c08481150ad71c1c91141098652074408a80210816134c929832903a21b84002922304b6497438f83f3160e1474084904105ea53543cf856b21f5134e19481d100420efc08a432983a20084370871b09a60ca4382870124aa452c029827689a71c6c269840b03a20084370922304b61c3492a850e89a70744010871b0796143c235870520a1102e0e8800525d907460e8840b0d1a00842ed839d073e1bcca63440b83a2001426985b9037e0da42059535019117362918dc102ba3aca19fcf051d6a05746e142bd857a0d0419f8d6b1c56057471d42bd857a0d0c6cf8ed102ba3a422e3d3f527e516e60e880210dc2001499081bf0b72108c2e38399145a1a1c39b45c789a654d22dcd2ff09a7074401086e1000a134c31281bf0e221c1c38094372a2e0c6c1b485b9081603248a583cb009a4c244e045b983a2008426987070e221c0400281bf0c4a1b84990914b0846014c5168d4315860f2a27cca0b09e22812269c1d100421b840028d3724a64674343831b2296013438d85fb0a3e1474806906f167d115e2fc93dc81930324a6b440b940228941ab8a02878704940968e48863b30bca818e3c857b390c6b8815d1c650a6635386be851754547514259892244d20e8c02104b21a342ed81d10e3e54d4383839683a3001401086e1037e096488780e500561a142e885db0d1a14cc29a853902760a2c12881d105320e5c38883cd030a1474990900520023f7c008805b00b204843e2813119822dbc3cf884527b24cdc55986790cda41ac2698507089245b214cc6f30517008412c86850d1a0a2ca6392068517096428791030796307c64480592009096601086e1000a0964377828b0e3e1c0438293ec85170964377800500421b842a5937123c5096600280210dc2143c390871b0e021c142fe93ec83cf3c3c6ff8f1520fa365a0e7c07902a9073604280291a9102567fb9504804300140df87f7012a0d541e180210a6a14cc0898c9320464c8419481e70a1a55f2010c1cd0042025408a41cd8e42008404a80050a961c6c38086df065217f492687370125008600281bf0fee02541e181cd0e4216149908355057a143438f86ef06d21c1c3808ac701da1a3c8a580590b5245ec8be84ad0042204c54b85551456148ca0b84770a224b4448085cc839b00140e68711012a0f0c0df8355039e041c00c83ef193a2fca0e7c09507861fdc0e68005037e073c256850d0e22147c2a585fb06aa0af40268053020209646a181331f3a126c039825f1c59096600281bf07861614990835504b20a2c29194431429096600281bf264224ac3e68812839f00140df809507861fdc0e6850d0e22147c31c858526420d5415e86690cc612fc26087e90cba4d9432593f322ca2b9c0e78953152e0da41f78ac71b8e3c5c7c482a721c1073604a83c3000a06fc3fb858526420d5415e854b0a1e157c2fe851f0a360da435d91812032452c02d8053298e03b40e6847517d2210c6a18453143a4b4c29181df0ffe429c4fe41cd8fd2215a076c7630f96509472040958fee00140df8817012a09442018c93196e24aca3f81ad11ad025618e860901da025438f87050e021b742868737280502560768005063a1c4428f851d09ae1b74304854b249a171c99088170fee06fc28680d30e8a500c2dc809509b6100402b8053265e177c8a583ef04360b5c27384231f121e5c47f88e71caa07342918e43040f1cbc77441cd9f0a3e1c75a840b1c3d03b618e87f7102e00140df86dd264209ac28680ed0e3e1c1c38287012032452c02c804d00a645ec25685d5040e0a6422b825926fa4b2c907940f039a41fa12cc609054246fc27c8c2504b21a6c9b445d58c121b746a18fca840f00140df85850846204c5158523106611dc6c58df528861d22076c7f7102e00140df831d0b0a182436e93210e224ea428e851f09b623bc42788ff01da081c71b849119a61752103c4db0e22161430482071ac6175625685230ba903b609b80ed06e117562c280a1024e00c400293a907e218e406485d51fba3e24473872f8686)) (q (ReplayFast.packedGroup 6 0xa1c499928f0b9e175c13b93f1270219ac025818d257e008418986e12986467c7fb85630d7d02ee9768000802f29ec000c1090042005c38886df000202ec28785fd02061c04a638c1f0d1e52f423a831520c502ee00b8711004202ec18a8687021206340008105002e4cec06485850206189436f8707183e197c07584ed0a1e00f499840eb81d646d428740eb8bc6439c15c8423057a0cfa05dc0170dbe1c3200bc001031a042401086650cbe005c189940924a60e741cc82bb281a4cecacf833c802f063408480210e36000433484ad0dba197c332865502060414286933b0b0a24bc291801701760694a5e80eb0d0e0c54058851917d64e2442083670bc502c624b80b103a103ae06d833d047e017c2208ff70936146205dc585158e03243348665086e0c7c28e851f09b638dc6b193e701760ccc11c8a9703621cba05dd3e701920c7c19e8ff71fc61564653872e802f16142918ac7019210dc31c83ef07da05ac0d193a905ee0be4a1f82bf1ac64fbc6538017271a2a5c39887270e6a436c3a387eb00e611dc251851909ae48243618b4303ce0ea477e40739ac612d487794431bbe05846ad40178046005c00d805f08b212542204001831a0424010800106260e642ab8001021206340108313073250241ce86e1233a068c92982612a36099c2f085cf020604148cf80731fee4aac716804f203a013c19e938d0aea1f32039c5e105321462000c02100021b7c039832f0e1901ce0c6810901d6000438880210206143c2fe855f0c4a1b7c2e3831f01921c048e48f2f0d1e5564184831501da026c0d294bd0a2a418c3c985e308ea02ec03993931c59026eaac8a1b141a289c4fb8141049e28ba000c10901d6026c010818d0e3617ec09b836f0492088419783392a2248f436e858506e2171c286868f02a2135c7fb8e53028a05ac0d2936519a619ac21b86291f1a2a147278b750b9a00020a2c09b0042063438d85fb026e0dbc6458249067254441b8854b0a3e1e7c248842305a2051416583a91419054628e85190d7e069424d94ce81370634010871b0bf618e4286892f07c6560c53e815104be0694289809b156e0ab430e948f028221dc87f8b4284bf03242e38639063e147c80684db04be0a9c9d480b305920af416885df0bf10b2601d916b26ce0cf212fc5ef236619e415e906b16022c2c8f78a0282a3560c0c685850042040c28e851902d60694a5e928b08ee574424d80b10bde173425b939d231e1bfa075c70700421c6c36e85fb01d604dc1f783ed248e48f41b79511034618a4027824922560b5447a85e104be040c2868e2d09121322075c3ef07da03ac28981a30c9618a4153818d0212171c064823100421c6c2fd86dd079a18e4081850d0b0a0f0c49782c927de44ac16a85e104be05441998ff71c5a014402584c90d3621f487042c987da4ea41e6916b02a349dc27684072b060d1c55b40eb834604240c680210a3202cc06483c30b0a1e4c31493a9054e1c6c2fd86dd02060544a3585e104be0b240758f2f009e18dc35f42c9a7de192c2e380c9046218e454b841682a317ec36e803b22d60b2419e831523d504260c680210d5e170408486df0c4a1c4428785fd02a203d408287632946102c189901726762fa419e86672b3d054608486df0c4a1abc0c687110a1e17f49b885c1004203d42af810524361d8ca51919f05fe05ac28a840b0626405ca8d86b90bc21084716804f06de1e7448283b5117904260c686af0b82008407a876302120bac8c993d102a250348cf933b0f751ffe5588aa1154645cc55447bba02e17848c983130dc20cf4aa9823f2166532435f804b1fee38b2175c0f518da143c2fd82ea85f70bec08284c485d7143c36e865529450426010818d0d5e03d43b185c105d61b84189901702a217843dd813706de013c1248e2d021223d23ddc021031a1abc17590170bc2175c2e080f524361d8c17f83132a3605448c986e1067a1eec28c8ff71ba21ffc0278e2c8fff17842e7938d0aea38b43e6d58311ee232c8eb88c28f7700840c690170bc2175c2e780f50ec605448c9921b0b8203ac027824311ea122471640eba71a198c08280ea8f3b1e5c0ef832d15150bae3ce82ea85973c5c19685ef059622523cec0f50c4e157c36e85fb294503ae3cf80eb1fe2541237fcf8d07522d0c9388b4716a613c46ca42998d7e1bfc14c440b9266102a3b1c15719ee405a357c0f5033a46ac2a58fd70bf61eea27cc42309f116e6add8d9882b316e487186c302b116e67be80851ef106360c6813526ae16e40c68021215a06fc221819328990ebe0cf91da831b1bcc1d785b90bb606343b1828f0f3a1aba3b1c5b9031a17642e48c1f2a3d06361d785b90bb60634536808f298e549a047c76d011e143a0c6c3af0b72176c010818d0ec61abe3579526831b06341d7d53500420cdc1d747cb833a46a21d7cd370b7217642ed868d0b921c44a6383af183e1f2c1cf879d2a3d1f2e2dc83af1a6e1c4460f85d90b920f1c147847513810ebe2dc80211a6e1c44a6385d10bb2176c34685c9075e19ac3c487a907760e7cacc951e8f6301440278cc08f53176c2e882d30e6e4d1c3998a7b28b51cce2ed85d105a6055c3d443af9a6e1c44a6385b902460044072802b0ba2176c346853500420c7c60387cb07760e7c63393850a1e0b5c22d84bb075e) (q (ReplayFast.packedGroup 6 0x30e466d8c7d1a0a0434698411980521524608804502d23f7c07a80e50bb614cc2e485350146559c21f8c0919b255749718ff5099a238414f864b0442116c28687cb0e3a046409180851986316c61c8cdb1a0a34c40bb8df6814701140b481e4805301140b48fdf01ea1b04072802b0ba2176c34685350a724cf4800925125924cdc3688ab302220a5c218827702d606740cb828705b60044098815102b634e43c980610f6613cc014873508b61d2c287870f030a14642f784770146315a13bc0e5086203d48ed876300221c1c13b4297808a05a49288111267a14d429c92c90da22acc7ef93370d8217442ec85db0d1a172423a8d6316de143c387818504ee06740cb828705b605442f784d706a61e4a13bd1db0a3a135c0a84111822233220a8c0e500564824095815084bf48c4143910e82d303d44f39599243a24cc53d40478a92559c0238cd8821f043c0d84045808a05a408486f30a92176c34685c904be559c60492e30e3a1c1c16c425f82d204240f2c6f30e6d05a602285490d1a14cc29c816904a21bcca8c833d0229074e072802b061e50ac118887e82d301142a4823f0bb61a34299853902d20e740e98005067a48e4a8c81030322023c0d2945b0f120c9a0e9c5db0d1a0e742ba853303ca074c19e81db04be04f45aa91d51699097ea4a95631439074e2019563125505a60228549047e074c0b4423f88de11920e9c0450a92176c29c80050206074c38987070a2e4baca93947b0b39074e08281030bb61c742d185a503a600e43b681a124c6022ca9341d38e3a19940c881a50f120c9c4999579288a0234287416980fa01142a486850ba2176c3468169020606440e987130e0e20b41cf82d72abe476c3d441d380fa05a40818105008a1c742a485390a6e270428e8829004a0234931416987421a1402285490bb61a3429a853726420f141cf83cd0e0e56340c285a302d221cc41890a9165213b420e849b141105a6394875f02d24cac15a90aa808b176c2e48137267a011408483370de60f2c8ad829e808b17442ed868d0a6a14e402282510de61c3c38a9023073a04540c2836325921b1c16a92af0bde32ec64b815f1a39011602286d103ce04dc36085d10b9214e411f800506c6040c0c881d300724b1c28a84e90e3a1674220957b0cd5074e29a85392592176c346839d034a516c19392af0e3a03840e986390132556422d9234847f1b440728b6f0bb61a340f3839d267a1b0401585350a72079411f810323b64b240c880111a5e044c6229495196e34a4ab18c58847f03942999321080632dc63b8cd72ac634b40b68a3483cf04dc2e8868d066e0f2c2659375051e1d1438384012b1907962ed868d073a321c649947f075a42aa0e9c5d10b9207920e8c12d025632d20d8d56919f5067e64483ca82a3049c6354113806600c46384111987a058c694410f8456089466841098e82044c6138161190d03ce1d4878281d718d48e9409b80a2012c2674095852e56ca039c52302c6383200bc0170002476c28a92c6802f00040c68021002e06840cb91d10fde01cc00080390042025409780f3013613a4275868f062a03ac2fe8c170ee503ae07093ff2a620bf432b865108810256636800101e601cc00b8039031a008404d84e90a2613ac3478f2f062a143c2fd8095287218a415683e32b0629f45428f8d02822d0c7d18a92812b43ec9bd924d1c5901ce3f780010072008404a80730bfa517c28c84e909d6156c347936708a619a423a4073812a06340008017032e16140cf816b0c72008404d84d709d213ac287868f1e5e17ec2aa832f152e19a433284ad019224bc6b1869b0f6e148c0968ec900921cd490487db0e961b0c03984791bfd02566368001002e065c0c68021033e4b1c2758f2f09d2135c04a85c70b0a05ac075850f095a24bc47185b91f1903ae00080170342065c0cf864b031a171c2c280f302d618e4010831f013613a428984eb0a1e1a3c79785fb065e2a5c2aa86530cc603247b487b71a7a04b41568a8526c204440ae8dc481374b1c0004095831a008410791c8802f476c000c18d0042000400b809501d6026c1898707073103ae00080170e22143c36f80eb268e408c23593c081d7005c000809528b5026e00080170c4a1b7c084801700421b7c04d80eb0d760cbc34740eb813603ac00b80010c4a043c2fe866b0a364cfc91e924725f1043e04d80170dbe00043128150813703ac00b86df0002497404a818d0e22189408786bb0d1e0c243838423292a143c235925511ea06c49e0809a8363074c0d8410f8042063400b86df0002497407580950e2218943838423292a043c2fe91b50cd6146ca828ff909f606c62698796821f54c402a810f2872025c96a801b042e1e72087c5ff231e117c087879c81d7005c36f86250176000204ac0210b7a29ea00bc001031a008400b8095062650246368592812b1fbc00b80eb0002042431380950c524cd498840eb98da025400b8001031a00849a681a50a1e17ec1f680eb0c521e7ca1c84c329aa43ec2b28f2e82a3491ca984145828a3b948718ed8828b3cac8708c0321c6308a084c0e1007e54c204ac0170002063401081090dc20c4ca04839d24ba175c2f084710a3a025428f41098fde005c000925d0d4d03ae32980bb81c611bca98401780020634010806b002e0c4c05d819d029e) (ReplayFast.packedGroup 6 0xa42ed868d215a0a1c8918103269d03c6001868501e2039c08692490da5043600180f11f421de466c40f181e21a1408686d32b0a000a086c0f10faa000c02d901e81e3000c34280f10da61bcca3b873681e303c400186850bb614cc2e485350ef21bcc91f81bf0b5604d49ac8c1124c60a7c06c83c707165132078c0030ef21bcc9ac819e8147039466b853d1a59027604e82350452339204ecd1b044e33e2045c0e51a5a30c464984331a2102262998ad717862eec8828a5e81074214032c26f04e630a2007c5330a6a00ec44b85891125003629980352aa22242001c09d0a92000c007804719b20032023c68d00b20432006c003013a1524007810f0019003e04e85491822000c1d08fdf005217442ed85c90a6a1bcc00784a119b2559c604823f047a0a7c16a899d133224f44cb89550c1e0d12007c6f3000600362ec85c902d2547a001c09d0a9200a42ed868d0b92000c1ce800d19b2302411f823d04860a84041809d0d1a152466c8243067a00a49a7400d800602742a485750052003c3ea843d008e003425882eb01ca09dc0448cc5190e330c03282a4811309ac17582c301121d0c3e083b7063e4c9c0ed95630a660b241dc400d808e02742a4800f0faa10f4332955d25c6091c00180290d821a34299853924720cf4990810700224c3c00c88090126003466482bb198631ac26e80a2801b0d1c006822d04463392006c1d10019011e007809d0a9212c404e80030bb61a341ce800f008e15242ba80290a66094499381db139647544e940478a92199416e857500521a3429985350a7248e44e589cd1302273c19e85e50c1e258c32183fb1a2e251c12889d2801f09dc2ed868d000602740e88549005214cc2e4853905b6558c00782a105d6546419e81b1008e331465a956d195255d465888b91ee5011e13b8a8918424c841b3400f80060b6cab1809d0bb61a341ce8549005214cc29c800f2a320cf49a7400f85b6027400180d503a2152401485db0b920a7497d8243063e003c023808b196a08c4658408ba5f62a24081819105b215ec0b780670f5611dc0d982a728f61d9caaf874719de326c6784047844e089467d400f84d6035413b809d03a2152401486c101ca00ac0068cb519620d8417487af054e426caaf80331959003613b80e500562a243eb83670eda04bc034808b1fe20b6414b9496800702742a485db0b923044379800319b2302411f804f053e0f2c08180472245000e342809d0de615242ec80030cca12c441683288007027437985491822074401486c101ca03540d8800d07960c7c007810301e20bac0018cc519ba34546508d0723061eb2078c029111a223c15c806120b1003e04e86f3001a0f2c18f8549182206c406a827703a200a436080e50056408c00782d9005e426c3d7814904ee0394015802f0e6a1d2c84d875d0de6176c544816f00ce161c1e3952706e60f34383814b028e061433c844b01e23fba007c09d0de600341e5831f0a9230440d880d504ee074401486c101ca00ac446909b0f5e003c0a4c3611969003e44682770371003604e8549182206c406a827703a200a42ed85c904d60a7c03e82db02a20c7c081819105b20034654877d0f1232b2006c27701ca00ac01787350e961cc43b8909b0eba1dac544834702de019c0f481e30f86161c29f800d001e0724310814922da06d43ee415184ee035404e8549182206c416d86c10a6a14dc99083c3199231ac018815109ae13749b78cc287874c8413b802901ca00ac54487d706cf31fc2918c808373039401581b8813b14d429c809d25923f7c9288367267a00a42e885db0a664dfc99383c301d230b416a899512aa265c4b5959726590f0e29a8fe685f332a4ac5957514c102761b3933d0a66027417c93270da203a4616833f0da2176c346839d267a00a429985352ab21c544ca8997127a26642bb826f19c10be604e8137066e1bcc8ad82f881d3091433480e8810703940158d2919260ab46188cd719fa339c21882710066020a04ec46f013a319a1b8d33904ea0d1a022d32701ca14cc022436786ce4cf401485330da2562c4ca43678da24cf401480e50a660b6c99c83470a7a26521a3ccdf0a46337219fc0e50a6630c466b926d1a590c9e9da88fc85ff0b0c65880cd184d0be62ed85c918321c6217bc5db0d1a17241cf8b272a4d0226072879501123282175c57f184d0b6e014899285b3312462e852318c10b5e2e4853904824e3206ac2c3198a035465842cb884e0392164d1d513290aee654822319590ae613b80290d8203940158731219e436c6a5936318790ad699385d90b9211d4299957119ae26944af81e1127d0ab665b812b1a510a6687b8926836306c4ab4822b19a907460e88c5519910a5e01a802f18b509de072842f0862352a0f2c181126104c60638c48824733f4647815f1961046634685330a72048a014c029037e001408185db005206fc0c9818b0bb2046403d8135288a0712091c2510de6481208cd3590051028e072802b086207449044045995232dc6138275199900a6346804502d200a42a480a3021e143c881956719b24b8c086c2430219043e34685330a72094438a951925c6043619e9004814700a42a4804502d203942998535182204640b58005033a065c18f801102461e240519567181255747fa88e1021e116c0428cc31a26)))) (q (q (ReplayFast.packedGroup 6 0xe0078251001a012c009809300060042007c029001a004c0078745000500a6008800c80070034026804b009e014400185db0d1a063412f8108802320a400187b1007a00e429985351116226444988970af21eca007c003001a1ec4026804b006e00e402780510ba2176c34685c91052028c335800f298e0e5c9188c45297a229a007c037007a4b7c026804f00a2000c29a818d15f255544458897111e2224443800f2a81003600692f5008e00d400680030d1a0044022802904a255dc633866901d20cf44f08d2d19c20c8c6208c3e808b00440068003008e1a340108045067a55dc128850f05f61c82022c011001a00a412880e88053004402b800c8023011c006808300520944abb80350d1a0cf49908809021e0744072802b16de004404e87270e8e019408a82b50bb614e429b934f008a0e5c14380f51fbe1c1c95883f3004a11dc1538061014a0b644c94045808a440c0248cd71a5a08bc045404981ca14cc4c9837105d500a60328047006a00342ec85330a720354041802924720ca4abb402983a2176c346839d16de0cf4404809d021e00a403493210022039401580490f924ffc811845b188a101484e958a8053202400194c70e4200a4a7292ef06a5020e0068003195501960418251001a55dc023800300421a34032408380060084023800d0d1a14cc29c80d5021248e4032ccab0679011e00680470de6015e0018c1e808f1bcc001800d0bb2176c06a94c72a4e0a3c19440358a6a14cc006800306f100a600180211325003601490550b92174401a866b005204d400686f304a2000c2ed85330a724bfc3bc923f26b206fc856938d209e4c8c61680f106de020c03280888053003401a86f304a2000c34685330a6a14e40238d4518ce0b2c17f80570c721c440c2808f03a200a480981ff18f60c7c06f893d1336265c4ca869f215217c42bc927881bf074417f80e5005604240888fdf0f8a438c0a289d11a59023e072802b0a664cf4681808f185a33b419f8065127a4d0452f405784a21bcc63380030ba2176c34685330a6a14e438f92ff072e015c99e81fb202620f402c923317961244288851701063f543994057800614cc29a808f185a0cfc0328bcb2b1e24f2023c00d006a1bcc12885c90ba219ac00185db0a6614d497f8047107a2f2c6848ccd26724e1a023c5c90ba219ac00185330a6a023c5e58d091a5a4ce4670826f14bd00d600185330a6a011c3bc8034808f003437980030a6a14cc02b92450232011c241900480af003437980570006301c29982510a7254642ed868d073a04240349245023101a69a782b480af094400185330a6a045408c92c500ae573a006c00d20aa01a400185d10b9219ac3904089800614cc29a8a6108f62a0453f40838a6a14e410f93291a3501a6006800313ad00d691f85ac8053176c2e482a101ca00ac2998c2d03620cfc0328a61210a00d4aa8400d828e000c2e885c90052022439081d10c7219ac6a282cb022601a463382ff01be03940158533036200346168083067d01a62e485d10cd618e4072802b0bb2176c29a826b264a0a743a292e708de01a414b859f0252048c6588c49018e2b6a094c53504420864697412385860394015930d0e6a33f467d8c8f18a21da493041138b9217440148003028e0224390866b1a8a0b2c31c81d101ca00ac34685330a72008418f833d022607ec633948104420bfc084811118f6143c7ef87c5028a116c4e8815882270394015826b264a1d14973806902460a5c6769085261a04c2044c029028e000c2ed85330b9214d41a8933d053a023c0448d4518ce340c6168ced067e01945308113129e25344a4915f232d044e2ed85c9053a14cc616833f011e0b0c08881630a1e04ac0948c3e8113000c2e885db0d1a172433587170e0e0e5c06a808913c234b499c8a3881ab4b9c39b408f8bb6172414e853305f1022600189d506ba150a014c003180e09dc0a385db0d1a14cc29c94c7072e05240e880292a32556419e8cb726aa0222014c14700061c6ca638c0701aa14cc2ba85d10bb617241359325053a4b9c04781db04864c04014890b05a6044c09181d303be0e1c9a3815f2a99052634685db072e035413b80030a6a14cc2d3863901ca00ac29685c9267a4b1414e843d2ab2340c65b8cfd1a460ab49aa8cd71a4a0fdc4c98bc317762d2c115854121e245b437690e0828f17242e880a3028e19ac6a28003031a0394a63814903a2054400681b10296319c17f89c108b607320a5c003298e176c2e4814b25ce0a7a0a8c6850d1214cc19d8d5100b254ca0a5c5db0d1a17241cf83c506760a7c3a2808f00d2069439d87328293000ca6381e724a20bda0a3c003180e052400185db298e1c6c0a39526829317642e489c125ce11d20a3c003028e30442e885db0d1a172414f8169011e0e7c3c482d3268e0694399414784921f1a051c0030e41022e02285332ae20ab4051890d0115043e00180e50a6600cc67c8ce519a2247467a410da6760cf2078d103000614cc29a9571014634b42c08bf681bf076c014c0030a6614d44cb899d132a55cc4cd40038052110c00140298052037c2a48cd900b2434400140df8052152406f80030a6614d438a84e081bf000c2ec85c90a1e4d6423a402980061b4407885db0a661724924958501b2037c15082d7185a0cfc00181bf01e2) (ReplayFast.packedGroup 6 0x39846ea8231055e105c6794063804e08d47508de704620d040928063023612a46a74235804e1cfc70793511ec623547af874b0e9e11749c787db0e920b9425a40ef9ec23ab47a8873f1cd9000e0ca8193031e00140c591d1005e011c3bc90d5010e0874aac86dd01de146454280030e3e075414940ef800a06540c9818b23a200bc023877921aa021c108821d060603ba043c211008e00140ca818b0ef24354910802f060648fc0c7819302d6021c55c84050fa603be2898235247e04d40e280ef082a3fea11acb4107f503be20f85690ace1b4c38f408792a636e47348ea91c2a3d2c7b78f5d004e382c077812504623dc446a8fc31ed64e5c39a808524b21d440438f6d07ea3cb461a4211800a515c023802f0e3a1b74106c32f05f100be0238005032a062c3bc818f032605ac28a85170f260844287870f06ee1f4c8d7870f0ef2435491086df0606474418f820d005e04d40e280c1046a3464a5d86b9068e512a11ac4371b560fdc11882351eb50fde55c83f71eb23aec39f8e7887ef240447990e31cf50dde387877906ee46bc4a9877921aa0c0c91f831f01ce009c705944b0b621f4c7bf8f8121c63d821bbc3330dbe1c040da421188861de491f85d525ea1b7c38091c8808f00140b583f7032a062c0c9818f088e011c10883770e22143a1bbc3770bfe4bd48c78779247e117c8e891af150a085c2ea8405880a102c0b08e991c6637a4a1e8e9086ef4bd43bc845f0bfe47448c791af05db085c57a421188860fda023c3f7008e04e42239458808f011c28740e7a44236e46b78d7b1b621cfc97a8da6808f0fdc223818f0326062c0ca800502d6011c07392f5008e1e4c002844707ee06540c5818f032618e40b59055005f1de491091d1063e08340178161042235846ab873f1ab908460338211081636a4118878f054e0fea108c06706ee08445a38b5309e236ba017d021005e35f46ac8d811ace35dc0968341055e0bb2017d021004e00bc6f58dcb1bc604b427a80310e7900be013802f08122ae474c8e331d6a10d4092873c8813018c1088e9b29a1084615782310f1d083691084051b6a04d40e28409041a35e47538e9504e6200452b420d82c208447f08757055e1d3410644099bca05846af421186ee05846b68db701de566c61a40e78e2217ec8e88135038a407c07384090c4619ac081842104220b4498f8f6888434b3457a4409a03e1c443bc91d1081219348ac91b315e9105e09681251cdd10260e280e7203e1c443cf86270a31011e002844707ee06540c5818f032605ac289813509021c443bc922123a218e40e2901f0182011c35e84e724ee37247f182d115ea2a1455c81b7080a10d4096840b004e1022023c7110dba474431c831f09da06d418a83470a8a2a5c023909705a24fbc57a8a85157206dc21a8405025a1024205cda91ae23584a1e8d9e8813058439e8e98808f2a5c3cf86290c46409c5428eeb27de2bd40db84f7008e10166d981611d450fee6a68f1c87ef111c00b43e38bea1b9a1f0c00512a90f5e12e959487ab37bc60241b1933e06c44c843cba56626221e2c40922ad07262ff81c8821b5034aa9810c8787187c00643b98cea2d221dbc1ed06790d1630a834487671adc0a2407580ea06e21c8c2df15250e2e09f8a1084c741849b640038006098a1c3c00310a10dc600188ee8177000c05d436f8006193a05bc003016d080600182008003000c000436b8006119a00bc003002d0d9e0018ae0807f000c01f40438006010a1aec0030d9d0d4e00186608697000c71b434780063cba19fc00329690ca600187728647000c57f428380060a0a17fc0030cb90bee001908085f3000c95a40958006025217bc003287d0bce00183d485d7000c66542e98006500a16dc0032a590b66001943885af000c92f42d580063c6a165c00328310b2600189a28587000c9d842bb80064c2215cc00329450ad60018754855b000c23142a580063e4a099c00302650a7e00191008503000c14040b9800602e214bc00323010a4e001907a851f000c3ac4277800647aa137c00320e9097e001946884a3000c9b8423f8006519211ec003278108be00193048457000c92642298006452a112c0031dfd088e001925c8433000c86b41e9800649520f3c0031f39074e001901883a3000c82841cd80063fda0e4c003201506e600185e2836b000c34741b3a10625ba0d8c9992a9626320cfc3d312ed06466348a64830b31a4089416987c245a20acc69f0d5625d2041d34d010505460a09118829718a426a414987a246e20a3c1771cc50516001919e8263000c1c841298ade048e46b8a0c823f266c08ec97b069625aa08cc0a50df5045695f848c822727dc1da8a26802317fc12d8010822317fc12b82f528824ea2041c0830845043e94e92da8213000c370919f229503ee81580f18006036ca3840ab81324ffc02a80aa81d308cc18740e5875a2d4206fcc6f14b502ae9a6809701320b4400d80aa81ab5024a6c40a5924e0f7c4b540a38c2218744d9409d944e0ecc500408f85264ffa045c3d712f502265858a9d23ae2e0a041c11d2632047a034c00301f5019630f86f8806b0c2c01a4061812213f202bc3bf0ad501261889292808f04b49b040458bd20daa01ac3dd26b500a606287aa80231b8459f400f85e64332006c5f50f69000e00184430019)) (q (ReplayFast.packedGroup 6 0x5402783072812041a0e8c1530002012c02884cd091e121404d81d10c0e0a7c9da4403805e14720a9c01502d6004c0a9804d009606f401b80390846100c00092fe88070134025816b037a00dc01c80150026054c211870710761472000c44308061b8c000909f0a1d000644284110072146441d8000882b05ac88744118e262214026804b00720714000440f8f262872201c4031209102e31281b88813221446e8919081e2442202c8851192233c0c988cc8807221401c8715088600021ffc61120a50fee2f290ba86b70f941ad43f98a221454454435b86b61c9411f43f7807a00e434384ec87eb1ad43bf43058c121b74025804f058a0fb4182905e858b095c14e82a3058a00fa1d1c61d07450fc6368927a87b7184ca8043cb81fa3af40a943b793360d5c4ae43a5a366077a1c7c00513310e0e4c5899b131e314c4c8437d96020eb44b5437ba6ce06d21aac01b26ce246cada4345849e0eaca87837a85db4c5c0da42b98c064f8a14cc0f50571070e1da8344829b100c4ce840305da100c4ae4123a95a2f6203dc80710ee1d9428140439bf638746ed402f8086249c021807b03861434017814d0a2210a426381bf142e288c50d8a0d142a048c225861325b617a464f85c5100e27dc3ef83c108c201f4256414d9452286c50681891405010e0df850d005e053414c851107de0d540d6856f1d06010c7d6435587de06fc4de8a0f1d0651fc5e28bad16fe2c4c7e990a48533053428f82990e1e03ca14cc1c30a1a131c0a681bf005e06b43e9856f1d09053636e807b0a1a00bc0a68293262e1c3c4cf899126660e3a0a6c02f029a144408f414d80f6070c286802f0a3e131c14b90c50d4a268438393331d6501ee0df81c30a1a01ec38f92ff004214444c984c7124e26a48ed8e3480f71bbc1c18fbd07061c3c37981c30a1a00bc2ba93ab00f628740a68931126a24a425585e9053105360df814d024651cc740414da8fe4cac1d28a2114522cf450d407b8e1e1b741498309038600bc1db814d137a23fc03d947f177e0df45e2414d805e06b42b7807b8e1e147c36e86ef0de606fc286802f1d020d541f78e83029a18d482093e9007e125c03d43b78a1a267c4c8933312f60e3e8aa898a87071c3c28f81c323b60e0a14cc2990fb10e0e36e82930d6e136c114813725c250a20e1c1c3039b1c4428f41c3805e1b7428881c3039a1c540f28021023d070e288802f0dba070c14982cf837e084e00b811e83cb18e486281d7837e005a0e1c687137d02ce11580b280af03640dd402f83861aec0a280570a2214343798711280e1c3c010895503ca2684493898d12d624f44c883db005d070e37981d706320c6c28f81c31076084c1f9839b04ce40340124213907641fc377829e8387075c18c831b0626143428f8021133e070c316841920ee47e495d906d04260984a0283b720fe0544167838f0b6210fc9c141c383ae0c4c010899306320c6c343850d0a3e0e0c4aa83b7038625721dbd4ab0e3e41fc01d913083870e3c4cd80a502b21bec43b881b0a1a1a541db81c303ca278c208927f0f0d0ede24a89be871f18049ee438382b202940df850d054e0fccae4871f071e266c22b80a502b2187c8258875101a1e9443b882706d225ac1c1892d06ae47c4774816d1d450e3e49b89611f46257a1c1c86f29ea25920ebc6f3233901ee0b5851f10761b7414986b702d6476c0e9842309da1264209849503ae01ec0dc80250de2494c1f741d7871e075c1f880b300490c5e5a588031789054636e85fb04ed03ce0108a1d0dba06fc1c1815701e6182438883c10a1a4bfc3808705036a0c5c0a88511076e088c174929708450ede26381bf0fa612b20a8c51b067e108c01b81330936125c1ff83d681e70e0c4958157037e063400b850d2b963a04a3f815114be2dfc0798bac82a351fc52f8b7f175a2efc852808102a2201c31d863d0fbe206c7044383837e00841de94470a1a1c440988301270e53642e38103020a1d8c38581088263464c098940886df10fc02987e906de468c1fc848f037109067ff8241003e4daa1bbc33103690dc609593be8173124405c418781f2061c8d342f3844a506a176c3a712f50abe0b591da846b17fc1b8421b844e4822108c6150afa19042ae41f5800a25720e1c5fb04bd064e0a0923b0cf219dc33f906b274e170c2dd94b283130f4c355867920d64e9c2e185bb0f7e0e0a09cc14125ed046e002899e811f50544ce408b81160f2a021c3df07a22d5a01fc043007e023a07fc3b109c903be17986b30d6e1472073c5150f9d030e0fa8550817f144c05f8bad17fe2fb44c986fd10e641943dc8b90817f14545e2409f875a3f6c127951d070241aca7340878312502203ad19500ea02fa017d1bd0f16027a007d06b0e561fd497b85270a4a03fc84c4003805e011c00281950316110c3bc923f031e064c0b58003001e021c3e992f5018653ac8e88135058e0a6c6a68a850809021e18192f508861de491f85d523a20a6c55c81ed03860872007c02f000a06540c591d108861de491f818f032605ac97a80c3010e095c00792d50c5e463c10d40c382720b1c19c829a810f0bb4031c315076d000e0238005032a062c1818779031e064c18f816b21aa0844043800301ce382c07787d308ee018c7a28ef11c0e3a5c72d81250185018e4a980631cd6) (q (ReplayFast.packedGroup 6 0x1afc081802502f2144c423840712ae08144d3410d879a04343329492821b1c540ac921910ea1e944c992530a1a1b7422b825b002218141ce8387061251844c5836912d60edc9208f470412128c4d840d5849650bc06a800505c1035638a80d502190b861e689550e2a0564929850d0dba0b8412d881d073a07f4343805904510b864c5893d03f73e8c4c8410d8e221c54929850d062650240a2810d073a099c04488f503f6017402a84c902060aeca85802484971c44463410da4a60c4ca048145073a546404440d5a4a60c4ca04810c8113099c2f083130e221c54286833d248e48f404d810311ea05e4a868024808b0224379942f24a614340228005281247440a280d506020f9c377871f0d9a1b2c93b95570b8e1de49c6404585c61bcca17850d2b9247441cd824b13261054aab89eb139226b41708ab5008910564c985150e1e0e0c4cc42e387ce267a170c0050367145c4cf40898de602240028999285e02240028955011200140d983dd12d506ce044800502d614344c981b310ee206c3ef898b0c2212aca7f927f118a3f247da82e305c2220c21c95c0836700240d940898dea1b741de8313281247449fb850d24a60e7418083cd0dde1c7ca6c814506460be42f082670766040c34e86b52b421f3c0bc938d157e4f24203805d00aa1de443b84cf1036105404484ab29fe12b47f940899316171c256863f0111105655f93c910ee209c20a8bd11556186c5988fa31645107e403887720b6141220cc35b00f5105e25583fe853f113c14f441594ea29e43bd8a6e880b10145aa84150e222d4220ac415080a2d543878b52882b105420b8b4918a60fdc5a34417882a12ac202898716ca11246298fc716be145450942ed85da256a20ac40516d610543e784098e1e102220ac70f0a2a10260798992880b2d2c20284150812144420b91c110d61cac5a284a3218e25ea204c409168d10165a884ab080a105e2048b470a2a2832204cb4b08122d4c359841516a217cc3198707082e145c5a48b450cfa53e45768b4e882f102420a8b51141a12ac202cb490892101220ac71316a510265a591c1081221ac5a2872b0a2e28348c4897a8823130410544098d2213c488a44059f8e25ea1fcc13f25ed0fde28a83f582ae00ba11cd1b31fc6095c14e901104724f2a1ebcc150c910f2e02594aa86f7206c3ef85e908c2191c03e82dd23ed0d9628e851f09d254121adc4ab0f010b5631282d4839318940e443558e1e008216ad19328121b7c2ff825105a9086601e8218869b116c28743278d220d32183c12b2411000600083ca860b00041bd42fd80020d520a8c00102a10bc600083d680230004008411580020452058c00101610b1e0008596803b000400e42bb80024e72156c00106c909de0008c168417000448d4207800213120ecc0011875074600082fc8387000417841bd800207620bcc0011c59055600094c282a7000415d40eb80020ab2050c0010d15026e00092f880e70004931405f800209da028c0012401013e00082c6809b0004641404b800241fa01ec00120c500ee0009014804b000401240398002017a01bc701028900b60168ecd040d00b62a98e42802b00040819330802709440aa4001910a05e400280130626070c00a809b000200f401b85190e3a0ef414385d70bc2127a009c1c3000200b438e86f30002012c02783070886004c0498015013600f401d8037007203ac0de4039910a0134025804f00a248c42e3402d83a2070c4428179000a00540a9840f01360004026804b007a00ec01680370072013c02884430e3e1c7436083f5078248c40d283cd060a07dc2d5820b27224f5420284ad064e028419c8073191a15c465380c90ab22b1c90484dd0eb50c9e00a8409110a234c0c988ec8417005404d803d007600dc075c0eb0a3107460e18179009a012c027805108860fb491894bc8387013402581c50e0205e44428005009a012c01b8039009e0144a2d8145246106f60008326802b20ec221809b02a60004442804d009600f400a8013006e00e40278051037a54ec9d081c302b6516c45888b3115e22b4450857d028237b41fc41c3809a012c027800100a206f49d0953b0886135c1ad85150136054c000803b002a004c01b80391162287445988af02aa227444f857d04123d0c76b8e571c0a3a4c2538af6837b000438f409b837a054c0008885009a012c0278051099a026c0e183f71242236448f88b1075a48c448a81d10282082c2d9909487ef012c0288001099a026c0e18411124a184446d83f7110a144c4879269122d104604d88d3110a0eb404d83f70bce0054009815b03a3012c0288001099a07442508153110a52f428981a710c6103a1fbc00100960144266809b038607442508153110a013401d8037009e22d445b88a10bce18441d688f11f76549444e41c382a6000444285170a2222c445a88a1115a22ac2f38139205a49ba04dc0010136012c02884cd0942054c44283f706b6145c31888b1116a227413781c311350fde000871c83a306f40009454837b0004286809a813f050404f4179914e054e0a98707009a012c0b581bd006e00e420a842282a705ac887800111fa0134025816b037a00dc01c842307e6000401b804d009605ac0de80390e3a10440bc81d12b1a054c01e803b01d646741fb85208823013402581530002) (ReplayFast.packedGroup 6 0xa241ef892705160f344cd86ab033e1a443f6919923ba19fc09d9517285a072ca7b895d2bb62762145c98512fe54fc834898f0a2625f2144c28b051256e2145d1ff13890a26834922d23fe1a5c4da82e113b5067e286899c819b143406689c7129e0a240cf800910e63eac9d78976833f1434066819e851314341b99558819b0dcc28680cd2ab209461e983110d561362066c25106e614344b791f3124e25b4066825904ff144c4c742598d5213448c388610dd616cc2da93d684a31434128896f06e603347dc42518c3a4bc449e4241a31a00720f3c9ab00ca27a20d5c573277a15b20d4c2f7060103ce07380f2819f2d44a5f8bdc8017283c00540bd817a189c0f340cd819a033a0c3c6db109105b601182fc82bb037c5d2414987a63d3a069c60901a504de32f832881030204ab540db893a036a097c1292665049ea238354816709440594125875a505204ec005013904262df850881ab1b8406a40db81b60b6a075c03d01d503c67738e4106863b3a067c96912ee0eac49c40cd819a0eb452540cd948a0ed458440b9830e0e6418d91a6810302041d683a91505020652983b516e101fe1c58a3316c5015e01e943280770a342a69518803f34ac65c84b91a4d00364b889791272185c006401d8a1a180c95c913f19fe113c01d945f0976166c3139023003e127c00e8547011a07c40818333004a104c02b81b50e021afa02bc6df0e3500ee2868603257244fc67f845b00ae10fc25e846f007600e40908105025e04d4a7b915300fe1b8462583c90f421fe46958cb91a1a33a46908c951866089c2188d1080ff33fc89f843f0c064ae425e8039020a4b941b740578a1a180c95c913f19fe517400f85470666015c68c86450dbe0c8a02bd023089e55e49a585a1093e18c438b401f80a60414a948092801706fc00f805723b6264c50e8e83035206ac3608149084638cc1118d7d004e058c754807f0516002c0408425017238d421a8c90801708c41168227185e3a2c0058e90810300c41af810b04fe324203fce3300621b0409b833707c632441ae8eb104823adc21890ed1d1630dc3fd401f80ae1b0450e814913260dec0df91db08460584076815d1c863634018802702da333c066807f1dd204dc19b822919223ffc1ae82410d6a049c867801f1e0e4b2475f407f943a05240df899306f6476c211815d1b1a033466780570d820584076816d004e390c0188109027a049403f8ec7045a105439a87fb0fd602048179499019e0a9c18740cf9c86287421180bd09363c0465f8c908103287421180f11c6a033c81582a508ee126c848829109660e7c0408a50819f213416083fe819b03340678edd1e0603c61a9835904b2124423680f080ff390c0928d8d004e264c6488421084e033403f8edd00160a2415e8a48884f333c01890ce884308c41138edd00163b420b6cd8d004e390c0188a1d0846264c0a4868707c60cc402d8121026e02e41458e35192210d427f87fb019e426c20a8231194a3b720aec16d02ba35c220ace4321e63b1a0b0c16102be3632084ca1d00a610543438109137910560df899306f6476c02a8b1312560e7c13095170732085caa182bd05150ffe15e8b0487c71a1c198822886f728740a4822323b6293c2114057943a264c010818d06f647449e78057027a2d6c582810b1cd205840af8d71149e390a02bc993031a28740a48ea907c6088c6be816300ae3a0a1f1c37b279e28740df842282931b840a4437b821e264c01781bf002e1c5a1bac17d02e205dc6f24149937a326209fcbe929b9043e087813f0e262efa09fc13f021e145450e86bb0dbe264c01081b5028a0c240eb8c0b166a05245b4410f821e04fe28a84091785043e1ba8b4b0a2a28744c9810f027e2eb2087cbad0d7652140878699028a2b5a1bac99306ea0eb42f38515143a3d24589437586e60fdc5e1435ba5360f8a1a6d2872066527a12ac14507dd01961a6837b131a01941c3899304aa1b1441f9065088a0dd212ac991132a264c222861308b60d6c4038507027609541c1438780ca3b021bdc99b00cb264c4c686132ac201944ca870f133e1e041c340658e1e01921bac9910a0e4a8c09d82558a2a00ba032c6ef131a11143099561133e0dec4bd8415049e094c12a806507fe0dd451d44158dae520c03d899080cb267c22285e912f601941278255070e0ffe22285e90fbe206c230927f0b060f6a1bdc6d70a5e111430985e9070e1f7c40d948306f611841ed83bf04da24f21bdc3ff127a111430987e710360dec154895487ff17a420a896b0d5641cc1ff887704da1f7c7e2441598e60e1e43b907312d50b8ead2897a85c3180c14f4115a3ca0452125c3bd27ed07ee17a8257292105666718730821b1bcc01a40d5863606d2022c711133d00d6022850d285e1c5438880352b92474400289552b0605644c5896b132224f455e8fa2806b01142fd8715285e494c28683cd04960354838810d05ba08144aa899302b2486443c872b006a162ca30882509420e1c2929295131607ec4a14035879a011438a824b040a0564a178955243221d43d2850d05c225ac4cd898b006a07ec4ae940912790b860228997040b1434023410d808a1434023804524a650bc06a824b079a1c4438a850d12aa264c0ac861f243221dc3f38827021a0c4c0a2839d0bc2099ca4990b30aea))))) (q (q (q (ReplayFast.packedGroup 6 0x16ec0108403027602948cd42878d820c7c010850d131611248f6813b080509f61ab896b04eb1b0418f802084cb03fc4cc42638dba0a4a12fc2930a39092604e81ad1759091635683c4847727ac4b99037130508de37486eb0ce219cc2db8c2b070106660cc8da88423055c3838e3282fb0c441e884d11f9e5334268941082e70cb43f8416f82fa0dd4751816f1c21051e6e98173028d07ae9dd815283af00a428741bd8dba4b1c35b91750a1a0d1ca25829d2ab602620aec2792aae56bc0ae41b3870e26ca0d8c4490c2210620c2c513005d05b67b88f0502be3ad20b0ce8302c255120a8cde11d1a0ac46f140b38c6a02ca078cab120f22aa43c8920b0df6421c5558aad0d522a7c85b8aa081bb193432c81b881870cf412493ca817b0a1c28e405f806e017c28e803700be030c38d8313050e09941338035029e146424482ba81131b8424380dd04be02f202fc313052e0c4c02f839d202e022426092b081130c4c02f82870dc2017c189839d020a030c17f871b06d6098c25f8039036203d40de81eb02a1017e02f826107e6474407a805f0ec6474202fc05f022a030c38d82650bc256dc189912504b6173c33486630a1a02249c68055201a132202fc0c30726043438d40258dc2017c133802481870414061400781e2001a061c1b306c616948ba83130362442c0c2844728de05b41308713067a07cc06187150397072c5cd8b8d173a2e3c5398b928397072c5cf8bab175217b483441cb8396075c5588be3105e2ee20ebc32110e61ca410881d7154e465c5574211962a465c58e41d787ba40fc5ea8bc70bda1a5c916416d80ba01540b6871506261b841ce82ff01ea00f428741b386261b8414981d7007212fc0d941d7898206ca0e5ca3f148e29ac52c903f14c506ce389851882f31784133826502f106c611d82370679061612286e4824f0b8c4cf409d8362286450d8127144606140d98715144e027412c41b19436049c511818503661adc38a8a2703963ee481c81b1142d06ce09381b3144506c685b81b0830b28a4089c12714461c4c0d9409d924e526c089809d2812464c09d83cd2145049e1088127144e286c45288a3143a0614434886110d61f9c40d908f1f3e1cac1198a1704ea075c51442338bce112c30991b1094e0f6ca7c847f08fa14942948233018e10b41834185944e179c0c286ea84eb423c1088a250d66049c5138a1b0db2144450c84d110724bdc2df827514021a6439c8a0284eb05140974211824e18e43608720824f049c108850d142a00bc50d8a19222641ac43c94a50e1e28a2108ca25024e286c2868a15143a314c0178a18824f0844514812714321c3c5128a1b0a1a28546298a1c824f1b7435d82250e1e049a108c9271436143450a8a1d049a075e8398a02824f249c50d850d142a11242f48a252776055c830813b024e27fc5018a1d095646b410889f71442182416141cb924e02740a2949a830b465c50f89272936061404e41b383ae249a0d8d0a9144106ae00281be833f378474c41238d6a3f8a068c75301a223440b18e0d1b5e35cc6b295391b4103fe032898a819b39046b48e451c9609d471c40a38dbe102a033d153035500a64c881cb014600dc49e819f1a8225747d888670f3600a44b5895d0d320c2c1db80ff064a076c67f89948053067c4ae8fb110d61cac430908f10d21f9c0e58699132625ac1858067132a1c4c120899900522632033c6b30ede450c2ba83510da500a622584a7105e355489686130a0e11fc2948067025600a2007c867101a21ac35184f104fa003a051c0a31326143406689f10246263c0d889ed0d4613c40d989270a2e26dca7c8385078a455c40289e913ca101c40694ad28a227742ba8693206906ce2688987129e093c0d941b18246263c268850d019a261c4a7824f0362249c0d9c87112ed06c6051850d019a27c4091898f130e253c1278517136e53e440381b10e2627a20d8c44b0db256fc3099483284627748c689e48247143406680a313e2048c28889b68247143406680a313e2261c4a789770896145449390b121822172066c0a312f606c44f781b112f6048c4c9893d0bea0eac066898f09a206cc34892130d4613c443590bd0622003a0d9c98f0e4626d20d8c97b0246264c28681b3039603344a081b10bce0a24338955925090a2689691e8819b03348f441cb8146267a0d9c123014614344c781b314aa25444dc85f50e4506ce4c784d10366218484790c3131906ceaac922524ea06c6389894a824725ec051893d019a06cc49340cd849e0eac0a18fdb09be0e04835867310d62fc2051c0cd12f626444b58123033e06c40e58941048217b40518a608397552c834894b0a9e17b20d8c123033e1bd40e5854f048206c20e5c19f12d626442fa899501471aac34b9197255248b441591dd10c22af41ef813b1f3e249c37b81cb0146144c4dd4123833e03340918939051225544b789750bea41a43f689690dc209844b6822f12e50a2630f89750d221e3442d4123833e1aac091893b128a253434887ed1f4a42344a5813b0bfa0a241308629053e02844a0839d07423ee2144c955157a420c91688770bda209c89f94ad0aea4852091c6ab033e17d41448955157a420c43b887310361ca48cb91e10cde1a4441a89c513b6112c89f89b50aea007445d812285132644066819f0bea) (ReplayFast.packedGroup 6 0x3fb45eb409580de022c04e800523260f3401780270276011c0008ab1154656bc550408b808e00040b5851c810700bc013813b008e00042078bc5154a2eb40b48ba080df011c0178001004e01bc5a3813b15422eac2348b0e80df011c0178027027601bc0418aa3177211a45884083969201be013813b09a200bc0238a850cda2c7c013813b09a219b497b906b10f200bc02380f1101642e4013813b008e20dc5ab402f84ae009c02380010c1200bc28e8519033a52ac9d984552022045401387a102ae095c02380130002182436e8519033a18d49d994e3059500be1df83c1004e02540ab40278a1a00bc0df8027017e0012013c06f000200bc0df87cf02d61de402380130c1209ac36e898f00ca07d41e087150386463c286830326b247dc14d89550666022c19182f907da085c09a92c71e56071421b80c101b206dc0cc80c727de13cc013815880df00bc22681be805f0194017404b83a64d0c0da402f808e0004017806f0106502402380010a320fb41e086090dba0b14a5581ed0206012a041d4090782011c000851d0a321f3c04181a525165744542816d02ca14349a6408380024b1a017c95d0782182428694f32812004c38a800102064b1c132804707960fb401780b1034900be023802e80df001428e40478e1e004e02380131336047c00980a512ba1c7c31c90c50782000412d80bc808f004c4c9850d00020e0c08e40138a1a034c9a68083008e004c30480010dba005c037871f034a1c0438282e900a60b5a037c06f0c12005c38f87010e0a0b22069c083008e01bc00980210782000430486dd002e1c7c38087050a2e0b2c1a391c9258e573415140bf8782000a023c0130a1a00841e0804725fd020e28680210782000c009406f802624cc0104013804200040098157004200bc04e8711037e143430483c100021b7497f851b0e020cfc041842301b64722017c0010a39004e098851c800301bc04a80bf0c121b7401780fd00261c1405f802f02ae03f430486dd04b6004c34382eb20c2000403582a10caa1c7c03c851f09324df414784ec817f01bc131823100de008204ac06503e901be36e809500de02fc061c2930e3d02fe03782968177108c04e406f80de0c4c1fa409580de0f0404a93a90e220fcc8c98715059d025638a806f07821b7404a82350c4e1d14069840103ca06d406186bd03e607dc14285ad03d20db204ac1cd00df0f0430486dd017e01bc499810d037241040d98639038e025414180bb11ea030c8629359002d071e28986dd0c1201bc08681b9126606cc38880bf038e074434386bd04260f0491f8779235e452497a826883a306cc31c86dd078206d410290c4838f06cc33481c7036601bc08690410c121b740dc825d26ee24cc38883ed09d6415414c81a4838f0f0436e91c8821b175c499806f07821b7408681b30e2208f417d82ff01ba19541f68e7326f64cd49ac81a509d60d1a0d9c0bf17f1043649980bf07821b74086871f0d760bcc1a38c1a821b24cc1e085d700de1b7417f80dd0caa29ec739406f926614341e080bf00de182435e82390d761c7c89891a507da040c08291f5021a46fc15a934d041e0692086c6bd06f2074433484e7088101be2f083c10c121b7403786090dba0f042f081b2817f0f0430486dd0d6e0ecc05f85e1021a06ce1828451036a0ccc40c410d8bc21adc1e086090dba01be0378347054502fe0868715017e2d2a086c513021a143435b87150e1e0c7c36e82ed16922d5c5a18b5116020934839410d850e1adc38a870f0d820f0426b860904d61b7428684c729e60a4c0868a8507da3e2c197917522ee3cf41a38f65044e04b418f8f29038e078c7c1877708621402086c6dd0a1a0a4c14381b304ae4104981832f0dba0a4c38a84c70d6e1c3c1e08609234a45d42ba955b25c2071413f843d09da4fac1a381a1053a0b7408680ff218904360868f031ede057c759410d821a033c1eb87b884ff43742d581f326f506ce38a870f0a1a06cc387827e850f1c5428687d284ff2e749408193171d06ce0d9898a84eb019456b41c3a47e48bc09a81c284a70fbc005423180ca25720cfc06515c505fe1ef806515890596256852302c1054628b89ea82372d1454f83cf161904361dc8bb8818f05440cf407b879e0c44129872d0f4e0adc1598349069e031c11882ee80cb029408681650e2a266403281650236267c4c8871513320c7c30889930a1a262c5fd81b10892265403d93d71036263c1fd932109b6265a0b2c31f000a046c28e86b70a3e1bbc36e8403044a004c24c89be821b0c7c086411b814a0c7c387810d8042266a033ccff283a019a052c31f014a0434002811b023b1c444cc411b863e02940028065021a145c052410d82360c7c052800513220474086813b02ca0e8c4c64165863e029400289930d82046c34f931b0d2a04744b5810d029e059443a880d0d9213c413f41658dba54f4a549083215226344cc8955132e331c2fd8261042a013208dc31f02360296052827513250296052827502fe0594288806580ca09f6286898a82cb09f40bf80a50d82059413a8695063e1b741b4850d131e13c435186c910b21c04383872b067e3d9c733817502164a64295417f814a1c441434147828e38fc6f9817f1dd10a1e13a899882cb09d449340a582ca1b0418f802113221a7c360831f050e)) (q (ReplayFast.packedGroup 6 0xa69798012804f006435a80090dba0114009820d0de649dc7f186b7258e1b2c37780f502b601c453d815702d61e8409d806f0002567c0ce821d05a205743cb801b8332058c76e40198026009c37787050105004e037800100320c0400d80270c66004c0708092802714343798009003201bc009801b0b0a1bbc01380f3000216a402286dd249e12b4380870707ee148ca0982d7068e05840648555273203341a080290a2e036c27c4029881a2f9a013c06f0e3d006e00c86f30e1e006c37786c1000201bc18082a70026011400486dd0a1a08349ff924f019212b42c2812d0a4610d43e9840300b211dc0b580b5258e358c94593e703520afc80780511fda0c8c653855924121cd43a580a7004e373200dc01b0d6e1bcc000806f00320024286916304a64ffc25685130fa5006e3e7851c80331bcc023806f0e3e011436e802f0a3a146410680290012171c00080190a1a025a00cc0290dde002400085c7204601bc023871f008a1b7400d801900da02cc02681bd262100be01480010012171c633802f0a1a016603781850fa500be0048ee1005e057c74e40478052002402385c700021b7438286ef0a1a0b62023c0bf001100a6023802900de00245a880011fca319c004800100de29941d4806f177e1bcc06940298012011c014812900b201940a08b4b01fa2d5c308807d079a029437e407d8002143405540658002011c0048c67005201642b7812920462d240008a5d0bd60b94004903b175a23a447582a700ca15d403e870f0a2e14545da8b8f173e13c446f407d8012000481d809514b901963798f2300124b440d780650c7e129c25791c31c3501963798e171f0243943a58371289d01660378009000209e40a08391149900a6063804700b20024000902300fa319c03286f3019e00a404c80b101e202f2058c2a70de605ac03780090e3e02c40c981892b560f340848b0e81633c8c004800114d6241c48480b082131adc02286dd05a2069436993cd09d20be48bf81d4813301940008a4d0bd603f45ab8611083e02643ef863f0d420dfa014c0650aea00a404c8b5701fb1c3c28b851516a62d141c28b468133000452685eb0c2256ac20f8b471036441c04c402980120004014800901e30ea4069c8331d59033e0328f2302d6002400080cf147e2a4c45f88c101630b941d480b0819f019400082df149a02f41a68a6a818f011c02c816b00120004811806f04f2297447588e9175a2d2481d82a705ca0b9c63386f301633a047568de7035e129c2578c5e80b3002400080b100b240ec1248e81080602fe387818c80b30274004800100b2002400081ad239e1bcc74083a90a1a295a058c09d00122d2c5a491cf06fd02560588bb8808f011c004800100ca02545268a5d005302f40148a6a817b000452e806f14ca1c3c28b8a6714b20e1428a8a5a812b011c032806f012a1c3c28b80bd16a62d445a48b45070a14545a340bd8e1e00241d480bd02821c3c00480450dba06343808d7b04e20d1c74440bd80122ed428a8b9f09e206342c24095801201bc000809516922ee45d9903b0163534c5884095801202c41d48094816301bc032800916ae2d445809073014b09341bf40998a262d1204ac06f001202545ee80cf0325025604a800902820264ad595a8813300240a0824f175604e4833880a812b00240a0824f012a2c7c41087bd20d64b6c28540958012050408486110326107c28994f108964a02032c06f001200040738a5f16962efc5d68bc5075205040a48b12808f0024000804728fe092404e81ad00b3297c1d48409062d011e37980470e1e100a023c12f1aea3a04139809d00de000409792ff1d0629341e88a46808b0024010870f012a01141aa8008808b002401086dd000a147435b8225243633dc9dd806f00024014131850d00ca067c56e8045008e027413a80590b5255943c28acf02fe1f82049c0010dba026404986070455025600480050805020e36e829880df01bc3608009031a005c10281be80df01bc38a871117c101be38a800900de005c0df808316a60ef4045d0ad032a4742041cbb50012062458d406f80ca1c5456f40478002019452040298312291a004c009000224f2004c029001201944c7895d133e1aec0a283f68053019402386f50012000436e8991131e257486282632556047c4cd8997077a00a429886172152262c43b84490bee1d848fd91ec808f09f44c9899112d641cc43b87df0d5618442f586d7089206c425584170d4226541369482808b019456a402f8de63d42013cdfd09ba37e2004c4d7004e267c004899b0e2a2664a52887320ca4a8c13e4009932613c42868027133e1aa44c884d100ca2574004899309ae262c951844904f620149eb87f30c3e138c4aa8175124e092c09340279326135c00087110e1e2664014838280270004857400993220024009911304f9004e8358679008900264c984d7133214344c58383222641ac33c870f133d00060238027005e4ab40378001232608c2000c01300de1c5402380010106022c04e800523260f3404a8b9f174a2eac004850d049a2dea04ac09500de022c04e800518d20c4c0098715008e1b740528b1117722ecc5d794a510ee209c9db8fed1761029604a806f011602740029193079a31a4189802700261c5409d80470dba4bdcad78807163e2f745e78827276e) (q (ReplayFast.packedGroup 6 0x16bc28c86b90c56019a06accff227e090c025853a80d700cc89f918d2486012c035805701021acc28c4081a1b2074a02bccff03de09dc0e0805680d701ac67f913f00964adc370832280d746340258033227e15d401a806b01022d3c5668b5d14a62d64432869906b502068c6804b006644fc2ba8cff03b600d436a80810bea093c06a8aeb15de2bec57485310c322194225902881ab17d467f81db0d320c349ca4081806a290c53f8a7114ea1a64186832b21a62192035d5bd074e0eac521404b806633fc7d9804b068e1b7c070806e809701ac343804b19fe07c47d9913f0c0601bc7f582b91a3210fc8c8801480d733fc0f8806b020600f2035c6830c0606e4025870900dd012e365913e806733fc89f82430c0600cc370804b062607c469d82930b5e4d1421f810302f2055419d805700d60e72025c0330dc2012c35b829301aa0c6407587050025012e019804b0e0201ba025d3210dc244fc8a680d5036a13b402d8319057215840754033810233fc01980f10dbe1aec02540f180424c72040c033227e15d467f86b7231a4c8402584ed0ba6177436f8bd1010203c40ab851f07b21224030849b1fb206ec6218a3c81e300d4002823b03e902068c68cff227e090c0fc8241157500ce67f803301021adc1a3408199fe0ccc14b806e80673ecc30186df010200cc2c6806e80671b7c67f8fe300de135c67f913f04861b042ca810506720cec01c8d0d1a4234ac67480c1005604b42188033043502167938f751ec23dec116808480530e848e8802881c70bc49fe40db81b603ea070c2410a31037e5d28b97177e2f445d988531709034e2028b42816f4194394881f2185023e816823680f71c040a280d50dbe01ec383921b25aa16a4114407b8e02051402c830101aa0bac90d80a71ffe1c1c95f870100e21b4c8ed917703be05cc5454059800a0002028c98f00a225ec026899f00b2255403d92fd127901ee4c8805912aa25ec0268051133e1aa448188731f56212c4ae872920ca444c4c58fb32a110166028899f009a25ec4c884d100b22664a52885f10ea21cc4c587291046257403d8fb3132a14bc34b818712d501ee0288991133e0134013825880b3014402c80511322267c0268259009a01444cf899105ea1344354897b0742023c93989950d2e462a028c07b0d66014449384d70dbe25ec4b5833f07a2042c028812f042101ee0288927009a25ec36d899b0d221a8c4b5817d13210146026899300a21c4c4cd86a309e2145c4c68991064e09148ab85752786265a028c517131a145c026897b1332179c07f899101be1c8c34b8027011e3ecc4ca40478286055c7e0400d8e2625ec093804d008e0034028837d12f225c457e80d3162a47644ae40518e260134023800d12f6038481b90bf12ba21cc8ec87292a110036093897b004e0034128899e808f1c4c02389550b22244c03d814b091203844898713008e25542c8807b029610ec026812712f6034c4ae8051016e0444071820b2b8502de0a5843b04ae17fc314823d016e0ff40fd841b066a45d2070c713133d01ee3898059933e009c4bd896b29b624f2028d3a90b22244c0a5843b01c6082c3694047809a011c13586c10c7225ec4b58051074e025430f86ab210621ec03d82030412442c4cb40518eea42e4436887b221a420c2a789de808f049c4bd8027008e01444bc83c3127101463ba90b910f6420c4cf4047808e0164028861f2971037e2f392a522b9034e59d8873074e0b3485a8fae81a318e403840cfa9fa2a62066d0650e5247f205ec0df011609e494192f680d301a403240bb87ce464c0024087810e464a034ca8b161a2c444178a4680831b34020814502ad010605f80130a3e1474366804100d2126c1d784ec80d3147c05e80bb00d217741b240bb837e02ea020c013008200ba063c4a70235030e01380ec817f1b7c10640bd897e1042000c00103ad02d600081e6811f000404740b380020532058c0010abd02ae00089668103000404040a7800229a2052c0012a4d026600094c6812f0004a1b409580025122049c0012869022e000912881070004855407d80021c6a038c0010e4101be000871680db00041e3406580022c7202ec001155d0166000894e80a300044bb404d80022672023c00113e101160008b9a806b00045ed402f8002143a014c001011e29a4911897a804f0004aac401b80022eda00cd26b10d2206c3f385e7094e4a84154867b0f310026000871d00125024a1680190d6a051200cc0010a1e153c37083130526072c191946f026e157a009c0010e390026370831304bd00060228013077a00048e88035028a1c0c91440018026000400d8045062601bc36e819d01861472000c01b02760114009800100120ef428694d900320c4c18f806f0dba405c9e892bf0e3e1bbc13383010d820a4c17c8323028a4b1c8f1833d0ea64e34a8d86b502d61f3c3ff816700ba015411084cf19a610dc0cd93ef01a2426c3d783611846148c77686808037011401b80128033011400983bd011606fa009c009002606fc28686f30005004e00c870f0032004c6278157008a1b74377820d0106009c369801b27d6158421e85130839006e0148019008a002436e8013041a03d401386d30dde020c379815b00e229ec0ab816b0f4204ec0378001258e146431a8301150a45dc57a815d0035) (ReplayFast.packedGroup 6 0x724015400d801a00aa07ec6392a4503ee0a5802a80bf017c01540dd81ba00aa012c0250055028e051802a811302240154035806a00aa079c1fb00550046008802a816302c401540f183ba00aa00bc017005503be472802a81d7523401540e9a95a00aa072c34b0055038647a802a81bf0ab401540d585fe00aa065c2fb00550316103802a817b51bc01540bb8c724f7a05ccb07005501ce039802a816f437c01540b5a78e00aa055c22f0055029e200802a8143153c015409b8b1600aa009c6390025023e2c8802a81171c4c01540878cca00aa040c663005501fe326802a80f7189c01540718c4a00aa037c5ff005501ae2fe802a80cf1694015405d8b4600aa02cc2f50055015e25d802a808719ac01540378d22480a018c0f9039d006601780190062098431983e5241a024c30580a0806300641f280310e020baa00cc01900ba00dc318826f0032015c0218aa280af00a401b4043806e00644aa8a3f244e218484783f9165900de00c8955006e2a9400c8aa30056179c00c88c1117e2a7c309844b094e02dc7e387e3102220fc04e847d08fe149429483db2362145421580c5025603a49258aa0806f006402e40318062464c01b80190056010c3188633153e01745528a8722ce2a8a021c031009600ba018c03128a60c6c021803702d6073c03d823e8063006451f805d006200ac00c8043006e1c04382818300ba2a2c51f92bf150e0c2c34c8fb110ce21ac3cd872b00ae2a9c0f0832a80af1b843808225154a03ac54e94c512a9010e01b92bf0032501c8e892230736173c9ee9223147e4744543805d076205ac95f81ff154e07847448f2502e205ec76280b91c9900de00c803700ae501c0214057806e006402b863307c2027202bd2bf00b20272025d2bf23420c6c0a9404387c2044a014c517013900661538019060200a4a049589008648bc90f920f00e21c1c04e9409012e012c51894288097025c211831b022d010e1538019060200a4a0482dd0a2e0f9c05d80e72a2e025c021831b0e0a054a014c2a700320c0416e802b0052145c1f380bb01ce464c02b804c808700ac02b80b480531c1c00c82a7060200a414887010dc21c141b38225039d00a600c82a70602096c1cb831b0e0a07ac0174019805200ac02181bf0a2e02ec0738087009a00644ae40438056012c153808b0bce4e1c01481a705be2974021851714b2129c05b9088808706fc014c7070052012c02191da80b7220444182331319010e01582df054e145c28a819700860e8402d9193017607d44c7804d13223ae44c6405b8056022c52e8a5b0cb62962021c02b2446474403340298096010c01492bf2a2e0e8409d802b054e027428b851501ce016c8c980bb03ea013400cc9910d3200644c6405b8056022c2f380bc8053010c02d802b013a14540cd802880cf022c52e8a5b14b23ae452040298a2e0184026898f13222634014865a80c31c040a2800480b7010c04e945b0e0a01660a78701005e054c0a28058808700ac02582a700b601840338217043e45dc9d680551fea010c31f8e650fca05d40bb8ddc80cf05ac9f2406180b605ac025806127ca016c382842302d61c04370802f00ce0894a89876302a6029a033c0ef00e101861ea817502ee0aac6e7405b8e021b8403384a50626016c91180a701d9016e38084a506360c4ca8b87052b3a054c4e0404b8e021b84025805b0e0e0184581831d00cf089490d406182d606fa02dc2af0097012c04e803701ce145c015805783ea00142f3926710d2206c1ed898c809702743808145000a013201cc63104de00ba01ac70105a900ce1bb91c8805706040154031876a2552015c02b013a145404e838f006200ac04e80331a7626645e8803500720ed44998a6480732f6401a921310c23e7c8548bdc80673004018c02b013a00c45ee86b7028a2ecc01a899901ca3ee42898b9680630e3c04e402b813a2ecc01a87cf0062145c01983e711f623e45d28b9729f2201c835908f0fbe21ac4079197179200ac5c287d301be17cc89c914522823f14294862b00e21a641d084ef09e6032c0b1909d27f62b749fb92bf0442085a019c051006a03945d98ba516a23f94047813880632f745d98035174a4aa412c86990d2e07d45e4899901ca0ed40c8402b809600cc67f913f0486180c22d805700b6019c360824103de018401c8135020200aca2e829504ee00c403580ab00a2001403f8e811d5e12e4756406b83de12640754031827629ec97680eb000a054430689bb294e270a015c05700ce090467f913f0486018402d8039009600cc01580310dc2096c1b740318fee0142015c05700ce090467f913f04860184237805b0072040409a8121013607bc0259321089e00cc018826f00a2001403f802a8063122c2498473057500ae055881704d616147558e811c623a8464a802b086200c4140952f1d2d019e02b913f19fe090c02d85af0c5a113c025806704021b7c03740678096015c89f8cff0486016c2d7862d006609bc070405b80ae012c019913f19fe180c02d843f0b42163ca2e801d020e401407b80d480af012c019913f00ce01ac21e805701021c0428c40d5852a0a141ce80e080d744fc67f824300d616bc03381ef0066012c06a808100ae15840a980e18042014206ad13f19fe090c2d786b90a31019e019806b009633fc89f824301aa)))) (q (q (ReplayFast.packedGroup 5 0x1d4c16487a105e6313c01d8d63277a00bc22d860b004e02142538b8f168a011404f8a58801f1acc00c80b30da6003412386df03a602ec07e80630c660864017400d8a2e1acc00c86d30006003405981050dbe1acc0e9819b034614541d7802f06460d1c18a800f058e166406b80ad1e3a032414d82bd00d1003e059924302aa07640578027074a01a2006c00f00321acc36f80030a2a4b1ca2d800d005d003e00c81090a2e1b7c35981d300061b4c01380b30e0a145496381a502b64b7496681df00d1000e09a901f037e41540d581c502d60364001800f00260064359851701ce04241688011004e063c3cb80c70d01004636f8135247e1de4027901f0065000e001800f802602fc0d54003826a071406c923f0ef2013c0d59055037e407c009800f259a0fa46eb92d50006085400a400f8da6048cad0400d844a313c17980e280030134008800d131e0004014899125521a5c007401193362644000800d2a7e263a006c99100021bd400686c100f90036000896b13360044355800c802300a44398729232e003e0508994801b0034000948f260d0036000800d0dea00a4007811910e6413440a8729019a262c09d91970742265428f80e900220072007c0010d5625aa006c001005200345994001933e0004028897b005200344c8899b0d22003c04e812f0a22263496d880b20d642e4435896b238e0122007c001133e145402840018052267c000808b001d00a6009801901a22644360804b00a225ec4c9804d00720a5c4b583090d4a0d1449e8fb3132a465c434886110d61f9c40d908f1f9a1cac8e5802900b5012e009801900a2144407f4039816600de00c8012806b00ac01740318116005a012d3cd01890086007806f011641849dd802101f2009428f402180421472015c0ab0a3d008600786b704b61b8428f92110195003e0158021001e00e403e400f932600ac4ae803101a201f403883e70a2a00bc02583a1001d00c60df802b06d2041c12d86e101a201f404c806f00e2040401882230146036c03a808901e601541698043016e07f404d8fe2806302740a3803102dd003e026899b1322263c01b800f0dd100ae12d86e10776405c068805f00b203ac05a81311266088c05c80a7006a09542b2802a8173096c1dd80b9202d0166068825b0776405ca048059033a00d612d83bb202e00d41f940a381461b84099911a816702cc08681568167205c08880b3021a0274089932101d9044e086870707dd044608681be801b0034028410d800a25ec02885150a260432006c6b7001904364c68991009a267c0928fb882131c1c009410780424c6a015d4e10055006631c80188203) (ReplayFast.packedGroup 4 0x1e001800d002e001401780130116001c02b808122ea1462003c003001a005c002801301160024082802f08b61b0400395c30b9601cc048806d004e007a003c003001a005c002802f0026022c004800f06460cc4003400f8006022c8ba8519002201ec01f80bc800f00140818105000601ac22d80170d8205ac033808700ba01fc1918073011e0c54060800f03aa00f400a80dd0fa20244a368027296e06843a988d10d0212e40034013820a000c017806b08b6005c19b832f01be0be436080030dc2174c36f83f10086007c013809501f603c42f7816d1a6a12e465e4011800602c428c400d800600bc0359359026a407c00281c520aa00542e5800f01de008c18a830506461c0403e400381a200dc009800301660cc4006400f811a02a409f4003806e000c05980bf0025003636f86b30369000e00980030d821b7c00c86b30166074c369800d013a476c00d8011001e2c0454580650bce033a00dc09d01660c7c041947f035a0eb409e810f16262e841e886b1021639ac7308e6f0ffa1e8a008c09d003200445808065027a0eb40ab8e80802318cc00c80b30dbe004401380630432034c04e83d1075a011c00d40119dce39041a081091de5003e1f592cd0059003600786b300321b4c28b800d25b2039c36f80030a2a042438292c7034a)) (q (ReplayFast.packedGroup 3 0x204012802e8027001c3d080b3000600bc03580148023000c045400f833a001a006c1050165002600480070316055a005c00b02ae001a005c07d000e46ac001825f005e0e5401540098006005a003c003000e002400b808b00160fbc1f986e104c2000c01a400b800e000c00480170116476c04e800d0022051400781ad0015004604e84230006022c34186b70d96148403d849101ca029c07080a50126030a007c0070006002400b800d008202748ed8423011605143698c9d010e32f411183770066030a006c009000e476c04e84230006005c05986e1012e1a1c07b82291ffe014ca148d43145a0e2406e4009837e) (q (ReplayFast.packedGroup 2 0x240038003001e24cc010400f801a000c00b8009028a1b2c36686b7001e0024001801300c2001c370802f002a0e340558518802b000c0358009257e405c02f92772b3e0382007c00f0027003400180310015003685680068013001c53d800701ea056c03c8013000601dc06a8013001a002405980030d06) (ReplayFast.packedGroup 0 0x80050006003400b4005800e0014008800a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32907 : (runProg 6 (evenMask 217) (s32907,get4 s32907 0) p32907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h91 h96 h106 h109 h110 h111 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u106 (R u74 Z2169 74) 106) 110)
  have u108 := (R u110 (R u106 (R u74 Z2175 74) 106) 110)
  have u98 := (R u110 (R u106 (R u74 Z2180 74) 106) 110)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u128 (R u111 (R u110 Z2483 110) 111) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s32907 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u66 66),(R (R Z4939 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1734 u42 42),(R Z5800 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2784 117),Z6952,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z248,(R (R (R Z3997 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1103,Z5184,Z1103,Z1103⟩,⟨(R Z2002 u47 47),(R Z6214 u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2929 57),Z7297,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4459 u32 32) u96 96),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R Z1230 u96 96),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2313,Z6458,Z2313,Z2313⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7454,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4819 u78 78) u112 112),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1472,(R (R Z5592 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2677,(R Z6774 u108 108),Z2677,Z2677⟩,⟨Z3505,Z7757,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R (R Z4986 u32 32) u96 96),Z970,Z970⟩,⟨Z1816,Z5954,Z1816,Z1816⟩,⟨(R u53 Z2822 53),Z7007,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z302,Z4068,Z302,Z302⟩,⟨Z1126,(R (R Z5238 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u57 Z3001 57),Z7343,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,Z4720,Z546,Z546⟩,⟨Z1289,(R (R Z5447 u91 91) u112 112),Z1289,Z1289⟩,⟨(R (R u111 Z2452 111) u112 112),(R Z6540 u98 98),(R (R u111 Z2452 111) u112 112),(R (R u111 Z2452 111) u112 112)⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),Z7512,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4838 u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1500,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1500,Z1500⟩,⟨Z2706,(R Z6813 u108 108),Z2706,Z2706⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3828,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1010 68),(R (R Z5075 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6034,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2880 u64 64),Z7192,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4203 u32 32) u96 96),Z334,Z334⟩,⟨Z1161,Z5311,Z1161,Z1161⟩,⟨Z2066,(R Z6320 u98 98),Z2066,Z2066⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩,⟨⟨Z609,(R Z4757 u78 78),Z609,Z609⟩,⟨Z1347,(R Z5507 u91 91),Z1347,Z1347⟩,⟨Z2580,(R (R Z6610 u98 98) u108 108),Z2580,Z2580⟩,⟨Z3376,(R Z7618 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z4878 u78 78) u109 109),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1544,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1544,Z1544⟩,⟨(R u53 Z2732 53),Z6850,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3599⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u117 Z1064 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1948 u46 46),(R Z6082 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2901,Z7238,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4425 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1189,(R (R Z5350 u32 32) u96 96),Z1189,Z1189⟩,⟨(R Z2210 u47 47),Z6394,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7428,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z660,(R (R Z4791 u78 78) u109 109),Z660,Z660⟩,⟨(R Z1420 u32 32),(R (R Z5559 u109 109) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3456,Z7691,Z3456,Z3456⟩⟩,⟨⟨Z882,(R Z4894 u78 78),Z882,Z882⟩,⟨Z1573,(R (R Z5651 u32 32) u96 96),Z1573,Z1573⟩,⟨(R u117 Z2751 117),Z6919,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R Z4961 u91 91),Z935,Z935⟩,⟨Z1782,(R (R Z5818 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2788 117),Z6973,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z254,(R Z4008 u78 78),Z254,Z254⟩,⟨Z1113,(R Z5208 u91 91),Z1113,Z1113⟩,⟨(R u111 Z2008 111),Z6236,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2939 121),Z7310,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,(R (R Z4467 u32 32) u96 96),Z493,Z493⟩,⟨Z1235,(R Z5429 u91 91),Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z6486,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u111 Z3254 111),(R Z7461 u98 98),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z734,(R Z4825 u78 78),Z734,Z734⟩,⟨Z1478,(R (R Z5596 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2692,Z6782,Z2692,Z2692⟩,⟨Z3540,Z7780,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4990 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5974,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2836 117),Z7173,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨Z1132,(R (R Z5242 u32 32) u96 96),Z1132,Z1132⟩,⟨Z2042,Z6294,Z2042,Z2042⟩,⟨(R u57 Z3011 57),Z7353,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4739 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1312 u10 10),(R Z5476 u91 91),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6550 u108 108),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z7533,Z3331,Z3331⟩⟩,⟨⟨Z759,(R Z4845 u78 78),Z759,Z759⟩,⟨Z1508,(R (R Z5623 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2714,Z6820,Z2714,Z2714⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R Z5095 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),Z6042,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2884 u64 64),(R Z7197 u108 108),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4316 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1166,(R (R Z5327 u32 32) u96 96),Z1166,Z1166⟩,⟨(R Z2078 u112 112),(R Z6330 u108 108),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3075 u64 64),Z7409,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z621,(R Z4763 u78 78),Z621,Z621⟩,⟨Z1363,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1363,Z1363⟩,⟨Z2584,Z6646,Z2584,Z2584⟩,⟨Z3384,Z7641,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4882 u78 78) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1551 u78 78),(R (R Z5639 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2738 117),(R Z6861 u98 98),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1070,(R (R Z5125 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1954,Z6172,Z1954,Z1954⟩,⟨(R u128 Z2905 128),Z7248,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),Z5369,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2233 111),Z6412,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7435,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R (R Z4799 u78 78) u91 91),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5568 u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2659,Z6749,Z2659,Z2659⟩,⟨Z3471,Z7721,Z3471,Z3471⟩⟩,⟨⟨Z890,(R Z4899 u78 78),Z890,Z890⟩,⟨Z1599,Z5674,Z1599,Z1599⟩,⟨(R u53 Z2756 53),Z6923,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z944,Z4975,Z944,Z944⟩,⟨Z1796,(R Z5829 u109 109),Z1796,Z1796⟩,⟨(R u53 Z2808 53),Z6983,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z270,(R Z4027 u78 78),Z270,Z270⟩,⟨Z1117,(R Z5221 u91 91),Z1117,Z1117⟩,⟨(R u111 Z2012 111),Z6250,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2947 57),Z7323,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,Z4620,Z517,Z517⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2444 111),(R Z6502 u98 98),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u128 Z3292 128),Z7472,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z739,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z739,Z739⟩,⟨Z1485,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1485,Z1485⟩,⟨Z2697,Z6786,Z2697,Z2697⟩,⟨Z3546,(R (R Z7798 u98 98) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5029 u109 109) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z5990,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2846 117),Z7178,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,Z4108,Z322,Z322⟩,⟨Z1146,(R (R Z5246 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2050,Z6302,Z2050,Z2050⟩,⟨(R u57 Z3015 57),(R Z7362 u98 98),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4747 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u74 Z1320 74),(R (R Z5484 u91 91) u109 109),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6574,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩,⟨⟨Z773,(R Z4854 u78 78),Z773,Z773⟩,⟨Z1518,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1518,Z1518⟩,⟨Z2718,Z6829,Z2718,Z2718⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3859,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R Z5108 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2892,Z7217,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4369 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,(R (R Z5341 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6350,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z3096 128),Z7414,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z639,(R Z4767 u78 78),Z639,Z639⟩,⟨Z1394,(R (R Z5517 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2608 u122 122),Z6668,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3422,Z7646,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4886 u78 78) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1565,(R (R Z5643 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u117 Z2742 117),Z6905,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,Z5144,Z1088,Z1088⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,⟨(R u57 Z2917 57),Z7255,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1209,(R Z5394 u109 109),Z1209,Z1209⟩,⟨Z2248,Z6426,Z2248,Z2248⟩,⟨(R u128 Z3199 128),Z7442,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z708,(R (R Z4808 u78 78) u91 91),Z708,Z708⟩,⟨(R Z1446 u96 96),Z5582,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2663,Z6755,Z2663,Z2663⟩,⟨Z3489,(R Z7736 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z899,(R Z4903 u78 78),Z899,Z899⟩,⟨(R Z1603 u96 96),(R (R Z5680 u109 109) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2760 53),Z6934,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R (R Z4982 u32 32) u96 96),Z966,Z966⟩,⟨Z1808,(R Z5843 u112 112),Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z6996 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4040 u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1122,Z5232,Z1122,Z1122⟩,⟨(R u111 Z2020 111),Z6260,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2953 57),Z7334,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z541,(R Z4648 u109 109),Z541,Z541⟩,⟨(R u121 Z1279 121),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),(R Z6514 u108 108),(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7499,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨Z745,(R (R (R Z4834 u32 32) u78 78) u96 96),Z745,Z745⟩,⟨Z1496,(R (R Z5605 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2701,(R Z6798 u98 98),Z2701,Z2701⟩,⟨Z3563,(R (R Z7810 u98 98) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5041 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2859,Z7188,Z2859,Z2859⟩⟩,⟨⟨Z329,Z4127,Z329,Z329⟩,⟨Z1156,(R Z5294 u112 112),Z1156,Z1156⟩,⟨Z2056,Z6312,Z2056,Z2056⟩,⟨(R u121 Z3036 121),Z7381,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4753 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u74 Z1328 74),(R Z5500 u91 91),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z7591,Z3357,Z3357⟩⟩,⟨⟨(R Z784 u32 32),(R Z4858 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1526 u32 32),(R (R (R Z5631 u32 32) u96 96) u109 109),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u53 Z2726 53),Z6839,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3863,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1919 u109 109),(R Z6070 u98 98),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u128 Z2896 128),Z7227,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4408,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R (R Z5346 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2193,(R Z6370 u98 98),Z2193,Z2193⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7423,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4784 u78 78) u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R Z1415 u32 32),Z5538,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2623,Z6715,Z2623,Z2623⟩,⟨Z3428,(R Z7673 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z859,(R Z4890 u78 78),Z859,Z859⟩,⟨Z1569,(R (R Z5647 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,(R Z5168 u109 109),Z1098,Z1098⟩,⟨Z1984,Z6198,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7278 u108 108),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4453 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1218,Z5407,Z1218,Z1218⟩,⟨(R Z2264 u42 42),Z6442,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3233 u64 64),Z7447,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z716,(R (R Z4812 u78 78) u91 91),Z716,Z716⟩,⟨Z1453,(R (R Z5587 u32 32) u96 96),Z1453,Z1453⟩,⟨Z2668,Z6768,Z2668,Z2668⟩,⟨Z3498,(R Z7746 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R Z911 u66 66),Z4918,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u1 Z1668 1),Z5695,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2780 117),Z6939,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R (R Z4953 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨(R Z1736 u42 42),Z5802,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2785 117),Z6961,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z249,(R (R (R Z3999 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1105,Z5188,Z1105,Z1105⟩,⟨(R Z2003 u47 47),(R Z6216 u108 108),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2935 121),Z7298,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4461 u32 32) u96 96),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R Z1232 u96 96),(R Z5422 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6462 u98 98),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3244 128),Z7455,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R Z728 u47 47),(R Z4822 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1473,(R (R Z5593 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2679,Z6779,Z2679,Z2679⟩,⟨Z3527,(R Z7770 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R (R Z4987 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨(R u117 Z2833 117),(R Z7009 u98 98),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z303,(R (R Z4069 u32 32) u96 96),Z303,Z303⟩,⟨Z1127,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1127,Z1127⟩,⟨Z2032,(R Z6274 u108 108),Z2032,Z2032⟩,⟨(R u57 Z3002 57),Z7344,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4721,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1299,(R Z5450 u91 91),Z1299,Z1299⟩,⟨Z2472,Z6542,Z2472,Z2472⟩,⟨Z3319,Z7520,Z3319,Z3319⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4842 u78 78) u112 112),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1505,(R (R Z5619 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2709,Z6816,Z2709,Z2709⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z5084,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6036,Z1871,Z1871⟩,⟨(R Z2881 u64 64),Z7193,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4204 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R Z5313 u91 91),Z1163,Z1163⟩,⟨Z2068,Z6322,Z2068,Z2068⟩,⟨Z3072,Z7400,Z3072,Z3072⟩⟩,⟨⟨Z615,(R Z4759 u78 78),Z615,Z615⟩,⟨Z1349,(R (R Z5509 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2581,(R (R Z6612 u98 98) u108 108),Z2581,Z2581⟩,⟨Z3378,Z7621,Z3378,Z3378⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4879 u78 78) u109 109),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u53 Z2735 53),(R Z6851 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1065 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1949 u46 46),(R Z6084 u108 108),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2902 128),Z7239,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4433 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1192,(R (R Z5351 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z2212 u47 47),Z6402,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3158,(R Z7429 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z666,(R (R Z4792 u78 78) u112 112),Z666,Z666⟩,⟨Z1435,(R Z5562 u109 109),Z1435,Z1435⟩,⟨Z2647,Z6725,Z2647,Z2647⟩,⟨Z3460,(R Z7692 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z885,(R Z4895 u78 78),Z885,Z885⟩,⟨Z1593,(R (R Z5652 u32 32) u96 96),Z1593,Z1593⟩,⟨(R u117 Z2752 117),Z6920,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z4963 u91 91),Z938,Z938⟩,⟨Z1787,(R (R Z5819 u109 109) u112 112),Z1787,Z1787⟩,⟨(R u117 Z2789 117),Z6976,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z257,(R Z4016 u78 78),Z257,Z257⟩,⟨Z1114,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨Z2009,Z6238,Z2009,Z2009⟩,⟨(R u121 Z2941 121),Z7311,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,(R (R Z4468 u32 32) u96 96),Z512,Z512⟩,⟨(R u57 Z1239 57),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2321 u47 47),Z6494,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u111 Z3256 111),(R Z7462 u98 98),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 Z735 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1479,(R (R Z5597 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2693,Z6783,Z2693,Z2693⟩,⟨Z3542,(R Z7782 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4991,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5978,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),Z7175,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z310,Z4088,Z310,Z310⟩,⟨Z1134,(R (R Z5243 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨(R u57 Z3012 57),(R Z7354 u98 98),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4744 u78 78) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1313 u10 10),(R Z5478 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6552 u108 108),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩,⟨⟨Z760,(R Z4847 u78 78),Z760,Z760⟩,⟨Z1509,(R (R Z5624 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2715,(R Z6821 u98 98),Z2715,Z2715⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3840,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R Z5100 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z6044,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2885 u64 64),Z7200,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1167,(R Z5333 u112 112),Z1167,Z1167⟩,⟨(R Z2080 u112 112),(R Z6332 u108 108),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u128 Z3083 128),Z7411,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z622,(R Z4764 u78 78),Z622,Z622⟩,⟨Z1364,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨Z2585,(R Z6654 u108 108),Z2585,Z2585⟩,⟨Z3385,Z7643,Z3385,Z3385⟩⟩,⟨⟨Z833,(R (R Z4883 u78 78) u112 112),Z833,Z833⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2739 117),Z6901,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,(R (R Z5126 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u110 Z1959 110),Z6174,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2908,(R Z7249 u98 98),Z2908,Z2908⟩⟩,⟨⟨Z384,(R (R (R Z4439 u32 32) u96 96) u109 109),Z384,Z384⟩,⟨Z1205,Z5386,Z1205,Z1205⟩,⟨(R u111 Z2234 111),Z6414,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7436 u98 98),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z705,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z705,Z705⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5570 u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2660,Z6751,Z2660,Z2660⟩,⟨Z3472,(R Z7733 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z892,(R Z4900 u78 78),Z892,Z892⟩,⟨(R (R Z1600 u91 91) u96 96),Z5675,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2757 53),(R Z6927 u108 108),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z4977,Z950,Z950⟩,⟨Z1802,(R Z5838 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2809 53),Z6985,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4028 u78 78),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1118,(R (R Z5222 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2013,Z6254,Z2013,Z2013⟩,⟨(R u57 Z2948 57),Z7330,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z518,(R (R Z4624 u109 109) u112 112),Z518,Z518⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2445 111),Z6506,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R u128 Z3295 128),(R Z7474 u108 108),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u111 Z740 111),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1487,(R (R Z5602 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2698,Z6787,Z2698,Z2698⟩,⟨Z3547,(R Z7801 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z5032 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),Z5992,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2847 117),Z7179,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z323,Z4112,Z323,Z323⟩,⟨Z1151,Z5255,Z1151,Z1151⟩,⟨Z2052,Z6304,Z2052,Z2052⟩,⟨(R u121 Z3026 121),Z7364,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4748 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u74 Z1322 74),(R (R Z5488 u91 91) u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6578,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7582,Z3352,Z3352⟩⟩,⟨⟨(R Z779 u32 32),(R Z4855 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1519,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1519,Z1519⟩,⟨(R u53 Z2721 53),Z6830,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3860,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1038 53),Z5111,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6058,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2893 128),Z7220,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4372 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,(R (R Z5343 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6354,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3102 u108 108) u122 122),Z7416,(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4768 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1396,(R (R Z5518 u32 32) u96 96),Z1396,Z1396⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6682 u108 108),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3424,(R Z7647 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4887 u78 78) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1566,(R (R Z5644 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u117 Z2743 117),Z6906,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,Z5159,Z1090,Z1090⟩,⟨(R u110 Z1970 110),Z6184,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2918 57),Z7259,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4445 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1211,(R Z5399 u112 112),Z1211,Z1211⟩,⟨Z2249,Z6428,Z2249,Z2249⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7444,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨Z710,(R (R Z4809 u78 78) u91 91),Z710,Z710⟩,⟨Z1447,Z5583,Z1447,Z1447⟩,⟨Z2665,(R Z6759 u108 108),Z2665,Z2665⟩,⟨Z3491,Z7739,Z3491,Z3491⟩⟩,⟨⟨Z901,(R Z4906 u91 91),Z901,Z901⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5691 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2761 53),Z6935,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4983 u32 32) u96 96) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,Z5854,Z1813,Z1813⟩,⟨(R u53 Z2819 53),Z6999,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,Z4052,Z281,Z281⟩,⟨Z1123,Z5234,Z1123,Z1123⟩,⟨(R u111 Z2021 111),(R Z6262 u98 98),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2955 57),(R Z7335 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4681,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1280 121),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),Z6526,(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7501,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u111 Z746 111),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1497,(R (R Z5606 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2703,Z6800,Z2703,Z2703⟩,⟨Z3566,(R Z7835 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),Z5045,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z6006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2866,Z7189,Z2866,Z2866⟩⟩,⟨⟨Z330,(R (R Z4137 u32 32) u96 96),Z330,Z330⟩,⟨Z1157,(R Z5296 u112 112),Z1157,Z1157⟩,⟨Z2059,Z6314,Z2059,Z2059⟩,⟨(R u121 Z3037 121),(R Z7383 u108 108),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,(R Z4754 u78 78),Z599,Z599⟩,⟨(R u74 Z1331 74),(R Z5501 u91 91),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2560,(R Z6602 u98 98),Z2560,Z2560⟩,⟨Z3359,(R Z7592 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4872 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1531,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1531,Z1531⟩,⟨(R u53 Z2728 53),Z6842,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3864,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨Z2897,Z7228,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R (R Z5347 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2197,Z6374,Z2197,Z2197⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7424,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4785 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1417 u32 32),(R Z5552 u112 112),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩,⟨Z3430,Z7676,Z3430,Z3430⟩⟩,⟨⟨Z864,(R Z4891 u78 78),Z864,Z864⟩,⟨Z1570,(R (R Z5648 u32 32) u96 96),Z1570,Z1570⟩,⟨(R u117 Z2748 117),Z6911,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3651⟩⟩,⟨⟨⟨Z225,Z3886,Z225,Z225⟩,⟨Z1100,(R Z5176 u112 112),Z1100,Z1100⟩,⟨Z1990,(R Z6202 u98 98),Z1990,Z1990⟩,⟨(R u57 Z2926 57),Z7281,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4455 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1221,Z5408,Z1221,Z1221⟩,⟨(R Z2266 u42 42),Z6450,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7448 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z717,(R (R (R Z4813 u32 32) u78 78) u96 96),Z717,Z717⟩,⟨Z1469,(R (R Z5589 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2669,Z6769,Z2669,Z2669⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩,⟨⟨(R Z913 u66 66),Z4920,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u1 Z1674 1),Z5699,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2781 117),Z6940,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,(R Z4957 u91 91),Z928,Z928⟩,⟨(R Z1738 u42 42),Z5804,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2786 117),Z6969,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z250,(R (R (R Z4000 u32 32) u78 78) u96 96),Z250,Z250⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u111 Z2005 111),Z6226,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2936 121),Z7301,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4464 u32 32) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1233 u96 96),(R (R Z5424 u91 91) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6466,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R u111 Z3245 111) 128),(R Z7456 u108 108),(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨(R Z730 u47 47),(R Z4823 u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1475,(R (R Z5594 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2690,Z6780,Z2690,Z2690⟩,⟨Z3530,(R (R Z7771 u98 98) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3787,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z976 4),(R (R Z4988 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u117 Z2834 117),(R Z7017 u108 108),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z304,(R (R Z4071 u32 32) u96 96),Z304,Z304⟩,⟨Z1128,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1128,Z1128⟩,⟨Z2033,(R Z6276 u108 108),Z2033,Z2033⟩,⟨(R u57 Z3003 57),(R Z7345 u98 98),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4732,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1310,(R Z5462 u91 91),Z1310,Z1310⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6546,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3323,Z7522,Z3323,Z3323⟩⟩,⟨⟨Z752,(R Z4843 u78 78),Z752,Z752⟩,⟨Z1506,(R (R Z5621 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2710,Z6818,Z2710,Z2710⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5088 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1874 53),Z6038,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2882,(R Z7194 u98 98),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4261 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1164,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1164,Z1164⟩,⟨Z2072,Z6326,Z2072,Z2072⟩,⟨(R Z3073 u64 64),Z7401,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4760 u78 78) u109 109),Z619,Z619⟩,⟨Z1353,(R (R Z5510 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2582,(R Z6622 u98 98),Z2582,Z2582⟩,⟨Z3380,Z7633,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4880 u78 78) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2736 53),Z6854,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1950 u46 46),Z6094,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u128 Z2903 128),Z7242,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4435 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1195,(R Z5356 u112 112),Z1195,Z1195⟩,⟨(R Z2215 u47 47),Z6406,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7432,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4794 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1436,(R Z5564 u109 109),Z1436,Z1436⟩,⟨Z2648,(R Z6726 u108 108),Z2648,Z2648⟩,⟨Z3467,Z7699,Z3467,Z3467⟩⟩,⟨⟨Z887,(R Z4896 u78 78),Z887,Z887⟩,⟨Z1594,Z5654,Z1594,Z1594⟩,⟨(R u53 Z2754 53),Z6921,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R (R Z4966 u32 32) u96 96),Z940,Z940⟩,⟨Z1788,(R (R Z5821 u109 109) u112 112),Z1788,Z1788⟩,⟨Z2806,(R Z6977 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z258,(R (R Z4023 u78 78) u112 112),Z258,Z258⟩,⟨Z1115,(R (R Z5215 u91 91) u112 112),Z1115,Z1115⟩,⟨Z2010,Z6242,Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z7320,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z514,Z4491,Z514,Z514⟩,⟨(R u57 Z1242 57),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6496,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u111 Z3257 111),(R (R Z7463 u98 98) u108 108),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z737,(R (R (R Z4827 u32 32) u78 78) u96 96),Z737,Z737⟩,⟨Z1481,(R (R Z5599 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2694,Z6784,Z2694,Z2694⟩,⟨Z3543,Z7785,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨(R u4 Z984 4),Z4998,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z5982,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2844 117),Z7176,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z315,(R Z4092 u109 109),Z315,Z315⟩,⟨Z1135,(R (R Z5244 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2045,Z6298,Z2045,Z2045⟩,⟨(R u57 Z3013 57),Z7356,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4745 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1316,(R Z5479 u91 91),Z1316,Z1316⟩,⟨Z2507,Z6562,Z2507,Z2507⟩,⟨Z3339,Z7568,Z3339,Z3339⟩⟩,⟨⟨Z762,(R Z4848 u78 78),Z762,Z762⟩,⟨Z1510,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z1510,Z1510⟩,⟨Z2716,Z6823,Z2716,Z2716⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3854,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1887 53),Z6046,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u128 Z2890 128),Z7205,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4340 u91 91) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1169,Z5336,Z1169,Z1169⟩,⟨(R Z2081 u112 112),Z6342,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u128 Z3085 128),Z7412,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z623,(R Z4765 u78 78),Z623,Z623⟩,⟨Z1365,(R (R Z5515 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2599,(R Z6656 u108 108),Z2599,Z2599⟩,⟨Z3386,(R Z7644 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4884 u78 78) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,(R (R Z5641 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u117 Z2740 117),Z6902,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1079,(R Z5130 u109 109),Z1079,Z1079⟩,⟨(R u110 Z1964 110),Z6176,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2914 57),Z7251,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R (R Z4440 u32 32) u96 96) u109 109),Z387,Z387⟩,⟨(R Z1207 u32 32),(R (R Z5390 u109 109) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2239 u105 105) u108 108),(R Z6418 u98 98),(R (R Z2239 u105 105) u108 108),(R (R Z2239 u105 105) u108 108)⟩,⟨(R Z3183 u46 46),Z7438,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z706,(R (R Z4802 u78 78) u91 91),Z706,Z706⟩,⟨(R Z1444 u91 91),(R Z5571 u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2661,Z6753,Z2661,Z2661⟩,⟨Z3486,Z7734,Z3486,Z3486⟩⟩,⟨⟨Z895,(R Z4901 u78 78),Z895,Z895⟩,⟨(R (R Z1601 u91 91) u96 96),Z5676,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2758 53),Z6930,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R Z4979 u32 32) u96 96),Z956,Z956⟩,⟨Z1803,(R Z5839 u112 112),Z1803,Z1803⟩,⟨(R u53 Z2810 53),Z6992,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4031 u78 78),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1119,Z5224,Z1119,Z1119⟩,⟨(R u111 Z2014 111),Z6256,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2950 57),Z7332,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z526,(R Z4636 u109 109),Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2446 111),Z6510,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R u128 Z3301 128),Z7477,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u111 Z741 111),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1490,(R (R Z5603 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2699,(R Z6788 u108 108),Z2699,Z2699⟩,⟨Z3548,(R (R Z7803 u98 98) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z5036 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z5994,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2848 117),Z7182,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,Z4116,Z327,Z327⟩,⟨Z1153,Z5267,Z1153,Z1153⟩,⟨Z2053,Z6306,Z2053,Z2053⟩,⟨(R u121 Z3027 121),(R Z7365 u108 108),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4750 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1325,(R (R Z5490 u91 91) u112 112),Z1325,Z1325⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6580,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z7586,Z3353,Z3353⟩⟩,⟨⟨Z780,(R Z4856 u78 78),Z780,Z780⟩,⟨Z1520,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1520,Z1520⟩,⟨(R u53 Z2724 53),Z6833,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3861,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),Z5114,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1909 117),Z6062,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 Z2894 128),Z7221,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z353 4),Z4377,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1178,Z1178⟩,⟨(R u57 Z2102 57),Z6358,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7418 u108 108),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1397,(R (R Z5519 u32 32) u96 96),Z1397,Z1397⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6684 u108 108),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3425,Z7650,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4888 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1567,(R (R Z5645 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u117 Z2744 117),Z6907,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,Z5161,Z1093,Z1093⟩,⟨(R Z1973 u98 98),Z6190,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2920 57),(R Z7260 u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4449 u32 32) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1212,(R Z5402 u112 112),Z1212,Z1212⟩,⟨Z2259,(R Z6430 u108 108),Z2259,Z2259⟩,⟨Z3211,(R Z7445 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z711,(R (R Z4810 u78 78) u91 91),Z711,Z711⟩,⟨Z1449,Z5585,Z1449,Z1449⟩,⟨Z2666,Z6764,Z2666,Z2666⟩,⟨Z3495,(R Z7742 u98 98),Z3495,Z3495⟩⟩,⟨⟨Z905,Z4907,Z905,Z905⟩,⟨Z1659,Z5693,Z1659,Z1659⟩,⟨(R u53 Z2762 53),Z6936,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u91 91),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,Z5855,Z1814,Z1814⟩,⟨(R u53 Z2820 53),Z7003,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z291,Z4056,Z291,Z291⟩,⟨Z1124,(R (R Z5235 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u111 Z2023 111),Z6266,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2999,Z7337,Z2999,Z2999⟩⟩,⟨⟨(R Z544 u91 91),Z4683,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1282 u91 91),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),Z6534,(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7502,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u111 Z747 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1498,(R (R Z5607 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2704,Z6807,Z2704,Z2704⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),Z5053,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),(R Z6010 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2869,Z7190,Z2869,Z2869⟩⟩,⟨⟨Z332,(R (R Z4140 u32 32) u96 96),Z332,Z332⟩,⟨Z1158,(R Z5297 u112 112),Z1158,Z1158⟩,⟨Z2060,Z6316,Z2060,Z2060⟩,⟨(R u121 Z3039 121),Z7386,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z602,(R (R (R Z4755 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨(R Z1336 u122 122),(R Z5504 u91 91),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2576,(R Z6606 u98 98),Z2576,Z2576⟩,⟨Z3373,Z7599,Z3373,Z3373⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z4876 u78 78) u109 109) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1533,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1533,Z1533⟩,⟨(R u53 Z2729 53),(R Z6843 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,Z6078,Z1937,Z1937⟩,⟨(R u128 Z2899 128),Z7229,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4420,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R (R Z5348 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2198,Z6378,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7425,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z654,(R (R (R Z4786 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1418,Z5555,Z1418,Z1418⟩,⟨Z2635,Z6719,Z2635,Z2635⟩,⟨Z3446,Z7688,Z3446,Z3446⟩⟩,⟨⟨Z873,(R Z4892 u78 78),Z873,Z873⟩,⟨Z1571,(R (R Z5649 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u117 Z2749 117),Z6915,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3671⟩⟩,⟨⟨⟨Z228,(R (R Z3922 u32 32) u96 96),Z228,Z228⟩,⟨Z1101,(R Z5177 u112 112),Z1101,Z1101⟩,⟨(R Z1998 u47 47),Z6206,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2927 57),Z7295,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4456 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5411,Z1224,Z1224⟩,⟨Z2267,Z6454,Z2267,Z2267⟩,⟨(R (R Z3235 u47 47) u64 64),Z7451,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z719,(R Z4815 u78 78),Z719,Z719⟩,⟨Z1470,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨Z2671,Z6770,Z2671,Z2671⟩,⟨Z3501,Z7752,Z3501,Z3501⟩⟩,⟨⟨(R Z914 u66 66),(R Z4922 u91 91),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u65 Z1698 65),Z5721,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2782 117),(R Z6941 u108 108),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z930,(R (R Z4959 u91 91) u112 112),Z930,Z930⟩,⟨Z1765,(R (R Z5817 u109 109) u112 112),Z1765,Z1765⟩,⟨(R u117 Z2787 117),Z6972,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z251,(R Z4004 u78 78),Z251,Z251⟩,⟨Z1110,(R (R Z5195 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2007,Z6234,Z2007,Z2007⟩,⟨(R u121 Z2938 121),(R Z7302 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R Z4465 u32 32) u96 96),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R Z1234 u96 96),(R Z5428 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6470,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7459,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨Z732,(R Z4824 u78 78),Z732,Z732⟩,⟨Z1476,(R (R Z5595 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2691,Z6781,Z2691,Z2691⟩,⟨Z3531,(R Z7777 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4989 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5970,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2835 117),Z7020,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z306,(R (R Z4072 u32 32) u96 96),Z306,Z306⟩,⟨Z1129,(R (R Z5241 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2038,Z6286,Z2038,Z2038⟩,⟨(R u57 Z3010 57),Z7347,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1311 u10 10),(R (R Z5474 u91 91) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6548,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3327,Z7525,Z3327,Z3327⟩⟩,⟨⟨Z758,(R Z4844 u78 78),Z758,Z758⟩,⟨Z1507,(R (R Z5622 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2713,Z6819,Z2713,Z2713⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3833,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1877 53),Z6040,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2883 u64 64),Z7196,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4309,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1165,(R (R Z5320 u91 91) u112 112),Z1165,Z1165⟩,⟨(R Z2077 u112 112),Z6328,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R Z3074 u64 64),Z7402,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z620,(R (R Z4761 u78 78) u112 112),Z620,Z620⟩,⟨Z1358,(R (R Z5512 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2583,(R Z6634 u108 108),Z2583,Z2583⟩,⟨Z3382,Z7637,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4881 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2737 117),(R Z6857 u98 98),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3876,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u110 Z1952 110),Z6170,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2904,(R Z7243 u108 108),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4436 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1198,(R Z5366 u112 112),Z1198,Z1198⟩,⟨(R u111 Z2232 111),Z6410,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3180 u64 64),Z7434,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R Z4795 u78 78),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5566 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2649,Z6748,Z2649,Z2649⟩,⟨Z3469,(R Z7700 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z888,(R Z4898 u78 78),Z888,Z888⟩,⟨Z1595,Z5660,Z1595,Z1595⟩,⟨(R u53 Z2755 53),Z6922,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z4972 u112 112),Z942,Z942⟩,⟨Z1789,(R Z5825 u109 109),Z1789,Z1789⟩,⟨(R u53 Z2807 53),Z6982,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z264,(R (R Z4024 u78 78) u112 112),Z264,Z264⟩,⟨Z1116,(R Z5219 u91 91),Z1116,Z1116⟩,⟨(R u111 Z2011 111),Z6246,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u122 122),Z7321,(R (R u121 (R Z2945 u105 105) 121) u122 122),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩⟩,⟨⟨Z515,Z4616,Z515,Z515⟩,⟨(R u57 Z1244 57),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),Z6498,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨(R u128 Z3291 128),(R Z7466 u98 98),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u111 Z738 111),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1484,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1484,Z1484⟩,⟨Z2695,(R Z6785 u98 98),Z2695,Z2695⟩,⟨Z3545,(R Z7797 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z5008,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),Z5986,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2845 117),Z7177,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z321,Z4104,Z321,Z321⟩,⟨Z1137,(R (R Z5245 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨(R u57 Z3014 57),(R Z7357 u108 108),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z4746 u78 78),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨(R u74 Z1317 74),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6570 u98 98),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩,⟨⟨Z771,(R (R Z4852 u78 78) u112 112),Z771,Z771⟩,⟨Z1517,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨Z2717,(R Z6824 u108 108),Z2717,Z2717⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3858,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z5103,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z6050,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2891,Z7206,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z347 4),(R Z4368 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1172,(R (R Z5340 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2082 u112 112),Z6344,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3087,Z7413,Z3087,Z3087⟩⟩,⟨⟨Z637,(R Z4766 u78 78),Z637,Z637⟩,⟨Z1367,(R (R Z5516 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2607 u98 98) u122 122),Z6666,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3390,Z7645,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4885 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1564,(R (R Z5642 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u117 Z2741 117),Z6904,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1087,Z5134,Z1087,Z1087⟩,⟨(R u110 Z1965 110),Z6178,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2916 57),(R Z7252 u108 108),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u32 32),(R Z5393 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨(R u128 (R u110 Z3198 110) 128),(R Z7439 u108 108),(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩,⟨⟨Z707,(R (R (R Z4805 u78 78) u91 91) u109 109),Z707,Z707⟩,⟨(R (R Z1445 u91 91) u96 96),Z5574,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2662,Z6754,Z2662,Z2662⟩,⟨Z3488,Z7735,Z3488,Z3488⟩⟩,⟨⟨Z897,(R Z4902 u78 78),Z897,Z897⟩,⟨(R (R Z1602 u91 91) u96 96),Z5679,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2759 53),Z6933,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R Z4980 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,(R Z5842 u112 112),Z1805,Z1805⟩,⟨(R u53 Z2817 53),Z6995,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z4032 u78 78),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1121,(R Z5228 u112 112),Z1121,Z1121⟩,⟨(R u111 Z2018 111),Z6258,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2951 57),Z7333,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4644 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1271 121),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2447 111),(R Z6513 u108 108),(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u128 (R Z3311 u112 112) 128),(R Z7481 u108 108),(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨(R u111 Z744 111),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1495,(R (R Z5604 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2700,Z6791,Z2700,Z2700⟩,⟨Z3550,(R Z7806 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z5038 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R Z5998 u98 98),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2857,(R Z7183 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨Z1155,(R (R Z5285 u109 109) u112 112),Z1155,Z1155⟩,⟨Z2055,Z6310,Z2055,Z2055⟩,⟨(R u121 Z3028 121),Z7368,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R Z4752 u78 78),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨(R u74 Z1326 74),(R (R Z5493 u91 91) u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6582 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z7588,Z3355,Z3355⟩⟩,⟨⟨(R Z783 u32 32),(R Z4857 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1522 u32 32),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u53 Z2725 53),(R Z6834 u108 108),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3862,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z6066,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2895,Z7225,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z361 68),(R Z4393 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1179,Z1179⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7421,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4773 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1398,(R (R Z5520 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2613,Z6714,Z2613,Z2613⟩,⟨Z3427,(R Z7655 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R Z4889 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1568,(R (R Z5646 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u117 Z2745 117),Z6908,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1097,(R (R Z5165 u109 109) u112 112),Z1097,Z1097⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z7263,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4452 u32 32) u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1215,Z5405,Z1215,Z1215⟩,⟨Z2261,(R Z6432 u108 108),Z2261,Z2261⟩,⟨(R (R Z3232 u47 47) u64 64),Z7446,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4811 u78 78) u91 91),Z713,Z713⟩,⟨Z1450,Z5586,Z1450,Z1450⟩,⟨Z2667,Z6767,Z2667,Z2667⟩,⟨Z3496,(R (R Z7743 u98 98) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z908,(R (R Z4908 u32 32) u96 96),Z908,Z908⟩,⟨(R u1 Z1663 1),Z5694,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2763 53),Z6937,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R Z4985 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,Z5903,Z1815,Z1815⟩,⟨(R u53 Z2821 53),(R Z7004 u108 108),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z301,(R Z4064 u91 91),Z301,Z301⟩,⟨Z1125,(R (R Z5236 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2026,Z6269,Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R Z7338 u108 108),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4716,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1288,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),(R Z6538 u98 98),(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7510,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R u111 Z749 111),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1499,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1499,Z1499⟩,⟨Z2705,Z6809,Z2705,Z2705⟩,Z3569⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z6022,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2878,Z7191,Z2878,Z2878⟩⟩,⟨⟨Z333,(R (R Z4201 u32 32) u96 96),Z333,Z333⟩,⟨Z1160,Z5303,Z1160,Z1160⟩,⟨Z2062,(R Z6318 u98 98),Z2062,Z2062⟩,⟨(R Z3050 u91 91),Z7398,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z603,(R Z4756 u78 78),Z603,Z603⟩,⟨Z1346,(R Z5506 u91 91),Z1346,Z1346⟩,⟨Z2579,(R Z6608 u98 98),Z2579,Z2579⟩,⟨Z3375,(R Z7600 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4877 u78 78) u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1535,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1535,Z1535⟩,⟨(R u53 Z2731 53),Z6846,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3868,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1946 u46 46),Z6080,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2900 128),Z7236,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4421 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R (R Z5349 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2204,(R Z6382 u108 108),Z2204,Z2204⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7427,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z655,(R Z4787 u78 78),Z655,Z655⟩,⟨(R Z1419 u32 32),Z5557,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2639,Z6720,Z2639,Z2639⟩,⟨Z3452,(R Z7689 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z879,(R Z4893 u78 78),Z879,Z879⟩,⟨Z1572,(R (R Z5650 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u117 Z2750 117),Z6917,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3675⟩⟩,⟨⟨⟨Z242,(R Z3995 u78 78),Z242,Z242⟩,⟨Z1102,Z5183,Z1102,Z1102⟩,⟨(R Z2001 u47 47),Z6210,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),Z7296,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4457 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R Z1229 u96 96),Z5413,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2268 u42 42),Z6456,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3237 u47 47),(R Z7453 u98 98),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z722,(R (R Z4818 u78 78) u109 109),Z722,Z722⟩,⟨Z1471,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1471,Z1471⟩,⟨Z2672,Z6773,Z2672,Z2672⟩,⟨Z3503,(R Z7754 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4924 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1706 u98 98) u105 105),(R Z5734 u112 112),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨(R u117 Z2783 117),Z6944,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32907 ok32907)
