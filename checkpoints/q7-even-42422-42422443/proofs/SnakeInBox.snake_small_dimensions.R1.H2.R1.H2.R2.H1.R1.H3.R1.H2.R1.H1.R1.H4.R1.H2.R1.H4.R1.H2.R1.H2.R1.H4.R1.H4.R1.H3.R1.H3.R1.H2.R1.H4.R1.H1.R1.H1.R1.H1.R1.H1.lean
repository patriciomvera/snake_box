import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36486 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 122055320911886) (lf 90117)) (node (lf 88859811120685952419553286) (lf 138550142418951) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503794375) (lf 837764094328520748) (lf 15503794375) (lf 15503794375)) (node (lf 123710025113761) (lf 8486529217773582450784) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1646761) (lf 3375405) (lf 7674584212968361459744) (lf 1646761)) (node (lf 792728653582860428) (lf 119852807913479) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 1135033561612337198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132506789404873) (lf 16845537300) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10134659219) (lf 3424599) (lf 972874282441343024) (lf 10134659219)) (node (lf 12148170915) (lf 1144050653854679160) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1144026463994478646) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584210991) (lf 1022435873809694758) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111115) (lf 3473791) (lf 122059750096976) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 8855464088253328293964) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980582645) (lf 1044959922616074328) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597575) (lf 3383707) (lf 90169885884436) (lf 1597575)) (node (lf 7046832169) (lf 138550545784884) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 138550008512556) (lf 7047159881) (lf 7047159881)) (node (lf 1859747) (lf 1135043460975231078) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3359031) (lf 118757993938976) (lf 11476885643)) (node (lf 105015240155307) (lf 16912121863) (lf 105015240155307) (lf 105015240155307)) (node (lf 999913480043151502) (lf 7896125296833490157620) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909421) (lf 16845553686) (lf 909421) (lf 909421))) (node (node (lf 10182981059645284720644) (lf 3318163) (lf 104465953177656) (lf 10182981059645284720644)) (node (lf 93091568007182266614972436) (lf 98967723868206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 52232775721031) (lf 8265060181606887161914) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129722499121) (lf 1044959919931719728) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1297089471455625232) (lf 1106004) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 17046683732) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357895706) (lf 138552827101268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3260687) (lf 9932865556) (lf 1105927)) (node (lf 3154468875) (lf 139647037456438) (lf 3154468875) (lf 3154468875)) (node (lf 6107521035) (lf 9371954890327439704108) (lf 6107521035) (lf 6107521035)) (node (lf 1892455) (lf 1044959917515800588) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3178813) (lf 855774093315112996) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 1026943869403299936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432137) (lf 8855401024664405458996) (lf 14027432137) (lf 14027432137)) (node (lf 1941675) (lf 1022424878290599968) (lf 1941675) (lf 1941675))) (node (node (lf 1253401) (lf 3539303) (lf 107758314094652) (lf 1253401)) (node (lf 34638441930791) (lf 117659824472116) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 9150566947541339553850) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919390896) (lf 16845832248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12349472928) (lf 131956428636256) (lf 12349472928) (lf 12349472928)) (node (lf 69825498701915) (lf 1117019159478976596) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456473) (lf 101164465455116) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598041) (lf 3244315) (lf 114359276273686) (lf 598041)) (node (lf 33538124898317) (lf 1026932874152804428) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 1144009971319881774) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454243941) (lf 15234875406) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940559) (lf 3342663) (lf 11140562982) (lf 14026940559)) (node (lf 11879702673) (lf 1144039658604183652) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609772716176) (lf 8855473082258443518004) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693613) (lf 1022421580024102948) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 3473779) (lf 7674737355146901635140) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 16107044918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348809) (lf 1080976068271833164) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023635) (lf 16845930564) (lf 2023635) (lf 2023635))) (node (node (lf 125906229436579) (lf 138550008184837) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 16913465464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051161) (lf 9372026971011221946454) (lf 53332690051161) (lf 53332690051161)) (node (lf 1007675) (lf 6493974567954688507918) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 155659) (lf 1148555360443678910) (lf 82473304375316) (lf 155659)) (node (lf 1035920284480454790) (lf 918833288956182580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503909063) (lf 918828887621337132) (lf 15503909063) (lf 15503909063)) (node (lf 123709958062240) (lf 8855473106447699329120) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1812045835) (lf 3359023) (lf 91270202834976) (lf 1812045835)) (node (lf 1062944631225090188) (lf 125353251864660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027415695) (lf 98961684086836) (lf 14027415695) (lf 14027415695)) (node (lf 132506789388489) (lf 1022413882503069718) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403111059) (lf 3227993) (lf 107763951239216) (lf 10403111059)) (node (lf 837768498751226002) (lf 95669054717996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 46734814781461) (lf 138552827101238) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 1044959919260631078) (lf 16175194343) (lf 16175194343))) (node (node (lf 981886983751221386) (lf 8926167047) (lf 127557845188696) (lf 981886983751221386)) (node (lf 105015911211163) (lf 131955086458956) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570696) (lf 8855473095452583051340) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980549813) (lf 127558583386204) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 3260681) (lf 7231952420594004721684) (lf 1335443)) (node (lf 12416524455) (lf 112159246352438) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 8855401020266358947884) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280644) (lf 1022395190134030348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797105876965343236) (lf 3522871) (lf 91270471270436) (lf 9887797105876965343236)) (node (lf 131403519221927) (lf 1008923973335646294) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978770662473870) (lf 9150503893848021368884) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909411) (lf 1022421579353014298) (lf 909411) (lf 909411))) (node (node (lf 810731505810817156) (lf 3490145) (lf 108863999754296) (lf 810731505810817156)) (node (lf 99517816152213) (lf 11677630510) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470535) (lf 963872580610719802) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510795824) (lf 16845766704) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1297089471455625232) (lf 14630838362) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 131955757547606) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 138553095569492) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 6493974566855176880140) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3227925) (lf 7674566193072293806102) (lf 581639)) (node (lf 11611234467) (lf 1080966174076698682) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1135033561478119468) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 1022399588314824718) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3350935) (lf 90166127984676) (lf 2214731791)) (node (lf 26941189365777) (lf 138553498591328) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 8855419039062914973748) (lf 15101206729) (lf 15101206729)) (node (lf 1958059) (lf 87967574753312) (lf 1958059) (lf 1958059))) (node (node (lf 5972893719) (lf 3391851) (lf 13959299132) (lf 5972893719)) (node (lf 34638307581975) (lf 126455917625396) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 1135030263882711098) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 15234465852) (lf 974947) (lf 974947))) (node (node (lf 11476983971) (lf 94566925910060) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 126459138850916) (lf 5033746499) (lf 5033746499)) (node (lf 1576329145255452758) (lf 1144046255204073556) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 136905641238713) (lf 9395732492) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1253511) (lf 3244321) (lf 127553416003606) (lf 1253511)) (node (lf 33538124849165) (lf 1117004865827602437) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 1026916379263664174) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 1022407285298987028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587985) (lf 3211601) (lf 108862791794726) (lf 11879587985)) (node (lf 11879686289) (lf 1117019160485757030) (lf 11879686289) (lf 11879686289)) (node (lf 5704933443) (lf 9150666023434607001652) (lf 5704933443) (lf 5704933443)) (node (lf 16175177933) (lf 124805576359972) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 3375481) (lf 8560226106682844512324) (lf 14564139161)) (node (lf 12416622761) (lf 112162668904506) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332377) (lf 8412679180088710447180) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056371) (lf 1022439174492110918) (lf 2056371) (lf 2056371))) (node (node (lf 6641602578041397330052) (lf 1144008872412823596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311491) (lf 1135002775152082988) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 9371954915616207143002) (lf 53332690018337) (lf 53332690018337)) (node (lf 2056379) (lf 91268994875406) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548883) (lf 3162371) (lf 7674566191972782178324) (lf 548883)) (node (lf 2751782949) (lf 1008905281503756340) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1135019267826745388) (lf 5436416071) (lf 5436416071)) (node (lf 1859683) (lf 1144052858850623584) (lf 1859683) (lf 1859683))) (node (node (lf 5033385995) (lf 3522863) (lf 936836688792485920) (lf 5033385995)) (node (lf 26941189349391) (lf 126452897726548) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040845521) (lf 7527109350565335220276) (lf 16040845521) (lf 16040845521)) (node (lf 136905372803273) (lf 1022431474689376278) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161240211) (lf 3391835) (lf 11811913776) (lf 14161240211)) (node (lf 33538661834773) (lf 112161729380396) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 1144037459110920246) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718439) (lf 1022424879364341808) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805747853) (lf 1089590) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 14362001492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9150593986187843141784) (lf 9150666036628746534988) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121147495) (lf 1044959923018727518) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106501) (lf 3195149) (lf 101165002326036) (lf 106501)) (node (lf 15637749925) (lf 126452763508790) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 8412697176895033917484) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644037) (lf 1022407284762116108) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11611021453) (lf 3277113) (lf 96768029491236) (lf 11611021453)) (node (lf 96218744414351) (lf 1035945571099918422) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 1008905279020630068) (lf 53331750395921) (lf 53331750395921)) (node (lf 811083) (lf 1044959918455324698) (lf 811083) (lf 811083))) (node (node (lf 10256777027746147745798) (lf 3424613) (lf 12348784696) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 131953073193006) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 1116994970223018042) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507191877809) (lf 1022431476971077688) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15100813457) (lf 15436144742) (lf 15100813457) (lf 15100813457)) (node (lf 12819308721) (lf 123159932829786) (lf 12819308721) (lf 12819308721)) (node (lf 1126020317460381850) (lf 138553498271828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2039929) (lf 7969732107153134878732) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3162391) (lf 96767089967126) (lf 1630343)) (node (lf 12550791339) (lf 138550948438074) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1135043457082916908) (lf 14698504387) (lf 14698504387)) (node (lf 131407143297191) (lf 1022413881966198798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3227973) (lf 8560172045895129923620) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1080989263955099748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 8855446060660679245876) (lf 16174948497) (lf 16174948497)) (node (lf 2056363) (lf 1044959918857977888) (lf 2056363) (lf 2056363))) (node (node (lf 3825475609) (lf 3375473) (lf 15570108476) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 139650057355316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1135032462905999418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 2056252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528357437477) (lf 94563637493767) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624713411) (lf 139653278580836) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 1135026967226826838) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933496) (lf 114358605185036) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253509) (lf 3178789) (lf 96767358402586) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 138552156397644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 1135024765519183918) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 124804502355988) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1543675923) (lf 3162451) (lf 8191327237512327004198) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 138554572144647) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107586579) (lf 102260219002934) (lf 6107586579) (lf 6107586579)) (node (lf 15906676909) (lf 16845668388) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738707979) (lf 3473785) (lf 127556503011396) (lf 50031738707979)) (node (lf 136901614280857) (lf 123157785346106) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769369) (lf 9371909871923351961676) (lf 66526963769369) (lf 66526963769369)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1368103) (lf 918829990421299246) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 8855247897879028072492) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555735073) (lf 1135032465053483098) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105000128748) (lf 9529950222) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 7231862348601457147924) (lf 1335429)) (node (lf 3288670245) (lf 1080962875541815348) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1026915279752036396) (lf 5973286981) (lf 5973286981)) (node (lf 811043) (lf 9372026978707803340900) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3309873) (lf 7969876233336327274528) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 136347495596039) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966939791) (lf 8264979113515059462196) (lf 14966939791) (lf 14966939791)) (node (lf 8855486620552901755048) (lf 1022439171270885398) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801155093) (lf 3539291) (lf 882806686598266936) (lf 46732801155093)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 138553900974134) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718383) (lf 96763667775536) (lf 17114718383) (lf 17114718383))) (node (node (lf 10335977612) (lf 13691314252) (lf 10335977612) (lf 10335977612)) (node (lf 173726931304500) (lf 15435874388) (lf 173726931304500) (lf 173726931304500)) (node (lf 51133398278171) (lf 1144052857508446284) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800663) (lf 5903597691702104670220) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3326221) (lf 9932603412) (lf 1155205)) (node (lf 1400875) (lf 136348368306230) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 9371927868729675431980) (lf 5167996995) (lf 5167996995)) (node (lf 9003074085041039229092) (lf 1022425976460066828) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3440955) (lf 7674674287159932289060) (lf 1171471)) (node (lf 7010555477762724118670) (lf 1117012562409111557) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 1116991671688134708) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958125) (lf 1022413883174158368) (lf 1958125) (lf 1958125))) (node (node (lf 83573018345606) (lf 3359079) (lf 936853181466918972) (lf 83573018345606)) (node (lf 9002839869819446395028) (lf 12080037940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1135024766324490298) (lf 122610110881991) (lf 122610110881991)) (node (lf 132506789224625) (lf 1130525564609478712) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1335331) (lf 2064389) (lf 1335331) (lf 1335331)) (node (lf 12752191664) (lf 16913219674) (lf 12752191664) (lf 12752191664)) (node (lf 51133398294605) (lf 1117018059967332436) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872496543863466164312) (lf 7969786150348663422988) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598023) (lf 3293463) (lf 104463671476246) (lf 598023)) (node (lf 1417261) (lf 112159246417996) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8855247898978539700270) (lf 42336231399437) (lf 42336231399437)) (node (lf 8781695141208057757862) (lf 1022431474152505358) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 3211591) (lf 118758262374436) (lf 5436219409)) (node (lf 97318524526737) (lf 1117018060974129252) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 8855464075059188760628) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584194661) (lf 1022408385884373028) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805780631) (lf 3482023) (lf 118760007204926) (lf 10805780631)) (node (lf 66524279136309) (lf 14362001462) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 963882476215369804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 16845881406) (lf 2007251) (lf 2007251))) (node (node (lf 88255274414891845003001860) (lf 1080958477495304236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 139653412798566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 1135032464785047638) (lf 17114587355) (lf 17114587355)) (node (lf 1121530463204868280) (lf 127552744914956) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1384593) (lf 3309861) (lf 114359544709146) (lf 1384593)) (node (lf 97318390243469) (lf 1144026463994478599) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 9371954891426951331886) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132506789404901) (lf 124804502618132) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3473749) (lf 127554489745446) (lf 1812127763)) (node (lf 3557187619) (lf 138555109187704) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 981896874993221686) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1022424878693253158) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1270064576834265098) (lf 3359103) (lf 118760544075846) (lf 1270064576834265098)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 1135026966555738188) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131061) (lf 15235416144) (lf 8121131061) (lf 8121131061))) (node (node (lf 56628540203047) (lf 1080959577006932014) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 94563637575724) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600452128) (lf 1135039062123348058) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14093884496544902529118) (lf 936826793993306126) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155653) (lf 140204310257855) (lf 127552879132686) (lf 155653)) (node (lf 127005338427555) (lf 138550143148078) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023060679) (lf 8043618180232095678508) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709622460577) (lf 8855464099248444571744) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767374980) (lf 3440941) (lf 90170691190816) (lf 7379454317793767374980)) (node (lf 1062946280693907620) (lf 123151745449991) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 1135039059170557998) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136904835915977) (lf 1022405086409916438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3473751) (lf 1044931877553012784) (lf 10403094675)) (node (lf 12148170899) (lf 139654889250942) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 123151745450038) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735143) (lf 124805710577702) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698373275) (lf 3506559) (lf 127557308317776) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 119860458373196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 9150611993433217990732) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114405) (lf 14496325720) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 3178761) (lf 91269397528596) (lf 1204363)) (node (lf 7046897705) (lf 138550545801268) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1144008871808499756) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1135043461646319728) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3408183) (lf 10738171936) (lf 13624369291)) (node (lf 97318524510351) (lf 16912539732) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074081079438) (lf 8043699249423435006004) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893027) (lf 1022407285701640218) (lf 893027) (lf 893027))) (node (node (lf 10268876947) (lf 3375457) (lf 7969876246530466807864) (lf 10268876947)) (node (lf 93091568025196665124454420) (lf 11677384750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65427317923927) (lf 8855355991966666555450) (lf 65427317923927) (lf 65427317923927)) (node (lf 62129454063665) (lf 11811971120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 158336117121048) (lf 14362402902) (lf 158336117121048) (lf 158336117121048)) (node (lf 69823216705583) (lf 119861129461846) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584816600607743361050) (lf 1008926169741606996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114800375) (lf 81373255860236) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3326223) (lf 127553281785876) (lf 122887)) (node (lf 3959775267) (lf 102263507550266) (lf 3959775267) (lf 3959775267)) (node (lf 1679563) (lf 8855464070661142249516) (lf 1679563) (lf 1679563)) (node (lf 65427989127207) (lf 15234859020) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 783705509597364358) (lf 3195197) (lf 882795691481989156) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 1035951068658057312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206733) (lf 1135024765921837108) (lf 15101206733) (lf 15101206733)) (node (lf 1958115) (lf 1022425977802244128) (lf 1958115) (lf 1958115))) (node (node (lf 1677910037) (lf 3228009) (lf 1044942872669356092) (lf 1677910037)) (node (lf 34638441930775) (lf 119858847760436) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1135026965347778618) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367650955440) (lf 124807857881148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 138553900974164) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456441) (lf 855760899175579660) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 598057) (lf 3277083) (lf 118757322850326) (lf 598057)) (node (lf 33538393350181) (lf 1026932871938015239) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 8264979110216524578862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755045) (lf 16845488142) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3375437) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 16174686383) (lf 1144039658738401380) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 9150620987438333214772) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 1022425978070679588) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 3506547) (lf 891820484533469252) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 16643981366) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769431) (lf 1117004865827668044) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 1022431477910601798) (lf 2023603) (lf 2023603))) (node (node (lf 99517413531813) (lf 138550008913964) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 139654620758136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051153) (lf 1144052858179534934) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072827) (lf 87970459942926) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 286731) (lf 1148555360443547838) (lf 6493947549655459119124) (lf 286731)) (node (lf 1035923583082487942) (lf 98964972666932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 8043699245025388494892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709957996704) (lf 1135033564967780448) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1812062219) (lf 3408175) (lf 96767761055776) (lf 1812062219)) (node (lf 1062946280693858444) (lf 125351037140999) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966988999) (lf 981883680853508148) (lf 14966988999) (lf 14966988999)) (node (lf 132506789388457) (lf 1022418280549646358) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12013723795) (lf 3277145) (lf 108863462883376) (lf 12013723795)) (node (lf 1482805) (lf 98967589650476) (lf 1482805) (lf 1482805)) (node (lf 51133264076869) (lf 1080983764853276726) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 11140882470) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805797013) (lf 136348502523909) (lf 14898937948) (lf 10805797013)) (node (lf 1126004372998078634) (lf 136353133035596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008925627905540248) (lf 9150621000632472748108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 811100) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3293449) (lf 7674674278363839266836) (lf 1597587)) (node (lf 15637749927) (lf 8926167094) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 9150548925446248644652) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076773038304280612) (lf 1022398488668962828) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270128132100) (lf 3178809) (lf 6789194542823244169252) (lf 9887797121270128132100)) (node (lf 105015240155279) (lf 1026938369496236039) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1135019268363616308) (lf 1712209) (lf 1712209)) (node (lf 1007727) (lf 1022425977399590938) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 3514795) (lf 114361557975096) (lf 1237015)) (node (lf 101716973625493) (lf 119858445107246) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1008908577555513402) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488242360368) (lf 124806918275128) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1319065) (lf 15033491552) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 136353804124246) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967331868874) (lf 1026943867054456916) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17114783959) (lf 87970325725196) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3277077) (lf 87970996813846) (lf 1171591)) (node (lf 12550774955) (lf 1116994970222804997) (lf 12550774955) (lf 12550774955)) (node (lf 1663171) (lf 9371981911925203976236) (lf 1663171) (lf 1663171)) (node (lf 108203214782563297027211302) (lf 1022405085873045518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3547567) (lf 11006345252) (lf 3288473615)) (node (lf 62125695688749) (lf 1035953267547095140) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948553) (lf 1135026964945125428) (lf 16174948553) (lf 16174948553)) (node (lf 1859787) (lf 124805307924512) (lf 1859787) (lf 1859787))) (node (node (lf 2214797333) (lf 3441003) (lf 14496235580) (lf 2214797333)) (node (lf 65425170161703) (lf 131953475846196) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068439) (lf 9371954898024021098554) (lf 135804653068439) (lf 135804653068439)) (node (lf 974931) (lf 127558583386172) (lf 974931) (lf 974931))) (node (node (lf 12013854883) (lf 837764097616855084) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 131956697071716) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195735) (lf 1144050653250650196) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905641107641) (lf 104463000387596) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384583) (lf 3277089) (lf 87971265249306) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1117004866700378188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1035923578652622894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454227529) (lf 1022408384810631188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027071633) (lf 3244369) (lf 7969930279830390702118) (lf 14027071633)) (node (lf 16174686381) (lf 138553901228134) (lf 16174686381) (lf 16174686381)) (node (lf 5704933395) (lf 1135039059573211188) (lf 5704933395) (lf 5704933395)) (node (lf 16175177901) (lf 1022439172210409508) (lf 16175177901) (lf 16175177901))) (node (node (lf 7969822190145161576596) (lf 3408249) (lf 114362363281476) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 12482936890) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865737) (lf 8486466156383682871372) (lf 66526426865737) (lf 66526426865737)) (node (lf 1859795) (lf 1044959921408114758) (lf 1859795) (lf 1859795))) (node (node (lf 8412490009117514285188) (lf 810743599364210734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840344261) (lf 810742494550982700) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332689952801) (lf 8486529214475047567450) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105000128748) (lf 96766553096206) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 87970862596116) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1026919677798285317) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 9371864818334892130348) (lf 5973286983) (lf 5973286983)) (node (lf 827491) (lf 1135033565236215908) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3211569) (lf 87967104729120) (lf 9597722763)) (node (lf 34637904994343) (lf 131950321729620) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966988943) (lf 837768492375031860) (lf 14966988943) (lf 14966988943)) (node (lf 136905372803241) (lf 972859989528608790) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 122057602613296) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 11543412780) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1035953265466703926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958119) (lf 1022425978875985968) (lf 1958119) (lf 1958119))) (node (node (lf 87971266199692) (lf 1105974) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224227823600260169882) (lf 14630469716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454455960) (lf 1135039061183823948) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121147479) (lf 16846143582) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 172037) (lf 3244301) (lf 855765297222090772) (lf 172037)) (node (lf 12416589993) (lf 126452897726518) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 8855419034664868462636) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 1022408384273760268) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13758505101) (lf 3309881) (lf 828752495416639524) (lf 13758505101)) (node (lf 105015105904783) (lf 1080981567373705302) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 1026919677798547508) (lf 62127843418129) (lf 62127843418129)) (node (lf 811051) (lf 16845586458) (lf 811051) (lf 811051))) (node (node (lf 84023517546404981246148614) (lf 3457381) (lf 122058139484216) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 136351119769646) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110882003) (lf 8265105217603160948794) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057856721) (lf 101161714286648) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1843361) (lf 16107233392) (lf 1843361) (lf 1843361)) (node (lf 12819308705) (lf 125358956118106) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956382669815962) (lf 1144037459110920276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440295481) (lf 90169349013516) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 139271) (lf 3211543) (lf 101165136543766) (lf 139271)) (node (lf 11745452171) (lf 138550947823623) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 9372062976718496792620) (lf 14698504331) (lf 14698504331)) (node (lf 135805189808295) (lf 1022418280012775438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3260741) (lf 107763145932836) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 1117018059967332357) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 1135030263480057908) (lf 123709085556937) (lf 123709085556937)) (node (lf 1663147) (lf 10738229280) (lf 1663147) (lf 1663147))) (node (node (lf 5972959257) (lf 3408241) (lf 107764890763326) (lf 5972959257)) (node (lf 1515577) (lf 12482723894) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1135039059975864378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 1022431477373730878) (lf 2023669) (lf 2023669))) (node (node (lf 55528894341157) (lf 1026915279751708677) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 131956831289446) (lf 14161584323) (lf 14161584323)) (node (lf 17114603743) (lf 1135030265761759318) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521802424) (lf 118756651761676) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384581) (lf 3195173) (lf 101165404979226) (lf 1384581)) (node (lf 97318390292645) (lf 138552156414028) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8855419035764380090414) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 1022425976996937748) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812111379) (lf 3375445) (lf 118758396592166) (lf 1812111379)) (node (lf 1466419) (lf 138554572333168) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1008908577555300406) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484301) (lf 1022413883576811558) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270046982567772170) (lf 3187075) (lf 936857580318883910) (lf 1270046982567772170)) (node (lf 16711622825) (lf 125356808634426) (lf 16711622825) (lf 16711622825)) (node (lf 103971162662587912732344344) (lf 8412697194487219961932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 124808529150032) (lf 2007157) (lf 2007157))) (node (node (lf 30239724216359) (lf 95666437783598) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878448541828) (lf 9150395803058917769260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332287299617) (lf 9371972930014716657754) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 104463134605326) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 7674584206371291693076) (lf 1138823)) (node (lf 3825541157) (lf 1116991671687872517) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1035922479140995116) (lf 7047028805) (lf 7047028805)) (node (lf 1876195) (lf 1135043460841013348) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3375413) (lf 107762877497376) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 136348502523988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966907023) (lf 8412553066105004310580) (lf 14966907023) (lf 14966907023)) (node (lf 9150634525732254580904) (lf 1130525562327777302) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10182836929063844724740) (lf 3162463) (lf 936849882932019256) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 136350985551916) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 138555109081142) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958063) (lf 124806381666352) (lf 1958063) (lf 1958063))) (node (node (lf 10738630796) (lf 688133) (lf 10738630796) (lf 10738630796)) (node (lf 173726931255340) (lf 16107044948) (lf 173726931255340) (lf 173726931255340)) (node (lf 50033349713947) (lf 1026938369496236116) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523800631) (lf 6493893502061884063756) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3162383) (lf 7969849205141493235732) (lf 1220741)) (node (lf 3154485291) (lf 16912523318) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 8412724198492798189612) (lf 6107537483) (lf 6107537483)) (node (lf 8707908163813707907236) (lf 1022431474018287628) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1215980696489771014) (lf 3473723) (lf 7969822192339821985828) (lf 1215980696489771014)) (node (lf 8781505959783715651750) (lf 138553095921754) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 138550545383476) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941731) (lf 1022418281220735008) (lf 1941731) (lf 1941731))) (node (node (lf 963853893275631750) (lf 3408231) (lf 972881979022753852) (lf 963853893275631750)) (node (lf 1098977826827436180) (lf 102266661453876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 8265123232001670463546) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587536) (lf 1044959920468590648) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2617548835) (lf 2064517) (lf 2617548835) (lf 2617548835)) (node (lf 12752191648) (lf 139652607492186) (lf 12752191648) (lf 12752191648)) (node (lf 53332555767885) (lf 138553766740052) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496543863466164280) (lf 8560081960708442816524) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 204817) (lf 3326231) (lf 107762206408726) (lf 204817)) (node (lf 26941055131685) (lf 963882479503720524) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 1135006073821233198) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076843046387410583718) (lf 1022435872199081998) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731956877) (lf 3227975) (lf 96768163708966) (lf 9731956877)) (node (lf 132503030849709) (lf 138553766739973) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 9150611980239078457396) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194637) (lf 1022418281489170468) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416393367) (lf 3359091) (lf 12751437886) (lf 12416393367)) (node (lf 66524279136297) (lf 14630469686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 1008918473160163404) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 1022425980218163268) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414894044227608580) (lf 1080958476085460999) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 9371972927815693402198) (lf 17114587351) (lf 17114587351)) (node (lf 2056315) (lf 81373390077966) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1646737) (lf 3162407) (lf 118757591285786) (lf 1646737)) (node (lf 130304007577765) (lf 1144026464598868044) (lf 130304007577765) (lf 130304007577765)) (node (lf 936861435992506508) (lf 1135032462100693038) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835916005) (lf 1022439171136667668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570224147) (lf 3490133) (lf 828759092486406192) (lf 5570224147)) (node (lf 3959873587) (lf 138555109204088) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1026932871938015286) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 1022425978204897318) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 3383707) (lf 13288308806) (lf 12550627475)) (node (lf 34638710399003) (lf 16912957498) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 1135030265090670668) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852564565) (lf 16846028880) (lf 7852564565) (lf 7852564565))) (node (node (lf 88858040197222780681601030) (lf 1116988374025961518) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 138550008266796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944727638820388896) (lf 9372026973210245202010) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14093884496544902529086) (lf 114358739402766) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 90119) (lf 140203773386943) (lf 5903633724897170210836) (lf 90119)) (node (lf 783718705347707014) (lf 98964972421172) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430036163) (lf 8855274919476792344620) (lf 14430036163) (lf 14430036163)) (node (lf 123709958062288) (lf 1135032465456136288) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1138699) (lf 3457325) (lf 7674593220167616217120) (lf 1138699)) (node (lf 8707655931444491223180) (lf 123154362794068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027415751) (lf 1144052855495180334) (lf 14027415751) (lf 14027415751)) (node (lf 136904835915945) (lf 1022407285433204758) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013707411) (lf 3178841) (lf 11811651632) (lf 12013707411)) (node (lf 12550824099) (lf 139654889193479) (lf 12550824099) (lf 12550824099)) (node (lf 51132995625029) (lf 1035945568885194806) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449927727) (lf 1022439172344627238) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868947) (lf 3539327) (lf 14496268376) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 123158993305676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930377) (lf 1135032464113958988) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114357) (lf 15235481688) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335435) (lf 3211529) (lf 96766955749396) (lf 1335435)) (node (lf 11342766245) (lf 1144013270325116980) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 8043744281021662281772) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 1144052860461236344) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3424567) (lf 122056528871456) (lf 1155085)) (node (lf 105015240155303) (lf 139646903238740) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159822) (lf 8412634130898297126964) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893003) (lf 1022408385213284378) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 3440993) (lf 882806688208945208) (lf 12147925139)) (node (lf 101716973740197) (lf 102266258800686) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 9150503897146556252218) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 15235153968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 158336117121040) (lf 14630469637) (lf 158336117121040) (lf 158336117121040)) (node (lf 69823216672815) (lf 123159664394326) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825607806998102042) (lf 1026940568519524436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130791) (lf 82472767504396) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3178773) (lf 84672461881366) (lf 188423)) (node (lf 3959775243) (lf 1026922978548154426) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 1135032461966475308) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 16845471756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3244349) (lf 936838887815741476) (lf 1187857)) (node (lf 1450033) (lf 138553498271749) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 9371909858729212428340) (lf 16174948557) (lf 16174948557)) (node (lf 2056431) (lf 1022431475360464928) (lf 2056431) (lf 2056431))) (node (node (lf 2214797335) (lf 3309929) (lf 13153894460) (lf 2214797335)) (node (lf 65425170178103) (lf 123157382692916) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976631447) (lf 8412724206189379584058) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085497268139327664) (lf 124808529051708) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476967587) (lf 783720902088310828) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 16913268832) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 1117024657037197396) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775325369) (lf 972854491232043020) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 79791760605869320014184452) (lf 3178785) (lf 10067083286) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1026932874287022156) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 8043699246124900122670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 57731273498697) (lf 1022399588717477908) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3457357) (lf 104464745218086) (lf 11879456909)) (node (lf 132503030849681) (lf 1080990363466727526) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1135033562014990388) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 1022431475628900388) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 3539315) (lf 8560181070686570725444) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 2064438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287332425) (lf 138552155996236) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056419) (lf 1022435875957178438) (lf 2056419) (lf 2056419))) (node (node (lf 125906229469349) (lf 138550008930348) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 17047715966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051105) (lf 8855446081551400173658) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089211) (lf 90169483231246) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548875) (lf 1148555359906676926) (lf 84672327663636) (lf 548875)) (node (lf 1035923583015338118) (lf 98961684070407) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 1013431976446263456) (lf 1135039062526001248) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033287691) (lf 3440943) (lf 101165807632416) (lf 5033287691)) (node (lf 1433647) (lf 125353386082388) (lf 1433647) (lf 1433647)) (node (lf 16040730823) (lf 1035926877187260468) (lf 16040730823) (lf 16040730823)) (node (lf 136904835899593) (lf 124804636573718) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 3342681) (lf 114361021104176) (lf 14161207443)) (node (lf 31339638579237) (lf 11543167020) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 1144034160575987766) (lf 51133264076821) (lf 51133264076821)) (node (lf 1974511) (lf 15235072038) (lf 1974511) (lf 1974511))) (node (node (lf 10805797005) (lf 11678048302) (lf 15570108508) (lf 10805797005)) (node (lf 1126004372998078618) (lf 16913104972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454570648) (lf 1135033563625603148) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023543) (lf 1859676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3326217) (lf 7969822183543728963604) (lf 1597603)) (node (lf 11879653541) (lf 123154362794038) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1135024765384966188) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076771388835266596) (lf 1022399588180606988) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797121270329483268) (lf 3211577) (lf 7969786163542802956324) (lf 9887797121270329483268)) (node (lf 131404458762415) (lf 1026938371845161046) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418185) (lf 9371864822732938641460) (lf 62127843418185) (lf 62127843418185)) (node (lf 909387) (lf 1022431474957811738) (lf 909387) (lf 909387))) (node (node (lf 47832447000599) (lf 3375461) (lf 972878680756518968) (lf 47832447000599)) (node (lf 134702591025317) (lf 123156980039726) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1026922976333430842) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 1022421581366280248) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 15100813465) (lf 15301927012) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866543) (lf 16913186902) (lf 140200551866543) (lf 140200551866543)) (node (lf 1126021967331868826) (lf 1035951066443415636) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577781975) (lf 6789140486433576091660) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3293461) (lf 90170020102166) (lf 1237127)) (node (lf 11611234443) (lf 1116994971095728186) (lf 11611234443) (lf 11611234443)) (node (lf 1794251) (lf 1135039059036340268) (lf 1794251) (lf 1794251)) (node (lf 131407277777063) (lf 1022407284896333838) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957263) (lf 3490115) (lf 104464611000356) (lf 5435957263)) (node (lf 62125695688745) (lf 1035953267681312868) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175079633) (lf 9371927873127721943092) (lf 16175079633) (lf 16175079633)) (node (lf 1859755) (lf 1022439171941974048) (lf 1859755) (lf 1859755))) (node (node (lf 3825410069) (lf 3457387) (lf 753724) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 136351522422836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 8855464078357723643962) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 811068) (lf 811091) (lf 811091))) (node (node (lf 8338730055520019054755) (lf 918828890909671468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 136354743648356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321435) (lf 139654889193556) (lf 15101321435) (lf 15101321435)) (node (lf 136904835801273) (lf 8560172032700990390284) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646727) (lf 3326241) (lf 90170288537626) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1117004866834595916) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 138550142730286) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 1022413882368851988) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 3260753) (lf 936839988132839462) (lf 14027202705)) (node (lf 16174686377) (lf 138553901244518) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 9372026952319524274228) (lf 6107619411) (lf 6107619411)) (node (lf 16980484325) (lf 1044959919126413348) (lf 16980484325) (lf 16980484325))) (node (node (lf 1269787) (lf 3424633) (lf 118760409858116) (lf 1269787)) (node (lf 16711622837) (lf 117660227125306) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 8855401037858544992332) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859763) (lf 15235334214) (lf 1859763) (lf 1859763))) (node (node (lf 8412526037914533249156) (lf 95666437537838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 6862999537914772619308) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555800657) (lf 8855464095949909688410) (lf 53332555800657) (lf 53332555800657)) (node (lf 16980590836) (lf 101164599672846) (lf 16980590836) (lf 16980590836))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 738671706776043540) (lf 1138821)) (node (lf 3825541159) (lf 1026919680013271092) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 963864884029325356) (lf 7047028807) (lf 7047028807)) (node (lf 843875) (lf 9371981942711529554020) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3244337) (lf 10737909792) (lf 10403029131)) (node (lf 26941189316623) (lf 136347495596037) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040730767) (lf 7896044232040197341236) (lf 16040730767) (lf 16040730767)) (node (lf 9150666052579048063176) (lf 1022435872735952918) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3473755) (lf 127555160834096) (lf 1220629)) (node (lf 33538930286629) (lf 123156845821996) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 1144039658134208566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 1022431476434206768) (lf 16040911023) (lf 16040911023))) (node (node (lf 10738679956) (lf 12483338298) (lf 10738679956) (lf 10738679956)) (node (lf 33539064504365) (lf 15033172052) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 9372026965513663807564) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 15571116136) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 303109) (lf 3260685) (lf 936830091722719252) (lf 303109)) (node (lf 15637815465) (lf 131950321729590) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 9150566939844758159404) (lf 15638143177) (lf 15638143177)) (node (lf 134705543946405) (lf 1022413881831981068) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13758734477) (lf 3359035) (lf 7010591500505180471332) (lf 13758734477)) (node (lf 105015105872015) (lf 1117010364258517078) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 1035926877187506228) (lf 62128917192777) (lf 62128917192777)) (node (lf 614443) (lf 1022407286104293408) (lf 614443) (lf 614443))) (node (node (lf 10256777044238889312262) (lf 3506533) (lf 127555697705016) (lf 10256777044238889312262)) (node (lf 1098979476296319140) (lf 16912859182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441748167) (lf 8412679170193105797178) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057856689) (lf 124806918537272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 15100813465) (lf 16644087928) (lf 15100813465) (lf 15100813465)) (node (lf 12819243169) (lf 131956025983066) (lf 12819243169) (lf 12819243169)) (node (lf 53332555817045) (lf 1035953265466703956) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077785) (lf 91268860657676) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 204807) (lf 3227927) (lf 10066821142) (lf 204807)) (node (lf 12550758563) (lf 138550948454458) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1144052855360962604) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 124804099702798) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 3342661) (lf 936838888621211684) (lf 3288604689)) (node (lf 97318524526761) (lf 1117018060839911524) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579145) (lf 9371954894725486215220) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224444023323630321834) (lf 15235022880) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5973155865) (lf 3441009) (lf 108864402407486) (lf 5973155865)) (node (lf 31339772813353) (lf 13690830902) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1135043458022441018) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 1044959920871243838) (lf 2056437) (lf 2056437))) (node (node (lf 88253503491431971867082756) (lf 1026915281966759980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 9371954913417183887446) (lf 14967070935) (lf 14967070935)) (node (lf 9187586568371679461560) (lf 9395994636) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646725) (lf 3227941) (lf 10335256602) (lf 1646725)) (node (lf 97318390292621) (lf 1144026463994478597) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1135026964542472238) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751456828358694338600) (lf 1022431474555158548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422724115) (lf 3391829) (lf 11140825126) (lf 3422724115)) (node (lf 3691421747) (lf 1144046255673950320) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1080966172666970166) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1022418281623388198) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064574753816586) (lf 3219847) (lf 8560226107782356140102) (lf 1270064574753816586)) (node (lf 16711622809) (lf 126456320278586) (lf 16711622809) (lf 16711622809)) (node (lf 103972048106303450790821912) (lf 8855419052257054507084) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131109) (lf 1022439175163199568) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628540153895) (lf 95666572001326) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026932878649892996) (lf 1135006073687015468) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600517712) (lf 8855473103149164445786) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 69826975096895) (lf 107761669537806) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7969732111551181389844) (lf 1204359)) (node (lf 7046766629) (lf 1116991672560844852) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 1080958476085788716) (lf 5973352521) (lf 5973352521)) (node (lf 1892579) (lf 9372063007504822370404) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3424565) (lf 108862389141536) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 16912121861) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845455) (lf 8855274923874838855732) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579047833768) (lf 1044959918186889238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10182981044251920580612) (lf 3244383) (lf 12348522552) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 16912842796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 139654889193526) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 1022439173015715888) (lf 1974385) (lf 1974385))) (node (node (lf 1318945) (lf 1089620) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 16643981396) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 1035945568885194836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986798679) (lf 78074720927756) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3211535) (lf 104463537258516) (lf 1351813)) (node (lf 3959791659) (lf 16912539702) (lf 3959791659) (lf 3959791659)) (node (lf 5167996939) (lf 8855446056262632734764) (lf 5167996939) (lf 5167996939)) (node (lf 9003056068993060733092) (lf 124803965747212) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961448974183116652550) (lf 3506491) (lf 8560118002699601379364) (lf 9961448974183116652550)) (node (lf 8781442908838841073806) (lf 138553095938138) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078722576) (lf 8043744285419708792884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056429) (lf 124805307662368) (lf 2056429) (lf 2056429))) (node (node (lf 117657945956486) (lf 3424615) (lf 1044939574134423612) (lf 117657945956486)) (node (lf 1098979476296204436) (lf 112162266251316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881943) (lf 8412697184591615311930) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587504) (lf 12348842040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2885984291) (lf 2064391) (lf 2885984291) (lf 2885984291)) (node (lf 12752126112) (lf 125359358771296) (lf 12752126112) (lf 12752126112)) (node (lf 1826911) (lf 1144039658134208596) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 96766418878476) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 335889) (lf 3162395) (lf 891795195766030358) (lf 335889)) (node (lf 26941055131661) (lf 1008918475777507404) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1008901980485500974) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 124804099964942) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715087) (lf 3260743) (lf 101166210285606) (lf 10805715087)) (node (lf 11879702697) (lf 138553767010404) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353737) (lf 1135032462503346228) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 124805576097828) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563877015) (lf 3391859) (lf 122058542137406) (lf 14563877015)) (node (lf 66524279136281) (lf 15033172022) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 1026932871938080844) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 124807723843652) (lf 2056439) (lf 2056439))) (node (node (lf 99517413499043) (lf 1116987273641295877) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 16913399920) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144037465621479638) (lf 1135033564296691798) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1040507) (lf 82472901722126) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384601) (lf 3227943) (lf 122056126218266) (lf 1384601)) (node (lf 130304007577741) (lf 117656804573268) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 9371972905825460846638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608659657) (lf 1044959918052671508) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3422773267) (lf 3359063) (lf 7231952435987167510576) (lf 3422773267)) (node (lf 3959840787) (lf 1144050653720461432) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1080976068271767606) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 1022431475763118118) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111123) (lf 3408255) (lf 118761215164496) (lf 14698111123)) (node (lf 34638576115739) (lf 139650460008506) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 9371954907919625748556) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852564533) (lf 124809066020952) (lf 7852564533) (lf 7852564533))) (node (node (lf 88859811084653856798556166) (lf 1116988374160179246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1144008871808253996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 9372063002007264231514) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902398014) (lf 118756785979406) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548871) (lf 1148555360443678942) (lf 6789077440436839301140) (lf 548871)) (node (lf 8486285992611741450374) (lf 837768495663366196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777987) (lf 9150422824656682041388) (lf 15503777987) (lf 15503777987)) (node (lf 1013431976446263456) (lf 9371972933313251541088) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1006739467) (lf 3522861) (lf 7969741125347505913888) (lf 1006739467)) (node (lf 1062946280693907596) (lf 125351037140997) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989003) (lf 918833285130797108) (lf 14966989003) (lf 14966989003)) (node (lf 136905372803301) (lf 1022408384944848918) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161191059) (lf 3211609) (lf 104465416306736) (lf 14161191059)) (node (lf 12550824083) (lf 139654889267326) (lf 12550824083) (lf 12550824083)) (node (lf 51132995624981) (lf 1117010363385823286) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523735087) (lf 1130525563401519142) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073868939) (lf 9060139013) (lf 122060286967896) (lf 120409073868939)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 9371972922318135263308) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980549861) (lf 124809468690524) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 3227913) (lf 7010591491709087449108) (lf 1597579)) (node (lf 11879653543) (lf 1144013270459334708) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 8412679162496524402732) (lf 14564270279) (lf 14564270279)) (node (lf 64328208785445) (lf 127558583541864) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887652990688889487364) (lf 3473719) (lf 127554087092256) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 139647037456468) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065127054) (lf 8855355988668131672116) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 892971) (lf 1022413882771505178) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 3473761) (lf 107764488110136) (lf 12147957909)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 9371864826031473524794) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 11812167728) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1297089471455625232) (lf 14630469639) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 125358687682646) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1080983764853276756) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130775) (lf 84671790792716) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3195157) (lf 6789122477532624715798) (lf 319495)) (node (lf 11745468587) (lf 1026922978682372154) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 9371972904725949218860) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 1022398488803180558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3277117) (lf 972867685371576356) (lf 1140973581)) (node (lf 26941189365801) (lf 138553498574944) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027432081) (lf 8412697181293080428596) (lf 14027432081) (lf 14027432081)) (node (lf 1958091) (lf 1022435873407041568) (lf 1958091) (lf 1958091))) (node (node (lf 3825410071) (lf 3359083) (lf 13288128572) (lf 3825410071)) (node (lf 31339772698647) (lf 125356405981236) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 8855446063959214129210) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 124809065988156) (lf 958547) (lf 958547))) (node (node (lf 12013838499) (lf 810742499852582956) (lf 12013838499) (lf 12013838499)) (node (lf 5570601027) (lf 139653010145376) (lf 5570601027) (lf 5570601027)) (node (lf 1576312652513886294) (lf 138554572144724) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 136905641238745) (lf 1044912086343712780) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1187975) (lf 3211553) (lf 122055857782806) (lf 1187975)) (node (lf 33538393350157) (lf 1035940073541779532) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1135019267960963118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642343) (lf 1022405086275698708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 3490125) (lf 107763280150566) (lf 14026940557)) (node (lf 11879686313) (lf 1117019160351539302) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 9371981916323250487348) (lf 6107603027) (lf 6107603027)) (node (lf 16980517101) (lf 1022435873675477028) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 3252619) (lf 936856480807256132) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 17046683702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1144026463994544204) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056403) (lf 124807858061382) (lf 2056403) (lf 2056403))) (node (node (lf 125906229502117) (lf 1144008872278605868) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904068) (lf 6641611587432091074604) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 1135030266030194778) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056411) (lf 7969741115451901263886) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 6789122476433113088020) (lf 286739)) (node (lf 1384489) (lf 98965106884660) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9150503889449974857772) (lf 4899528773) (lf 4899528773)) (node (lf 123709555343520) (lf 9372026976508780085344) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 2885902347) (lf 3457327) (lf 855771894291857440) (lf 2885902347)) (node (lf 34637904994347) (lf 126450682986501) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027382927) (lf 138550545137716) (lf 14027382927) (lf 14027382927)) (node (lf 136904835899561) (lf 1022425977131155478) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12013756563) (lf 3359067) (lf 118759067680816) (lf 12013756563)) (node (lf 31339638579221) (lf 102266124582956) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 138553498271798) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 16845684774) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094669) (lf 12080685108) (lf 127558247841886) (lf 10403094669)) (node (lf 1126004372998013082) (lf 139651667968076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117012018962432152) (lf 9371981929517390020684) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523817079) (lf 2056284) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 828743701471100948) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 125353251864630) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 9371909854331165917228) (lf 15638012101) (lf 15638012101)) (node (lf 130307766132933) (lf 1022401787203895308) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13758472331) (lf 3227961) (lf 8560081973902582349860) (lf 13758472331)) (node (lf 131403519221903) (lf 1035945570965700694) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192781) (lf 981883680853753908) (lf 62128917192781) (lf 62128917192781)) (node (lf 909355) (lf 124804905271322) (lf 909355) (lf 909355))) (node (node (lf 10256632912558071889926) (lf 3391845) (lf 118759604551736) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 125356003328046) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1080966172667183162) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192074417) (lf 1022425979412856888) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (node (lf 139650796044462) (lf 139652339056726) (lf 139650796044462) (lf 139650796044462)) (node (lf 1126021967331803290) (lf 1080987063388209236) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1144050661371723990) (lf 738667308729532428) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1368199) (lf 3326229) (lf 91269531746326) (lf 1368199)) (node (lf 11745452195) (lf 138550947823621) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 9372026947921477763116) (lf 1663115) (lf 1663115)) (node (lf 128108608413863) (lf 1022408384407977998) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3195205) (lf 882795693092667428) (lf 2214731789)) (node (lf 62125695688721) (lf 1080989263820882020) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206673) (lf 8412724202890844700724) (lf 15101206673) (lf 15101206673)) (node (lf 2056395) (lf 1130525562998865952) (lf 2056395) (lf 2056395))) (node (node (lf 5972893717) (lf 3285391) (lf 14898937916) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 16912908340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 9150611983537613340730) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 1007676) (lf 811059) (lf 811059))) (node (node (lf 1351717) (lf 94566926155820) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 16913301604) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 8412697199984778100822) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 107761535320076) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187973) (lf 3359011) (lf 91269800181786) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 138552155930629) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1144009971320127534) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738601) (lf 1022418280415428628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1204243) (lf 3342673) (lf 114360350015526) (lf 1204243)) (node (lf 16174686353) (lf 138554572316784) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 1144052855897833524) (lf 6107586627) (lf 6107586627)) (node (lf 15906676941) (lf 15235055652) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738707987) (lf 3449251) (lf 13154091076) (lf 50031738707987)) (node (lf 136901614280873) (lf 119859250413626) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769417) (lf 1135024767532449868) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 16845946950) (lf 1728691) (lf 1728691))) (node (node (lf 8412526040113757855876) (lf 837765197128482862) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 810742496564248620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555800609) (lf 9150612001129799385178) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980590828) (lf 78071500079118) (lf 16980590828) (lf 16980590828))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 7010501419716539875348) (lf 1204357)) (node (lf 7046766631) (lf 1026919677798285319) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1008900880974118956) (lf 5436416069) (lf 5436416069)) (node (lf 811075) (lf 1135039062794436708) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3260721) (lf 104464342564896) (lf 11476770955)) (node (lf 34637770711055) (lf 136348368306260) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 8043618184630142189620) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052579048063144) (lf 124804636835862) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 46732801122323) (lf 3490139) (lf 855785088431390776) (lf 46732801122323)) (node (lf 33538930286613) (lf 125355869110316) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 1117019159478976566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089199) (lf 1022435874480783408) (lf 2089199) (lf 2089199))) (node (node (lf 10738679948) (lf 12483354682) (lf 10738679948) (lf 10738679948)) (node (lf 1423171021246464044) (lf 15301640276) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 52233044189211) (lf 9372062994310682837068) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800679) (lf 16846225512) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3293453) (lf 1044916484390223892) (lf 565253)) (node (lf 15637881001) (lf 131950455947318) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1135026964408254508) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 828739303894351884) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046280383705464964) (lf 3391803) (lf 7231952429390097743908) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 138552827502678) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192721) (lf 1080962874132299828) (lf 62128917192721) (lf 62128917192721)) (node (lf 109412288176133264657432618) (lf 1022408385615937568) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 118207768879251) (lf 3539301) (lf 882809985133166652) (lf 118207768879251)) (node (lf 1098979476296319124) (lf 139649654702126) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748119) (lf 9150548933142830039098) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 1022439173552586808) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15100813457) (lf 16644104312) (lf 15100813457) (lf 15100813457)) (node (lf 12416589985) (lf 136354072559706) (lf 12416589985) (lf 12416589985)) (node (lf 53332555817037) (lf 1080989262411497556) (lf 53332555817037) (lf 53332555817037)) (node (lf 66527500640313) (lf 6789194529629104635916) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335879) (lf 3277079) (lf 7969849206241004863510) (lf 335879)) (node (lf 12550758539) (lf 112159112200268) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 8412526041208705155118) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266394278) (lf 1022425976594284558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 3162439) (lf 114360215797796) (lf 5436088337)) (node (lf 11879702701) (lf 1117018059967332359) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353741) (lf 8486529193584326639668) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 16845635616) (lf 1941613) (lf 1941613))) (node (node (lf 10268893333) (lf 3457393) (lf 114361960628286) (lf 10268893333)) (node (lf 31339772813337) (lf 688182) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1144052856300486714) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 12751495230) (lf 2007267) (lf 2007267))) (node (node (lf 88255274378863047984037892) (lf 1080958476085460997) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 16913317990) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 8486529212276024311894) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531562716496056) (lf 122055186694156) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1253521) (lf 3260709) (lf 104463939911706) (lf 1253521)) (node (lf 95119232770189) (lf 1144026464464650316) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 1135030263077404718) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205353373736) (lf 1022435872601735188) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5570207763) (lf 3424597) (lf 122056931524646) (lf 5570207763)) (node (lf 3959857203) (lf 1144046255808168048) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 138550947823670) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270064576834265106) (lf 3416479) (lf 114362497499206) (lf 1270064576834265106)) (node (lf 1116994424494424216) (lf 131953878499386) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 9150566957436944203852) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131093) (lf 1044959922079203408) (lf 8121131093) (lf 8121131093))) (node (node (lf 30239724199971) (lf 1026916381478387758) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 1135033564565127258) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 69826438225983) (lf 108861181181966) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8560027921910960783380) (lf 1335431)) (node (lf 3825606697) (lf 1116991671687872519) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1116987273641623596) (lf 7047094345) (lf 7047094345)) (node (lf 1859779) (lf 1135039062928654438) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3473717) (lf 114359947362336) (lf 13624270987)) (node (lf 97318524510375) (lf 16912523348) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159878) (lf 918833285667848244) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9150666052578913616040) (lf 15234940950) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 83418980840614172431630340) (lf 3277151) (lf 7969849224932702535736) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 139649520484396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106587159) (lf 8043699252721969889338) (lf 48934106587159) (lf 48934106587159)) (node (lf 62129856913489) (lf 1130525564072607792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 158331889188880) (lf 688135) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148527) (lf 2064468) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608357357961242) (lf 1117010363385823316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 6493920523659648335884) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3244303) (lf 107762072190996) (lf 1613957)) (node (lf 3959808043) (lf 139646903238710) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 1135030262943186988) (lf 6107521091) (lf 6107521091)) (node (lf 9003074083391570215076) (lf 1022439170599796748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1215997189231337478) (lf 3522875) (lf 101166076067876) (lf 1215997189231337478)) (node (lf 8781505959783715651726) (lf 1144034161180262490) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461164236816) (lf 8412679166894570913844) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941707) (lf 1022421579755667488) (lf 1941707) (lf 1941707))) (node (node (lf 117657878806662) (lf 3457383) (lf 12751192124) (lf 117657878806662)) (node (lf 34638441930803) (lf 12080283700) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804250415303) (lf 8855419042361449857082) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 15235219512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3422855203) (lf 2064519) (lf 3422855203) (lf 3422855203)) (node (lf 104465954111648) (lf 126458870415456) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332690034775) (lf 1080990361923141716) (lf 53332690034775) (lf 53332690034775)) (node (lf 113643491687329514818043960) (lf 7231952416195958210572) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 598033) (lf 3195163) (lf 108861718052886) (lf 598033)) (node (lf 33538124898341) (lf 1026932871938015237) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132727140365) (lf 138550142484526) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 1044959917650018318) (lf 1908841) (lf 1908841))) (node (node (lf 11879456911) (lf 3293511) (lf 855775192826740774) (lf 11879456911)) (node (lf 132503030849705) (lf 138553767026788) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353681) (lf 9371972909123995729972) (lf 132506252353681) (lf 132506252353681)) (node (lf 7315693645) (lf 137999715631140) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780629) (lf 3424627) (lf 127556100358206) (lf 10805780629)) (node (lf 66524279119913) (lf 15301640246) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1035940071327039564) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 15235317828) (lf 2023651) (lf 2023651))) (node (node (lf 125905692565667) (lf 1116987274514333740) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 1135039061854912598) (lf 1843297) (lf 1843297)) (node (lf 1007707) (lf 84671925010446) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646745) (lf 3309863) (lf 127553684439066) (lf 1646745)) (node (lf 130303739076749) (lf 119852807913477) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 8855473078959908634670) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905372803303) (lf 15234924564) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5570256915) (lf 3408215) (lf 101166881374256) (lf 5570256915)) (node (lf 12550840499) (lf 1144050653250650119) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 1117004865827602486) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523751535) (lf 972868785621631014) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627467) (lf 3441023) (lf 13959397456) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 13690896460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509721) (lf 8486529206778466173004) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852433461) (lf 1022439175700070488) (lf 7852433461) (lf 7852433461))) (node (node (lf 88859811120682653817520134) (lf 138550143131694) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 7527109346167288709164) (lf 14430052551) (lf 14430052551)) (node (lf 123710025179297) (lf 1144052858447970394) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544365527102) (lf 9530212366) (lf 14093884496544365527102) (lf 14093884496544365527102)))))))
set_option maxRecDepth 524288 in
private def p36486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x343e3b2867f259e4b2470592d10b06374c2e287970e061fa46a482c50fb60bac1718c3f18ee08f41d1922d03f2343a968cac925654b263b285c10d8a1b3c39c8ef7258f4b3c7c987e70fca17742c192b29f2f059c7b7c0e90105317e1d083a318bd3bde025805109451d9652392cf0eca1d7436287550e7a1cec3e892c7046603b47b7808323ee014432b8ef715d93dbe01e803f1f2e3bc43128f609def3e5c78786451edd3a060fc8ef6948f4b3c3b2875d0d8a1d549648a470d0e1cf439d86370fa218e411980ed007e020c00f823306da0bac0f44a47a59e1b145238e8104661a4c39e52cf8eba1b143aa86910e764b2e21887ce9d034b2474092c90d8a1d0456e8adf257f13440414f4181d6020a523d2c90eba1d543e886930d22291a740cadd15be4aca66ec19d0781291e7a08f51148e33741ca8317188a4b2c7404a478d8a1fa45238a45257e4b3c0414cdd8ed21b143aa8cdd066e00ec56f808325664b3e3a080eb07814b360d783c0a5971b4417583c103220a1a964c7690eba1d5496386871ea20dd43e98f4102c60cdc740831719b94b1e3ae87550f9e4b160b487d0a58720c44ba8852a58323cc28a52bf948e291495952bd90e62092414c829023a253c425521380ca484c48552bb904e259c47552b98da21b148fb808300960b0a43ac96710e94ade0708082a56b05a404152b385de0bb404152b184320752957c7e70e2e113440787610b554ab694b85b10daa13f427d824d2557092401752a9860e0c1492a525d8fca1c6492e48bf917e232c48c52a78fca1ea43888808a4ff1f841d08928a48f49fc404490192de24024a3c6b70e4a491c4a352a582d208cc951c0ed01054a8646588bea53f229c49fc959127d489e3f083a1244d4a7620486548fd713b42df859c87171fa43f5875b07154a6e0c1838ea5331e5c38187f8a52f1b2c3b585b0a52b113436a52938e361b52948c6e70fd54a3e26284a2a38b110c23c5193885e020a1c8c7e90d2e0e448c98305060e495a3f6c7e90fda1fbc3ad91c490bb25cc42e528d90d64a2e90980648d2f1fa4369825504ae1a5a944c869115f259c45748b3924222ca943c4ed0a5d4a160d98608a507193c34d52818dd21cea93fc763071549f637f87f8a4f705941bb52798e1e1d0293bc94d0d6d49d63858806a4e71fb43ac85aaa4e31eac403438f8fd209441d3838ea4df092c05a8286a4db25ec48747ff8fba1ffa935c70d0e7547f638691fc92531e6c3fe481d903a24a290ac065242a0d9a934c109027d163637f879b0ff116262c4807f0b19155e3f483908aa3155c3b085508ff71c1c3ee879b074a1fea933c7e9071d499638686d4a4c7113c225802ea4c31f743cb87030ff5192e30a864aa4bf187438984090f5a1972922c443248949761d68808a4b708ac1128638a4b318743108206904320844a386b6922f207448b491192ee244292bc45308a200ba92ac449088a00ba929c7f91037206c48852518dea0a0a927d23312fd493630f8621005d23964ac88e4a4971bcc3f75249a32a2542444c6dd24621c9c444924792f62542922c6f723f9490e27385b90b39490637f923f8fba1fea91ec6f1050548ee12882bea47302e425152378c361bc48fe489185961ca240fc81f112148d6446923392de24f2918c23b05960a62917c6c90d8a0e2a8ccd1990d6d48b6400921fa43e0a62915c6b7122a25644a65229816a0a22913c2fb06fd489611f82fb0709488e272852c8ff31f743fc5221921e25ec471488f92b2223a90fc88f12b2260290ec2050e2a082290dc1010251486602782050e2a478290bc36500ca48564589213929e20a2326c04f0c9a0aa4103433d807a08940e181ec86670ccc3ad833ca423013c11382a50409483e0a580f30236068c906c847241725d4433417989ea16b20bbc179001205da904c0cf033d041608381050ee1481e17f838aa40b1d8c3b7854e8a7714cc29d8770a40704442d384fea40300ec0b08082a3df193c21491eea3ff070c0f551fd8fd2092c36a51fb8e2647e622186d4a3df013c8f751f7809e08a404151f5843e0d828f9c00b0002086c0ea51f1888e1b528f7c209005a102a8f6c0510852020a8f5c3b1211547a60c5833aa3cf064419d51e587660edc883487392ea21ca8f0c22523c1478e005800103aa1b840ec51e1809e070c10451df854a477602782270415235e4b988d6a3b71f943d191d889a7134c04151d98e320eac40451d78fc61bb43c387eaa3ab0dcc1ba8082a3a710cc04151d192be25bc45c51a98fce17348d451cf80ee162a8e6c71b095122d64bd88b4a3971f7417d879b070a46943fd51c9a36217d240dc81b12f93f0e89b8fc308ba44e28e3c7e904960e3a8d1c6130efa1b848d151c58d820e2a8e1c2ff0675470637a91bca37f15742fa51bd8fc61faa8ddc61b0c6d46e642a8967107d46de3f384470b611fc63f186f3088e1fc43ac85b0a36b0db419b51b3885a1f3a8d8d195124546be3c091ad8fc61fb20f1c1ab03c6020a8d5c7e709ea17548d4c44d0b55469e3f384f50baa11342d951a592fa22de4bb88b6a347074c31651a18fd20e2a8cfc567233b0d643de519b8fba1c1c11d87fb0d6e25f48ccc9771291465e1e784230f060fc28cac97b12f1464e2d8876f072146462dd85128d2f16c427d84fd005d1a5634a80810d2d) (ReplayFast.packedGroup 6 0x82a0f5c03d03d516be3f385ae8b5b1f9c2d643938fd20e4a2d9c7e70b6516ae3f385aa8b631f9c2d841cd8c4207321ecc61f07b1197630e865c8277013409d413f809a04fa09ec04d0279030e02580c2816f00e405b4129807604a209cc04d027118e630d86388c7b186c31e465b8c3a196a32cc61d0cb1195e30e86568cab187432a41e9807a07a20f7c03d03dd07b601e81ec87df00fc1f743ed807e0fb21f9c03f07e50fc601f83f087eb00fc1fa438d8fd20e3231dc61b0c7518fe30d863e8fdf1f8c3f75309807a4c223b2c6e50ec94a5e3f39296a4b3013c92c5197807e465a99ac26704c63eca408c8110025027e061809d013e1b52999c56320c54cc688a910f0f6e43fa997c40b0c3e0f543b8532d8d9a095c12a8771265713dc27c802ea65342548a485f32295379e0a780371bcd4c9e0cd8195012a02da992c7030c914c8e12380e101ce0af48f08284a6431d5c3af87cea63f012c02782bca63b1e0c34387cea6371b840e9826aa6332f142e08bb8a53b1e9c386861d0cfe4a728d9c0510aa118de3c191b30c6d4c5e3d385530eb21f4a3ecc7070e0632023ebc7d70ea61f6298acf1f0c1d4c4e27c930ea623109c21683d89e3f161478f530f8b061552986c70d08861292985c5830aa14c26035801f03d94c1e38684c50e814c168ca892ca6071854382879f03f21922980c2eb05154bfe0a69216a5fb1d6429b87d2a5f7184c496889b0c560c7432f83530fa14bc630e92f0a5f31e8c91c525d8f46497297bc89f110b256444252f5a19640e418c911ca5e71c3426684a6a5e319fc3d28a46a5df0b1414c52ed8e1a13343a052eb8cfe1c2439e5137a27a189489b52e98b8a1fe2973c03b0072066a6f3c50f1bcd4b9629a8770a5c71f8411f839f06fd4b8601d803d25b14b7e01d803d238524ce4998959113d4b76498896f11054b6e51092d986da0cca96bc6c90e814b5644788ba92bf25bc271895ea3a347443a852cf8ba2183295fc2111e11280e0328a03015948e63858808a4431c34266873a958f1c3439e4a478e12195a487c90f12f6248c2fa494da442118a49ec7a70afa1f3a3edc70f05c61cf23b2c61b0f061a1c31b475d8eba00e401e8765148e1b4449e8739050a131433f86130fce1f943ed87e914e21b7c55d8b0314a22bac4f1843b047a1c0c35b894d12b22454266843b158e17049218a9e92932564499493d8eba00e401f87650cfe197c52387e70fca1f6c36786c50fd21d0423e82c50c262aec5818a5115d629c43cb870305d60b8c36f843b13c627fc11e83a30d6e252c4a4896f12ee24f444592bd05360fdc91c483b808625cc41d80baa57b1c0c323482792ce209c032486d91de0684464886ca57712f4905d2bb00c93e4e03292bd03a93e3e0ad80829edf3e5c78387d29e732414428c97310a13c7e2c380829e0f05947b7495d92ee25743a84edf9d420d1c78748299052019274dc1a11a1f343c42a4de7944604746bdc907108f25d44234a23883215e2501d2c71049279643481a891d303c4098475d8eca19fc349865f148e4b3c36288e90e8227943ae497992f2280c6bd85b91b61280e2da85b71ac925e66f38d790b7636a23aec75d0eaa1f4c36286d10fb61f943f38a2314063b7c36789791d360af495f82089d9f057409c4e9b851a1d743aa87d31d021f9c3f2871d0f62038415a80830282160c0b3815d0bba3e3c79c8f1f1d363b3c783821f01aa0d1c1698365115e22524bcc75d0eaa1f4c36286d10fb61f943f38a2314063a044bc92d501c2020c2c181671f263e3e9058ed70bca3e3a905c7e70fca38446f385c51ba53e4e2498f9298ef067c418d20b106125e6740855b190a31d463b8c810b821c0c3cb880112f225ec4798c6d0b6a1dec273851307be131463352d58eba1d543e986c50da21f6c3f287e71446280c1058f0f1cc60a5479452bf805a3a0426880830b06177420584a89d03161c51ec4df0105280e309804b009e2af45838aed057a13343818797140628f456481f90b823a043244edf8eba1d543e98f5914470e745118edf0106059c1df4edf873a03ac1df4a238fca1fa45838a55074228f24f2c7650d8a23a43a08693148e188c96786d106da0dd44f28a2323aa007c0f6828294471b143a086d101ce0a1a4f2c62303de4afc3f48a5513ca288c1ca81d31dbd4b4e4bf88a592de2292968c77d259325bc4afc95f0ea124264b38908a57321947bdc97310753d860d089091a1f259c43448e98eca4b3c3ae875511d21f4c1ba8d0e9bff1e5c38185551bfe154a740d24f100137fe2de83f71002493c3234d0f8d261d743aa87d30e721b3c3628d0f05ca4ae48f682ab0945343e33f875d0eaa1f4c68787e907624acc8ee8a5515da280c51e83a31d01343e3f28b0706ea4aca474c7650d261ce447492cf0fca2c1c6878e111bfe1f9c17780830b0617726ffc7e50fce37fc36786c51f2616fc6f1849f094a160c06f91ec9a1f4b3c3b286930fca23a458387390b0e020c6e680e50fca1f9c6ff86cf08fe3e3c2dc8d9891d31d9439c8693148e188c96786cf0e3a343c2ef858711d21b3c3628ef691d3020c06280e501be11fc1fa8f8f1ef639147318f610062117c0438417097e02a447492c792ea20c2687c7650e721a4c96787e70d9e1b146878de7157a4b1c2de85c31ba212942c180df0105)) (q (ReplayFast.packedGroup 6 0x1e2c8dd538f8f064e3a9fac6b10b394fce3d1880aa7e3024c01753b58e324ed29f7c7a50cb94e1e3c1938698ff1c1c63f53ed8f4a4f9a9eac3a727a94fae3d393e6a7d31e8c9f3c78506da1f4a9f2c15702714f8e0f38638a7c3493c98153df8f3e07e4981929fa53e0d329eec6150f3e4b229edc2ff07194f6632f865689e713cc40b53d7847620829eac251240d4f4e1ac891b0f794f4605a86f7048e0b5c14353cf918a212408d53cd827e49a4085838ca797035c946d28d033d4f26040807d0b254f1e38b8808a36b1e148da53c58da60a1a9e1c2fb07014f060ae813ca77f08a410549758d721b044ba522f8ea61d6c9178808a77b1c641288974a77701dc27053b985fe0cda9dbc15902714ed61d5880ea767079c9d8c6f10c7d4ebe03b8592a75b1bbc1f853ab888e4e6a9d4c183236d4e9e12591a0a4170bfc3b844bba41612ea9d2c4470b554e3e3d2938ea747102424f53a187a60fb29cfc7a90e22201a9cec3a726b14e6e37b80b508fd4e663bf92c8a72f0db43e85395a32a167435687f8a7270fdc29653918cbe0fdc32a538f8cf64e1632a865b0d721c5492d938504094e3638a8654a717071c0f4538983060e429c3c7a50cf61f3c3e8855b06e614b41fb86550cb61ae490e9385838618e29c1c6df0aba1dec27285bb27030f7c289846326ff239447c537d886a19529bdc5850d061f3a9bcc22b04094dde488859ca6eb0f849b9c8c900c94dc604f84a28c6f1a3431b536f8366183a1f5c6ef07d646ea9b6c95d12f94dae1a98334a6d3245c437534d8dda4d32958c3df25614d9e04d80c2a6cb04249b1c15b02714d8611b8698a6bf1dd433187baa6bb092c2ab535b842e209a9acc2512341226685390a10f6e4232169c82511320b4a9abc663248f1b7c92352b18b724ac44a2535592fa24444a2535387be45ba8c8c3df0aba13943bd9190a6a304cc9a7c851102d4d363c391baa697130c221849ea6930b8416e80828fd716dc21d87eaa64b16dc992534787561c6440653458c524d0e289934191f624d299fc7ab23b14cf622685aaa4e31c5c938533b8de646f2992c43b0b394c8e38b93138ba6201a987c7ab0bb64892980c22d03dd4bf63c087d0a5f708d434c52bd85d20b9c04152b18a2623dc48952ad821204e293bc7770ace1ee2939c5510a9e13e409c524787be18a2921c23f070948c611a869ca45b1e8c91244a18d8e12828bcd0f30c8a45e2914c3cf0815489638b8806a407157c3dc4945887625128f5c77d25f537fe3ee8dfe940700c450151cb8fce4ab2783c7dd2459027e025809e9d030b64991497b89ba3a02444c2cb111118de30d863692ef1f9c93949758fca491a4b9c3a1239525be30a932492db04dc98949678ec24bf2474c04511d1259630a92bc92c71bac980496184663c1a4adc7a7261d1fae3ef87ea92b300d495849578e0248c24a7c6f72451252e1cf922492531f7449449458fbe490a4a1c533240524e61d991ea8c53184c314411b8066046a323c6150c8d075e01a81d683b300d40ec41d5806a07521f1c03707c50f8601b83e087cb00dc1f240ab806202aa053c031014d02a601880a8815b00c40564133808a04ca098c045026104d60228134825f0114097411f8066047a05ec043017902ee02180ba817f010c05f41fd808e07f20ffc04703fd07ee02381fa824300cc09043e7806e0f9a0edc03503b508060238200823b00cc08e43fb80920fea1fec04907f90fe602483f88ffb1f743fe46498c2a192247ac97711e924be4bb892e905725ec41541c192f60702495c97b127123f64bd88fc914325ec4504013929e004a469c94f11a521de4a78876906b253c41a4897929e225a420c94f108123b64a788ec91bb253c46e481592ce205246dc967128523464b388d090fb259c43e485592ce2152424c9671091232e4b388da9153232c45448879196221a1e6c92b079923ee49588fa91cf24ac473493192b249da490c95912ad246e4b7896c913b25bc44e48f792de23da46ac96f1261232646488d4921b232448648ef919223ba470c8c911c123c649089449133248444c487f924221fa43cc92110f1204e4ba8812919f25d446748c392ea230a42fc97510bd13ce4b984f2902325cc40848cd92e6246a43dc97310f51d464b2875090df258c3a8482d92c21d42415c95b0ea11ade4a586b689e723c427943cd919a0f320e0c86f038101964168064904b20ac0324823904a019240bc82300c9004e40b8012903320640094815902a004a409c81300254ce61ef86df0ef611a40528289266f073c316437f8fc20dfa1c2c7e107090e063f0838087071f841c148018fba20022d0c7df0b4116963ef85a48b3b1f7c2ce459f8fbe167a2d1c7df0b4518ae309862a8c5b184c31653118c3e4c42767c04d1d9d4be63f292f8a4731f9491c4a478c3a291a986c4c526194c1e3749306a4df1bdc937475d8fc61d72948c7e3252149d63f29274a55f176495752718fca49c2326c2270c9948661129218a43b013c90e525b8c36496a90dc03b243549461259250a4d30134934524b8fc6492a0bcc7e702f1481e3f49206a3ff08948ff51ef845647ba8ecc7e523b108160278204840f013c1034209809e0822106c04f0419102e028840a90171f9440548098fca2022406c7e51019201e3f28806901f1f94407420b809e) (ReplayFast.packedGroup 6 0x42c2a3454d889a12922a3c5470a9a1dc202bc0471fd201247fb8e631cc2015c2a3854d0ee253540e588db041201f409c48db809210247fb41a7834e219c423811a80af3ff40238fe900923fdc55586410c9e194cab88057200519d645789e480af398473194d52ade011c7f480491fee014c02a805900ae55dc7f687b7153204ec03f81571fb6069c28788691fea236c1e786750c460fc2abbc15b298604ec181810d0ee12aae7fe80471fd201247fb92291fea55dc8f091ef1fca18f4801862515162aac2af8ad6aaef47bcabb815b0fad55de09d91ef00521f5cabac229041155ce0808157027555c632786530f9d55be0248ff70be617a47fd848b2001486e0ab921aaadb070c0f4556b844e08d432d544f89da513aab4c1ed067a08c432b4305860a09548d053798cba4de432a55678dde0fa431f55658dee0a22a77c77529dd550e3d19542aac703ac07683bcaac30394076847caabf03749b3555d8e6e1cc436a555b8e860edc3eb5559a3aa020c34987d6aa1f0f7ca8755578f3648faaaac22f03dd554e3d693feaaa300a40f6554f8e1219fc39d554d9082218aaa5c6e7281d55264b487bc8e8b4acc3a1c7450d721d0aaa3c6e909ae1ceaaa2c78125211a5e3b785a70d2e0e4aaa1c3a91011550617a87a1105554fe20494152a6a156432e8ecf045654f60148204aa77548c392553982b604f29f9c3a927e554de27a854eaa6b10243d6854ea5d31e649745533904e2792a98c6f1050d54be33487b8a3f718748fd4985a542261491f552d8b9605e2a95d4ed0c55224e06882d1014e4b1c4495529a9da1ee2a93d23f0d5e0dfa281c89d12364b2418f85030f7954963dd952392362552a90c7ad0ca9547e23184ab0e75547633c87090e75546e4108880aa3324c44165517a87e48faa8ac5d3273d544e4a48914aa235434234550f8c52118ca86c8e71269542e187882aaa1308c40f75507885e0fd2a82c2f51055540e1ed8462aa031bfca7fc6db29fb12bc39254fb847a0dfaa7cc6ff0f1e19a4a70923ea9ef130c8e2536b930225fc4a4891b0c561eec0e7936aa9eb1d8c19a54e7a9ce260291ec1e7247953ce4978952a8a7514c4bf54f18cd218aca7687baa9df19a431454ed925e25aaa0bc949282d53ae1818125066d53a63308628a9cf248439354e5a4921fe299bc3db266d538e322918ca7c71bc49f153ff8fd24ffaa70d2490e4922a698181f9128222a41a84c37987e30842da8c36a9bf1a4c4dd8082a9bb138407084a8a90352041f654db8f8e1f043b854418052008c09b9440a9b303240cf54d786320752a6ac10d02161dc2a52c4430e365292421c8e11085534e41988cb07f14fbe287811f81e2047a241c69927de1a7a23dc4830d7e11ea436c0d710da12e2a68c30504aa155aa67c11b299b0d84a65c8b31099532620783c5023a528c1f054c78c8a07f2a62c6f10c71530e0ad822906ed47e61f883ed0dde47e2a60c851025d18be317847107dd52fe36086d308fd52f67b08572a9770cac094549f8f9a527ca5cc6e50d3552de470885a894f143c1e283e08943128425354b58e22203a464c3e1119220e2a59c69d296301f42c854af81da1382a56c0770b2145e68bc9188a957525c27041fb825e003c0fd54a9a9460472a53c6b90d8e11fa60ad4a70ace158c60a54a7983e157461554a58dee502aa51c8c9109d528633083e2a93f1f3434e483b811620eaa4ec415104d526e35f86d30505526637a940ea92f11b423a86d4a92b086c01a8045028e4a2aa49c1bb00b6017443f88b310f207fc1b1866303b15246221847ea91f0fd41f6858b0b1e00843478f1ea91b165c5ad545781b6515aa45c63307e1522612c81eaa90f043c3b8548581e251caa41c1c703d95206261858aa8ff0894102483780c2017c03181d510f2213441b947d82360024053547b8a3a162aa3cc879106d51dea10811ca8eb03cc08e547391d251c6429946f908e0472a36c009015151ae43c884ca8d30f3c914867b07e151860439460907b4b1c41e5467823650cc0985465810e02f2a30c0bb28c220f2a31c0f902ea04c442a8860a8c34b1c054545f82ea217441747498e921d3ca2ed23f234a0dfaa2dc22d03d950c69319430a32700fc8c952bb883a17cc06b92baa8b318cc1fa5457812602daa2ac4f50aa5514e48d87ba99731dec3be87751971514627684e51b51513e3c985630b7e14b2a26c5671b41512e3de9449905625a2a23c0f9025d511604580baa88721540974f019eca3c043228f8091e3143408e4677904a23c433b5441a656154a4b2c79724c2493c4b25229884648a2a1fc91b12fd50f60dd81d4a87709e40f551b18ffe46c42fc54398eb6155aa1bc159027950d608d9433908e214aa18c7130da950be3838800a85b1e2417f91bd28571b042ab5429843a4a2aa13c3a9284b0e3493387630d922022a11c6df2805508641a884aa83f10ec234541d8f1e1ff29dec3ad2779506e084813aa8330bd41a74f078e0e3c1aa0bc1cf0c55505638987ad08121952a09c4350d3d50460e9877d0c5525d61d4922f12ea46f2a07c789237950361238286a817091c36a5409819e02b2a03c1d30639167e273859ea80b1c641d6880ea8070f7c316540183ce0cea9ffc2ff265a481a406c71710194ff63d68770a7f7130c22193a38e264e8a9fcc6ef27ef))) (q (q (ReplayFast.packedGroup 6 0x5c0b18431010555f6abe80a8ac9f109c041564d8e2a1b52afac1452be9592e3e287cb020959260548839907223be47784b8ac8f2384032564588aa02a2b21c45507d91cce21986f10e661a7ab20c84d11660d9a145c4352bc10a0614086c1051558fe46b83f8ac7b04ccb1dd4b707f958e642b88dd07f157860b395e0a8df15d4a378906ac6f18cc34d45478a8e15cab1ac209243a1952327c64f041158ce1e283f8ac6310bc1f8562f8852102a196c1e9065a07b2b16c1690f9a10d42c74e099c12067ab15d609023558a61e7842307d9589e216858aac4b034c22e80a8ac47034c22f80a8ac430224054560582965812b0fc7ab0bb6202ab0ec41107f1586e2cb8bb0ac33051474d8130ac2f08dc0415615828e088c097836511662162ad0c14328e25682b09c0c728c1584635f84a8ac1f021c06380baac1b1a1c372873cac170474b04c8472c0f219c0cf560581e256d2b01c45b07c158061e2852b07f157f611891ec93874b1c46795fc9383270c4e08082abff10c43018590abfb11841f0800d01515276024949cabf7005400d8082abf3104425c54cba9960482afbc461015157d6022928c92770f441f7432f92ba24ec3254325864a07b2193c129064e0cbc3b855f3a45257c63898656abdf130c2c44099829651d204bc09701321b52af6c53d2bc557ae218815d0a7a162aaf4c63307dd522e217948aaadb0894ab64829806620a2af3c033029e107441455e5878a19141fd55e382ba506aaf0c03901c6020aaefc489092a1b52aeed46302ea576e02d8863106a02a2aecc40f078a0fe41f088cf11b150162ed9404abaf1b9491055d585460abc36a55d381e61444a6454798a4e04c2236c0e708da026405b40ab815651e4a1e55d181e60c6408d559f842a567aae7c5ef0a1a52f2ae6c15d0a7a04eaae5c8252b9322cc1b055c790fe07faae2c02d03d9570e01a8149008a1084a1455c1828a03e474d812eab7f03cc0a7850d1af704746bd85728a8b1514086813aab7b042476751cf80f6473aaddc44d0b6156e601280c2ab6f08440dd81d8a90b050ca4255b58342483408e51d381da474aad9c03708324a2aad8c08b017956be73586451ce53cae2938e9c925f24bc49d4edb81364932738ce711db63cac18d8e6eab5b032472c55ab8dea56a63ab91bc9b6b199c6da55a788ba034c05655a5862e053408d55a382865686078812eab3f0d041b04dc18862164a6c8c61d2b3e37041ef8d911b1719846c5559f8cd2198c6c483df1b7d563630d861d19ae336c3338cd8a57f563495f8eecab3b0c6ca1e559b81b6024c0615599807a00e41445597a5161edc4588366ab2b033cac9c089014d564630d862128b5563e0b1859299d303640658e5899c733a46714edd863632ca738cedd1ce20c547344edd862e0c6476e558d843a085c76c4f9383763e4aac4d5891045562e06780d71c7551f641388231066211ca3e5589908e0482790c32b1c053bce7798f2104263c22779c221042e3bca98fc427263d561e73985271cc956160798de6a9f31b64a7c55838b2e3a5a6e0c61b0c3a37146b1cdb90cc237026afcd631abe198c6ae55818292149479cc1311e7215ca674c66119d155fe063928aaafb20c40d04e09a9822192701c61b0c42287a700ce031c0219a47044e038cc6199c701557b916a226a760c6251d8155e60a281309b3b186c30e8d9d0cc6366aabbc75f0ed615542458552aadf144465955699f2a3e143db8f3ea987530c2f985f11ef9530e7b985ef1ee14d1636f83df26894f8e30d861f07e14c7e30e861f0a72102a965d2c7014d4a0e7c28f790be63b52909c3471d05262601d89889d3310ac073847309c12b5e19e82ba95574c7c9264aa18d221cea54cc75f0eae10cc9654a1f845e07b250bcebb1d6a0c647334a0d9ed23dfc2938e9893cb0b6c39e49898206025492648db8c36187403f807d0d3119460c0817d005d18d637f878f247d18c63c593e280ab011402a8fdc8663484c2b9432d8de246ea02bc4270b1d015602b80491fee0cb42a08ffd0ca20cc47ed80551fea465c1e786530f1618c431a900280ab0cc47ed865100923fdc19685411ffa1524800851d00ae011c7f4850f1312236c50689e500aa188c19e8fe50c4a0c648018fed0f92530a4f2c04d0bd2179c7f18ffb02b203ac04191f7044a3fb418c8fe491b7143c3c48aa0866319440248ff7065a15047fe8057008e3fa490d8331065e1e143c58fe51fda194c7fa88db200608ac94148db8f6e189456b4653879e0fc2328c0491fee0cb42a08ffd0a92400428e80471fd2100c2148425084647848018ffb1fea3f942f3862500aa142c7ff4055800e015402c857307ca151e469890a865b0cb403f813c865b151c7fe80491fee011c7f491ef200604fc02b80491fee00ac014810108163f6c32886350f160fc47fa850f15322a2c3db86251fda0cb47f2463580ae011c7f494c31fda1edc54c8a1f0a1e0c647fa8fe50c6a0fc2328c0491fee011c7f486510ea61e148cb87832ad23fd47f2850f0c4a2a2a2a3c0491fee011c7f491ef2006015c0ae84270276163c0808785232e1f2c3c18fdb1fea3fb419e8fe50632189450b4057808e3fa40248ff71cc6398402b815d0a82109c09d802b29aa194c20540579cc2398c0248ff700ae3f8c0ac854700ae50dc7f145478272) (ReplayFast.packedGroup 6 0x2f5c5b281f9166911be23784770da95ce63bd83df2e725cfe273973ea9e31b64a78573f8876168ab9ec6d90cd25cf4a7746298b7218a2b9ed4f30e4d5cee415892cae73544c31657378d725cd63638478ae670f441f95731885a0fc2314c77b0db219a427383df087618a4a8985a2ae5f1c04393572d8cf65cae3d28656ae53066c0729326ae4f0f441f648ef91de0192b92c7830cf64e3c31c863d08460f3c37783ecae471e4c2af87bcae43058c094571f8102163a9bec58f00ae4df2495c92b12a15c7638d82baa6e31b2436686d326e15bf60ae813aa25b5bf42d5502fa25a40bc287912487af0f5c27f5205a40a3b3c2ac571b8fbe139c4ae5377a5d213b42e2937712f9505e33487750db25bb431a82c51302505c141571985d65c5e3758740ae2b08fc17d971383f2229e1a68299111e229ab88d0cd04d23f2aa7ac75329e95c3e4a489210c56098c393570d8cbe1c9a92bc76f0606495c2d9570b828a0d3ab84d7070ca216b42d784fd08a600bab83c4fb08a216aab82c447016a5c0e37b8480ae0300b41ea9682adff1874548924cadfb1dac36a56fb85fe4d72269c4d909a55be636c866912922484a77845b0e495bde199949b0502063c2d843cb85f608fc4be83cb116e0e12b7ac6692de7514c31a56f18dce48e4b77c75323795bb637f86d90c6a19a4a7356eb8dce1bd460e56e98cc64c0ab73c2470dd61b52b72c77d0cd25b5a8fec6eb089a47f2a2dc6f72aca516c14356e38e021c1c6e456e18fde46b435c87531011546e2e789778fde1afc4bb426f859608eca8d826eaa4b549439356df8dc21df433496d729da5042b6ec6692db70e94b6b943f0c6928f626e8a3ca53f1e7c0fc929f2db3198498154fb85ee0e54a7d43cb930225fc49888a5259202441a680ff0b360f2c0fb801310c605d26dac6691b695b5e1ac87950f750cbe30a832ea957039ca5554df8d22537aa47c42d291d50c630e94309bff18546ff40a38d9e028ab49c14b2d25151e20c8546ab9f054cae7546f829e51ba055c21101550c9e0b08326ab6b052cada5481884a5202a67c14d299d4aee0a992baa65b1fa4996532f80a24cba4c2c79b13095abe0aa96aea8c3031ca30561981f258624e1c0cf13855b562f29604ada705140d0544180e25102a6cc15129b152ce21a94b291531e7c45447498d521d22958c77b256122263808888a41f00cc90756c785f65b1ab41c7112d05555e37f9556ada31b9c3f756a3846a5a8a1f5c03d07d50f8621083e0ad2f0534b4b568f88565a3a7a0c04d1e8159e61199678aba30534ae856cf819a5112b66c0cd0175579620d95e4a8f30524a3c559d84225672b65c14b0239129e20984a6a7df05249f754c7842e531aa6bc21b29ad527e21a949ea8d310bca34537b8f4a4dea9afc79126bd070630c81c0879b185c1e65637846258dab4fc2312d3d18be219862ea46310cc91855ff82ce57fa192c22f064957ae2fe95eaabd310bcaf4464f8456193aa02c7ab280950f6108943ca9df1b64a7754bb82c252eaa8ec6e52a3951960639464a87708b4a1d496f8f2e25ba4b6c7a712d923a60a188e892971f844a5494387a6250a02ac04300a9194e2118652ad9310b49f154b58f5252d29d9c78b27651d7635e875ca433070c90c51ff807a47fa4c2c3a1130a489ab63c23d07420dfab41c7a926f1028e08880a30311559e1819682a5534954954817b0aad35ee0a78d7aa55702d430d84472396120436a817d03020fa4955540d85b65032126c78b03ce253cab3824d049200bc181812506755b1622385aead871b5c3f78db0917f22fc1c145a18b42206c40056c1886a164a95ac23325695afe38a8658ad7b0fbc01380b6ad7708b40f456b988661ce4b5bc2350d3d5ad64ae88a30699595e1f6965707e15ace20e80d9102d5ac6218858eac6f10bcb1b56af8f6e0d92b56c08100f609e4a1d8025016d5aae040807f040a00a409d56a9808a052441353f783d24fdc0f556a78376075ab52c7830c715a8e39a827b05e15a8638d84a2a8b310bca2c569f8c6607b2478c0f3029e23c21f5d1ff2ada1e2c1f543e182aa1edc2bc4007806e2344413800707c15a7606f9366ad371b2436984a8ad3300040018174ad2f0c640905695a58e5962a30c46128c15a4e28895b4ad231ae43648282ad1f00fc0738473010600841f74897912e21aab46c16701d6464ab30c0e72cc15a2e2399628a3a708d48e94485890a1b52b44c0ed046a1ce4178568781d61382918c73924615a1614a95b0ad070c040175681805a07aaa3fc1c328fd59fe38684430dd21b52b3ec185005d3d060ac8f408a8f151c1f0520b8fd2482a986c6e908864c34aead5d501be027ab3dc7590ec21f4a4b3c5510f4e259c2a75679845e0a02a56cf7b10a202ec004812e858301eca5642b985821b2415c56778e020a6ab3ad1ad0f021e245a65673a74e1bd43ad91bcace3481c3c486c1237959be17f91b4acdb19fc3eb53ada75a11faa74c6d929d159ae11f8972ab4303c4ad056698a9204eab33d28b121615dab32c3ed2c520f4424f56638c4a366ab30c473016d597e41f9444abe311cc1f65487abe2102a088c111290d597622f9659810e5962b2dc7a70b25596606380a8acaf1bbc31c427784ee1b522e3c5e30b2e171ab2ac037082e4a2ab29c1a1107720ec4325651803a)) (q (ReplayFast.packedGroup 6 0x5efc5ae5849808e0d42bdfcbc523ae5efac13c16f02e20692bdfcb7105f6609c1d097bf0c69609ec208bc0aa4f609c31a53fd89ea4ff23a4c44726761d642d5450386b20e8417d878f0fc2549c3a48502ac8f591cb0e58478f120e8417d878f293246f4c2386bf047a4692667ccd1308a333a8d2c3a105f616ac2d885bd02da46943fe5847987a30ecc22d5110c69610e4bf8800b0835b445e2583f8ea64a420d2c013034960f60098ed3034b21ac0d1c1a300b60692940c4c5250160eea829548b04b1b94c125839847a5fdc4b9553589ea1754a9a91a6a47b091c91e5837a4fe4fd44bf86a9259160d6273971b259225f445c927f0b2e0e12280c7770cd21402282c5052a5319a4a9494eea6af1ddc9ab51a5a34a0e12a9ac7ad081254d4ade8558b06708ac105578b83f25e2ac18c78f24f921be437855b11f6145240dc81b25d160be37f92e8a7eb1f7c3fc897f27ea25f2be0c77709ca5f02c16c61d0d2a3e52abdd2dd2635517648d88f70eee146cbcc87b8a583074ca088933064549e617b823d03a60e0cabd8322a4070b8c93c4d3b87461c1c11f945c9a671ddc272855f10564b02690c2cb2dd90c363348d3b061a3484bb58949235625c49018d32861b19a436c86ff0f1e1ddcbb386f3193246f43ac93a50b7a1fe44c0897f2a22252448d862b061a1eeabdfd51117795de696489130b39544633486130f1e1f743bb898112fe252448d850125914d063c987772f7d18a636d843b09ce18a49a0951102da5de2c15c383305322d449657bf8c2619a4bdf582792fa22dca7d58258cf21cf2c11c2eb07790ae617182b8b0431b24143581f8dca46eac0ec5bd0b65606e3758286a7af10ec9eb58198e06192ac0bc5c517494cde240933712c54e463c9855f09ca240448d852d2722480ac0ac6d91261604e0749811844e0bc2c07c2472529603619e82bcb017452c8a887b722396026215873eb00f1b7cbfa58058f561dc2c01c03f007640b2c00c42b093d5ffe8d687590eb6060c2ab97fd8da616c2bfdc03d00760ceabfcc5d910155fde0b691a6afeb0d4c1ef877711aa23dca019247039e1edc19981150a355fce20487ad0e264de2bf8c40926f15fbe9aa87fcafdb1d8c4075253a4a62512a8fc635260a5daa93ac6df07be10ec38586e724ea16f44a2891512922394a8f9246afd7541c1fa842b0e75547e32f951eafd341048c2850f22dd5f9e0fc864aa7eb4b2448893f4afcb131439f57dd8fba5f72be8c4e52fa21d3e3f088b70e9d5f8e7bd80beafc31c1c91f4253a52e094c2d857df8cd253bc28587b8aa4f22e4a9357dd8e921d4496492a12a4f25fca93575da4c25d744be47498d661d22bedd14b228a143c81c56e78e1e5b9abecc42d0b255f5e2148550afab02d40cb530da61a4c1abe9c6e9007e00e4be557d192d65c8abe7c5d924491d3e3a7895caf9b19e439f425389f613f412986d4af971314221847caf931314221939aaf8f10ac1fa578581e2050cbc2534fa69e04c2be2d757090154163ca9504af871c4432a57c18f265efea249202a8171bd4ad5940aaf7b10b41fa5771aee204c2bdac5bb0ace1ddcbb586692f6a25243a589710f715eee29d85889233139c48c57b9807e00f431f57b7833a064abdac77707be4d0cbb557b38cbe5052958c4e725615ec627e91b6af5f058409457ad91ca118abd5d7990a255ea63658770accf1084b3357a78f4e1e1417f932d2f39495e1809256af4b559c3b857a389ca5d823a7c6b30e9e0dfaa2ac7a728a95e8631283e2af3f107ca99579d85fe155abcdc41f104d5e6632f83db23755e5e3d28654aef70f7cbbd5795aef21462bc9c75b0ec61f52280c7b90a0253babc8c04f00a21972281c79505ea140abc7c1f912ad5e360e18206af171bf433387910c9154b60c1952c88d700dc018846aaf134ae40d05787828a21b2abec089019e55f2bc2d435025d069e079814b034d5e0e90681a0af0300cc01b8518aec31854bb0577f82da5df622685cd0b5d094e129824f005d5dee28c941f2ef30454bbbc0a503251c7e1ef877b0c2610ec2dc86db1292239449892470e3e118abbac45308a2559c01781dd06695dce08a8514824b049419957718026215aa86d50d283d5dbe28988fb10dd5db6a249722a83f16e4a0f52038eee480a896c71b089a1734b84824f22595c8e3bb9722aebb1ddcbae52958e364a52bb5c3df29dd5da61f8847aaecf1bcca0752038f26480abb2c07f00fa1a7aa88c3df2a2253ba9a0c77707be53bc9a08518aec753bca79d4f30e4922fe45f91229233246489157618f3a4b2291ac299246a1922bafc12b0ab14f66447892105321c9c0f893d88d6f235435b575d8c2a1e44b8d481990f22062badc7110f52195abacc23912615d16081812892331f84489891925924a8435983848a071ddc281573f885a0fb2891c5b92e7d40be0d681272e8940b6891902d205d48ae2dc843b24555d5e35f86d305115d5601e803905015d4e0c4810303355d4605980af018552462619490a8031e2ca00573d87be5cf28f8c6e923e15ce62dc9738ae9f1eb4523574d81ca02da915d22b2e7d5d2e0c78288ae9324fcb745747831e0cac1405123a05e14342889122a05b40a4285902cae8b02d40cd45ad8b5a16bc3b786d30aad388e7118e170cc6387a710c6691c415d0e3b085b2ae83) (q (ReplayFast.packedGroup 6 0x2e6a0dec5cb2da2621c8eb81bd02da257c35f85b10eb246b24afd1bd0eb256ea0dec5670eee0e843ca82fb0fc24ce435f86f512be1abc11e923f13b6303462189d712fe4f4c0de495f87420bec3f0838512e6469445c86a912bd4ce62b3877707421e54a0791bd0eb2620411c86af0d6a08f491f898112fe2524472891b0f7a0d6466c8ca717e216ec99c4d9b8c6a25fc48d8795281e46f464f877306b25b943de85631b35115e1d0863512fa22dc4c086ff0fc20c346d596c308ae1dd460bd85b2d8d115e31a898112921bfc6d58d5b2d86305c30994f929de1bd422b9759282d3b263ba952e993f327cc3e8cb29b5f1f8c7644cb18f2a36bc6d58cb10eea0d64b7a4c19847a261437f8b9a98133024c3e8c189a8f1dd4c2d4c27a832159c3bb87950f620bec3f0851d0b8613942c48d4724fd306e1ac83a10f2a0bec4bf897d114a246c45b834d0f7a5b5ca7d81f10cbe306a2e5c3a10f2a0bec3f091d712ee5b443f791ad0b7a172c35f86f50eb21dcc3c4927f234a25fc359823d12364b246138c1d185361b460c4c2789ca30a4c228c26b0db5b945f75735835a11342e6870d099a46ac24f80570c094d5637484d7086a10b4b9a954690df4d5440041a5832a0694304811510dd16861c286af0d6a16829d1c4cd0e1a06cc30693a305c60bb4177988b293e05b4c468193137e15ec90053a3899a61b4266860d07824bb43a186bf2745623626681b30c1a1c34c46988b0326058c02b858f093e10d435f9220b11b61b41e0549f85f60e144a58be9847a2fa29d1d3a3046e527ac45d4572e9a113c2525865899a6192c44c7750dbe18aac43c30d1b5d61fe0dd987eb10b158c2fa55d78cf2575ac41c6d30579620622691a4b0ff21fc43c81fd26be075a60dc7b1183230549af974f183561f625794f8b0f70d340f881ccb0f310242ac52818e1a4a02c3ac6e70fb561c611e9870b0cb1734305481980e2049cb94426d97725064136881930ea06ccc3287f30f620bb4175982506ee01c40b481610c1e135cb94586583660f042669864b0ef091c15e5875a83206cc1d087950eee2f7431a897f12362d3c1ac87bd0ab617343045873b0c605a430458718dfe2612c35c7ad30cf1c5432b552180f201dc1bb426d9772506440c826d30d53d5e9d298630c121d643b7952084db09b43f983af1eae619c5ee82eb1639619ec33835303660eea7abc7f304da0ebc7ab8bdd0fe61ec40d9982506d61734c314f57847a0e8417d87dd0f2a1ddc37f86350dba3d5c4c0897f259224c4271986f886e4692c36c7432c5a1832c35d4190fe609b41d7986983660ef2c33c3a105f61f743ca8777308a18d4b798b1d1eae25fc32f92c90c6248f62728dd884db48f416b82e3058a0e843ca87770f622f7437f8635163a26044bf823d0dba2214490891b12e61c9c394816d0cbe199c25581b3032e065430780a5024e156c02b826d0f7a073c1a994f507760a9432d8bd6a47b48f45ee985f06d60da40d992e730ca26fc51e58658e8658b430758638c125ac4305523d87420becc229743163a48f45e74819a3562ee2337c27304f61b520dec6130eee26044bf897d12924b2445b9247284613ac27483850cde06f40ea8245103161861d783bcad671c9c39296b30f71617e0d983c0b0af0f0490883bab0ab040cb90584785d6611ac26c7090cb1608e1d79822b08f1bac97658418d021eb438484030ca960e626b860ab04b0f041dd97f185c60ebabefc6351302248437f96f30e4e5efe1a982c507815dbe30983df2edd5d0e37f823d2efe25cab35c7072cd54fee2e893faae335daca7696e4aa63092ca98567383065df2a90c36b02c60cdaa0cc30d16b94ff61ac9418a6af1ddc309984c8a03246c3bb86130a013b2638d940a8a0314049644bc18c3a4ff25dfc7152a412cb617d8384861b59cc18683a9178e0c34b3983a7073a4d5cc209529165a1c1c5e08635130225f449f89112f162e1421d85b922464ddc5d28bbf02da1c4c7645529a4962f129abcbc5061a5ffc5d84ec9a9a23b22497d6e9125e4d5a986c70d26194d0637791fa9d931eb4bf84e0f8eee5f7a706c01d30ad069630b8619034a3b22703c5d9089a5d0cbe74de98dd61cf266ac70930490c361868b710fc20bec5e291d72da22f049878bbd0c2619a4be08ba483c71bac175873d2e3210cc05a84db30aa258c0f183c0861b0c34c208b71178a5efc6f48cd523ae381a186c30d1baa2f12702c77707be54a26eac6f50fdd351e4bf8ccf9f064b22186c30d178a30f68d68c3b8ea65f3a186d841061a1f8417d8c3b178230f47088dd523ae4d047034c3dace60e7431a9511178a475c5de4c3b978e13d461e86ff1876475cc1c8c3e98770becb39839d0c6a54447028c3b308e549c6674c3d9c1a383c61e91d7308e33446a2c3950a050c362ca8d4b1a8e35248eb830d1a895d8e3349762b0bb186c3789294af6304fc93497b0b0b719a4b875859913a0c72b39d67316b9615e0348128b0a308cc900584b80ee0bc2b39d857178a612cb68967323ae6142c2bd84b2ce22f12c2ac36b06d24acc04184db0e81614e20283d8b0a32f045de8b152dbe2d12c27c3a52fc135f616b923c99ab139c17d87770fc21e54309882b125a5c6c4b58e0f2ed635f4bb396e519a9612e5e2984b2dc22f1a9a0c4e526816136b9d976ab097) (ReplayFast.packedGroup 6 0xe14636839b0d4e090c6be88c50c2e36ea3a4c3a10c6a25fc48d81bd2dca36ec378977f0fce2a7c551966b225a31b230cc1bd06f209b46d497430349185e43a87752dda19a44ac862a8a8f0bec3f0984f2cd626042a3897e8c1b1f9c22692950b6205f4926459b8c261b7c37d4547a592166c37d41a5834a115e0de8b9e8797185c30c983c834b06f45ee83a105f60f2cbae9419034a06f422b86e50a8e0bac9764547abae312222bd41907960e8417d975d034a06f422b8b8d09ae54745eb4457847a0964a0c83cb07420bec3ca877709ce1f8422a843b0b725fbc48c86e30b7a17140b8816f0366115c91f951912fe185c30c8ed311ee22940d1978110ca214440895793091115e0d981bd07421fcc3ca87b105f61f841bc86a9259222e49d19824834b06f422b81a51b6206f46e39847184106961e581bd07421e5417d87e10eee50642738547179e184cb8d8751105625f495088f3247e49fc35785bd070a60d40d245478366139c3f0843b0b7224640b68bcf0c260f7c36f882b11c623ccbca846889e3187494a44b5899a183222bc1bd07421e5417d87e10796115c25a8db11b8e36ec6b281b309ae1ba430987750dc260e490185bd18da49fc8cd966b12fe166c96444b588ae0f2c11e81bd07421e5417d87e10eee50642738bcf0c2660d43a8882b306e4a8447985bd070a0696bc0816d02e205bc0d98b8d30722bc40d24457879606f45cf86e3087606f41d0879505f61f843bb85b909ce5f745e7861307be20ac49688e30c5a09a423443cb837a0de41368db11b8e36a41e3c1b330c906f68eb81bd078e12b42e083a1079618d44be88b712fe246c3ca82fb08ae13c45cb94f91d9212d42f685a10eea0e84a7c96ed01b218d44c0894929de1b64309897f0f2a0bec3f096f525920d741ad8007112a166c37d82d089e30e84a9389d719665d9c6ae44578b8218d44c1881d1302248447286ff0db612bc2db94f90e4a1ca423585f50bf22a2c339867101aa274a1e3d1d707420f2c31a897f123626044a481bd0f2a0bec3f084570e9213c430987752dea53bc76492c906ba0f1c276854693af1dd41d0863512fa22dc4c086ff0dba305a3a4c3a1079618d44be88b7037a1e5417d877728326114b8d924b0366298c52f86b30c2e186476998270709115e1d083cb0c6a25fc48d897d037a1e5417d84550db6115c0d991ad0fde1dcc3c486f52fbe19a43a48c292a4e32ca3a4c5b90a373e2cb8d43cba3ae06f41d0879505f6146c2e0927f12fe229448d83cb095a13c43ba96d11ac21bcc99d97670ea632dc1ac89d72dae0d349af8c1d0cbe07c45e980b50cb6195c32986c7090113c69258d5c895b1e543bb84ac879706f428d85c124fe25f445b891112fe246c45283a10f2a0bec2db97ef0fd64c942d087470e9a13c427781710e921b7c53f96eb07962e6a37dc7e10e0e08fc49843cb837a170493f897f123622941d0879505f61f84948940f0ea62cfc1ac96d718360d349af865f05d6011c0f898750e7a291c37d8a8f079631aa53fc1bd0b820e843ca97ef13ae29fa3a4ca87151636dc373940f19660d64b6b81f70cbe61d4634451b8742146c3a48a81249646b4b6887ef0f121bd46538d4518191d2692596d11b01146e0de83a10f2a0bec3f0851b0e922a0653f89d72dd61fba53fd6d1196e276e3c491ac93af1dd417d835903a653ec1ca985911711d263ba94190b725fbc27381b30b7a5dbc2ad86088a375b445e541bd837a276c4eb91d7074218d44bf891b05f6146c3a4984514fe2a0427547498f2a36943a48777233d146e36d851a8e93331cbb38d728a3718d44c1881d1302248437f84af29f21c946d2865f0cce159c2dd8deb0e9217d2281c3df0dbe1dd43ca83590a061ef44b8896b129223d4a01831b0a35284e2b397f50f79276e4eb81bd07421e5417d8a1323ae276a509c775308a5bb4b7a8da3058a0d4cc2f49db8fde46b437a87891862549c66349d7837a275c0de96d10fde46b437a87891866351466449d7ada2369a4e9c57125191fc63bc96d68e93170ca0a8dce83ef1e541a6834f0f7a07dc0a497708b970d741ad928c89d70e8431a8981129225fc3ca82fb0fc2184c3ba96ed2dea53e4a7792c901b20d741ad84b5078e4dd2256c2fb0fc216d42e084e7306d07f625684b3066106f61d087950b96475cb6881bd0de61d243f89767088e16f42d3816d234a49fc11c823f047a25fc48d84eb13a607f461493d1282e31a24e9c30d196113ae0de87490b7a49fc4bf891b0f2a1fc42d38447234a08f411f933b0ee65d9cb6885cb310e257c2b387bd06b22fc49e88c58837b5b448eb85cb074206f437f863508ae2604275816d13a6275c36b86f5181230646a38b9693af05b48d38d9a93a74a5c1d0863512fe246c22b87e30f2a1ec417d87e10eee159cc2287bd06a60d645a387892932503ca7586bf0b6216bc271876f09ea4b24bdd8335027e3a4c8ff83471dfd13ae1d0863512fa22dc4bf891b114a1e5417d8385129608e411e81fd18121bd4a4c9417237a327c63487530ee60d64b6b834d0cbe36d40f8986683fb0bec1d0863512fa22dc1c2823d0486091435993c3129625fc48d88a50f2a1f843bb8567308a4b243dc87bd09d613a4339866706b20e6c462887d03fa0d44022881513a6526450941bdada206f45cd495fada2))))) (q (q (q (ReplayFast.packedGroup 6 0x13c437f86670ce609b46088d8d1aca1b743bb8567184e15c49648d6f1f062efc29c817884db1bfc17d83a112fa22dc1c2816d244e25fc4808981124207dc0d281bd0f2a12bc36d85bb0e5236ec6108dc30b36549c65d878b0ae209b43b084f5270a36841fb85c30ac614b2136c6db0dfe248447287d90b621afc13645718fc2138c3a687d9126113c66c985bb1b8d03fe17d83a112fa22dc0de81a503ee0a34122838502da489c2ef865f12fe1e543f080ff087215c46b28c2709e115c633986ff02da260c40e8981124223944bf84af0db61ca42cd84670d624b242b887770f6a13d42fa85c31b41166e0448267112515c64c1881d12fe260496489310f6a10dcc0e85f4887306f40d285df0fce07dc3ca82fb0fc231346e38e1715e62bbc6a287770ace309c67593dd2592377c3c58e1f1f062f045df853924ad03fe17d83a112fa22dc1c2816d037a06943ca897f114a0e044c1881d13021f8407f84ef0dfe19c4339843909e7359427284f1a34e35ba21cc74d09c624844728595095e1b6c394846b126210dc21c85b30b7a17e42fa80d50ace158c2b884f289df371c27291a71bbd09164c0892111ca1a9c35786b5048a08f46268c110ce612bc394889308ce12b62dd8c20887b50545d343cb834a06f41d082fb30fa611453784ea83ef06f421e87750eee36ec21e87790eee1dcc0fb81a5037a1e5437897b90c321acc4c0893f124232ec636863107961c1c32f8d652606370c33c94ff1b8d10f60fb87e7034a06f43ca84ef0d6613c421e86f7088e5c149d5842b27c60fc41e99707234a08e424886d4887b1e540de81a503ee13bc359898112fe246c4c1881d05f60e84452838109e21d44256893f0b2a09643f088951a7659ac1cd816d1182225c30996e92592138c21e8567308a13943dc87bd0cbe0d4c2cd8d8d1b2635bc175974f28fe5bda2cdc5bb300d10f607f885d1aca166c21e8174912f2b6c6c28dbb0b76159c2fb85c3234e376244acc7b18da319c2dd86df08c91f6635a986e8ea31e540de81a50d6625fc48d88a507420bec1ac96d7069a1ef432f81f10ace158c3a881f91b8636ec6d0974f2dca371a3a8c35918f631c4b72935f12311ace1d0923f24fe613c3ec85c32a6a31c2278c4ef03ee06940de879512fe246c27884ad0c624ecc3c5865f085e00fc3dc87bb0ace0d4c6368aa3079653ac11f93a12eea4692278c97f123606940de879506b21ef42b3856318da1acc6d044ef83ee1f9c123985d03ee06940de83a10b4213bc1ac81a5037a0e843ca82fb12fe229448d834d2dae1ef40f8865f0ace158c6dd935f1b4261ac6e144ef848e07dc3f3985d03ee06940de83a1095a13bc27885a1a4fe49842e18bd72a6a2eb2278c61327a207dc0d281bd07421e5417d87e1130225fc4a4891b2592168436f987d09e21bee2dd846489e30b5c12387e71b8e1bac14181cf3112198c2788dc28b4335942b384e50f7235bc33195351b1913be0de8bce895b06f45a741f7834a06f40fb87730e8e1dd43bb87791b52170493f897d12224c946dd86f12f7232ec6b283cb954609320fbc1a5037a0e843ca82fb079607dc3a8897f114a246c37d8c75095a332c1ac96d7069a1ef432f81f90ac6274c6fb44ad8c62197c3dc85671b5107de0d285df037a22541e58d7d112e09640d285df037a25fc4be889d114a246c45b9319177206940de83a10f2a0bec3f084ad0b4260dc5a7817102de13bc27681f69233320cba78c8083ef1e541c083592dae0d3c1a687bd029204c410b885910a6211c08e8321006a07dcc3f43cb912e0f2c0d281bd07421e5417d87e10df637c46bc86130dbe24643a88c75130225fc49f88a512364b24b748df712b21e541ac96d7069e1ef432f851f13a750546e84919837a0f2c6bc8897034a177c44a86df0c2606940de83a10f2a0bec3f0897f114a246c964891912b3332c2328da892331e541ac96d7069e0d343de935f0cbe147c0f88df730d6374244bc3cb034a177c0de8978912b4c6493f43cb834a06f43ca93d10ea225fc4be88a5123622dc1e58897112a0bec3ca83a107024f440d281bd0fc2170425685a1306e2a8c54e8a9f18da05c40b784ef09da09340fb83591975225e3ca81bd034a4f443a8897f1236260449f80b507420bec3f086fb1be231d46d486132dd2159cc2292c91bee1ee46fc94510cbe258c6e8947f2e9d0f2e3ca81bd034a4f443a8897f12360f2c37d889595762af46d4824d0ace467466546fb834a16660de84ad173d151e221848087971e540de81a527a21d444be88b712fe0e8417d87e10a8e1a9c3518385259216646f883cb2f9237e22a3c795037a06949e887511302252437b80b50742151c6f88c750c260f2c37d8df9086e4cda3a8d27f309e170463a4547a7a25f240d281bd07421e545e786130796151c64147498e125f322fbc7950f721ef42e5c7b70bee17d406b841f0b951acebfb966a8c331bc43f3861b301d185e44b819e88cb246c50943cb8c6a25fc48d94f90bda3b220d2c1a5061a06f46d841a5834a115a121c1491e71069612181a50dfe0e8431a897d05f61e543bb971b0d6625cc0b78171036625fc4528381037a26e41e54381808e01141a8426d8e4a5e642324243837a0de413681a51b52186461087492efe06f465d8c21074218d44be88b71302252417d966b0702) (ReplayFast.packedGroup 6 0x1f843f78dd524961bb48a684e909ce12b437dc39509e51ad637697b88d672f747028bce8d5f19e431d46a790225aca351c07b275d18e607f8bde88d746ac23545a18dfa199c2d046198dda503a282c7770a0a13aa2fbc08b28c511ae987846a8b970f6c32f934c8b932f5c3338bdc8b4354ec93b459b81fe2eea235c46b0ae1166646685c88ae303fc5f2451b85f64b8a235d6d108d5140e415896b11e65eac93b446b88d603fc5dd830d23ae16d427385670eee03fc3ca82fb0fc2140c27783590f7a146c4b545038eee503cbb386d70a0649dc4b8896b12425c6c30986a91c3253f46c345038b6a139c2b3865f0a06386433394151c29140e3bb86692ede3652279cc4f188e4d5c60944ef99da337c275c61328923b22235d6d10ba213ac07f8bbb09ce1ddc3ca82fb08d625ac7a6971a89d703fc3ca82fb0fc2375427584e998720e54274446b8eee03fc3ca82fb0fc212b41ac846a89d7139c2568395163d13a68d68789199912b64ed91d719da337c9ab924b195911ae3de855b25091196078946688af08fc1bf44398eee5f421c0c7ad30f109b6a76988884a70f3c1f741bd85b61cfa0d2c6eb0e1e279207fc1a50b3203fc0de8bb883ef1c3425140ff834a06f43ca80ff0d660e840de81f701fe25f445b949f0fc20bec4bf82530eea1e5430992c909c6188c0b681a50ea246dc13686e1234e0e042728b9e87031dd46b78cc30df63682136c3a1037a07dc07f897d116e527c0b687e105f625fc12987750f2a184c96484e3236e10e2129c3a1037a07dc07f897d116e527c0b687e7034a177c3f987b106f2094c8db96c5252e1d643b784f52f760ebc235944d22b1094e1d081bd03ee03fc4be88b7293e05b44c08921034a177c3d8837904da08f4a7d91a70b1211943868b8d05f61e541d0897f114a0e044c1881d123623dc07f81a5037a094c3838c7109d231b2129c3a1037a07dc07f897d116e527c17d879512fe22941c08983103a246c47b8981127e06943f084570b8613a463684ad1b864c0c0fc865f1e0e0b1412944ad837a36ec33c84ac89d3158c2e187770b761394bc085f6895b25f445b8981111e03fc0fb81bd074231b41298619058a58a414c81f13099115e0b6897f123623dc4c0893f0f2a31c46ec8cc31b421b943c587770ace49dc2dd87bd0cbe51741a9835d237618e408a80f302360f6cb14947f066e2114289984d0ede235c2b884e908ae3772232c46b1bbe1bfc2328d6e88d71fcc2b183af22b111963718ddf18e212bc4484457ac3a5f9a1e5c4af0db61ca2136c3a1037a07dc07f897d116e527c0b682fb0f2a25fc45283811306207448d81a513c2469c61685c3184209b493b85cb2e4503fe0d281bd074216843f082fb12fe03fc30987950eea4b2427183a1114a0e044be88b70fce0f2c38782e308ae111c8db91a52fa606040be8239155647c222bc97d116e0bec3ca83a112fe22941c080ff0fc2184c3ba92c90796246c0fb81a5037a115c353823d182211945fa86fb184111963ba879506b25b5c1a687bd26be197c0f8856318925d3c616445792fa22dc07f87e105f625fc30987950eea4b2421c83a1070a05b40de84f301fe1b841d0897d116e53ec4bf87950eea06940de8b9f0df62d3a21cc7950eea07dc0d281bd18221b7c610826d0ace11942818bf48797138c0fb81a5037a0e843ca82fb0796115422391a5047a2784626984509d50f2e0fb81bd07420bec1e58c4d047a0e140b684ee81ff03fc3ca81a512fe246c93b845684a706f44be88b703ee1e5423542458dfe1c9207fc65f01fe0914374870f05c65f92122c0ff088e1f9c0fb81bd048a08e411e8c4d188a199c30d86ef2c9a3122122c7b1037a06942ef87950cbe03fc223897d116e25fc3f383a105f61f841c291a502da1d64271876f0ed65b1421c97bb0cce09143bb8567199d091622387e71b762a7c5518dc30dde1c5412940ff8cbe25f445b87e703ee06940de83a10f2a0bec07f870f05c60914136823d29f60e140b6846b0b7636145388a7319561b943c5873f04a612b48dd446b874236ec30c846b0dca469439f84ad88a210ac1f6426d895a3042122c0ff05c61c3c32f8983103a25f445b897f123607dc0d281bd07421e5417d8245070a05b42cd826d182236145388a731aca53ec37287770ace32ac39f87bd0f1612ac1a9945d0bea04542de9257066d166e171870f12fa22dc4bf891b11ee07dc0d281bd07421e543ac84e30ede11ac3bb85670a2a1ef408a835306b20cdc5a7446b9b7618643729809274109b60d281f70cbe0bec1d0897d116e0e140b681bd0f2a11ac13684ab0e7e1b945e7426d930620744bf88f7130223943f0826d0b361ddc2b392c90a2a17ec3518115033a5ddc233459b92fa22dc4c088e518421864371950288d70bec1d0897d116e0e140b6865f0f2a25fc45283811306207448d898111ca07dc0d281bd0fc21d1c2cd826d0ae21a84235846708c60f6c20d86190ace1ef42fd835d06b618c6067928c8c3336ec61086e529f646ec3c58cba8b3712ac39f86e51b76469c91e45718e9a260c40e898104da24c43718c2109ca469c616426d886e16cc2de85f50ace158c8d38da0848b1f9c0fb81bd047208f4622861b0dca4a5207fc65f12fa22dc4bf8981051a07dc0d285df037a0e843ca82fb0fc209141c2816d01fe)) (q (ReplayFast.packedGroup 6 0x30466da8d629813199c3308e1a967b1e0c38587a316792fd63c78e0e97e360c425791c897972514a89889097831c5c24f4bbf893e2d1e213840a967b1b94343960d263a18dc39d92a50fa12c661338fd495e7026c0c44af18866585a56dc6ff26ed2ade2e1879924f92aae25591c4953b0bd43bf895c951f17049294a8b82a60884946429f844e072414f8204950f08447c941fb90aa21f40fd4a81827a04e43d394d494ff1e048de4a6f8f9614dc3b84a63a21e4094287910894bf0c1c1c94a478dfa0f7ca864a1389ce144a4f2c44313c3131423c49d78fbe1fac27693688027004c43181728a0f03dc28395b493a70944949495981e220a2492c43b1261246630d982c919b106cbd048c184465aba44bc0cb2d09225603494408e931b943a448918ef6508a3edc79730311ed637497ca8e9b1f8ca0546fd8ef6491a376c6e128210c960e383248ae31dd49b5443986d210e2282c2d7078113ce21d85b708cd09b6331826d26bd13be1e082eb264d13a63d497c288d7135c23f847b294e1114b189546887308c4199430d82da064a0f0c7e105f61e5423584d90a0a13bc1ac855f09ca15c40f087770f6210e418685890b763e0c655882d10565b448eb894912d2329c7078ca488731f8417d879508d6136428284ef06b210e40d984e889df157c27287770f621bb2274c5050ae213640f0846b0eee03fc3d88cef0bbe139417d87e1195616e466585cf273e4d1c304986319ca316c03e81632ec20e7c11f81f9041622e41c29089241e408a21cc5050ae213640f0879505f6475cb6887ef235a1bd43ac84ef09d25b841ce84f306b25c8c21c8971072a25245888b192ed62c5a279cb430b722cf2277c5050abe13942b884d90eee03fc3ca82fb0fc213cc277839506b23d34bb645058ae20784235879505f61f8437e830d0ace16ec6b796d123ae35b42828d688dfb03fc23581e109b215c43a683590f621ed40d987db0dfa173c9cf934730e6618c6ee8c7100fa07e410590dc8fb71ed43ecc7ef235a1ae43a993128f6b03fc23581e109b215c43a68d711bc65b448eb8de12e32376a3a6ccc5194216e42dd8cbd2832546c66146edae4625ac4ae8f3d1f0605a4b8f83768ae315c42af84e50dda11ac3bb879505f61f843a683592e4625ac4b4895d11fa185479e8f832c5a492c4608bd68e9b13649258b4e8ae311ac2b844e3872a315226cc1e109b20c342dd84e313b62e32271c4d9061a159c3d8846b0b12138c3bb879505f61f84bb38f830f6a5ec4831874d09ca5f044ae865f11fe25ac46097230b920d1c38586e90e7a1f6c8ee90f28f6b07843a8c5b517711d362358bac89b3138c23587b1036613642e78f570e9913660f089db09b22ee42dc8b8c8e9b06cc304986330e601c403b81630782066c1998279264d1bf66e885b91add13663d8846b09c6174c0d993470c16618cc39983909b201f481785f585e20f02298d8730775140ec3983c089c703fc4ed8be4895b176499e41e188d61ec40f0830d0b12159c8c24407880e4de20f0c1e109ca139c256846b09c61ec40d985031ba2330c2e7835930e644c2281c7ef2a36453437a8cbd072a3092271c46b095a078427284e709c6276c6e884e98b9e4cf20f1c22d078107863bb879505f61f843da81e10dfa17d43bb87950fb1078637e81e1095a17d423587770f2a1ec417d87e10e9a0c342c48f8312ba20ac47f896b11e61ef43dc851506a6197c08a83330a06078c27491e121e60d1c298864517ad078e01e865f0e161ddc55b8dd92ede198c6b78ddd03c61ea48ff8a468a071b94281474d83c212b42fa879505f61f847c581b30e161ddc4ae882b12d623cc3de87b90a2a0d4c32f81150782551c19982eb05de00f499346fdada207822fac1e108d6157cb688bac83c311ac3d8874d0dfa16243a881e11f061ddc3ca82fb0fc225743ec41e18e9a1ec423586fd0b121d4418684ad0f2a0bec3f08f830bea07846ef45f58e9a1ec423586fd0b121d4425687770f2a0bec3f0895d2f8234cc47f896b0cbe04543de835306661724274c7110f525f0c32b83f728fe14b42de93b483c31ddc2758dd90f164b244ae882b09d224944b588f30d721bbc3de87b90a2a35bc1a9865f0cce045425783331bba17d40f281e10f52195c2de93b504091d46256846b0eee1e5417d87e11f06475c4ae882b11fe25ac47987bd0f7214541ac865f022a1d444488897112a23063d4939f2f8616f49c948978cce198c66c489599ae13ac6704891998213ac65f475186a6475c3c49499066653ac8ff90f3068e04fc83146fd8e9a1ddc3ca82fb0fc21d447c5895d0dfa1f664b587bd06b22d3a37ec6fd0fc20bec3ca84ad0e9a1d440d987772592257469988b912d604543de835307820eec199839d0756066c0ca827902da527a37ec7e105f61e543a6875108d61ddc37e8cc306b21ef44b587b59f16257237ec46b0df91d460d987770fde492c37a8f8b12ba20ac4b588f30f7a14549738353022a5ca41e0474d895a156c2b3941903661d1e2e986088dfb276c5d64571a4962eb2234d37f08d112b625696d10ae11bee26b936e8a071e2c274c5670eee257428144ad895a0c342b387b108d616248c244ad89d212b427191a8895b1bb407f879505f62f943f091d70fde12b437a86fb22991bb6925857089d315c407f879505f6) (q (ReplayFast.packedGroup 6 0x483e331866117b5481e9698350a40b0d6460352039d12040473651f186923a2a8e8c6c30d761d0407594de9bb31d7c30d861d0eae37643e851378c3a188411382089d7744dc75d51c58076188430f809b020600ba8d2c0c9233f355c05e519d819256c46abcf7b19df21940cf44e39aae138c6774e879d0e3a743228e8ea3371d5c35d91bd17c944de9098eb68f0b1e146e6512d8f3e1c141cf9714a05f56bc73e4f939d863adc3228ed09f073e0c7ca4f8b8c3a1884aba4f5b9eb618947714f839e1a19147b64f5d9f2a3d7c3128eee9c2b3a4c7684d1d9c2a3c5a642cd1d190a0e7c6ab4ef78d861b2c77b4f578dda60a4a7d44bf883a12fa788c4351e213ce611b8dc49e2308d46164eff8456081a77cc43518593b6e11392589db31d7c3ab87d29da73b643128ef89d83314c3318c4a9d273b0475a4e1f8632533a3cec79d0c91311636586bb1889386e1188d5d086a120a6f1c6210c3e378a70bc2f710553856736850f1e21383e35d95a89bf33bbc79282651c8537c603d80790d31378e32892969bc31c8c7924ddf845a07aa6eecee90c4a3d726edc0092d9537663e9843525f5373e0848eda9b8f10d434c4dc5886630b26dfc6c10d921cf26dbc0fd2ff64ffa5ecc66717b136d60678db38296067a6d4d4191b65369e2188a3d0b25369621892b69b4750645e14d9ba14645fc2f5918a9b27428c8c285f322fd36362f885ef22f9361621796649afb1e3c2e085b50eee10fc2b595489af310fc3de4d738d221a4c0414d718d7258426b7c4f5274935b603680690b1535a638680510096110c9474d658e221ea4bc84d638e1a1afc243873a9ac3109c218849e9abb00f4afe4d47845208126a2cb77030616f42d64c838ec648123edc79703f21fec1d2898112fe24fc4528c830fb5350eb9686f10cf651fcb52448d8292518a242c48d090934f608093e49a730144b274d33976e17045f14d2b82b6506a681c9090af120362e9880c984f1c146134ced84660bc266fc6f5049650e48de4ccba4c2493c4b74cc7884a102a229c0fd0fce1b2c22997a48b671f9cbd485b2998b0e54b3a4cbf8f2e2002403c7610b4e201a65ec4e72731319e3099814988b02bc2404c2d8c3a186c34d4c27873e146c0fc92d50531306e114927a97eb08dc1bb496b846207aa47ec095005d22260f897b3111123ae07e82ff2ff6554a3dccb6d03c22d623c4d1ff09b31974633865681fb306c62287930ee6331c2af80fd0f7223ac18584d911fa309a26ccc1b198e1e2426c8bf516f503f66638c1b01fa30b43c487530cd22f745b28cb109b22dea47ec5b50b7e157c272879312d625a447a88fd0a2a5e149434c2987ee513a475cc2911d5309e6139418988b32f43c48c1b198e2fd46224cbda61e03f262fcb6f03c22d6a622cd0903c234e2543c047150d30ee9878d2898631bdcbe24c29987603f2613cc4501f92fd661880fc94a7122c1ec4a4f8e124de2500c6eb281903f607e878917c91e2e22386e908f11e166138d568d67317c5bd40fd81fa147450040fd8f122eb45278cc701fa16f460d878b0f0a1e243ac93a5171a170ca0c855f0f1e30a43594a4f81fa23ac2e28a0181fa16f460d8c2d0f121d643a98b65175a03fc661828d0ff6316c4c0974917ad23ae3c48bb88d4f332c69546a58e1a127a135c27101a209aa2cfc12f0adb572442c456ba4da4e5221fc567283106feb7c937681fb306c65e8cc728321e2467680fd1a0633144be8911128a34cc5c640fd998e33b42738bf5197e306c3c78c2d0f121dcc21f8a53149e354cc1886d90dfe19a46609511183226044bf897d0ada2524490891b122253bc315859f0b3a0f7410d81bf012203f4353443f98361e2466f8cc719da139c5fa8c1b197a1e3c3ee8c2d0c261e241858773130225fc4be8949124223dc96489112f02167c4a2859d012203f435286ad087e4f5469e86691982306439287270c5615ac06c84b9043e06fc4758875102a07541658a009a7b1e245ee4cdfb0622f725facc1b198e32fc65e94190f121d645fa85b919be46a46a14cdf998e2fd42dc8cde97eb30b460d8cc717ea1e245ee8789171a340c60d8cbd198e5064699c4d70dd21e2c3ab87552cfe524422194f704a25d4432981f69a0732fc3c48b7a99db32fc3c48cdf16f52fd65fa983099bf1e245dc875919bd3396202849e99bf060cbfe979c999f05440d4928906c1333607f8b64999703fc6814cc78f122e7a660c78f306250fc7644cbd998232f2662ccbf18361e3c3c487f90e0e330a660ccbf0f1233043fd8cc396f64f5459a4cc198361e3c61687890ea625fc48d8b9f0ace49dc764865f0cc62f745eb8709272219542048bac997f306c07f8cbd8f122d92658c3a9247132b626b860e8a33139c1ef85b90a3132ae89b90c0994303c40a19434993f0f7ca86889099070d441fb975e99031f7417d91d1244d31ee3308bd4929b1b642da83df08762514257894c98eb1bfc3ff4c71859659da636c0f318d7052cb154c6989ce5dea633c42904621a7a62dc7132a7d316639a86d4989b078469e4c498752481c364880e988b1d4c99147198e322022621c53d0b1130c61d4922e985b1e2c3c48bce98535cd4c324c2783c234725fac98112fe252448d8bf498432cd41658b1c98371e143c48be098331e3ca299830982f36dc6e286631b7d) (ReplayFast.packedGroup 6 0xf41be8aca85ab023c0678e35019238a492c8e332b163c74720848f1c7219140258e010ebe1dac30d861d05aa00ec0ab95730926153c6d2822d17920df63128e3085ab5edc047ce3501ae0314366876d0c3618843ab80392876023c7968ee50096024c92c8f451dfa0df41c98ead0aae0b549449321067639d47a9831b06f62cea1c9c6210c3650ec7728e0107b61b2c35d89891cea567412c8479016d0b5606b808f1d2238d470086210c3650ec77282d50c4a3ddc11a8f2d009600e4049924d018a1dac3b681130726214443281a30246020c21a94c28727035c0478e351e5a012c01c8093249a03bc92c8efd00b60314097834926423d4a1bec0d7011e188471a861b28763b9479692591dfa012c01c8093249a03bc02d887110ee212c1be8e9129820e4c1a38f5307623cc21becf450072119216ac0d70c4238d430d943b011e3b9479692591dfa012c01c8093249a03bc7a2805b0d9a1db416a8f5323420df4438887710960e4c7488465a512493c73a439380b60d24a60437d83760174062861b0eae56dc0eb8259072a02dc99d8d5085ab38d41d8808f01ae38d479692591dfa3d14310861b28763b9402d805d0eda18743ab8f31066a0c5466b95b710e622b41b0959f03f23d4c1558c56826f016c02f8f2e811f0324730848f0d7638d40478757237a380402589890ed6124c98180390126493407792591e3a188430d943b0192016c3af861d0ab204dc1be82d51cca39ec7348e6b1ce61894322852b1bad0df67478e9685ab016c700861b0a22047442288d71b7638041ed8f5b2bca3b4a09bce9d1dda4e4473e8f4b1ed614ac048c31b08c9023e77d804b0072024c92680ef1c6a496478e86210c3650ec029805b00be01740628e01006e1d7c36186110926123c77581371ed63a747848eb11dda389c1e29289264206ec73e880f1eaa466c3fa87f705aa046c422884b11ae2174408887707f2024404791e32b6e14a42e289310c4e05dc1be882c85ab39f4310861b28763bb418d8f4a826f188471a861b2876024c249848f018a04dc92c8e010ebe1b0c366876d0c3a3a947518eab2bca06ec990864511be203c1c98ea916ea21fc8cd83a3298d04de3108e350c3650ec78e80931df6124c2478eeb0eda1d5c3af876b0b66496402e80c51c020f6c36186cd0c3a37ac990880f0726466c061828d026e3b4c3128f5b2bca3b8432288df16ea21fc1d08200826f123c249804b0072024c926875f0ed6186c5d985c50b822e9c5de854f026e130c6d282d528ad37ae700861b0c3a3a1474386252b0637aa775ce3524b2380430d861d1e0a3bac7b48f910c4a19145e44f1d88664bea77dce350126012c01c924d01de3a3c92c805b00be3804249848f1e3a3c1477d83c50a563cbeb1c81309e3b1dac3b6812b022603bc71a805b018a3c74abc812f141a0d1cb2882331e6e14ac7974f1d9c6a017c42b885111ba219478e8f690bca068a78ec12b1c020f141fc95e50a5628347c8843125f53a3e095805b00be3804249848f1d1e3d9c09883c52c7138d606a8f1b01aa38d490980d71e2a480c025803901264934077939309263c729c9c5e50346219442895790a3a14ac6638f12a407012c01c8093249a480c74493031d4e4e4c9ca80992747211c9ccc86703454e560258039012649349018e010a223c6a9c9c4931e3a179478d53919cbe124c7c84ddba58e211c6ed80a8a70b5084b10537f88224a2a99bc41525154c8615580c29ebf5e0c0904e019ebe5b2470052578c361884779943b257d47c606f92569b3f3e2c8f84d9d8ebe1d5c6ce87cf1b3d4b0630d861d0cd2199c5665289809a4a22950c77d258138067af861b0c3e58c47af93371c0138d606a80cf1c690cc629383309c03380495051f18092011c77d4f659eca3d9a700d4c3033a1b0c35d860f26422f0c39d8e011f293cb606b95ac9b5b36b43318daa9e573e047958f6a99c73bd48f88f2c99c31874ac68ce3241e19a4670537781f2090a9b5cebf1d6a496475b80ef1cce3a0c1a494c11d7a211492752a1a5423b52992c23724014a867af96c91ebe4c949b581b32541338e30e8ce32b194a8635d86c30e764c847c28f791f2a3e342f692a0a6d74cdc7af53698db25d8a9afc14308c9371636186bb1b8a0edc39e5357906a029a4acc14312b14d362cb852b28c54cf63af861b0c3a1d5c26b86030d2a4d843e953398d861b2c25152fb8c36187497d533788564f8a97dc73925f54c9630d861f2c613d967be85271d2d37867ca8de11ef13a3e7c38f670a563a5a506ca0d1eca14842928e8e9ecb3d942958e94a6270564a0d5303809a042447e483d810e583c41e80a6a5c71b2c36184a4907320e4b2c52d5971a2e7c969c5b917714ade3af876b254b01340288554a52b1b2c35d87572529382e7058dc30b6a37da950ce0117854a560c88481237a25e2949c04b27e138260a280f91c1133be4288ceea51f10c42c84e018c3618747005289820249324f0c6cb0d762782943c1012b994a162f296d2a38b012c8e24cc78c3a187c663527f8ae610fc2bb48fd8c42187c01c88fca4b3089c1539258a4f7021c053525785564d9a927c31b0235491e2fe858a9b8b08dc3e68dc4a47b035c0d05239808e085c411522f8eda1d5c19b9590a44f09a4a1e461782a20b4606a861705a1484e06480d51ca1)))) (q (q (ReplayFast.packedGroup 6 0x26265178611147521fe9de887e91bf28ec510835915f121fe51f8afd154a4f54512835900e601c41bb803b007200fc03a902d033606cc2c9482d83a616e41ef90ce902308f498d480f8ef64d123fbc6df03a65ce23eac03d007e1bbc3ea47f58dda0e54abd47d5af7218ec3c1869c8d6b0f7c8d1462785ae5d52308c7870d6916ce12386f52b310b0e027804b0da61b1c161442381be6042129c42304a514a601880432afd1196a6b946b2ba10e4e18c903686fb50fcb91424384ba2082089c6df2a1d02460478e010ed61db430d86210eae090c0488e830322063474b8e6502263a3428885291c92032c1be8e891d3a50ec74291e70c4a3b721bec091019a032c7488f1d1d1102461218091011e064476a40918486023c02d805f1c0202440c68e671d9603c4288811d108a235c1be8eb9019603647258ec5091e124c76196011d990df60478ebd1cce090c70083db0eda186c310875728760e4c75a833b0b66392a048c243011e016c70083db0ed61db430d8621022614a40488e671c9603c406680cb1d8a3ae4a1d8f1d226e3ad470a8eb71d7a0c6c08d946b2b6d02463b5876d02260df4121803900b61b2c30d86210eae059c70785b108ca033406587d50c0610c42c5851d0c2250ec78e913723ce189c73c8f4901223ba2313ce0107b61874705897908aa31149268051205e014470080f10a2253245078f4306363b8a308ce011d4e3c6c73680f90a2251ca232ce0102ce14a430d86211c8e397428884652876394467486030862162c28e948488cb38042948e5d0a223954707876d0eae479c3088e4c86fb090c700876d0c3618843ab837d28760e4c3138e0f23ce119472d8e471caa39342878611863632ea232c76d04860df41c986110c4e1d5c310861b2876479c7078e01019a1f5478e84651f0239dc7738f471efa189418d956e8fab1dac36585b11c020f6c35d847925aa3dca232c6210486186ca1d8e012aee331c78e84651cf239a4ac38e7d0a16598a232ce0107b6186c28784651ed63d0c7718f5b1db9119629384648c4f023c02d8e011d8e399c725850f01e2033408e8ec5108a55dc663885128f23b0a308c6210c3650ec70083db0eae023c3b6818d1d8e399c75a8e4b1d7a0cec28785b3863603346598ec51e3a38521c9c6210486186ca1d808f00b603143b5876d0a52044c0c6936705564daa1bec757011e1aec1be8eb91d8e399c06580d91c963b1424795771d86149c8de846486fb090c3b5876d031a383c0898529072616cc72d852706f916ce28e80cd01963c5478b8cc70a4e3c4a1c9c5b306fa03340658f152aee0e4a1bece511cae0df467445b38ed61d7c1fb85550726032c72384651cb514a601c86210c3e4a4a232ce010a1e36821c9ce0107b634746d042439c86034412184652aee331c2948f131d123c5c2938e0107b61b2c35d848107263c6a294c465048655dc6638e43018e023c0628e0107b6186c30e8f1d0a5216cc89b83b71d06392c7638ed11d6e3e4c76183490a4e3afc6eb82ab1d264d9c79081928b6714a472180c7011e16cc92c83b71c9516ce29484651e3a090cabb8cc7011e016c02f805d1c0216cc1db8ec71d6e3e4c76183c50a4e0ff4b1e88df001e571a2d9c529011e0edc741452988ca3c741219577198e390c063808f0ebe18743ab87d5226e14a42d98e951d3a3a2c74387b71a2d16ce89b875f1e3a1d5c3ea9577198e1874ab48d171a0e3c042938a0d0926395a294d1371d7614a474f83471e1914a689b83b519c511962948e428487390c0698f790b66390c06880c71ca2123c23281670862090c30845b388ca090c72180c70b66123c73045b38b663c7489b86271cbe395c3228e4e8b673c742189137076e16cc313c167086218463af876b092615642c545b39c02186c30e8e491cbe393c72983471466344c51886251f2e08b472644659c860344063808f1c963ae4249848f011e3c7492c8f931da23b0c0258e830862031470083db0ebe1dac30d861d1d9a15642958dd7155e3a4c95a822d245e058c6d242439c86034406380d3011e38041ed86cb0d76187412184650a52180c66385fd1d06392c75c8ec31d963b3478e92590a5611847c984811ad514a60698f7888cb3de43af876b0c0617f4725848f0ab1090e3af876b048617442a942439c860344063808f1c02090c23285b30c2214a47418601141a0e4c74b46119c0218747638e5b1e2e180478e9259141a3df478084611ad516ce70083db0a9f1b2c35d84808a53177c06880c7011e016c02f8e010c3618742948e4b1d723b0c78e9259078a149c7c983fd1ad6375c46b83df120a15ca294ce010c0228341c98f8c88cb090c72180d31c020f6c36586bb08fa3a447b18f710a4e3dc47008f73072711842858d588487177c72180c701a6017c70083db0d961aec30e861f198e58bc23e8e911cb23dc47bb849b1eea14941218ead238a39d42878d9c84871494700861b01f2090c5d383df17010df6abb8cc685ab46ac4bc408f80be380406780c91c6a023cac58e291e3a49647208e33091e38e41e2864505aa38b41be8e2f01f20e4c1fe94b72af10e4e2478e390a56124c71f437d9c02123c71c83c5238a124c7158e3f0a5658ec47442d5819e023c71a958b1e3a39040648e2924b238cc2478e390c8a0df40258dcf05a90df6700861b0c3a) (ReplayFast.packedGroup 6 0x1d422c86110f621a7c3c789c50e0e00ec3ba86d90cd25bb439395250746255450388d5072618aa186c45906262714383803b007a5264519833306a60c343c785b3146a26244e487750db219a416595248b670c4c4e283a501fe29244e58d21141d0c3601e803b08b20ccc519831329324b844e2870700722f6c4ef8a39149a08ec16583a512e647941864459807600f42d98a210d5e1164189801500de00f4039862705e242c2313c62715f21de41898aef138a00f401f89fb15ba1bc44ff863a8c4f116401d803d0c4e237c810462780de0c4c00a80730faa0bc43138add0efa2bbc36c86af08b227143838039007a28ec3cd87fb13ee260452889491242290c31687291f5e117453848df8faa11644e2803d062e237c1d88a3b074a43323eac6af08b200f485846af86262bbc35789c488b30c4c57789c508b21abe16289f888b31abc01d803d25b60c4c57786af08b2278c3138add0db200ec01f89ed12a21ed4312903f0636451222cc6af06262bbc4e287070fba00540378039007e01cc12c823b0dba074c1788add22123ef4791878313e61f544a98a7108b24662357c03915f21abc7de975513c6282613491048d5f0c4c57789c514122b7435796ec941301bc189801500e60bc457789c5007a00fc37893b30c7e18ec510877313ff197cb6d8a3a93f71de4b6e8a3a93f30b2cbaa89e293e700f401f97b90c7a1b5cb8649ed938a46543fd8a3a8d5f0e9451d4313862627b401c86af13e609947e449f393da0c4c4f8c9f10d5f00e401e933486270c4c35789bb2a8a552c4c7c07100e626164c2837711bd261601d803d062a0c5c81048df807600f485f831b20611abe4dd954b131d16ce07e8333238628ec1b68a5101fe2be2189c9c513da08ec38e8985062627cc2d98add0d5e237c57549f785ee34ea46fcaf90f1e28843838a3b11be0e9417a971293e70c4c4c28a2113da074c4f8c03d21950c4e4c289ed007600f401f86112a8a4a447a690cb207245143b9831303a6282c284c3df14110c4e3ee8a1515aa2a2418c83130f1e143c284944a930b552c4e289ed04761c1c5198a3b130a29424f7c775007a2a4c85586250f7527b6b688039007a258c4f149c5938a03f400a803b007a470c4f689ef01fe4b844fd49c5802a27fc4e296d113f1271600a89f3002a27ac00a89ff0c2227dc36c86ff0e3a1df401d8039007a01cc03a89f1138a0a041628a6113f61a7c52b878f0cd254941c9c315072529863c091c093e300544ff861113ee00f401f81d321a60f7c92589f094af00544ff861113ee1b6438e877d0c261f7401d803d007e01cc03a89fb0d3e1e3c33494f10c56407c868892d0a12542a522c015138a1fec4e44a43807200f41259564947f092cacc46af8dca00f401f86ae946703f496f4a2b85ea265200ac015137528164c08921048926461ca81d307be430a4acc0fd272d00568d7801490ff278c30889d48fab00f401f86ef0c7d1ed637f87268c4f00f401f89908b6700fc56e876515dd005e0228958802b1ed43138a050b662734379887f145600ec01c8017002a06240cc47b58c4e281401c803d14e2278c12386f705ae0a12313c62715f22abc5108a0514e22a7c01c803f146629443f482510f6a01cc03a8a3b15de5b7c56e93410fa928ce1bc8a32945f1e6c6404a2b8de600e401f84470901189e50286270c222b54530861115121bcc517887f84a20e9c1c546279486189c515887f1413492c504487f8eea21fc3c786e10c2200ec01c803d00e601d4aa58333147e1a7c1a986ff0cd253c4a92826304ca3f1a51fd54b27aa28fa515ca572ece282a313ca43148a189c5154a459606074c1858a4300e201cc1bb8071007600f403a8593087e407486383172175290e5359767143a074cbb38a1d14860e54526933b0eb64e72521ca97007600f401f90c3202a14448644a059576290c62b85b3140a277c4ed83df00e200ec01e803f00e60ddc66b8a1c940b16cc52183df00e200ec01e803f00e628144e481e113964f541bb89c706b240a456590b6940b290c1ef887f00e200ec01e803f00e629145d38377140a335e0e990b720320c5c8614ba787be184401c803f00e601d4aa5869f174e28d2522ca4307be184443f8039007e01cc03a81e1148a4f54aa58a490d3e2e9e37f866919ad291652181e107be184443f8071007200fc039807506ee2e9c50383a726b21d6c948869f1432291437f8cd7ae7a3f341339142974f00f401f8359174d315e55d8a430c222b545178c45874e4d643ad91ac974f074c85b4a93807200f401f90b71f7e099487e4a4390fe2a5c51580ff14864f54505862790fe03fc52186111512189c4e7939d2dbe1d6c9488a92960700ec01c81b303352aee54f8af90eee21fc3c787dd00e200ec01c803f00e628ec51993d514420ddc46f8b0315763efc7d08e370a12143cc1d4b0380e201d42c9980295772a7c57c8a3327aa237c039807106ee00ec01f8075205a163c58191250b7254b455d4b0388c244c2565c31b22312abe43f93d514a203fc51d4a45942a19a450c49b5808a4d424cec039007e3f648b8845d23051d2e3a5927c932b184c968487f90fe476c58191af10fd26463c193b090ff21fc4ce89b5132a07844c84a3f9492078451a4a33947607845284a3184d2271a517c98903c2283e522861114a1)) (q (ReplayFast.packedGroup 6 0xcc255dc0fd0766062c8da8a3906661d8c3b7830106064f9c3e8816704621a44343896b035e57ec0c4818d140212b41d74ab59f9209948654aaf8fe228444b44aa58fca601254fc01508624a8a54bc147025d2a4e2ef8d7c94df1e9c537430d8ef60c32137c70104dd27fe02489fe95131f7c65e4a87819e376a53bc0cf250929c617f8db694d71dbc6414a31806a2a1a353d4190d4d279e37092a08da31b4451840a18142279a4e4c04913912676b64899c924716dc49149d38fd2274a3fac23d0fe92986219933c8a331dec28c4a478dbe291a52bc6df193d28561ca8a1494a31b7cb9c4a4d81fa47a2003c143000d292607995a4948b103cb194a4385fe0cd2211c2a7084528fe06495b0947713dcc294a3981fa4ee251ac0fd241528ce07e94ea867703f419d433781fa0cda2b8c0fd0ae118a62dc862884df1b7413747918db25c3a2d0c7910b4111ae374846a94631b049b84a258fbe48aa510d3e323f128763d68c5a943303f48f34a158efa49e2508c7792a091c7e3ef871e941f1dd4a7840a38d96028a505cd911c0128261e79480940f005421a82351f2d00feb6685eb2f11001e078811a800b1174003883301520014006803e93ff035c9bf49fbb0624c14a7749f9957a16d455149f38d721afc25149f18a2203c40a194c893df1d4c3ac855493db03fc4cb49eb928a544c37e49e7802a0954b3e49e19c020f6c4f044658376119219cc0fd0671278e29e93c093bf3d8493f49d993b210fc5e1855d175527665ca8b910ac62e724ebc1530bde06822a5c15b027204f42a594d493ab1ba4978861d0eba4bacaa7829f088655724e7c01523a9273600a8af0939714acb0c49c9882a21fa46ec84111ba02ec00683f887cb0f1420783e483ff06ecadb866303fd271e117832b2aa252ea4e2c3c50a22580a4ddc163025203f4a5d842d0b1e58b43e2965707a60c9a4cec163085a164c2c587cb0f8a1f34b258327297613dcb2b498f82ce17fc2c9858b0f8a592c29983269313033c06b8fd0930b01242b4855d2c8d25ce13480aa92a7105c20f916492a31e4c2b18ec8924712bc3f585bf24da248cc42433581fa0cd246fcbc716ba0e845b8487f806a50a23eac43f1b46157469b478d82b24ab2313c1490261184612882ba8b67005404192b5046a1f42284c01501da474c95a87d080eb1c54b96956d2e4901ce00a804d1f1d01c606680be80df0d0cad1403f806e117420b9374802b00544dd403d8f46202201dc7a3264500e6a7d81d3116a47aa00cc48b273d005601d803d00324b6403780192a8a00540398781237a1bd417885b313d6271c3ea80388033006401d803d007e03f419997fb281e1d8c35c880907664b9a01fc5b316061844038803f00ea28545088a1d0b26282c2b3850922d916ce038803d00e60c2c8d785b30c4e432c18c83772239189e8d7830b131d16ce8d7830b00e200ec0398985207100e601c803d0d5d116611f8c2686271df4a0342398f26275a00cc0190472492c53b42398032116451291af15fa1844570803d007e11542d98af50472279c0e9831321a516ce22a8b030c2201bc03980750e3a19a434f84e11339116600c91af15fa2c0c3088ae100de01cc03a954b2ece1a7c2708af514ee19a44ce43938dce1c2c39e4313803229dc1ef8aa4861b16e493a423985d65d5200cc4590c220c4c4e28707072616cc37a8a612eaa56645ed8ad5058a092c36c8a4d07460064573866129ce498200cc4590b6629841c9830d143a1bd4acc824b149a2a5c17b89c50746184456a877d0c260c4c5ed86d90d9208e4baa82c50e0e1f7400c9241130225fc9ec92c90f5a139455a401988b216cc53083930dea5664364801500321e343cc937908122ad22d9c393061a116418989c50b6621fc4ef86270f0200fc8de88df2289189e4a88459072621fc4ef8781138a0c4c18685b313b21b6431387d50e0e00ec01c803f063646f47d1903f0de618944e68a4508ba53824a8c459072621fc4ef8781138a0c4c18685b3007a00fc86991bd11bf1bcc4e683df139d21fe4e28313061a189c3ea84590b66074c4f847d594320b2c4e3462786260c34037801500e60bc401c803d0c4e271c357d0b114123ef2313c06f0626005403982f1007600f48589025063644122d9c06f002a01cc1788611007a2b3c4ea8a15059642c443f910487270c3422c86110626271400a807100de00e401e80730f620e4c1bb85b305e2189c56789d5142a0b2c1ac90fb215609a47db4627862627143ba86270d5e0b2cb6e89c68d5f01cc03887b106ee00e401e8a1913b2074c1ac90b304ce3eb2313c06f0626005403982f1138a1fec4bf891b00e21ec41bb83a50f1e5bb450c89d906b227ba2d9c39301fe27141d2830d08b21bd4baa9599058a092c2d996ed141d0e4e22c83930c4e1bd451f46278c4e1164039831300ea18443d8869f0f1e0c344e28707002a01bc17886af0faa262243fc03b007209a418d8f9e8fab00e401e87750db219a485795251f76440c18a8a308d5f0c4c51a4627862628d41629755138a0b2c4e4439380e60c4c03a84590c221ec434f878f061a271401d803d0b660e4c16282cb2eaa21fc4e589c70eea19a41d189f72de60c5418b901e8b671e3c18989c5007600e45248a1907460bdcbf0897d116e490c0b6819887270c344c480730626) (q (ReplayFast.packedGroup 6 0x25ec4e782ed077d172e36d892111ca118c2e587249bd71e946f54e7b8c1218140b2c16501d6273273ac2471ce7186c37886d49cdb46bc5e14e6b8b6e5962734d3e10ff50056025801491a30f1446588d129420fea72dc42b295d39661e296029caf088c019814d29393956019947c9ca718ccb4095e89ca30114a5680bb0002205a49dc05108524c92337c153297919360e1864d009e10bc31991ff0cde2b5449d4e4f81e255e2726c1670b15392e5b0835917b5387603e984a9123074c98d92dd112138662ae8ab70b8647220e5c1cb04112ef65a28b71162a3d5c5de4c39a0ce0d2487b4c25987217042e18c24987330e42df8c2e9a0b1e6c3cb87991a0937f62f990789be7037c0414dcb8e2e00f26a5d08d225e17cc8954d118c665422679c04f0456020a129c25330020fd2631cc63262d31e60f7950906e61f5a5d8d1c918e900e617b839500710c260c4802506112cb611e8b2c899f133c2648082974731e45d18bb098c71e9c2a88c630f9e10249b04c7997462f1a5d8d817176119d633a836692670c4c49991a2977725543da4baf80f60204178426584ca3f125d1cba3177616fc5d74ba38b8617045d14c638f4e5f5c3e74c5d96720e9459043a38746352c688839f18f10e8e1d18c63074a33ca1d1c3a3074231726e4c3a1166d36f61d1839f16cd361e3cd834c9af3103cafa4d15810201f42c54d0d92fe32fa33bc625083619da66fcc9305ea33c263ec2b309121b524f0c9e1261931be8609117063240ca630c30103d5316e0db81b518b634dc2c286030e89316e0db81b518b634dc26e955a88a7137c26e89cf0fae1ce41df445188a2114a623c7052fcd27a64ed89e898471ddc6bc49e993d225d45a84bfd8eea235448d862b0f76073c1a9833496030d643ca87bc93d3475c8d78dd513d12bde273843b07be22445e58a27126a179c4738462944f0f7c9a1889093d325d45138c4713d225d461c87df0c26314cb688c4f0cd2308c2738aaf17f9289eb6889e912ea289c6f98e191c3a492c6c38a4102da1fb46de83a7224616e463e8d1512260b2c17a83590f2a2a2479983b11e3129068d687ef0eb650aa513c97503a6289c0b68a4115ee1fbc6e586f314a2365a57bca41144e05b40e996d112ea2bdc3f78dc90de629446ca4af78cd21bb449687df0dc2074c30996d112ea1fb43f783a70de62bdc2738a1114a2340257bc7df1ace31bcb7193d694835b444f489751bf637f433486ed129225c4b728d0c944f25d45f196d112ea2f7c1c786e112ea19a437688d5129225544b887f11b4a31824f4c975144e0c2c0c18c83235e475cb688cdf00da01ac03489e926122b8c57b8b0114821a7c1bb81d30cd20d6485e4a2792ea060c641942d144d2fc62dd8bf09c9301fc9dd4e47846208dc19c4e3f89a20b940608e3993e61d0216cc0c105b261da71bd79115d136e617b899499b732e466d877f1b7131fe38186ff18fd0f4e21783d307e1041e2d881070251387e0798e1e9c6b0cd418082049c6703c4ad24e31806203449454e2f8292104c293927e9c5b034cb1046ad8f1e17043fc41bf88761bfc97481bf13011aa635686a92ef12326b12845d119138ae07c81749c53186c3c187709c4f1bc4b524e1582c6589a705c3a3285d378e1dc8929845a0cd215fc251074e0afa358c79b1252245c2e087dd0b6a139c2ce86ad0d62200454e897c925317044c189290ff92bbe1d387a5273a1d6c3e883bb07721a143418aee9a331e9433d8d098f061f42494c5c1130631d4494879b16c124a668c8de32da2260c2e087fd12521e646844d19ada234626f1d6d10b82260ca0e8de31a3537ae3c0867f25d6553cbc892fd0f9e10c40b485089bc717044c189289a3317044c189290b82260c65f8d189a134a746844cbf8e0632fa6edc1552b95375e6d18b949b9f1c34373873a9b770894bc647f585961fd26dbd1b92c1d025e04b80b69b4f10cc27041e7adf6092c17f94010de2079cba547bf8eea54ac3df4da585965cba492c7df1249368605a975727352b4e1a38e0895730ea497c4a95835e06ac69b4469806200dc2dc843b0db611a46d04a698ef653a252bc0e505e1292ec4196a0935f0414b90498b935e262c4dc4a1b8f9a0f024eec36d30bd262e8d7898b249629a24c5d1af23ae2b4c4c5803314ae2ae44ed8dd51436277464196d11496483c6628da494af475c5698031006a295c54a4da585ee279a6d0c4e72f01367619192f704e1364607c81729afb0d1cbc24d73ab3a0c6c43b8d6b9096001a6acc213068e354618b94ce802b00546d24d3b802a378a69cc0151b4d34de00a8d7288a700542294d21802a34e259ec01516791d1600a874489df0054277460d802a183268ec0152f4d345e00a972889a700542694d13802a5c22683c0152dfd28f600a8a3c99d300547a04ce3802a4aa2126c0150499335e00a9566997b005495a4c9f802a4aaa641c0152711194600a8650990300548e94c5b802a556234bc0150d2d315e00a948e984f0054a184ba7802a4caa5aec01526912c0e00a932c95fb00549934af9802a4af257ac01526292bc600a8f1e95df00547b74aeb802a3e5a4b0c01512c125ee00a897a95cf00548e54ae1802a4aca1c8c01507212b7600a926295ab005492a4acf802a47da565c01523d900be00a802e8107005404143318292) (ReplayFast.packedGroup 6 0x176422183a9100a476cacd87a30b661f9438e80a309464e6c3e5842721223af2709c5d91bc2473c2d9901d04b21e8c85991af1b960ea440291db2b3602547d695ed0fca062481b89791fa200a41d88eb104fa09d4c2b8f310daa125c7cf8e131f32459c7fc917321aa43b420780c9146137867d6819a81471f4405181691a42128c8f88af31bc204427d6c5b3031a42f46e583b5215d38861d987d08b67174c2d9495392a654cc7108faca18b423482583472111371e23d86f323ae11fc22283f08b671f9438e85891a2a473c2d984310b16393438b81691b8e476c1e090c39bb20bc413a94aa9b8f16cc218858b02c639340c94809839208122d9c5890f46473c68a8d6d0b661c748ed8dc72b36110c05a82f1218605a44e78d21085a20241de8805094520261d997371011430e38e858923b6473c68a8dc70b6602d4178959b0782110c8e78d1502ce3afc69097370945371e2c491db0f46473c68a85b30fca1c749e38443218a371c86187cb07660db44d78192a18b0ed417886f70326385423e50c3878216cc85ecebf08f542ee0a1814d20a542e622196a09e2b035478a50b78dee0a1a855c14502a2414a82ed06920a21c8c83050478e46457a7d0c349068e448262bd059209e0d0482945b38b66419a56ac9db1baa3c4c09445b38fca1c743d191af208e173c2ff85fd0b0a161c0ca819718ae417456a80e500d608cc17390ab0b66376440287831e31315e3d187cd0f8e0f041dd85b301ca201400d8c571f412b568ed91af0e3a417407282f115e209e47068ad506da0cd2823c5d90e3a473c81691af12f2411a857c5d9215d42d63e88105064d42ce21683f50b161e0c96250af9c9a46bc21a90369f4303941d88f690b663e843e8806b00a2120a855c3bd0776039465e509187560bc22d9c0e50b6542162f89532a10301b40348590a0cf174c2c4505da5aa40d2824ce490b21411e7cf917ea07f087c946503792f240d68bf91110e464632819d111204a1444884502fac263faa816c43109c1371e38e861d0c36371c6f0502b81be16ca814ced322fd407e34280829ab303c46ac4bc18e2e1f94205809f01861afc0138d61168e2f0280ec095016d406eb648478889311ec013844927593a0e2f8979e867334ec2d48e82839747840e58338a033011482e44798d761b2c23c4c61866e318419946f98c7a1be280accd7066d3a0e0c085a71d061dc2710c9531c4254ca807c081201d404603d80770b1d1a7621a869d201f01f42c7500782d20dda802c08129613f8611a8df297831c5c5e04fd1a63e4ce27e7c4432e053f360a892149f8f089c0e54fc58d761b341444fbf84ea09f436a4fbb8d7e4f127a3c6b9304135fe33486671afd3cc67988f4684ff1b643ba952b1d9109de13f82769f6f2d345bc83951635388620d841522c12f06a6e8bc0813336cc90680989c27384c7db903506324312709cfb7062e0c5480d4c09981238847094fb7a17240ac18d911a9f5f08a40e54fada2ea103c8b44f479e8e40140a3900e88171284213840a98f731ec5e6866717913ea622184a29f470d0c7044c7b8cd231ea7d0d74d1d624ec27cfcbc5095e2e327cdd49b0949102e38b84a50942112c205495381ae0684434886b104e27fc4a94f77806e035c7bb4f3182963cc27ccd049202242448408d7321093e5e90492b92c1d0cb6196802d0386521a7c7c0872412467c43382cb25953dde20b95329eeb098c58b4f1f84360c6478f4f6f862e3c7a7b4c04f044e020a7b1c49b22153d86a0d90709ebf05340a7912e9eb7034c0638ffa9eab00ccac44edd84463b727a9c0d301ae3eaa7a5c6c310110b0e16196a08e5b035c3964f47829a052c0a190469e4b3ca479287709e8b3f4493d8ffa9e87569c05380871fe937ce0258df29e8357ec05b4f379ef65192799c3492b410d8e1a38362836306c47f080c71f513cc60a88145200d3bae02580db01051cb60648ffa8e5710ac77541b1819e03247cd41ad835a06c404146a18e5a1a843954f2f8be24432775c0e71dd5151e2a384e09e5b087c78f4ebd8782059c75e4f1f829a532c1b34f198df2025a78bc0f92b013c5606580d11f313c4e01180b69e0b5f8c4324efd81e204ca198c04506610b36166928c9df7335c01781c30675355e6ab80ba9dd757ecb304ee58c421aec3b693f706713b8e02493369dc3052c7af4edd8842565a769c0e709c104fe2a4813e9d9b28cc09c4ec7829a533409049e58dd22792762c6f11d871e0c8dd4c77829631da75fc1672c4d3af60d780829bc70da46f14ebb88b6574a75cc7e50fce1772464c417078a232275bd6cf1086291275ac0d3102e3decb07432981fa0ca43b84eb184f25d32756c1c324213aae18b831b21693aa618b83969d4f525c05b4ea5a9460f92751c15d1a413a56111979a9d23348421a938c9d1f089c1024a9389ce2a4a746c30714d53a2e5aa83a5164d33463f88cd10fe249dc65b4c278e261fa48d08c270ec65e421a7c35d069e05243de4aaf8c2a199c5574e899bce143c004801111913a1e0a688289d0b3a147438fd508b63f3a743c45d08be45ba742d16b1fa211848bf4e8387b2335a55ac21b043e42c2002c41700091abe3579335156933b635493f495ab1d8c3ad939692f710ac27040938096515c0498ad507b200ba229c0e519d90efe22984dd09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c282974703363bec8e08ed28e9b1c6c16b8247057a11343f38e730e9a471474c8ed3084a47342de85a707b2194410191908ffb34143fe5191873a2f9468287fd12fe23dc5c68bad173e46445e751d399060eba3ffcc7f0ffd472e5d794aea38b0b5c12382811ce660328b6cffd1fa651848b64be999062fa28e1c9d923094706215842507b12fa66c684c517d23632228c33529ea1dbc22885b097d32fa40cb80e70fce113438685b109fa470c04b873723820f028e1c70d089a1bac5734be99b1a2fa40be98252383132c2688afd199b0584900836902511e1666687849c4b1ce41e04be98fce1134b7398228f0b1e14712438585ee490c5f48384999b33345f051bba2c625e240dcf8d1f0a17bc76a45a58dfe206c2d24db98fc236e28dcc55d2561460625785bb1c3137c66f88da697a32df45e88b51142a2c7a87dc07b00fe42960948afc9b2746048a64d8d9b1a364a851d0a521450dc61b890faa33f1d643b087ce89b734dc3e744d589b61354041519b838a08b49fb4677843a19da851d0a3230a17a48c5519584424a2a6c6cd8d214217b484f5183971a16ec5cf50a5a30642928c3c0e7012d429685285ef230d460e2f085e5214146068a585ef212945d65bb917381fe2d828b8cbe316fa2d9c0f08ba0a2d71bac932516996522c8c0f08b24a2cf2e2c2dd8b9ca2cb1afc3638740999b33345bd4eef9c020f6c7778f0d1ce23d74adb44a38e1a1314251930699f3347c07f8cf89c773804230845b1c75458e70083db016a153a676c5c10b6a139c67651618e165c5a8a1c0e71d4d44967ee8295209d446e208841722c5446638684a8a22f058cbec5103886a10c43a143d7885a0f5a542ce010836103c7b54a5d950a2b041ef8a5c8947575425150f5809601442504457a2f6538c87a437f88ae0dfc11e8b0885cb1c347d442df85be0b9404150fd8fba1e5c9b69298a1f70dbc04140398dc200e27c1c5c1176911fe7c18acc888b111423f502b809640aa87bc405005d43b61a19030888b1114bb450d5855a0a9432e50d3819238226cdcd9b21a6427c2f29180a1a7178c2f890a490171eac40550d185420ab436a50cf9b9243261d28b249c9f0f1420783fc9a1f343c727500b91d204c407c900aa187235c1fe50bdac1e3faa2e4c5c917c1237647488dd10ad210e42180baa16721944338851258e51b409850af81f255e2833ce0f206f40dc7c65049959e5c72823c4f5236d40de69d89789fa303240d0400581a6001201fc0d7007d26eeb6489ba9073104441c4f15a77e3c526e4c39f1b9137ae3738dea9c7f1c3c71f4da58dba36924e2c40f1389047e0a1811e9dfb3f449714e5382863bf264fc2311ca531a621595f094770844b53444b889628ea46ac6df18d11426218850889d71dd4275450191aa1402378c6f1193d07fe10b81fe9073034c41c4ce38da6338a81ac7511789406e8239156a03325e47c647518ea22e7a7fcc5e52c35391e0418cd71c8d3eb64fc89ce9f3f012480c46c58d8a1b3c2544ac98f061a3c3e849f993f22b227ccd3a12c5215626dbcfd520823ffc8328db711d136ce42888651b6538ae0458e2a9f1f17c491e4f33886a1f042c74d7f81a64e125dfd4f30c550ade6bf8bbe85670f6c70082b7056611ba632d24124921ed215dc6b90d820aea605cc0b05963192798c1830bb93c56a3f820d06020cd2709c387075d026e116809a9bc300cc97f4d8b8dfe34146b0d4e50e511a7636c86dd162d026e63081ee804f026c916802702c6163c216871d273e1a7491287530e2e358435f91bb089a162402b934b237a3782684c0e126cd2efe6c58d828a070db41e0444f80560fc2205c6af2b25028e0a28f8e804f028c013809b0a06026c9128761095a1d4c0518bbf08160394013939f0e3a113c30592311a12025480e8eb1238253146f04d09804e0652227d2250ebe4e7c6849347089d102e05180270136102c281d5ef0c161622205c09b177e028c013871d0816140c684440b813648943b084ad273e1c74305840b2966515c81a8dd512f12f0606680d91fd5009e04d934701464e7c0134bbf81364e7c0519347004e066a227c2c11781009e38b95ff081603740618027089e2efa6f0cc7b25aa463263ecc7d013d3426218904895e70344069910c8b9f086c10a90a88b675cc4a458d0883633c540d845a98296051480441898296054481840a3a45a026e2d980a3031e026c05181630312163cb5885a88313026c2d980a30206058c09481891c2a162c1ebc43108f506263d185cf0bfa161423d84492036250c51a81888137419c2d980a302060f5c04d85d90ba62bcc8e7925d01850f5e05185b30206058c09480fd0f461f9438e87170bb2174c68a91cf0b1640b469084351fa2128c1eb90b48b5310b423d40a38ba616242e980a3086216a446dc1690b1516a62d980a30b52063438e84310e2e039c3f291db0782345486145f58192033c7ce45a9814610c479844ffa20e414486d8f332049028e38e80a3086a1f3468a91cf1c9a13fc8ed85f489ff028c2d987e50e3a10d42c588db1c9a37843e68e13100a13fc1e085a91f7d13fe40287a30f8e1f940888095086a062492e838709fe566ca6d932f07ae128a798ce4d0335384e3e683ba89ff1e8c3e387e5022249741c394db2e0213fa051ce131b96473c68a8d6d1bc2) (ReplayFast.packedGroup 6 0x2ac2560cbc31582198c5614df99eba37e458b4c2d80da01ac61651758e1645d2253d3ef2946129a8fcd1570be645628fbd433023d31663978c58a3db0bb426a51eb98ae0d0c87e51e9868641928f3c14702a2412a8f1c6e51bbd475617786c90d822b84344873b0856607a8e9c0e905e147367a382811f7648dc0f64c85990a41ea7d0d0e51f4241628e2d14d229617b48a451758e8652e43a05007805a0fb27a5d005200d2c7e5878b1f161a03fc58d4aa58f563d2c5524b8f971e2e2c8b6cb6901fe2d522a9cd210aa51ef63c795170f7945a610b8ee2a20308dc34f807f06ed43f61a490dca1f717d46948faaa1a31b0496b50c78bce443a84cc033104d409e3a987590aa5407e7008e791d5e56147be4f9b8a7e4b925f9c41d082e42625f7d6911f352fae5f68bef17e607845f550178b0616040414eab8d06407a65aceab202e0c5481346f5ab56092c37a8f471f761b52657c4252d0d325e0e986e104e1323665a8b7503c23232645ccaf192e07846454deb8e1237aa580c779160142b68eb8ca48977104425d4bbf83e239d24aecae1077124ae36c8bbe8b4b13b42d246678cce24aa197c1f9074a1c0c30a82f50f3242b44ae832f114614ac1a850b98f4228aa856c707074a0bd49ee9842a0375a243eb4e238dfe388a13fc66904fd3ee630a90fc9c471e642e2886e981330247114253ae66094a7d8caf90a053dfe3c797e09e331e0c3e7492baf1624ac6d24e878dee09dc23e4e758e265caa739c7630fa5396e33486ec9ca3452c82a8525229d37f638782e32c190b6e38782db2e2d19de0a58676998f1b0c66384a89b7b1afc363873a9b6303f419b8d638ec61f426abc7590ec21f426a9cd6303ed352680d91069a8f351cc2b4d298bea031c7f14d05843e032c7434ceb879e57a2669c22f03d1334669885631a5133368b48b32990b37f48354ad79cea091c56b4893843e224a344c68b0d12020a63fc1c51bbd30fe21593a0982b02240458f9c97d3122439b87312ba92f4e31c8b4e97a32a8c2dd8a72849f3d1cb06824e9723455c2f6915a9633453458c911096fb0aac1d74b3785c65a72573c0ed0e72369a529c7c90f861dc2502c6c10d921cfa08dc14f0235258e7588279004a5aea23ac73108e92376715954d28891ffe0728fbf012d18e658e839516f5028e31c80a30ffe1d5c35d91bd1c022e8c2ee8f871efe142c6d847ff9036028a31ccd3b0147028c31c87fda35e375a25fc8ed097d1ebe2868b948e9b19a42b846f18fae1f4c3c195068d6710cc76940758ca601d4914465199a630fc1ca8d4887e70fd41f980812b8918e60518bc48b4f09e404d44fba95a394440b883f0006510a278c001251909962d390c704ca4402248c0c9062e31b2241c235159642e417844758e6e0bac8c344719c3a04a2051c0a32145115e29388dc8147028c2ee4339828a067a127c2eb0dd6258c1439679049207b20e4ca0518e9028e0518d8c83031acc642417d870a2f7a051cbe9014605f48db8195032e13f4059818102c204a41b484c1010506068db84fd032e02bc27d802f08ea02cc0ca84472faa1f9c1e083bb21a22ebc70e874d025105f60518be90fce13c4076817d0466428c24884c12402066c74c80b5292e0ce4127845282fb428c0c0819b022a13c407682c502fa05b405184470956320c5f485bd0922122c2608471005a19443a686f107760e7422b807d07e25c1424093011c3a1b0415281cd17a2120c32c97930391115e1dd839d01da0b142558c8115f23da45ae87d70cb2364c22b863909c51bc622387e70dde1bc436a8129049e38723a6c301024e0cd411680828ca3475c37983f1090111c605184f1088e320c3f3833908e2194237cd4ad10c91a8659b8dbd16f919461dd90d1075d18e63ff898112423024350445797a62f6c22b91790bde22621c2d17517b5072668287fd12fe246c3288bd317b62d8431c8cd1241e35320c0c4f10302028c6418be90fce3a640c78339005a40548518475016a3a6425584910916525c12781c503925a2431d86590b7a02d4162816d24960eec1ce8d9309c631fc3ff898112420e1434e8728870b138c3ff897d116e0e12328c69d1b150e1667583851aa513c605184c7098213c40cd817d199a0f022d3c5a71f7209a485645a784ce098c7d844f1a146028c5f48e9919061f9c2488339292e093cc3040a397d2113472487e7014606540cb85af0b6255cc0838e991da6039c24884930eb21d8427e843309e2169cba6808513b61f3c78c863d297627648508ffd215618360648d568b4f09f457344f18b6213f43ac8197032a2fa43f384f113b60f0478c94bb0c7913c60cb8c830fce526413b845106da1e12051cbe9089a39243f3817d0302028c85183bd0776169c24984911902396c19c84f121f6345c8e580fd13b652ec12786f90c1913c61dd83bd04921b5413e819b02520db44ec916d23090ce62268d130ca2169c52940a39ce6028a0d8cb910f722eaa051d0a30e9a46440cd8be919060ebc0be90fb01fa392409d87e70916028c1528c810762396cb5f87d70f5e0ce2051c0fd235a06c41e0850329761abc60a91852142418c7fe8fd3221e028c2784edd82aa3b728c8c0e7203943ee72490fb02523bee769819a8e9b1d34739c49321451d360c0817d17d211348e982d70e36091c15e874d2146)) (q (ReplayFast.packedGroup 6 0x4adc1418c2d00a2013c026861d1f123c0c7b38f651561246677b85468ed70a0c30d861d14da299c3318a648c3f01440268283185a4adc52d8f2b009e18745368a6714b2157c78045479c1e286c2a3861f12321aec361873d0d9a10c45708163245e44dc3b54a1b8506187430d86950d76187c78892ec856f0a0c30e861b056e36049078d888a8f151c36186bb0e7624661418a1b1231151e30f82831e22151a52cc2830c3618746af4a1b8506186c30e8c088c3f183c2668e011f1a286c141861e941b0a147ca4a0b809a01441418c2d256e296c795861b12764b045058ad892774adc1418c2d00a2013430d861d15662b44572920f1e551dae70080371daa3e547868eef011e24ec20d887324711b360768431197919de21a958e8c3f0a1448c454785061b0c30d86bb0c3a1d0434a42858506186c30e8c110506186c30e8c1685070a0c2a3818b252e1b2c3b58e0107b60a1430f86030d9a1aec2408a7f009a0244028804b0cee27e44658eaf2cbe39722a3c6cb0ed638041ed861f0d76019c03682850506180c3668547090229fc028804d0c36297433b8bd111b237147a48e971cf2211c7198f348d9b0a14141861f0c061aec53f876b009a01b430d8191031a4a5c72689f90a3a3d2474b8e7926be0c2c18d93091dd1187e142861f0ed50a163b5806b050638041ed86cd0eda186c35d862114fe0a144a9854f22c606340f592970aae28644fc8bd31e91254e95b8051009a380430d8a5b14ba2f447b2428585061d5c3af87cf0ed64adc028804d050a18045308952850b0a0c2ef876b00a2012c50681910509283670083db08f21dac0268051256e296c7b288fd14b2116c7bc4953941a296a3b5ca7d05062a640b3895301d610c404186030d7629fc70083db0ebe1d5c28487d123a208ac1188547032206343b58f491e363cd47818ee91cf23abc131846495333b6453ec28312a603ac71d495392a634ec70083db08f21aec73b4a1b8a163e12198c50b0661254e0d9828291fb379c70048399072088c10b8ef490733cec10a8f0888ff086c7e642859c020f6c7bc8f6d1c863a1441c8e6085070a0c3af8757050a1f4478e847f11fa187e0258efc88ff0a0c3af8757050a1f4478e847f1c020f6c23c906688ff0a0c3af8757050a1f4447e84351bb2161c5704285850623f43af875702d21f3411982851e42187c0768f8b0a12348423f46779c02186c6b68a5d0a3a2f445228f6688ff38041ed861b0c3a3d7423f461f86da1d5c35d91bd050a187c70083db08f2383481b461f91fa1f3470083db050a3c8401b861d0c42187c2ef857d168e367caba9573257e3b540488df912a50a161b686bb11fa0a0c11987cd02d2380401b83db0d965644142956108f234842188f8b1b3e2a1403992bf14363b52142c2831a2e0a0cac886bb0eae23f48de82330f9a05a43d88e010ebe186c7e280e51a42367c542828508623e2c2848073257e3b540488a7d295e297438e8bd10ced29f62ef8aa89437024454c928c850b23f414182d72b223f14acd8efc85070f041b688fd050a38041ed84790862153c07382831c1a273a141c8fd0f9a380c14186bb050a38041ed84790a9e039c2188a7f1436236c8d58fac943723f43e68f8b1de6187430f85df0afa2d1c6cf8a851daa29f473f42838d9a1aec1418e0107b6186c7a48f1b1f123ba46ee8f74850b23f43af86c30d761d5c6638a1b0e7a1f447908e65155a10c476982849ccb331c3af875714361f4447e8e01006e187430f85df0afa2d1c5428d9f1f163bcc76a808f2a660514ab98e9e998f1aec47e86c3155a10c450d873d1df623f43af875714361f440b486bb155a1b2c366857d0bfa06540cd91910506331c1178014955b286c3af87570fa21aec3668e65050e2ab41424e6591fa286c3af87570fa239941b68e029ccb1aec366828328ae3bf250dca1b11f937e60a28e9e9553024470080372a662a660a581451cc919de70080371dd239e433b8f888ed7380473f85110ed529f67008037011e052ca99493b82960544737476b8f621d7c3b5876d0eae3c9473f8f3f1ce23cb2142c6cd0d760a1470083db0c3637e247eced911fa058453e81970d7623f453f8e8901ce4a5c0b092130ebe1d5c3e78a99103608dc4e6893b00e64adc55489f91ec919461b686509d1323f47908161242638041ed861b0d761874310861f1d12040cba2830b2aea11e49418a7f031e297469d802f12f202147b98ee91c7a3d24781845d12e53a269098e0107b61aec23c92971cef29fc80c4d5b9f1217bc7c048fd903639dc6ad92130336186c3af87570f9e187454c93611e3a4c1c47e4e779036484c3d8901f235e4a5c81a4e3b9532273a6add2131c020f6c7b88479250648ac47e8e891c76356c6f3c50b0a2239da47ece010c36297469d87b10d7623f453f80ef12f2379c7be522ba52e38041ed847924261ec480f91af12f148562a4813c955b38041ed86bb0c4208bc9fb4a7d86da5d1252dce010c36296c53e83df1559484e3af87570fa6183c3af861b0d7618743ab87cf15323c7497693609bcf379c73c4f719c02105c20c8f70a41b142c5114e898f6238047be8f731cf23a2471e4f879f0e3dcc2f58ecaa41708c419a41bd8d861aec0de4a4b8e36292a25dc0cd097536b65e194191b59480e8818590958716240514ab18c8a) (q (ReplayFast.packedGroup 6 0x23a23c5c3bb07820e7497744a3809a46ca223c4c50dd2111caa789e109461e2c2ea92288b8b009c9f4453196fe46bc5c087990b8a33fc2af91d72da233ec67e8ec9287e14c22e2d6d117122e048d787990b8a29b42af853112fe246c76491d7170d14c631a9831156e0e742de9419036614c2536c4e50f321f745368d771906475c6928d8307420bec309877b259225fc92045c5a35e2e045c585c50abe60c4660897f12362c044ed90ac8ae319a43c7967105fe0e742b8863497b31e3ca0e943f24ed251e3098669128d2f46334950092bb16042c1895c975351fc71a4ad995b22f7a5b3c0fd0f4e0db49f387d10b0634da5aac4c32c512d1e81a91b706112d060a480f111d21434a384b2b8af615fc57042bda1a20af22a6c54d09421c4c5a34b0f877647c41e04af7a20645d2576c5c516812b6656c8ba895cb0f043e6905c95b317145da4ad1995631bc7e18ca4959b07e48794ac195ba33940174a998f361c1c54c481b89ba206c51c985f024e2b82559cb9b03c22dda558c3a7071e4e74182817b02fe43dc7464aad8eda2e4a554c79527f910f632f843d18f52a6e92f8ce695330e944374a8da0360f02542cc8703c232a2541cb6916aa07845c54a81961e2c4c58681e114fb46bc58d4a6f8cd2291a533cb7b17c22e7c0f08b6494cb25ac1d74a6187624682308c71b0c21023e0478c5894bb023c7cd4a5b811e3a1a3ffc08f0ffd294e0478a5294b3023c5f44329811e0ca223ac08f08e9128e04784a2946b023c7df4a27811e461a50dc08f22d528660479142942f023c63e4a0d811e42d213bc08f04ed282e0478ea68c9b023c3264097811e025a4d7c08f135d152e047854a88df023c23749d3811e274a4c7c08f131d1216047848493f3023c54049e5811e29ba4efc08f2489261604794a492d7023cb734953811e47f249dc08f2cfd24660478a348223023c08848fd811e577a193c08f064d2356047964a91a3023caae483d811e535241cc08f292d027e047809e820b023c082453b811e14ea36ac08f0da91dc6047877090370da41b58a3c8edb317c5db43fd878a0ff239dc6c10d921cea3b5c23f04762c3a3afcbad0b8a2ee23abcb5b074a2caa39fcdfb1a1603fc69f46cb96d61b0e07f8b568d772f645f146ab96a22f8c1ac8b668d531d6c73945a58b8a1692322cd53094118962b38bf0877f316c1df43638b6a0d8a310c0a51a51187e063883c850b01fc1424283828e0a0a30ec27318fd010e0218eb48c371dec46a4617882226121a7c795069d153e8138c628a8f054c4ef43e387c64fd223cc305184d0f8e35586a886c71dec57b4331843e185a184d18317890ade0878308850b02047484283842a0d8a0e8c41b11a106f63bd8a268123086c70f408f850606f403680690122164c35d8757237a06f450d8091011e38041ed895313f2153c0c69296837b06f470781d0837b023c0de816701220a0c6e041d19a763e340488e0107b611e44bc41bd9c1e06f47c68d3b012238041ed89e512f106f60e881bd1f1a23f450641d19a763e34048808f1c020f6c94a41bd9c1e3e3447e8d3b0122023c1418e0107b61db430d862112f246ec23c854f12d63ce450c8e71197502460d9808f850638041ed861b0c3a1884047806b009e014461680911f263b445668e9303d656ac5764091811e0a0c616806900d601b41428e0107b6186c35d861d0c42024456081bd0bde07448b193f70b260a0c6168051009e380430d861d1dce3c043128acc83a306f404782830c3a0a1430d809115821dac2dd8330837b023c1428283143606f428e90808123023c1418c2d009a3a740258e5f028a013c7c48051150a02440208e01006e51847209257251906f61418c2d00a22a140268091009e010470080371d2e3c0c7b38f89028a085c1e286452186205a047c285050638041ed861b0d7618840e881bd0a8e11e421891632b1e023c9e485931cce187c9fb81690a223b447728e93142e32ca047c5471c020f6c8b181d108f210c422a81bd050a0a0c35d8621011e4f242c9865f27ee05a47728e7113ca3382047c08f050638049e485930c3e057473e8e9d0a225b544f88f91263e3daa0dececb011e074414282831c020f6c30d861d0b121a8c9e4851d0c3e3e246d686cb010634842188f671ee63e1c02483c518863a5c0a282b708f206f215bc0491c023e2420d80370c3a188422e8a451c7a235c40b820924ad06f67008f8908363b2c04783db0d86186c35d8621056e1cfc1f193f72d5a1d7c12c81bd1c7a3c8476d883914050f8e700841b006e0f6c6ee8ee907c608749b9475f8c365ab40cd46cb9c02187c7c4841b006e1874310814102c605a40ae8e791e6a3a5c0788223136a0d1c1048f028c3f0a0c77c41d1850a0a0c30e861b03a2206c6d641d18c3e0a1470080370c363e247688f81011e356c20c850b02a636ac5418d3b1c1e46ec61b95330c36188410781d103d63bb230fc2831c020f6c30d861d0d2a27942a3d067050b24642a382850d860144365804b0bfa12a2142c283185a014402685df1c02186c3ab92b7050a135c30f8a5b1e560cc41ef929115bd0cc600e801b0506186c6838a9b0cc62a32142ca1b050630b4028804f009a38041ed875f0d86282c49d854f24ae0cc414292c10a163c0471b4331950a024470080371f023a741988f6a9437) (ReplayFast.packedGroup 6 0x3409b495195e602244a5c45f1227517c05448d98b2e0224246488d8366422a438c42b222217bc4388fbd08e6063c838848b2216104c2939377170216e49d097272f8e16c48eb8dd090f344442f788791a7a4142445c4190a16270a43cc1531f7a033c0d08869121238bc88588651ef6126c85e4551a222443c2f78153033a444c304887920a214945d28b410aa240940c78fbd019e29dc2a3886510ce42cc210841910a24b1c22a9115221255e467580090d5e029a43cc277033a1824888910f0bde1eba438c153222217bc06781a110ca3dec24990bc903f123c8854809a22a07c410b95f31dc6442a3b5c4111ec51d1e06b80c9221a1cce2498fea8e0b104c347c48b22151a2e0a2814b20a209de69e9024812f11cc215972708e610ac1fa8f2901ce11cc21580971436092413b90b1220a25ac6f482590c4633543458eff21b628ec4388f7b0d1e464c775804d1fd641446b990250322063c84590710d8f0324a22468f9e52039c239842b012e06ac7948277216244146f482590d1e40946b9905102b63892347cde902c2389204bc0970dca5af2240c5e51fa1075e22a8235046e43fc11890b10456436c0eb910908b611848868fbd0d8e1a3c439939883af1154040848103ae188c1fa468fa8ae096488283152879120603e807900d6020443c83f50d1e1a242408235046e01f4c2f96c0890308d411b90ff02a208c485880350456436c023820f00f206748878a6d1b4e443420e80d71049075e11a823721fe08c4858822b21b606ec107807d00f2075c0ec825906160c64a2b902509023ef2363c5e50926444a240c0a50d5e08d4706919287e33d6c7a28f5b1e850fa618b82151ea9077e4ef86c707d2092c4a781df005a4e6c05a84c107e23f3a1f4c0b50dee1bec125945b19c61c140bf802f07d21202382d26f016a471c1da81968df70c1c0bd935c8d271c4c92f86d524b6202225ac7390c1d128e4a2891311ee2f2c18d8518890f15f43d384a3127a1d6495287d7090e1d0c26e84df139d121e2be84a30fae08cc3d3893d0eb24a941ba8a3d090d128e2e8869109461a4c0d6857d0969128e2be85d10945192e4cc89a1135227ac4d6453595be2a8c55e89eb14e513de53d8aa7157e27ac571446b8df611ac94086931ad202cc578446ba5021a1c23544878fae0edc307436f8a6e14d427b84f909ea14cc3b385810f4e160c815857d0a3a127c35f86d3088646f4510897922fe44448bd916f20ca3e7c88d80d9148a00dc46c88e1258e121c10780650286051c820913106de5c82243c5830b023bac58c95a71fa9116622f957c887314342b9443780be06821a8d1e103864874bcb41b186f63642021c031008500ee21a8439010500661ce83ab07621dac4a88459003246bc3d187e5261e1c5c01d97cf06a2009c9f48b9f0fa61e0c3b9825905f61f841628b35178a2ee45a78bcf175a08fc38084ed0c261b6485c87a10aba546444684372cee28d40d84351a35e0bac5ee401988b20bac4a8876b00324c3c0138b9b03c22f6a00cc76b07560ea4666823f12a20ed4162839d0032477c5b4879f1022197c3a38487261e276200cc3b507561ea41ce83a90ed6254422c801926460a266c68dd68363187c7e9401985ce0bac162828903622da4bad8733003106c6666823f05f61e7c38281f9225a0a64446888b114a48cc45b83510c96252c0a3816d0e8e4c3c70381b113b22ab4295908702e243c430684931fcd0a263f291dd28fe0a7c38882892a2a207a40ccfb703c20d6459f48118e0a07e491a4487aeb62b345b44459890e20446eb930f0b1227641d583a912a21dac4fa83b52146363440180ed2d12116470e8baf2122122c7b4956b22f22da222ccdd70b12363454684c52da2206422c4a8d89962b82408c3ab0752121c9878811201e404417896d114cd20461da8746890f4c3c4fa83b107560ed42438a91235e161c013858515c22f72243d30f12a21dac4fa83b107560ea41da839d102234548e78487212120468d787a3151a1f4c3eb93e90f06197c5e993291779121e8d782fb058a0bbc1768b3d090e2f4c1bf88bb110a2f3c58e8811169d2da65ea81e1173120f67f483471fb911665e982c5178a4ca422c84c515ce4e7c24584e888b32cd422c8bd6900f60fc91244ad8e2e381c40384ac907320f476742898dee20e4144495192a25b445b2495192a246bc5b2495196c20ed44a88ae9a61e174c57449519bae2d841d589510db22da24a8c95116d32d94591d1d716bd25465b18b61164619a416287010e4e255448d8951261e2d623b5c3a90ed62d4a243cb3d0f46121a574c0270c112a46546860e8ed71dac1d489fda35e2dea243c0fd27d231843e881631a6d0066388939f0fca0064b418249090e1b524a0c22717511dae1d4876b16f1207ea578433084a13a23b5c3a907561dac5ba8b25058a207c5bd91d716e62ddc380930f16da54549258b7116d22544a9183ca903f0ea4b688b7a8ed70eac1d48b2507522de438281f907620ea41da839d16f6475c5b996e91282207c3c5876b29320bac59d8b7706b20bd494f49f58752265c1d883ab076a264c6b28be915222fc44fe81e113e92a4657481e115212fc611f81f90e0a1e2c4469233137e26dc8eb96e913592fa68d789be97c72a547104bdf81e2144408e4a6d8c1e124c30449e1a3ee)))) (q (q (ReplayFast.packedGroup 6 0x51145e0910c82833e3c8884097801a3a643868096827b44244ce902481030d4c107807d01020244828800d0322409488283171ede3b1c3d8834721b608ac2c99330821b024482880f901e20c44838409182b24ab4086910d1a7a4094048814f029a443c87f84310281024669e902520e203cc086910d02b2013404890ff02ca44540a0843102790506838910523ca0dec1d9810d221a03ac69e902502b201340418369045e04e4858810b06360e3459d413da21e1084812842b084a4424531910b023a211442588d711a60f9409e851d28de198c1fe40919a7a409483880f3021a44341a98091081a10c4219842b221e298c998946f0a3a50da048d0710282211446b810d221a03ac0ac804d001a020c0ad91090122345428e8541148a442a048c15b22120564026810d221a03ac04190710282213445983531a7a4094079910f14c610640488139286e00ac011851d28de4cc41ac823119e6391c85890db08ca096435780b7249632ea0adc15902b604f2048c091118242c4118911482b7056c838851d221e0564026810d221a03ac0418141109621dc1a98d3d204a03cc0eb870522221434a379331046233cc85890db063256dc311844f0271075e887800d2226075c6eb85e12221075e3d387d3232e259a0adc159009a043488680eb0106083c8388141109a22cc69e9025001a164c3d8883b06cd050669e902514924412086c10d1a7a40940ce893921fe44143c69071149250dc0a0853d221e213c48685492216104c28e800d029a49fc2f691108283444c0268d3d021a0564812819d127243fc88281390056008c80a8317001a2d142f19110821b0ee488391050f1a41c40ac800d1e5204e4a1b810b021a0e340a08771154a152c2a188df218e444a0a0c159027200a4883837b1a7a409407e814121620c6c59d414181fa08bc50f878306ed04ee1408f471f762b5a006c15b001a443c0a9888c801b056c00690511e5206cc8458151029643fc812810103ae056c0d9908b001a41440a590250202050409d41d78a8614dc193415b801a41440ad910f03ae56f4838427790be05da0ebc15b221e0034828815d04ee177c0d9908b0bfa444c3378feb002a083c888859702da5df4261848f134a269c5c1910b03ae445420a95330a0e375496a466f8192594a13bc1b30c1605b40ad910f001a4144943819482b70034828815b04ed166e2198cf282b7156c888800d20a2177c286866f02b61e8484586090c1e1d1c38295b52b9e03cc2cd47a18cde44442ad800d20a201342ef87a11cf64454210881f0a3a56fc9b29070903f0034a9c90508f430034828866f02b644442ef8601221a107440f90710f4256fa337d1110a1a43fc337812110770c5c882481f801a41442e89312901321a41af8d028cdf156c2ef884710ce19bc84586090e8e0682337d0ff0cde3ef4888850d0bbe213c48683e1222a212c43b800d20a20564071881f101210cc6748cf3041e08c486d90b1008e0c64adb95b3287a188c884825908e65af2404c00d20a2056488885df109e2434886841d1011207e006905102b244442ef884f121a017c404c4390f43147409e466fa22214342ef884f121a0f844238867109621dc33787a100be033c063843921163fac300848f2226148488547a1a22a029400690510bbe0684845843302b203ac6748cf30462436c85883190d5e50f2337c84f121a212c41a855b2222003482885df221a183c20e845f02b210e4716859b8a3a3d82283c0cf01923ef4a2b8fea897306741de400d836600321a6d10d083a41c40c88fbd15e6022422f96488623062c81240dba8ee5972006d1112116003406d85fd0622443c88485d1091621c488590250a4e2d0206dc0db0c1d0c4601b800d2116051402291110bbe17f4887850b08320c447f580c92c0a06843379533204a219c4348527041e222c484910b1f7a288c028842501ce063c900907121fe0d6cae04311892600368458145008a44442ef91130c12182c00683111fd603841a69109006e12648128163031e00547de820f019e29dc230953310ce106c20792c7222a442ca048d5d0d5d12660a293a317bd0d361888feb0932177c1a681a31a1e409224cc52b103d0d361888feb028a44440b1818f002a3ef41078031019e29dc4358b55221614ac77190b303ae4452188c145222212044328f7b0622583c7de4311a2220514240886510a203240c790252daa23a4819852b2d16442a06dd08b028a44442ef8f271e46443430580d71f1e2194433886b10a24b1c42380db20e212647f5965d1f7a063c8129105006603c42839605000e23a4ad195a520660c4428e87a121fe58b42168a9d02d2228c2c783bd0f8a0e74404834c89331dac0a291111f1e21ac47680d70bbe173424c84b908aa117c7de818f2b36515c8128daf25a6581206dd08b028a4444886860b0bbe05b422c80db1f7a16542cd883b1fd6566ca2b84991b5e4b5241dc0d7028a20ec7c7459ba1160514888910d1f1e21ac47688651ef6035c30585df08aa12e4a22876b1fd5036e8458145222200348868f8f10ca21742ef907101ae570422c8fbd10d6182c0228e2b2d3205dc7f5804b01b61dac945820f15ea17342e9859b176d00368459071222217f488985df0b2e00344e588dd221604de2478fea801b03e40a280c91fd6123c885852b269a) (ReplayFast.packedGroup 6 0x442c888850d026e41c40c6849b1f7a025c7f580db221904de04c908b01224144002910f0292043400690252222143408e88451ef60204293910b0166444c24d815a81030034812809921160014887809101024142059c00d204a0014887809921160244828852501032d04888400d800a443c04c908b012241440c8818b1f7a44448388089001a444c29285970919003604c908b010244340c88fbd031641c40449111021a0014887809120a2025c246862710a64b1c0068e6b0e65003604c908b001a0204886809120a20434002910f012e189c42d890d1c5e1a3a04bc0992116024418840818132422c0c59111000a443c25585ed0699001688880992116059c0489051001a3ca40029105010203ac21891e5159e043486d8349012e40940c8818b133a3ef4838910901120dec2308d9110c2218c42a8835025e016c05440978132422c002816701024794048905101d610c456790db069244144c980968103441400280810132422c0b3809120a204340598fbd01c606340c89071204a47941d9837b028604dc28e813d023a13fc4228acf10ba10b421381772212442c2db89f0827b0264845800d1d7e40ca09bc1432016521442985b504ed02ce886845f016640bc040910d0bc6444c29c910b0a3a117c04c908b021a00140489051001a3ca48d581370b6a5214aec813c826f001404c908b07660374886845f014a059c4a88b8320e20f5ca5f90492abd02ce886845f0132422c08691050102178c88980050122414400680b3076640bc025849d0936442c09b85dd0b2a2544838818b204a025c4f8842d221104de95796e1004e00f4953844f176a401457b40b388be026484580dd205d001687f8005220a026484581670122414400680b3204a0c5ca3d935e81670264845810d21fe00140489051028e02040b3800d0322062c7de9071011202cc2cb85b72226162c28e813110a64b1c73580a91fd6124c57940b3801a026484581911f7a062c8388089000a0244828814702ce51eca3140058132422c0489051028e0204218842d086a109c086910d22124454885845b044627c4812819103163ef483880050b6a2542040c00d135602cc88680810132422c0b380eb0862020c09b90ff045e59e43578b14826f00344d580b3221a02047de8099211603ac2189105012e40940c590710112024482881471c9a375c28e91af28c6165481a40978132422c0b38083041e0244828800d0286164c3d889cf21fe0c5cb208e32810302648458167001a03ac21880830322025c81985930102273c87f40b3801a26ac04c908b02ce024482880b321fe441409b80e30322409418b8d7d168a436c199803b066e478411292190ec6348432a4137801a3ef422f9529170902ee0c5979c816700344d580992116059c0598b8508be116c7de910901c610b44e7859281670034a9440998132443405d8fbd0166443c00691111e5e117c5c283d71b8e2f1204cd1110132179488984931fd602ec7de9613222202ec7de80b3221e003422a8461061244248eb97bc8133026483880b3221e10c405d8fbd019e1a2c00681a1026e40940b195bd20a20504a3d90b28283444405d8fbd0166443c006845508c2442488b91af061104de05d819d017f04540cd40bb813241c4059910f0176063c8129111017e46acaf19051026e124c04b91132212179424c41378166443c04c90711e5202ec05f91ab2bc64144888818f204a566c006910d1e5e035c25c960520660acc1e940bf813241c4888818f204a02cc887800d017e443479780d7026e03c4ade9050817f026483880bb2222063c0068493012e444c81985e5172902ee04c9071031e40948888feb019202cc887868b001a02fc88984810bca21947bd80bb001256d409b90332e0e46ac04b854c817f0264838818f22223fac06480b3221e1a2c00695ed20a211dc0c18465012e4434797814116e221942568f7b295a2f1cb3580be88cb409488880c90d16119223bc09920e2063c81280b3221e57b482880f122223fac064868b001a04dc797809708cb4424b048bde826f56d46d191af206902660b6819d032e0264059910f001a04dc8eb8dd513b6492cbde90332e4246bc01186a3016d04de2328feb222204dc0b680b3221e003481a8309168e165482384fd2dfa23748284465a22205b4345800d07a61154221924b206a16bc249910d1e5e1dac43643d3a8ae37541844099813204de06b80c9221a04dc7f5409982da02cc887809902c60f4a227c59512f24c1c5ee43d3a22202cc887800d172a179479791130862162c2c98533235e2d1a09bc16d001a12242499113222216bc7fc409981324092059c1370e8e02cc81283d320e203cc88885ef0a1a56d21e9d11119ba02cc81281370e8e17bc286960526ca4142188d0510916149c88540b3826e0034059844f20e102ce18881370e8e156c345800d02da444443c85ef13ae26ac5e18869235e2424906910906122d1c05984770ec259ec8cf83d30c6e4c92227c18f10f10c46006843f172a17bc8884137a22617a434583110a3a148488581370342219c423852520a255cc812855b0aa241c44789110826f035c064813722190c462ad91130bd200341888ba4886f216c428890d10ca10dc93f4311a2260034888855102f2586c83841d799de23a20b2c347028a511a0adcfeb0916)) (q (ReplayFast.packedGroup 6 0x80e29b84f90ece497c3d687132f2201dc0b481670562127c25086bf15ba080c04f42b1a616505471287670eb2505492f87132eca392422186ef09521b54158869284ef1d641b784a084db505421a925f04561eb438997910afa4d2c2bf9413099e020c24f84a11b0a1afc0608a1d28fe1d6431f424981ce02da10bc7d519a1084607e8cd70ee107be37b82490da907a6204938e83771dfcbd141b19a7a06620cec4e708764e020bbc5c1122a26043a5859c82b71c6c15f4141843e088c393413da3f2425a09bc8390a864f02099c5d7004d04363ae84470bb902ce21d85a4815b375c8d78bc481570db451c818b27b5025e02280cd09f50086181833680373fc40868fed00363f8c010818d1fbe02b400d8fe30042025c0c6810d1fda265c1d993da812f006c7f18021031a3f7c0c88fdb021a3fb40278fe9009a3f7400f806b012e35cc7f281e91baa02ac52a80ad86f60ecc7f940ab8766471a04bc01b1fc604347f6801f04b2334c7f282630279008604b8e0d1f3a006c7f180971ffe00847fa846103163f7c60a810d1fda013c7f4830b065625cc7f2402180363f8c04b818b1fbe30547ce810d1fda013c7f4802100da02b4185832b1fca0fb41348455015502b670680979f3a006c7f1810d1fda013c7f4804d1fba007c0358fdb028604dc7f28097015a07a49848259028204ca056c04d1fba013c7f48fdb026e3f9400d8fe3021a3fb400f802100d601b41858007109620d405981eb07de096422a80ad0283034409e40b39fb601347ee830b000e212c0278fe9026e3f940868fed0286006c7f180511fee01543199003042e1054718813c812f01347ee804f1fd23e7409b801b1fc604347f68097061602cc133813d876e001204bc04d1fba013c7f481371fca025c98440b380a23fdc7fa840f009a3f740a18f9d021a001c422884b109e235c41a88d3121a0fc40598ffd0a4e143c253857507fa09b41f240b380a23fdc1e2840f009a3f740868fed009e3fa4034860307f257940599002826f09a46b940979fea01347ee814301e201447fb8623012e01ce752811c8037067400d80731c1a066a099c0511fee013c7f480550c66400c10b8415140611540994073803601cc7f2806b003e07a40278fe9016a09e4002821301aa04f40268fdd028a01447fb8055006604cc7fa840f251904ce010806d07d901ce00d804d1fba05140288ff7009e3fa4034806b006a08440398ff5026638347ed8d7301220964425872b13fe3fea099c04f1fd2006c0268fdd1f3a09a46b9813c80e7013c7f48211009a3f740a280511fee015420780731f3a17d41348a0308c23ffa039c0731fb6006c7064073809e3fa40268fdd00a23fdc034806700d601b46b982591e82115409b401b80a23fdc0278fe9009a3f74034806700d601b40998fdb00e617d406a872d000a006c7f28d7304b21cac0a08f40803701447fb804d1fba01a400d806b04f23ac4395814188aa3fd409bc9f11ffd01ce185804d1fba04cc7ed80071096234c41a8847006605140ce80511fee013c7f4802100aa45a480181371fca0504411948b1fea01cc311809707c901ce0278fe9042600140868fed00a23fdc00f806b03d650ec12c8f9d07e201ccb5c87cd1ff905060288ff70042103c0ad4137861601347ee81331fb6001c4258877006605140288ff7009e3fa4034806b00aa08440dd922703b227fc9458f9d0c463fec207968f1fe904ce185804d1fba05140868fed00a23fdc0278fe9004201b41958fe5026604dc7ce8269244e28c443a840f10663fd4b2180ac826f04cc0278fe9021a3fb41958fe5042200d40268fdd028a01447fb802100aa3ffc09b8ffb18d235e47fa413788224212099c0d5000a01340868fed009e3fa47ee83b11fe60d244c9410d809e01347ee883d028206c4099810d1fb504ce0d88141009e013441e8fe9042a3f740a381330322063c7f18fdf0ada42ba099cf9d006205040288ff7004204cc3108177082a103c8018ff5291658c47f28623026d05de0d8804f009a20f47f482151fba051c02a95ca826706c40a0804f009a20f47ee814703163fc47ef8c1501f204cc42c88531166217c8fa8176836306c47ed83171fe106c61858e0c82ef06c400283b51fe505060268fdd00a23fdc034806d0a3a149c2958ffd2002491c0268fdd00a23fdc2938ffd0a3a013c41e8fe9042a051c034806d028222c42c787b106c9056ea458ff4828301447fb8ffb0822013c026883d130e3f7429590010a4e3ff47f48215028e01544ff928b1fc617fc51684b7096228dc1728a28827b38347ed4137809e3fa4108804d1fba051c41e81371fb6383418595b710e622b41b04137863204366508e52816714742938ffd0f9a4a3a039c433041e02cc1098fed000a03b40398fdd0a4e04342868ffe821b10cc0768073290a3f72059c4131fc6052c310803100aa0854945882310964b1c43980b30a1e3fd40868fe5063256dc08d862300125914a83410d846218cca2c948b08aa00b4a448a02816701543108fe3029600c441188cf258e4a2c425969710523d545438fe500120c2c22a8231014e096464f81ef1fea188c1f24099842a0d1c4da40978a223ffa048c31b000d020619b876312824e340e5400d808e4d6a002c099211602448288005221e0524086800d204a02cc88980810a4e) (q (ReplayFast.packedGroup 6 0x159c5da84e719da2a4c2da856b05e60d4c4798515022a0c3c19b8b4a8b5f257c6ea89e9235e368c3f7924b2da2475c8d681b313b61ae43608bdb0ea61d6c3f68a410f1e4e741ce816d16c217b46ba8c73199237b46198e4b05ea1ad4497892d1bea22843c4987b0b5d17b65c49123122e260c7bf8b308baf2bb45a145d38eee1de43ba8cb2809f19a402795008b5327a43ab85a88b97172c7c18de48b97170405645afa6f2351c32b910108525adc1e045a98c6a26044a496ed058a1b643ba86690c56073c928924b17265dac60545a58b6e16e45ca42bd87de13440608e3f23de0af22ceca57078115fe2ec922c867f1ddc3cd87dd19da0cfc54944f789ee16042c187cd00da558c1f24575967603fc59c42d98e360b622b6c71f11f21462203c713080d1546ba981968a9b34c44918c3a8a6b16d42dd8ca28a4b17742a481f6842f177c10b450fa35614c2082c105025103860708a16865b1e0c3d2937b1a3224f4b92938f06e658a419640ab86da02ac1dd44cd899a4b3a1dfc3bf0e8514262db843b095e172a283cbf901fe307a27fc1b315d113f62658070826b051474d8134802b102400a44fb85de0fba1d5c4fb16520eacb7044fb92ea2dac27d8b3f173a475c5cb86690fea375458944fb973a1c742ef80fd29322c4c99d91d716fe2e5c257866916ae13ec59482cb0cce00145cc8019254d13ee99f83ab13b21624953917d1be24622050c1052f5d000600080a084230004108403b800200ea27cc00117c5077e00081de89ef00044ae44f180022d9a270c0011655136e0008ab089ab000440d44d380021b32267c00123a9131e00091ec8973000456144b180023aaa253c001202d12860008fb0893f0004344449d8002614224cc00109b50dc6000837081470004051448d80021352228c00108a10b7e00082de8913000480a41ad800206b2240c0011d7911e600084ce877f00041df44778002316a232c0011529113e0008aee888f000454f4405800257821fec001140d0fee000850887f300044e643f1800234e21f7c0011a6d0fb600088ea87cb00043a243d380022cf21e4c0011a390e4600084d287030004689436f800228f21b2c0012d190d360008ce2849b0004126432b800232f2145c00105150c460008c828607000464042c380021a5a15fc00123250ae60008ba6856700045ae42b180022c0a14cc00115f10a460008af484830004578419d80022baa04cc00112c1025e0008ae0811b00041c8408380022b72017c001005d01c6000808280db00044e7406ba076447c8718d7d20ad01a60008a7080a32d948d7805080cf1fac257890e80a32d945b18975261e2d4c5ac87e11baa475c4ed84ad0f262c345af8b3916b6184c334877505ee1bb4276973a809f2ff44aa401b8dfe3582000c9bf003626fc000806700da5b4492584e0809b47243fc404b831e606a020d0e1068e447200dc1b30035007e36f819c803b051c04c4001803e00044d9401b80d2019c00e89db2496375485240018096013400d82b100020104027904b20c21cb40388f7b10ca067c0d185a92156054c2ef83b120c641745728676809f0ac400080410096006c0358051009e012c026898d14960ec4862899280d71cb4782833880830144027804b076a292c4c6400185620ae487a85bd0096006c034806700a2013c035806d0566000487490ef138203342088f0b0e020e743ee8c75130225f4447893f0082001414887230e4225bc8cc83c9011a210c1fd4041873a0b141da82992112090415f40018566012c00d8051009e013414a8005076a0ec4000909d213e43148468411042a051c04b40018096006c02880410e5a05140cf860d10ca0004a5681f3068e4a34894841122550ace025801b00a2013c020804d20c2413c82f9125019a104400283b50762412c82990ab042a13c430642b185620ae4034806700d601b44e042b18566012c02889f30572019c16186d11326013c028801d074a43940fc89b10e2611e432e82b10f4a26da161c2b313190afe0a2860c8573007c028804b094226cc15f85db004e02b4028804d0e2e0ae44d18999095e45dc830852722f90afe2e990f48567014402582c2803f0afc4df91d700a2007c025806b00da0acc8d792910ea6293c34d8644857f014402582bf0b7a128215fc2bf009601440fb844d0e1a38e4322865f06061a1c6b4864a8607197c6b4806b00da0c0c8eb84f71aca1a6a181c019160d0afe15f839d1ad2012c02881f7089a0c0c57d941d12fa24445398abd128a2a8a181c04b00a2191438689f3009e01ac03691d70d365bbc32e42e584c6001215fcd6900a2012c32281f70cbe1a1c22691af0a690ae6028804b1f510ace027804b05710ac64c9806900ce01ac03689ed138109de5298bf4830f0e9c1da955f1e8e3eec25241858f3e311a050d1a7030e061422685d50fce1c3437286d513a6028412a84051582342488c426d8dde3b0a101c19730aa066a0f4cc2117b900563d6871324be5054bc8822b086a00542bf826d099e020c979849f01be459200ac1e907020574a0a96c10e26505492f822b03d20e040ae87c70406005436281368407127c36789f883d3505421a925f04561eb438997912a6a080cb60808303d21f3429b876f0ece1d6428e827701da131c00a80e71ae25a6c1438a7f23fe25e419a89af1b6d) (ReplayFast.packedGroup 6 0x32488291f11fe1102e146956d054a09642054467838655b4a3f921104b20a34205c33100090cb688e8f51042a087c11190e1220a0cb48a841cf8092015424d9146803b051c022821b006a073c0c5819120ea3f2407c8459003a208c87092c70596102a22cc0d3018e110221ec035085a10f484a84631ea201142348467229238540b185df0b1e45343d8845920ea040c4dd8129223a0c2c23f4459828a011401a84592a663f24107821900e20394882446788d24524216843d212a0514022803508c6119cb169151229a087412e4467a072073c2334469839e10b421e909508c617f470a88db2072119e88e92f5292a35aa231c0d7019211068a484931fe110f62ff8e4c880b14748a7818b20ea064407c914d02f246bc7e4859712f202240ba946308aa576a1f3c50b22990f362098419228e0f3c8a241ed879a07b41db911c879b0ff48a580e9045a057c08081031aba0c0c82a90752a7a451c8a482a70a4e3adc7f841ed87fa452c0aa8353083203bc011802b03860f6c116903909125f6cab681ed04f2188c7e483cd08c245321e6d4a907cd0e2e06b841111dd0e0e6bf947483c70da40f1833486e305a41b8859086bf115464f434b9bee16e46e1419d845a06721a2c4310c063932196d48b00561932191c7a50f5a163a187d479296e0c3a18cd65b0b150c3e2938e4e85f3070c32742bf846a0afa165c2270339071621683fd2d3e3444118802d038a101485b95e88577346433d836d06590a4e54585f884e313d4a9b854b0aa9097606b8e8284030224069894a8017011410d83191caa001c41b884b00164d5a0e0c66903a624aa0dec71713bd05c636c874c82df11946df411389ae1d0a009cbe51baa004a07bc0f701e6168a009c01316a21df430987df02262e8427381bd14f229d46098d270dc2074c17b8395047a0aec165931b04d609c4110817104ba02a408c88330646285443e889f113605bc4a488b5105618b4a7d83dd102a07041a5829304010b2e1ca82f703a6139c3be8883113a36e418e87b3071505c611e839505ee074c37084e70efa209c4198171059609c44418881113a36e445a831d29f61ecc1a28de08403190c10042cb84ba02a20b8c23d072a0bdc0e986e10efa28546ce817101510aee33686650cd6365c6c78d951bd6366212ec3950112110412e41bd9742139c0098b5108761b7c1ef85b905760b2c0e986b5179606f449a85bd0ab6239c23184ab0c090b2e62a8b5100262e8415d82cb235e314a165c65f0cd2313c37392208577197c15d8c4118aa0be4a0a82cb1d810be62ca8c2f184a46e2165c65f282a312c3309545189d0aee36f81d305960d8c6d48e6c82272d4408989e9057631546e682cb83a61b7c1b18e10857727a462a8113036627a45a88dcd022f074c2dc86b514a224d40b688e711f6186a089c9e91b31004e0098b51022624b437681171825044e009811316a1045e6ea8d988227359c27386130fbe0e0c1af8d9680270c3c5a8877d0c261f7c21d8ba109ce11a41ef85b9148e27ac37e880f125a24d493688fb2246146404481170226157c2908523079a20ac17b82f900262c148d78afe82272e842dc8b510efa10ec08984ab061e139c407855b13d616f415d82cb087d0aee27389eb0b72203c3be843b022612bc20e86fd126a23ec15d85770b322412187c30f17410e2e6cb8383a35e3662187c30f09ce2d446cc8dd518261bb44968383235e365a1c1c6130fbe0d7e5088d00861f139c5a8877d0c261f7c21d85b9148e27ac37e880f022624b449a841d0bce49b447d91230a320aec044811706be0c3c485886324fe148c70b817286bf2d442dc84e70efa27ac407843b022612ac2ad85bd0c090c3e06988ed09790b2e0d986068577139c2dc83df0a32053c289427f8b721824305855b0956007a12ec4e7047a0bdc50a8383117622f44a48917234614442d1425b8bbe1bfc21d85a50a1205da121c5c1095e006a0fec44313a506fe8d789e9061e090c5c982bb04ba177c9258dd513b62dfc65c8b9d0dfe1e3c33481bf167e2c4c4cf899b03a6283c495827f02aa0d7c0fe4141837e19a436c86130dfe60c466089fb1832260420c81551292248449285730c561c943da8141121612cc12d89d12b6509766ea91af13d20c3c6eb82bb0db2184c1218b930dfe1f741658b7f0b4a12bc21d81771262239449084670796540412e8669183d0b2e4f491af1bae170436c86ff0de62e74356866913f626041ed892115561c9215dc24323ae2e5a121d1af23ae090c5e68243235e37541878bb723ae1a744f486ff051e27a48d78b1b057608ec59993d5071e2d340b687f6857710ec30987dd144a20840b6892d285a1ad45a6428fa496159a121c30f13d2475c9258dd50d3a1bfc1c582430a025bb4b9e82f3273a3a2a121c9e9061e475c9258dd50d3a0e2c2b886130b521bfc3ee82c505760a3c5848b21164e396c21d8a6f048624b2147c6130dfe1f741658b112a3e10ecbb5828f0d6d0e2e1878dd523ae2c5c21e82c505962cbc15dd1af074e09449ea838b07720ef460d82ba887b31144f491af061e16a49258dd523ae1e3c34e8b2f16be2e1c1d28e23087a31922d4c30f23ae31142d445018f1e1f743348501177516a62d48bb2861f5b441874567a35e2e2a187c5af0bbe257c4f487dd235e2f6c2e5878f0eee))))) (q (q (q (ReplayFast.packedGroup 6 0xc6429980ef223a0354b908103168d03560b1830b01fa0ca41fd8005156a035433a407382c6000c84a8f51229a17c48a484310b160c642c9853300e603be46a832680e7058c84a914d0be2452421883190006164c0398fc90406124c07e83fb04f901ce00181630862162c2c991af0a6645340c78b46800742548a78179000602b202bc01120aa05140d09619216641d40c78fc8800742540ac807302c6004482a914f028a0684432886710a24b1c001851d0a56451c02b95c1025e41d4004818f229a182c7e495f71412451202bc073000614748a7801120aa14ac8a38135212a05140ac81a110d60114077953302c6004482a80451ea2015c0079151044621fc88e90cb03b32354a5d413582c600dc8a28a090c1503be0b1800f22a2106c20f914514124522007c01120aa58b48f780408007004482a9095028a05640d08869115e219c963886510a201cc0b18f512c3204d4abc907501de000c004800f031e45343058fc92bee10c4859914508aa5cfc0948c3f2e0e0c2c0ec89bb0b1e447419687b106cd076622a9629228e5ef48eb86232e7e00b4433887310d200442ac857d0f5a0d2c0f6949d03b24544b1b90ca83db083c0fa820921c101ce30480111ca2452c84a914f002241540a28073086e452431390af001241d40c7914d1f9229dc06788672166151c963845508c210841e680a7228a4544af48ae70d5d056606b81592291073e81c80cb8a1a4532032d229232e51a4ab88e748023019484a8011229e032c0bcc5e52299032e05680650022182469e95bd0195056606a80cf019244147e48ff1098609d2065c065032901ce06b841d0a8d0196065943700ca004469e807282ab123c7f84101891e451a039d03920ea452c8a780732299032e0d98065229600448a7818b207245342f087ae817b06447e4407382da05e42cb850d172501960d981591ea24f0428e85410a8614dc8a393b7005603bc0858101019640e48a28065223a0534039811d0a224532039c84511ae2912032cf5102b24f049db810b00ca10c44f2859280cb00449e08541228e4524208878d009214dc2a1851d02b23d447678d3d0056042c81c8033017a0ed400280d90196451452288e107664474039814d00c9032e21697311c52164a05ed14f229244fc405838d11be178c8a6401193c60042039d11d042a087c111821b065a43848829151219607b48a240118196004422c8fc88023032c0398011228d01ce24d8ff100a7033414a4011839e451400880bd223a1224065819120ea40e4079914b229a1434029910502aa05640398ebb0c4645242d383032196602c78f41cf802202f488e84890196064483a903901e6452c8a6850d00a64414478884f121a03140ac8f51039e45248e280cd07c23fc48a8842f1fc1073e300847308ea25ea029d03900a6017c68280d90881032e8a5801101963f240c8914d207214342449075207203cc05e911d02aa073c8a38049082620a410f821b065a441486591450b4e188c03941cf891241d4079801101c602f488e815502b2126c15180551052083c1118acb22a1032e05e911d2296055424490750022056406591470a920a8cb34957301de40e4245914904520e0c22e9145039e0cb44144229806244748a581552fb6073c24d832d2c523fc441184552d29032e2449075006202f488e914b02aa012420980cb2516212c69e84692071032e2449075011202f488e801102b2087c1118d3d065a44148a882af0606452205ec01102b23d4406590e1076602f489f40cb8a9603f43ad87530a8a08a49b1921504ee00a4b1a40bd88163fc424490750116004406580551ea2152c07e875b02b2151414b84bd017a20fc4f18d3d04ee452c81c9151029e108484c40cb819612ca25ec011042612ce1db910489131e34008440b802250dc008853d229615248a384130a3a1e3483a8f510a961d4c0ac8545229a069cadf903902020c9a157d1452fb623220d3c4932389004684a801113c60abc8a540118022425423181a7228e102c695907509363fc4b29814b2ae640e2205c1a7228e126c0d391470912452c15190950022118c02a95730815122684a911d02a2069c8a384632bda41d40d088651ef6126ca228ff088ff126c7f841a78966447423f95ed20ea122481c9095029600cc0ae804908c6069c0d092f510ca21a47bd8e572bd645448a4843504621044b678071207e3fc406f9104896711fcaf69075091240e484a814b006605740088463034221944358f7b2bd658b48a491512d9e27fc8b482211fe2083c87091051be60a9cb554489802255ca23fc0112ae6452c209909502a6012400884632072102c69590750342219c423846991e24532205d039006642548a5815308165f6ca99832da23a086c196440ba12a00cc0a99533223a42540a981a910123b82196c32d2195004669e90390a7a452c2a49147082642540a9851d0816453428684391af62414008963e881714f46c942af8bde4532151c41d052b122c8a4427d9fe2425488e8087014a00140a880d5033e4694433828d052a4b1c87080a728fe1aba13ad4571ea209d413e88fc83f7124c8a7406f822a44740a88f5106164bd40fd913f00de214443283392412031406b80d501923f248a491051fe209e404a82af0546282a0fdc28d02a2102c8708347042a07ec434833901aa) (ReplayFast.packedGroup 6 0x3c40a1914d00de11540988853258e59647f884931ade40d2015c01d0a3a000c81c801120aa4254a42807300563f2423980bda29a14448a2402b80224154001903901e200aa039c01d00ca01be16a914c80cb46bc92586a32da240b200ec589003a1e04aa2933b239e40b200ec01d068a425423184310083236c88e801120aa000c81c80f118d60ce497a806f10ca2144ad1834728fe4382015d57910a221946da401da29e004482a914d0056451c295801c80570d148a680032072004482a909503361794015960501920552015c00320721444b459144803b453c1a290950bca374a001c003028a004482a80f900ca00740209144803b00ac8a4801d0006004482a80732296189ca3c80ef1ca101ce3018e148083000c0c88fc901124534032801120aa03e40159149003a0104417885d02ea165c8a7807300564524008905528f203ba020c4610056452400890552bee596402d80d11fe204bc8828041229651e4080404180564524001801120aa10c426982cb008101960159149003a000c0328073868a452a032c85310be01947f8801120aa03e40159149000606447e48089229a05d42cb81fa80cb000c03280c701790196045801120aa052442b884110a603e4001802b229203ac0af80452b620a34032910506064544ae190cb045a01c42158425228a451c01b83c5061e45a4409864121c206e41034065802241540a48841000600ac8a480eb02be225c870859b22a2108411085290179015e8f790e0805700ac008905502f241d407c84ab003a000c8a680570bfe064470a8fc9228a11ec74280892c4a20bc42e80ad02ea16d45bf4057a29a004482a817920ea03e4001914f0b2e06441008fc8805701cc8a5841d1f92034c8a6845f095647140bc90752c4220cc484801120aa452c0a4800303662e546eb927f0a1601948a2401d8006062c0159145003a452c20c801120aa41d406a914f028e015c78b4147803a452c06a8135a29e17848a640d58022415483a80f9003a00ac8a2851d000606447e48089229a452c00890550c4e214c96384592bed015e00e914b00560f9c8a2401d8056451400e8427228e0f142189149081a000c0c590750a3a06447e4808929a6589200ec003031641d40159145006e14740089055008a3d448a681911f92118406a914f131e015c22c911d003a58840a390cb1066209c0ce821f0009035604480f90b2e5772015c51d0006004482a80d5031641d407c914d0056177c30185ff2292453c09a853f228e171c48e891f11962154476961d02620f0c02d973f08aa57e209ac00301aa062c83a842d229a00ac2ff914f0b2e004482a8603229203e47cc819108aa3f2404480d3122500ae7a8800301aa10b48a6818b02be004482a9117133a0c648d78405032214cc09a802b07a25c842d880fd065228341fe82810d5e30da09ac191085a5cc4b9f85b30f062b24b2b89af06ca112410840d5800602f400880d5229e452c28e800320aa062c83a88d92299035600890552296052428e800300e63f2409a81d90bbe18048a4841d0ae6241c96380d5028907660398fc92296147400180ad238a05140089055029203e43138853258e124c8a68ff11cd617da0bcc18b000505160c59074826b01cc7e48031002241548a581490a3a000c0af8045031641d407c81350aca4714075842b00e21164107881710a2189a09ac01120aa000c0c5907501f201cc7e4914b0a3a189c42992c7015a035604486012292588c8a640738322000a02bc419081e452c29c91468007000c0089055212a015c8a5807320ea03542ef81592c32149c8a3848b0c1d035684a805700e641d406a914c81df122c8a340d5802241548a581450bde2e542858da3228a019421b90ae80cb452c00890550a3a149c032914680e7015c8a5909500e645342f780ac80e742540ac85df00ae000c0089055028a183c2498ff1034221947bd818f2c1e3f2202bc0d5228a10b40018073229a17f48a4909502b2177c0b1801120aa05147a8805720ea58640d0851d10d2163c45787b1026a03bcb1687c7223a0cb44d7830b06cd03be84a816300e6000c2fe9149229a03548a28135085a05642ef801120aa586428e858f028a068443580451ea2454420f887f219607642d98d57005603bc0944135885a05642ef801120aa586428e858f0f6205140228f3306461f148a8898b065a097202bc0d5228a10b400180730bfa452484a815902c6004482a8145008a3d440c7810312863f2410180310616015c4dd858f223a0cb43d880ef1e660c8ca7a915123c2107c870882511660a0a077c42d02c6163c07e801120aa3d44506832928d2432c8a384110879015e00185fd229245340c78fc908be42540ac85df0a3a015a06ac00300e617f48a4914d212a177c22d841700225e1c82a407380e62e546d181630006004482a9095028a01147a8914d01aa452406b80ef0eb21d84299858b1c2a10342138435228a451c8a887d1006e0f1422d81d9219608749b988cc81df01cc5ca8da31ea203bc88e88d50f8a0c9a077c0d52292453403981630022415484a8145008a03bc2c58e15084e10d48a2914722a200dc22d8223071503be84a80d52292035c8a680730022415428e961920ea063c7e4845f00ad03560398b951b4646bc8a6941902c6000c0089055212a05147a884310b16)) (q (ReplayFast.packedGroup 6 0x14c5f5806b0356025c2658dce80d7026c02980e923a62ebcc0991cb046a4f241fa80d3016e008c5c893b700d5034e199971115a1032e04083b7076a4484001808100de0edc1da80cb01a60c5c59d40cb80de0c5c0a6809901020ed406580d501b251fc74790cd005206e410d93b720b238cc425884d10ee22cca6b836704b203fc27140d9862e05348728033042a07e43c6943720ee292442688b306ce03fc54d40d5a54e477487281f91691032e04083b7076a034a04cc08100de0edc1da80990006032c069c941004200ca065c3171641026604083b7076a4482040c0e9076e0ed404080990196000c069878d276e008c08580c3071a43748398fed06f60a5c59240d3876a0edc0408099019643f482940cb9d1e477418292a7017b433c350409980060b5c16e828d076e0ed404c833718c21d8c30c871901a6330a04cc2d7010201bc1db8099063642fc03996bb21ba00a41a493b720a5026616b83b7076a02643f980bd16160c141c796bb031a42fc1348fc081330b5c17181b3169602b45a893bd23b62cec5e98fb703c20eaa040c06f076e0ed41a1809905ae000c18b80cb010228e4182838f2d760634585904d04d23e92040c3b7013201bc001831701960b5c17183430366020499f91db23b21d8c19b8b4d1032326464e8c95004e4cca040c3b7013201bc001831701960b5c16e83430366237c05e8337066631840e3861901a602043b182dd076e0ed462b82a9041234640d5937d042e418a040c09905ae000c0378317017a0b741db8c6106660cdc0e380cb06860ed462b820903560acc201867d0101034e1d08be481971e34a1b8021071e4cfc05ecb3b07422d4204cc06f01320c5c001409986820d0c1db83b5013228e41828c5d1d1e2d44a12878d209d02661db83b5017a0e7c6e492a71642477404c40bd876e0ed459d89410133008462b406f80de02641db8341206101be81183b5207a01bc1db802100e6000c037878d201a0dec1db9031076a0a7c933833320420c5459d4099876a40f2039d47f05ae55b2037c3b5207a40241db90ec806700cc82c4065a24245643db915e80af0e3418393b680a732d463740418ede1d8c2a98a6a804334f401093b680670d1c872402b8d1a1f5a00ec0b505023684618842b0531004624a80e08007003c8a5801120aa000c7288527228e11fc007914b002241540018527228e3944029801c8007003c8a5801120aa000c81c8b4122990076007801d238a00ac7f8800f2296004482a8003207200cc0208457228d010600e800f2296122c09a4033803a003c8a580032072004482a85610aca5212015c00f2296007409a801d001e069a00ec00f2296000c81c801d0196004482a8003290a40e200ec00f2296004482a8003207203c40228e510a4e451c00e802b2bce0a52015c01120aa000c81c80f10286007408e884f121a003c8a58527228e018c2bc802b212a56841ad911d076e00141098221043243848a882f9219500ae00e801120aa000cb029038803b003c8a58003039d003e0089055000640e407881431e9e3d3400e85df005642540ac800f2b6a0684432886710a2211c47495a3000e1474272877f05ea0d54aa0911d113658b418e821d22a1003e00e802b212a05642ef801120aa000c81c80f1028600cc02281a12a6621940078851229223a42fe914f229a14acb49914716aa4512007c01d005642540ac85df0022415400190390286104420f914722a20684432885111d2568c28e800e805706cc00ec01120aa000c81c80f1028600ac08e801d229201bc8a7801120aa02b42f5909500ae059c0019039108a212c42888e90a3a14ac2e19147084e16440328041245a2d4202bc16700224154037914f005600748a4800320720c2c08f89e1108a212c28e852b10a2451cad184270b22019488e8db1068e015a037c02b003a45240089055000640e4078814300e60264037955f031a3fc47e480db22990266039802b003a45240089055000640e40788143023a21147bd90750332566cb678ff080e701bc0b3828d005600748a4801120aa000c81c80f10286011408e884510963dec4698073031a3f240699465229a3fc406e849b228e104472c8829228a083c216807080e7004482a8003207203c40a1802b023a212c46988451ef6521428e806f02ce0a3400e914920ea01cc7f8914d0936451c2088e592c4e4512039c0cd2b6101be015801d2292004482a80032072425406b80f10286582a015c003207200ac21680bc805700748a4801120aa000c81c80f1028600ac0b38e4d0b261474098885700ca01049af4065802241540019039028600cc02280990f9a00148a880d9083e4652020c30b002241540019039028600cc022911d25ea067400280d9043e4a2cb2a841f228a07148a8402b803a45240089055000640e40a1909501ae00ac83a914d1f1e219442888e90a3a0102015d095000640e400e914901ae004482a80f1028600ac28e8db3026100ae84a801d2292035c008905511b638240089055212a000c81c914901ae44747d1913f068e4384636830b08ce4bd200ec01d00060654218816701d6164c036911d086203ac0b38071229a00740089055000640e407885930f6246bc01590e11afa0d1c97a961504624542015ccf31aae2d1a00ec02b031a3f24032801d0a3a004482a80032072) (q (ReplayFast.packedGroup 6 0xcf40e180fd2df6246408883d500dd050eb7d81dd1232049c0c5817f0572618c25c41358132092cc0d9531181104c6125981b2a620a047a3812f14720cf426c869502621bec09a93b7000641a4002913521f235648214135850254c47a3824b303604bc51c833d09b202646044131878204be1409531049659e419291a10aae04bc1d9819a825f5d1c0b0837682473d1c1d4812282531e3469e819a82475fb49d3411f82c6025c21a82ed088e0bbc6908644823b1d7c5f2410fa79e0e5a086cb7f005632443d88a8482175fa47428b7e820f11dc30784df09ba01b2080c7a31e3103ae0da81b70016127c3a140e99b1a183c05640e18a0e300206dc4c52f8d0366a8397c70e85027e386809e817f0db401983c101022aec02b828d075e0bfc0b7855680d700cc281405780ae119402b847725f20ecc01987d722064c3c7264057a35e2d9401983c10e1600cc8d791db07a62ae497c839d01c201ac074865f1bd20d4c1b680db05f60dfc45c889d00ae02fc3b980d8817f2d3c05f831e80af00cc3a180e700ad01ae075870b157200cc8d7850307822f4c8b08de900d603be07383f881d700cc1ba83c081d32e7c5e78b8d16f62cd437e98290a350386019930681b72ae44fe40d98f462f3c5a78b7b00722c72019c03300324be206bc0f11aa103563ad8d6281a70e7404040cb8fce09c200fc5b9003d031e0a7843880d70db403540bd82862f7a016c02d080d02de112835081331fa437a40838dbe0d8a03dc07b050901de2e98cda802b505492f822b0812005438984a9056a08143d6927300ee56e2040c3b900160eea039c7dd065d01ae175824e80cb1f7c6764053907a3fb2019c05300ca002c039803305de0bb4101808309de0bac035810d0102026c3b284730131020600582ef05da0194035805300e600cc1018083032a0eec17183af09de04341c48e1305d602043ae81cd069a234404ccd9b0159020e17782eb02c65c840418f128067019400582ef05da01cc03580530eba0bac07e809902c6385404b84fb0066348404187651aae28346de94f52d5a065c58781f6813331843438db0811f355c2d840838dd20bb404b8033085a5cdc55040819d1e477401289d5016d003620d800c80e7002c17782ed00ca01ac02980a280d7090425a87d680cb0bb4177800b00d60a44177806d0d2201ac39d8dbd06ea0ec403283052342499c3ad87630ede043c24c931100df05fc017406580d60bbc03683b105c60bac005806500de01cc80e819480e71a4439d875d127501961ba836d0eba46bc09488d500ca02b2037c00b033501ae1778057899601b2029c75d05da0bac177800b09e21e9c253805300da0dd424c80570e6e1cc42468425144e27bc90d819a80af1e9c17782ed094e014c1ba84990eb60b8c036984123ba1a448cf83b1263a0bac2788c79090e14748d7800b0e76468402b806b190a04f499484e3003a0dec864406b8f620e8c3289139211e44ec86090df227a054c06b8035043a011cb334065830204f202bd36507fe1552029c00b07760bbc17684a70fae0fbcb3682e330661cd439c872f0d521e9c98e82eb09e231e43ae8053112a027c03286d30949014e17682ef094e59b417187d730660fbc35487a7263a0bac2788c790eba014c4b697f100ae0e24032c08f039a020a02bc2ef05da129c3eb83ef2cf6014c4ad97f112da1cd43ae872f05c6027c39c86a90f4e121c2ab94d10da6095c292802f07b24ea4378405385da0bbc25387d70eba0b8c1f787a7263a002c2a4816b0ca6125c22583af011e095412b8123005d00765fd8cf7072a323a005c01d0056276c005402baffe06fa005c01d0056000c0058b3916a60e54540402b9baa00765b2800b8056002c1db83b5031634f400e8305071e3a3c010401d801634f40c5815f03660edc1da80ad00ca00748d7924b13b61fbc5c7917122ce1afc2db80ff020e2dba00ec3b5076e002c69e80650042000c0c5815f036603a4029801d05ae0a9c02b8bd280cb456c8f4913080af3da481a830908a20fac2608482803b000c1da83b7001634f40108053044e06440c5815f036602f44a091d328fe00748ad4053876e0bac171894117a500ae00583b5254e062cb709427005500ce18184470fad0076bab801d020e25e2015c00b1a7a0edc1da8003004247747e391e105ae0cd45e94021a3d63e82005c06f076e0ed4040802114720c140158003224242ec82c8fa1053e3a3c153807324ce3fcc866818d1f965c44063800a80571e3402b402180ca01ac0d582b305ba020403780e9076e0ed40019121029a0c5c029802b169a008482c80331c66072c426867d1166457c1118366805744847ac868d0f0600ac09b842d1a4200cc1a8863c80a702041db800300d60b7416b806500a631845e94053876e0ed48eb91af00a5019603581ab05660b74040806f01d20edc1da80cb00ca10b46908447000644848ab915322aa053418b80990a22456a065c1ab00d60b74040806f036603a41db83b507fa0c0c15f8acb000644847af915922ae454c8aa8317087e0266090884b11a627148ad4053813631840298b4c80d7032c8d791d7013202040d983b7076a0b140d58dd50ffa492c04d833300a62d345f58795047601ac04b80d30cbe1a044088c8c81a7032c1da83b7036602048eb91af1baa1ff4925809b0666) (ReplayFast.packedGroup 6 0x347c2da81348217143c07b40dbaece03dc29891af00261e3c5bf810b2356036a09ac7770f1e170403284e715260bcc2b58353066e23ccbb9411583a6283a00fc23d0cd20bdc1ca8e5b003e279c49b816d022a221c0cc80a5192d040e2e6897681ef020c8d789e922e1020e3ec80f7010611544f48013235e1f8c6ea8dd723ae040caa586e70e16201cb788077073a006440183930e82197ca848a27026a10fc1868b1704ca4c3c2c44135972e184c09a8cdf047230ea09acb131eae2cfa098cb17072a32ca08dcd2f196e0e5460e410393d2004c0818ab316c1040e8d787d90106375c009810302365ed41d5411ba3ae2d7c0f08b96820746bc3ec808301ee375c00991d713d21534bda8b7281ef1f6461e8103235e375c08d89db00261e546ea80830dbe27a45c98c8b2f6a10fc0f08359180634fc0e996f10f7e006407b411b93b63754081808313d2004cb6896e116c20e74bda866919e22fe47ab8c88820727a400991d7164612b46268b9281ef197c1c9408393d2492c5bf91af1505007e17b8e5b047a0e54c154013a35e492c6ea91d70262007c07b8bc30106046c5a6811702062f6c37392910e1a1d4cbf5813500060e546078c1f162e0c3425185c1002504d65c98d77186a26446f741039baa046c8d78b4d003e04c408180a31869040e8d781028237046c8d78131176d046e8d7954b17b6040e07b8bc30262475c9258b8b173a2f3421d84af270625345d5930f1a65020e8d78b9d235e492c6ea91d7026203dc5e18003179a29f40058bb717160b9404140f7803e37548d7828f01ee040c60f4117a60255541e040f7803e59d417b91af2da22f6c0d985df0fc204c48eb8dd5249603dc58b8def047a331421d85b9117e3d34849816d0346065c43280a528ae3dec1378a3f1fdd03de8d687732cea06cc09891d71baa492c8d783df01ee30d42dc827f0b7a4ac4251855b22825f1c30740f787be007cb3a82f7036608f466288912f7e24ca00fc13123ae00ac6ea924b235e35046988c071a4a353c00f8bc30366045cb3a401fa35e00ac69891d71a9e1dec9258d251baa301c37183df026235042dc843b0106074c0018b4d0732097c134954b118a507c5ed884911c612bc2b6926d003e03dc08d41318056492c8d787ef235a1afc3ac85ab026234c469285d52352368c2dd85890faa4612098d1ad0eb204c48d487fc82631fbc35f91ad0eb216ac92591af0262175461e85311b2d04c63f786bf235a1d642d591af2da22f6c6ea84af0206307c2ea8c3d0b7630ac70c8c528207331400140db99f235da051c395000501ae051806b0096040a051c0a3220601ac17f804b0e86459407e87e901b60cdcb16853b14ba1a9206dc1632d82058c2c7853b0c15028e06d81270262036c17f833505de01ac9ea804b01fa028c2ab9367023e040a098c2ef00d6036c02582ff093a298439d84350207183c14440db85fe03f419b833b14c20dac051c4cf0c39012e08180db00960bfc26a84d10996028c005813114720cd40c5815f0aae01c41188dbe82630dac1b4807082070bfc1d480811bc6558c1b584fc81b7134417f80db0aae040c0a181e2820704ec27e40db82760bfc07e86d304ae092c12a82b901b603b409884cf00e207ac8e08335067600bc1d8810327b5036e09d86c10d92051409a82ff02761b043648255028a095c03c8369066a28cc06d802e828b10cc39e414383162934117833681b701c40f280db089504ee1b581271471012e21882ff00960cdc0b4833b045e04d6268807080970bfc0b1813500960fc417f8163026a04ec6df8237241504ee17f85570316078a09ac131088d012e02582ff0f8236fc09d85568097058c07e83fb05fe04d49ae824b009504d60a1813502765e7209ac2ff086203f412b8389056204d41a284d70492065a0a1d3db0277062c035413582c6164c1e4858a826308cc494412fa07a0c6c86641238ffa2b12085c4e70b8216d42b5896911e61ddc21f81e1152649dc032851504460bdc17e94ce81c710ec2db84af2f5a05da037c3052399010612382870d7a04ea00ac01500de059c071824b0df606cc0c68ecf0aae4f24020858880df0054125806f031a155a037c01500de0ecc0c691c680df06cc3ad801505fe1d8c125818d071e499cacd84f90fa2077c14586b304622fba00ac12f002a080c12582812a6204d400a8167025e0cf4c0d8f4700de06bc70d406f81020054037810b035e092cc0d90b7205a03540c38556821704bc00a81b3040502660c185ac802b092ca988281002a0c940989531050200544e3819a802b0f0404c80150c09026600a806f049642dc04c953105021aa42ab8183031628e41f989790215005603780150fae0a04a98824b024604d6192813187664682091c06f002a1f5c03781230496606ca988281064a092c2ab93650c12153c0514015aa620a0411884330496606c34c8123216e3eec0979483234200540d69686802b182400a80a2825f01bc281806f2cde062cb7d406f849601bc3b191a1273a155c097981b216e3eec7a383c12abe06cc0c38caf095104466a28ad880df092cc0d953105023d1c088833d09b21a540378131025e34f409a85ad21f244d48c79069231a41fc1a3948c826b04c4097818b07810446098812302860a02037c24b30363d1ca9882810fd2197c09a84d90caa)))) (q (q (ReplayFast.packedGroup 6 0x1f8401081550e024c3c0c0802d029a10ec4918c67028e350c0a0402d805a1f9422180b503de0a04b41947f09161004a43948b14b5008601080ad022b015c27f81548043008402b8155022a12bc0a684430e2e12ac02887e502f6006409881c3261e00140c080270b8a0714391855d03de1bdc05a828123125a7c23e417b8e2e00f40e1402180ae055408a84af029a06f40108717120601440bf83a92c3e5fe40c081752a860c140a3808f18524de208ac971022a16f40bd818b02fd06c60f8925f0205062e010805707524fcc62494b5028e06d40c5417b822a16f40bd81750b7e49c40c0418b8fe2053a0bdc57f0385045649384ad261e060409881b1237d019e2ec817480a3015c0aa8051029a0454010817b075a501405697f9030205d40338130822b476c0e1405180a24cfc0c0405180a2476c0a340518f261f944c2814b00ae05543d88051038607f49ea86ef029e05041ac811480af062c02b81c2839f0a9490894d1075d07368d480ac8397085466741c7834a03fc00e41b78f4a12c43e84179872a05e20c5c021196105ee1d6880c82bf0b0c9d44105a6ca297c9b1402187522034010402fa24254e482c402182fe1ea43d187ab0ec21d8c1d4939d23420c141c693cd041a1b4c12b818302f600bc0108105036e470a082c2c11e964c441b8408f82aa051c0b5814b0cce046a046c3a9274d02260d781b30112162404687e50f4602041b687cb014102362c481910112057c040806d06da1f143e581050fce3ae45d181c68113057c0c8818b01120234a138ba30bba071c2c540898016057c044808f00ae480a047c1911c2a023c1a2847a811f009c8168e85171102260c583b301121624726844d086a023a044c3af051a062c0c883b300162e8c2ee8005000644cc83e8fd704ce022444941c787ae06748c540e781ce10c4036406380c60c5c7b7856f1dc105a624e82eb15f9047621a816900e1004e009811c803b004c00e41c5802607a20e1c01314cd0706009875e837f004c5e941b7802640d20dac0130b9106c60098750835b004c18441ab80264b520d3c0130c71069600984e28347004c661419d802625e20ccc0132631063600989bc830f004c4dc418180262eb20bfc01316c905f60098c5082f3004c6aa417580262ee20b7c01316f505ae0098bd682b3004c68d415580262f720a7c013169d05360098b8c8297004c58e414180262f3a098c013173d046e0098b3481df28040d280ef05b5045e30484470c15043600987848207004cba040f780262fea071c70f07de0b7c39e40e180262f92033c5b50aba16fc03340a38ec61f1419b40838baa515203ec88924bd01e63bf8fb880ef1b6c071401f887e16d45094013803e004c3f98082802737548eb89db235e01dc07b80a300fa16542ef8079002606fc0d996d10f1e000c307860b040616f407080e5077a0e74bf7811b02822e5a03cc0a326de276c8d780f70366492c298857b0406038403c80e52a421202070d24b1baa052c57e40a380fa16540df8dd501ee492c07080a323ae5f1c08196d11a45040e05180e10206276c03e91d703665b4408b8d2f193a20b46a64103ada23012070c0a30956276c8eb86ff0026040c0708b1718024da41ef84c317fd040e37f84ab1926326c9b484c307be3242070d1d7095646b43b980a30dfe004c0e08b72814701f4070823d01461bfc081801301fe276c8eb81b32496000c1ca810d0c522d7a081c01323ae1a7425589db00fa1f7c925800316fe04c421d8946814703844ed96d10146046c00140a3a4965b444ed807d23ae5f1c0518ca702063362070d1af0026475c58b84ab13b601f4070814f029a11542dc83df2f8e45ba0a6d6d10299053e273878f162e1a74334824512aa36e45f5414da4963032081c5b926a501f66ea807d0206475c00981b313b6183c305855b0b7a06fc07b96d11766330469f8cc9014630ca03ecdd501ee040c0df8013235e053430085bd13b612ac8eb87e32da2492c3f791ad0d721b5c3a9875900fa46442a8819b00465d1419397650ba2122c1e08655058a053a03ed1ad0eb21d4c3f786d724965b446ea80f7020606fc009814d0c0216f425587e3032a065c12480e700462b54193807d0782020417885d109160b1486a814f9b161cfa0a6c9db1baa492c0d986090406464407381950297058c56a41498b7a136a0a3c01317c1051613c8a56828706cc3054129825206c209ac4350866181a085c41d2d51036e13c822d08da295c23a88d10e6e11cc8cd404f8f4a196a015c14b19de568a00fc0db0056013c00980f722da004c07b85750fe646bc99d8dd52da21e1c58f817d021603fc00f8b5e82172d4cb6f8b7281b703dc01580db0fe646bcb68817c81b7004c07b802b0d4e1e3c8d786ff095e1b6c365843f0b42475c7028a8f23021ee43b695351791013e01580f700261a9caa5804f01b6004c8b980f681b7013c06d801301ee03fc3c791d70d862d7c21f8e04809f036c07b80fd00261e3c09a91d7237a1afc36b8143021616f42e183810b560c0427a804f1a69042e3c7862524fa34b40858980828703dcaa591af070904d606d80f72a961fcc009813519ea1cfc697813b8b821e3c19f97ee826b036c5b780f70dfe004c3c785c10876494c2d2825b02ee34b4085c92117a1036ebb380f70026036c5bf843f0216) (ReplayFast.packedGroup 6 0x1dfc517403d80421f3401685850b0e009c00f985f05660eba016c14b004215f40c0813109ca007c07087990b0a161c013839d0ab60e9c0bf811b0e0e59cc0ba81c110de20040a6898112fe11ac447890102aa5e3c4ab922302d607c41fb87a5270e013c32e87cd0d0a1ae41c8844503661672013c021004e02ac0a7802d0f9a0202016c01f01c2010408d8707007a009c016818102fe1e6c02880ad0b8620044c0892100ae0b14019815522ba0f2c2ee815f0299015e013830b008200f4010805702aa35240028081038a0dcc073806e80af440c3a1808109a201b2028c05100660efa028c0410236009c0bf801f01c20084098877f005a0604272807302d61e942c2858706161fa4c34800b053202043e580a108a6066a020c0210082161c2c282b330d10106013803d005a060400f80e1015a170c8ae929b0bb900f6013817f06f2007c07083a50346053c17a811b004200b40c0803d0102007c07083730f8a090403680ad00f604c42e1816b09ca01e201ec2e10182056a016c01f01c2009c0bf879b0fd2008428e87a709ee01a42be858102aa053c0568131010201b417a877f0f9a1f2c05080c52ac6019409b8175005a0e9494d811a805b40f46a490590232002c0eb9096804f008400f80e102de05fc3cd83a101020db41b983750f9a053c013811b005a13dc2c084a702aa27dc0df82992ac63522016c02d015a009c08d802101021f341a9816f02fe0bec00f80e107421e6c0c085c31c1625fc4528d87007307c473a8102805b009c08d808106da053c01087cd06e60d4c0b7817f003e03842be81b30482060409884e50efe01cc0b5802d037e0ba41de402d85f60e843cd874f11462efc6c3402781020db40a780210f8a1f2c0b7817f005a052c0df8026805b008404087cd06ea0db40b7801f01c205fc1d080ef05ae01040aa80e71a91009e00f80e1074261c401c81551bfa0502010c051004e007c070817f074205bc01e83a5023600b41ce802100ae0c14aba4057a73a0dd43d3875b0ede1f3c2aa842905661842016c0270042007c0708181005a02b42e180512a7205fc1d083a502de046c9ce838f1f5e3cc461c405181a6009a016c027073a02041b98375036611e43074027804e00b4264936e805b00b40bf87d706da053c17a801f01c200840b580ad02621ac40ba80510302015c9b291a680af00b43d387cf0f0605048cf8027004205ac00f80e113de37fc212866102aa00cc3a140518fba170c0dd8d0c805b009c00f80e1004205ac32f86910d1a10cc0aa814102fe4dbc0568ccb020604c400f80e10db21e5c92089811242091425b897d116e252466581f512ca1c0c0c3877b0dfa29a40a683dd27a2185c0a591590f220e9cb63816e804f05fc00f80e1004205ac38180270fae59ec354865f005a06040288cbf130224fc3ce810300ae053c033d1b5066a049c118807105664b3202bc02102d6009c0168181003e0384b3d8051197e25fc3ee82f5037604c2028c181003e03842e181cd002500b63eb865f2cf6007c070802102d61c0c3cb87a727d637fc3e9814f026204ac3aa878305ea22a40a0811b247e26044a486ed0dfa052c4c2814c804f007c070802102d61c0c3cb861506a60db41ba806d029e0bd4013865f0f861f249ef811b005a01444c0897f127e191c1fb813101962a240ba405186ea007c070802102d61c0c3cb9241100205543ae810713f2020c0cc402d8566197c00f80e1004205ac3cb8181005a49040aa870d057900b600f80e10e0626044be893f116e1e740f880c105b200b2013c36d029e0bd4036837506a6007c070802102d61e5c0138155248225fc4be88a5116e361c0f8810305b20acc060802d82b6052ca7d816e804f01b41ba84d107c9008600f80e1004205fc098802d02de0e8401384e5282a0602016c02102fe007c07087a50f9e04c43ad805103021394016802680a30084a0a403d82fe007c070839d074a0414128811a805b0e949ce811a804f1e9401087cf0f06050430993ed029e05fc17a801f01c21e6c3eb83530ee61f7451596b512fe07c492092f102a900869f6814f003e038432f867f0cf605540a080210fd205fc3cd8027248226044a486ed0296092c09886fd029a1bdc8fd4027804205fc341801f01c20e741d2811b0e2a009c1ba806d056648ec06e83bc804f00840bf801f01c20e94227811a80434fb40a7816f05ee19ec0a0867f02aa007c07087dd02fe1e6c1d0924112fe265409884e509ce0604a9a8174803f008449f805702aa014408d817f003e009c0b5978b245a051a013d39f003f05fc08a80ad0042248402b815500a2046c3808027005a1c4401e85d90bb6051c0ba81810f2a158c3ef84ed003e050436c866909d61c9c17982fb038a02340b7401f80ae0554056814712460534010892100a2046c00f865f1b4a052c0de81c2803f015c0aa80ad1246053437780512eb613a4a3f83f7026218eca27877707b623fc47a801e805b009c0bf8021127e015c0aa8051023605acbc58dcb028d009e0bf8115004224fc02b815500a2046c38087e5075200644018005038a00b40b581030f3e5e2cb6c8649030a051c0a0865f0e460fdc3c1895902023b1471387d1016e43bc01380e70a7604cc4ce83b3056e064a016c019100a200c1d48115015a019c02b8051000a071408d816f047e)) (q (ReplayFast.packedGroup 6 0xec41bc82e905ae096400380030032002c8f880c30086073c04285cf009e016c0288315072e064c4628d3d115e21d41b0943d218a033c7da4051a106033c7d9404f809e014484181512c0d014618a8397118a231c43a8835287a029c7da404fa58e230c0538397062a3eca020c18f033e20c401d403d862a086c0ea403b9fca49ec7d94037a0da3f942489020801b0b5c00c83ae800f0ec401d8fc100164234001803d00863fb4064819f10ca219c7bd8847001a414c0038279217e0244818818f009d001e1d8800d20a6002c846803d00763f040218fed0192067c433884710ca3dec07280030d8e41cc0c7901d206244c400380bd01220c2c0d39127217e0e9c68892810071003602089e300820ec4005908d007a00ec7e080431fda03240cf88651ef621ac4349133001a02b42f29130801b0ec40ae800b211a010c7f680c9007a015c02880af0286045cb308303044e449c89a90dd006e003202bc15d01ca0ec400582e704f20a6475190bf026a44a44e4913480a3039480e804f8d8e41ca020c3b1001642348978041226617a430480ac80830ec4005908d007a00ec7e080431fda03240cf886510ba00640209073233a022c14683af06f205cc69e80f3206101061d8912f0016423401e803b1f82010c7f680c9033e21a448491310bde0102021c2ab2b35010608492691a7a04fc28e90312252104c063403b8762010c82980a5001634f4020803b0325010e1d8800b211a00f4904886510ba00640208fed01be47c41558b7d018641cc1bc80851b2101061d8800b211a3e5c01ec1891a7a42aa01dd1f11fd900e61168144805f1b4c36486c108e61ffa016c46f2e99009e84690a11dba429a00bc01f01c100560a981a1097e21aa009c06b009603aa002c0150026052c00f80e1001e051c3c7811b02fe0e9491f897f1236229444e8005058e0b24086800304c6005c013835306b2053c0258a3921a202ea013c17f003e003c086811b01c20e940a3878f247e25fc44e88a51236005c0d98c230261005e0078147030e06341e0806b06a6053c3bc82f515521fc45808321069e108400b80f12e464d3a00ac0130236007c070817f074a003c086814b0476051c3c787dd030e063416282ed001601ac0a7877906b20bd445381f3002a0ec491f87bd211a3cf44c0897f02a6223c452891b25920a6c55487bb0a3e03ec0648421269d00866568d16802b0204182837719a6058409780028027046c00f80e102fe0e94007810d029608ec0a3878f02aa071404792410dba0014632898112fe002c70e86730ce2223c490891b12ae31c439481f10956004c0a782ff03c6295c00a835307620fb47e58181005e04b4021401582fe061c0c68ecd218a42ac9e5401386b22c042ad860f015a352c1d8813c801f007c0708021004e0e7400a830b005a052c00981550dfe1b7400781bf074e05fc08d81c50f36555c11d800518ca26041d8800b0cbe223c01c878a802700b400a8013004e0e7400f80e102fe1e6c01d811b0e0e0104400803d1301010600f83af01c216f404c8198807b00b40a580150066252401e8141260e053435a8130807b1a1c3728ac6807705fc17a871d02960e7400f80e1030e063414683a71bfa05bc0d38141047a5b1c7ab81d30dc222ec45c8949110a22748d1931b04d60c4c20d822106ae0b4a016c021005a00cc88186eb25d600ec2c1803d05b61c3c74080e2807b004c0568027073a00b40bf8015003e038409886b102ea254c1d7403b805a00cc37592eb02d61d7400980ad004e060401d97c9029900ee00f80e1073a170c65f897d12221fac0ba844d12a62992016c013004200540168155004e156c0bf8131061602b41ce801f01c21ac41d7817503be060c0a681ad0b5a12bc2de8bb0805b0084009801f02aa096400a80ad004e0e742ad80e1051a0b5c0bf80050f360bd4aab898112fe260c49088a5103a4f440a69501095e08840d685fb06625c2c1684015803e053c00a811b06da03f401080e100760f040b381af005a06dc4ac816b0cbe39a40bf403b829e005408d80bf02aa04c40108013003e003c0568027073a156c07082c50076096417382e90736129c462818110921e642e184e5156e46044bf814d11ee2404126852f0a5a0504003877b0db2145c0e88c6480770b14009801f002a046c05f8155004e0e7401080e1029638745d786dd0b160c644ac865f18ca1e5c03e816a802b0db40098027073a008400f80e1051a068c0bf879b14663b3c00a8155248225f445b803b0a06141415582a50296014c8628b2d011642ac8d2403b80420db40058167035e00b44ac843500ce00ec3b4876f065206443578281029500b63d380890145005607e80332206140c0b3831909f1004e01085870b0a00b414c801313ba053a009c01300421614016830b0366141403680b10405004e01085850b0e00b414c8027003e0ebc00a80130942053a009c021003e009c1d7817f01c2046c383857d030204c4272877f00e605ac01e85bd0132004a01ec17f05ea00842be81810262139400f80e10f32009c1ce87dd100225fc4808995270e050200ac5ff002900b601680210afa009c00f803d0082184c30a814102d60aec3d2826d12b20ebc03a938e8083052c016816f047a00842be8181026213942c28587004e007c070817f075e0acc4ee814f037e) (q (ReplayFast.packedGroup 6 0x324015802d068e46740d391a520de00240c78c6b204500b602a800b23ce413c83082151d4203240cf91a510d60214b2a802d20b500ae8f380351d4200aa01ac3471e1e00ae8d2808514310056017800d000e000c1d88039008600d400a947f00a600ac76f803c80570324019800b00560d1c877833910ce21a44238e332046047c30790f30be6048c5e1835b021500ae02a800b23ce413c8308215005641843728f7720b618cc9354015801a00e40218035006600bc0058007000600547ee8ea1019200f4a8e8dbb209e085401b8ccf06160c5c4b19009023e32b46eb4037a0c200ae2f89064802b003401c802f000e00d400a8095031e00acb44803d2cc21d54c0f402b8016479c396802b06721be47ed4015807200ec01e872d1c120054015811f201900563968e0920f200e438e800b006e0c2c83d8c8512c6115400a403dad12036a01dce6321a63aca01bc72d2a3a38246dd906f190a072a01ac0330762002c980809b1bbe047c0128eb1195a049c6eb84c71b1900be005800d0762008c0bf40278446085485390890cf236ea011cead21890036003800300320ec4005800d00463b5c8418315043600f402f8061006e3eac0209013004e00ec82580f1299e431411382a51d1e0a7c105803f14ae0094384909f005a105c84d40278016008c1d88019000e00f402f8061006e3eac02c800321060c5401a8ed72142009c20e84190826427c84d909d005e0f3c317848480770104ade803a8083002c01183b10032001c006803d00be018401b8fab01ca103476b80470082431411382a51d1e0a7c105803f1ed2295c0128709213e058c0168bf28083002c01180070006420c18a8b390016008c1d88019000e00f402f8061006e3eac072840d066a0c04c2b8047218a0104093823500e1011e005802307620064003803d00be018401b8fab01ca0164206800321060c5401a957302ae01c411a90a7004e10542a0909c806f420c10d8003062a09a401b88ad06c20d9c3d8805706f203fc8b8403d8016008c1d8803d066a0ccc1809857008e34f486240478016008c1d8803d066a0c04c2b9089008e1dbc1998125000e420c10d8003062a00d400680f7024e09a47d580e5008208d41818acb057e01c484f8093086a3f8c85080cd1bb50106011800b00060ec419a833321060c04c2b908929ea001c10d8315214e256402083611a7a479a020c8ab115a21ec43981ff02b100f6003800b0046420c0018315029d008e003800300460c540a783b1066a0bfc00c83af0556015401e80070046086c01a815107620ccc946840d024e0aca01ec0070006008c18a800d00320ec406280cf007a47c41558b7d0086030c0e783790fd2262404e8a5909265a2424784950aae16b47eb8fd91d1a196417f80d50222175c35d403f88da089c14f88d114ad00f6064800d000600641d8803d075e05fc0df82a5024a0ccc093813900a500f600590fb001a1cb423680c91cc60314003800300460c5400c83b1074e00f4b448fdd200600fc0e78fdf1fd2014c0b2949310b100fe7318389070e234419a8baf1c3a2ce47b48052807b0e9c2368d3d00760e2495688d11c3900ee0058194806f21cc963831504d247cc0534023801a001c00183b1007642a401183a705563f94034803d209a055c0204023807642a400385cf001a000c00c800b075e014401f82ef004601b4005806b0066014401d90a9008e001c0a8800d000634f48108317169a00dcade90d9004210fc03183e880471c740238ef123e2010c52c80c320da3ecc86b802315a600c482692bb1d9e436201fce1d007a3f9406f91f1018641b40118ad30272413201ec0b900d2413469e92ad006d00ee0038151001a089c1528e8f007a53448f88fe50076295c7cb8fb280770a941d8894103e200ec0038019073a00cc0a382c50d5600fc1ac817e807f2c847bf8707009d00f615283b1128207c401d800702a200340018019073a0b140d2801d0f3600f4019803f038e2c9438397e1009f08ec90f403f82f22d3201ec22703e20b142118a5705e23f947d980ed010e098486b91a5007e3c1a01dc00d000600641d8803d06f2016c11382a51c6a3a3c0e3802902fa00cc027842314ae40842fa8c7700750146064805100863f9202dd0a9000e003407b8347209a00f41bc800d00060ec469e8041866606fa01ec00d000e000c00c83b1007a42a407b8347209a01041d38d3d0666408418b8bec808303dc1a3904d00060ebc5218d3d20420c5c585403d8762089c1528e3503e2001c0a8800d000600641ce800b01ee3a3c014803d2042013c03394d123e2010402d4067a40a2fb2027c03308e100f618b810f17ce2fdc07880f50ff61e6c903400d800e000c00c83b10016096417382d705d600341bc8a430496013c02a805700b60544064803d00ce3a3c0e780290082408418b810f1d5203c446288c71186253c0c1904d109220d44338ecf0272048401d81a921b201fc29a85df0be640a2020c0c90081019e00190a900ce0c5c8108d3d00db4134034c34702fd019e1bc825900060e5c461886729b100f60018035062a086c1cb88c5115e21d44138367007a076ca1e840d0f6219b40dc86230d3e615c87c405b80063f9418a8397118a21d401e943d0372615c7f440578006420c18a8397118a21d401e943d0372615c844404f801a) (ReplayFast.packedGroup 6 0x2003c0e1400186f2005c0bf879b00020534002800f028e002c4bf891b0262001c0a780030345001e1ac87f11846197c004400382fe00040a680050016260449f800f028e00540018027000e0504b74816b00320032003c005004e005c0bf83a50e0e0a340988001029a002c4bf891b130224fc447800f028e000c3cd818703ce004c010814b015a10fc611816b1e2a040c11d927706a60d6c1ae8185053a197c51c800727f2445c875400b802a005c3fd81fd023500160078147002e1bfc1bc817f0f36002c0a782ff27aa068c1d297e102e205040f38004801704c40078147062205d40bf801706b2002c0c0837d305d002e00b87dd062205d409884e702fe002c0078147155e05ac00093fb0299002e1888175002e05fc3cd80ad0016053c17a81310efe0192005c01702fe0c440cc858d130224fc000814d0fd20de49ea81a30016092c37b81e702825b648fd816a8017005c37f80048003002cb398001015a12bc00580110db6005c37f845502fe1e6c0c68187253616b408d8131035a16f41d2804d003646c40e484210ad20b3c166400b80021b6c00b86ff08aa05fc3cd818d030e05d421d801d015a06740cc84af02ee01dc005858d009a23944908983083213cca80881d01a20a4a00ec1750876005c0008455003a06040d58ada803b00441c7801702fe046c1d2879b2fc226044478011000217440d889570296092ca6885572fe60bcc3b1876f0fb605aa008c01702fe1e6c0b6818302ea004408d83a52fc225f44889123026100460bf800102da060c00b81750166060437f879b026205249294001801e051c001817f004a004400f813108aa005c05681ad000204ec0ba4001815a00443f480170f3610fc00e8001089a06044e986d50b86046c38383a5009a2f64255865f0045009622a802b005206b4098814107be000c012916e805704c40a083df0ef611541bc81750356007401585bd04a645ba015c4e7002e05fc3cd8a9907c6068c17a814e8027004c0aa4029878e0552001c00302a9009e0258154804b03640aa400980120552000c00102a9008e502815480431d240aa401fa5da055200ec70d02a900663848154802b1ba40aa40118dca0552006c74102a9002e36d82428013000c0894007809212ea001c0090066002c0018dd7000e13146c640078012001c94040038022002417780030016020400684d70c1e4d54195400d803e00cc00584b88013003401980090032375a006c00d0996025a006c00300160eec177807f02d10026176800d00120052006d36f05d6002c68b800d023d005600a836e801b0bac005800c8033002c1758d171b1a047c006d45700190056001808105d6002c0b080208023138400584cc801b2cdc0cb40098006002c26983ba800f0bb41778003023a0202001c00700320ec400495bd00060e1c354810c8007001c69e800d07620cdc00182790251000e003800b001a0024ade8003037e1fa41d38129007a03a2004c0071a7a003400183b10016064c13c8009066e06fca6896ba8013002c0038d3d076200340c98279001208b400c938b0d5228e4086400982ba3b3c76680292d75001e00e800d002a09e416b82590016001c8f383b1002243ec0048fab0c3e3f8a004c27904b20ce443280091f3a52b41a380268013219c963886510a2029c0048087152e51fc0294011801a005413d82790046009406789891c8a0042012c00d002a09e400580231ea609cc13d8ed711fa427a011d1f1003a003400a827905ae096400383b1001600940118fab20d603e4ac992c3152d00960128fa715a6009ea3f8fb4804b0ce443392c710ca2144053959500122a5c1a3947f20dd0076006801504f20964005800723ce412c7d280cf033e219c96380a72b2a021c82291f11fb900560138ea1003a003411680151fba037c17880c3013e00948f140158016009c82580151f4a001c8f38f96804f0074006947f000e00ac10a822300ba009c00e8015001a43e47da968921de00b47f48339010e219c963962501520d7c873402d800e00ac10a801d044643e4787800d045a037c17896a3013d00ae013801d002a002c003800d045a00ac70e8baf1be605fc8f3834728fe3ed47cb8fe88057009c022801d002a002c00391e7001a08b400182ef02fe0d1ca3f8fb50062033c19c863110ce103442380711c66408c0b190f3083a1084877968921f1009e00e80150016001c8f3800d045a0ec476b80230056037c8f882f120d603e4013802d0dca027a016d3010616167a013c215004e47fc844402b80160034003802b042a51fc844402b80163eac01890fb0056427c7f18087008a0034003800301ae404c01690a7005e104420b909d21360f3ca45402f8062208cae592c706165894688909a805b002c84f8fab1fc6021c87d8031001a001c1d8865f083e3a5490b95cb1066226418596592c4a047cb5d845521362ebc803402b808a0034116800700060ec400580ed2d120bc4853822301ae404c08f90a11132108490b401d802a002c00391e7001a000c1d8828d074e0a94155802d0056008c7d590891fc6007410a830b06c23cdc455402ba3ce00ac029817e805b479c8258fdd1f4a021c8d2402b82fe46941a380871f690056005800723ce000c1d8802f002a0a341d382ad05420a94155817f00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36486 : (runProg 6 (evenMask 217) (s36486,get4 s36486 0) p36486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h94 h96 h103 h106 h110 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36486 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,(R (R Z7035 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z942,(R Z4247 u62 62),Z942,Z942⟩,⟨(R u103 Z1797 103),(R Z5105 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2489,Z5838,Z2489,Z2489⟩⟩,⟨⟨(R u68 Z173 68),Z3527,Z7405,(R u68 Z173 68)⟩,⟨(R Z1123 u94 94),(R Z4559 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R Z5305 u62 62),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2698,(R (R Z6168 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z415 65),Z3719,(R Z7647 u94 94),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z4728,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,(R Z5453 u91 91),Z2138,Z2138⟩,⟨(R u53 Z2810 53),Z6430,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3884,(R (R Z7841 u64 64) u128 128),(R u78 Z634 78)⟩,⟨Z1470,(R (R Z4993 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2276,Z5694,Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z6682,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3341,(R (R Z7094 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z4306 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5155 u62 62) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5866 u62 62),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3572,(R (R Z7482 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1157,(R (R Z4583 u62 62) u106 106),Z1157,Z1157⟩,⟨(R u103 Z2025 103),Z5354,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2721 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z466 u14 14),Z3756,(R (R Z7704 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1312,(R (R Z4921 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2194,Z5525,Z2194,Z2194⟩,⟨Z2875,Z6486,Z2875,Z2875⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1566,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1566,Z1566⟩,⟨Z2319,(R (R Z5759 u62 62) u106 106),Z2319,Z2319⟩,⟨(R u57 Z3015 57),Z6737,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z88,Z3386,(R (R (R Z7169 u64 64) u110 110) u128 128),Z88⟩,⟨(R u53 Z1039 53),(R Z4368 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1891 53),Z5177,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2613,Z6022,Z2613,Z2613⟩⟩,⟨⟨(R u103 Z317 103),Z3598,(R Z7522 u94 94),(R u103 Z317 103)⟩,⟨Z1180,Z4652,Z1180,Z1180⟩,⟨(R u103 Z2057 103),Z5386,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2741 117),Z6318,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z546,Z3792,(R (R Z7744 u94 94) u110 110),Z546⟩,⟨Z1346,(R (R Z4943 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2224,Z5563,Z2224,Z2224⟩,⟨(R Z2909 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z833,(R (R Z4118 u15 15) u79 79),Z833,Z833⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5038 u15 15) u79 79),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2404,(R Z5780 u106 106),Z2404,Z2404⟩,⟨Z3086,(R (R Z6838 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3445,(R (R Z7282 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1084,Z4490,Z1084,Z1084⟩,⟨Z1942,(R Z5221 u91 91),Z1942,Z1942⟩,⟨Z2667,(R (R Z6098 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z367 68),Z3651,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),Z4690,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2082,Z5408,Z2082,Z2082⟩,⟨(R u53 Z2760 53),Z6366,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3839,Z7797,(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4962 u15 15) u79 79) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2247,(R Z5668 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2937 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z899,(R Z4181 u62 62),Z899,Z899⟩,⟨Z1734,(R (R (R Z5054 u15 15) u62 62) u79 79),Z1734,Z1734⟩,⟨Z2455,Z5813,Z2455,Z2455⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6934,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3259 u128 128),(R (R Z7052 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z4266,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1808 103),(R Z5128 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5843,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3536,(R (R Z7422 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1127 u94 94),(R Z4566 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2007 103),(R (R Z5317 u91 91) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2704,Z6186,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z424 65),Z3727,(R (R Z7666 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R (R Z4904 u15 15) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2145,(R (R Z5479 u62 62) u91 91),Z2145,Z2145⟩,⟨(R u117 Z2833 117),Z6442,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z651 u79 79),(R Z3935 u106 106),(R (R Z7848 u64 64) u128 128),(R Z651 u79 79)⟩,⟨Z1487,(R (R Z4998 u15 15) u79 79),Z1487,Z1487⟩,⟨(R Z2289 u106 106),Z5698,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2979 121),(R Z6694 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,Z7120,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4324 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z5161,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2581,Z5954,Z2581,Z2581⟩⟩,⟨⟨(R Z250 u14 14),Z3579,(R (R Z7500 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1162,Z4596,Z1162,Z1162⟩,⟨(R u103 Z2029 103),Z5360,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2726 53),Z6258,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3762,(R (R Z7717 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1322,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1322,Z1322⟩,⟨Z2200,(R Z5542 u106 106),Z2200,Z2200⟩,⟨(R Z2883 u64 64),(R (R Z6492 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4092 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2336,(R (R Z5766 u62 62) u106 106),Z2336,Z2336⟩,⟨(R u121 Z3036 121),Z6781,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3415,Z7196,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),Z4406,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R Z5185 u62 62),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,Z6034,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3613,(R (R Z7527 u94 94) u110 110),(R u4 Z339 4)⟩,⟨Z1185,(R Z4668 u62 62),Z1185,Z1185⟩,⟨(R u103 Z2061 103),Z5393,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2745 117),(R Z6333 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3803,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z555 4)⟩,⟨Z1358,(R (R Z4947 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2233,(R Z5570 u62 62),Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R (R Z6554 u94 94) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4130 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5042 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5785 u106 106),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3093,(R (R (R Z6847 u64 64) u94 94) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3471,(R (R Z7292 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1093,Z4501,Z1093,Z1093⟩,⟨Z1949,(R Z5271 u106 106),Z1949,Z1949⟩,⟨Z2677,Z6114,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R (R Z7617 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),Z4700,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2091 57),Z5412,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2782 117),(R Z6386 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3858,Z7806,(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),(R (R Z4967 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2255,Z5674,Z2255,Z2255⟩,⟨(R u121 Z2941 121),Z6642,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z911,Z4188,Z911,Z911⟩,⟨Z1744,(R Z5071 u62 62),Z1744,Z1744⟩,⟨Z2461,Z5822,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,Z7076,(R u1 Z16 1)⟩,⟨(R u4 Z973 4),Z4286,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5136 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2507,(R Z5852 u62 62),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z193 1),Z3543,(R Z7447 u94 94),(R u1 Z193 1)⟩,⟨Z1132,(R Z4572 u106 106),Z1132,Z1132⟩,⟨(R u103 Z2011 103),Z5328,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2709,Z6210,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z431 65),Z3735,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u65 Z431 65)⟩,⟨Z1294,(R (R Z4909 u15 15) u79 79),Z1294,Z1294⟩,⟨Z2154,(R Z5493 u91 91),Z2154,Z2154⟩,⟨(R u117 Z2843 117),Z6462,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2293,Z5702,Z2293,Z2293⟩,⟨(R u57 Z3001 57),Z6702,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3373,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4350 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z5166,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2600,Z5974,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z268 78),Z3585,(R (R Z7511 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1167,Z4604,Z1167,Z1167⟩,⟨Z2045,(R Z5375 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2731 53),Z6286,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3778,(R (R (R Z7729 u64 64) u110 110) u128 128),(R Z515 u15 15)⟩,⟨Z1334,(R (R Z4933 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2213,(R Z5548 u106 106),Z2213,Z2213⟩,⟨Z2895,Z6510,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4104 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1637 96),(R (R Z5029 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2346 u110 110),(R (R Z5772 u62 62) u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3052,Z6801,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3422,(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4414 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5190 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2658,Z6054,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z346 4),Z3635,Z7544,(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z4680,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2066 103),Z5399,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2750 117),Z6342,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3826,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z563 4)⟩,⟨Z1367,(R (R Z4951 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2237,(R Z5575 u62 62),Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z877,(R Z4151 u106 106),Z877,Z877⟩,⟨(R u65 Z1692 65),(R (R Z5046 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2432 103),(R Z5794 u62 62),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3100 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3488,(R (R Z7342 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1101,(R Z4506 u62 62),Z1101,Z1101⟩,⟨Z1962,(R Z5283 u62 62),Z1962,Z1962⟩,⟨Z2683,(R Z6130 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z389 1),Z3697,Z7624,(R u1 Z389 1)⟩,⟨Z1231,(R Z4715 u62 62),Z1231,Z1231⟩,⟨(R u57 Z2102 57),(R (R Z5421 u91 91) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2786 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z619,Z3862,(R (R Z7817 u64 64) u128 128),Z619⟩,⟨Z1436,(R (R Z4972 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2261,Z5679,Z2261,Z2261⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z917,Z4206,Z917,Z917⟩,⟨(R Z1762 u106 106),Z5084,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2469,(R Z5826 u62 62),Z2469,Z2469⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7087,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4298,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z5151 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5859,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3550,Z7463,(R u65 Z208 65)⟩,⟨Z1151,(R Z4579 u106 106),Z1151,Z1151⟩,⟨(R u103 Z2018 103),Z5333,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2715,Z6222,Z2715,Z2715⟩⟩,⟨⟨Z456,Z3741,(R Z7689 u94 94),Z456⟩,⟨Z1302,(R (R Z4917 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2161,(R (R Z5501 u62 62) u91 91),Z2161,Z2161⟩,⟨(R u117 Z2847 117),(R Z6477 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4076 u15 15) u79 79),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z5016 u15 15) u79 79) u106 106),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2302,(R Z5707 u62 62),Z2302,Z2302⟩,⟨(R u57 Z3011 57),Z6716,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3380,(R (R (R Z7136 u64 64) u94 94) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4358 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1877 53),Z5171,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2608,Z6002,Z2608,Z2608⟩⟩,⟨⟨Z281,Z3593,Z7516,Z281⟩,⟨Z1176,Z4637,Z1176,Z1176⟩,⟨(R Z2052 u39 39),(R Z5379 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2737 117),Z6302,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3784,(R Z7735 u94 94),(R (R Z540 u79 79) u91 91)⟩,⟨Z1338,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1338,Z1338⟩,⟨Z2220,(R Z5557 u62 62),Z2220,Z2220⟩,⟨Z2904,Z6524,Z2904,Z2904⟩⟩,⟨⟨Z811,(R (R (R Z4113 u15 15) u62 62) u79 79),Z811,Z811⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5034 u15 15) u62 62) u79 79),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2353,(R Z5776 u106 106),Z2353,Z2353⟩,⟨(R Z3073 u64 64),Z6824,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3428,(R (R Z7264 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1076,(R Z4476 u106 106),Z1076,Z1076⟩,⟨Z1931,Z5204,Z1931,Z1931⟩,⟨Z2662,Z6078,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z353 4),Z3644,(R (R Z7560 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1211,Z4684,Z1211,Z1211⟩,⟨Z2071,Z5404,Z2071,Z2071⟩,⟨(R u53 Z2754 53),Z6350,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3830,(R (R Z7790 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1398,(R (R (R Z4957 u15 15) u79 79) u91 91),Z1398,Z1398⟩,⟨Z2241,(R Z5663 u106 106),Z2241,Z2241⟩,⟨(R u121 Z2933 121),(R (R Z6600 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z888,Z4174,Z888,Z888⟩,⟨Z1706,(R (R Z5050 u15 15) u79 79),Z1706,Z1706⟩,⟨(R u103 Z2441 103),(R Z5805 u62 62),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3104 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3495,(R (R Z7387 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1114,Z4511,Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z5297,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2693,(R Z6154 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3712,(R (R Z7632 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z4722 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),(R Z5446 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2805,Z6418,Z2805,Z2805⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3880,(R (R Z7826 u64 64) u128 128),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,(R (R Z4976 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2268,(R Z5685 u62 62),Z2268,Z2268⟩,⟨(R u57 Z2950 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z935,Z4238,Z935,Z935⟩,⟨(R Z1787 u39 39),(R (R Z5092 u91 91) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2478 u64 64),(R Z5833 u62 62),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3232 u64 64),(R Z7023 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3256,(R (R Z7036 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z956,(R Z4248 u62 62),Z956,Z956⟩,⟨Z1799,Z5107,Z1799,Z1799⟩,⟨Z2498,Z5839,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z174 68),Z3530,(R (R Z7410 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1124 u94 94),(R Z4563 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z5308 u62 62),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2700,Z6174,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z418 65),Z3721,(R Z7650 u94 94),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z4730 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R (R Z5466 u91 91) u106 106),Z2140,Z2140⟩,⟨(R u53 Z2817 53),(R Z6434 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3885,(R (R Z7842 u64 64) u128 128),(R u78 Z635 78)⟩,⟨Z1472,(R (R Z4994 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2278,Z5695,Z2278,Z2278⟩,⟨(R u121 Z2974 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R (R Z7106 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4308 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5156 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2560,(R Z5869 u62 62),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3574,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u65 Z219 65)⟩,⟨Z1158,(R (R Z4584 u62 62) u106 106),Z1158,Z1158⟩,⟨(R u103 Z2026 103),Z5355,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2722 53),Z6238,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3758,Z7707,(R u78 Z467 78)⟩,⟨Z1313,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1313,Z1313⟩,⟨Z2195,Z5528,Z2195,Z2195⟩,⟨Z2878,(R (R Z6489 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4088 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1568,(R (R Z5021 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2320,(R Z5761 u106 106),Z2320,Z2320⟩,⟨(R u121 Z3026 121),(R (R Z6747 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3390,(R (R Z7172 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4382 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5179,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2622,(R (R Z6026 u64 64) u128 128),Z2622,Z2622⟩⟩,⟨⟨(R Z328 u79 79),Z3599,(R Z7523 u94 94),(R Z328 u79 79)⟩,⟨Z1181,Z4656,Z1181,Z1181⟩,⟨(R u103 Z2058 103),(R Z5388 u62 62),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2742 117),Z6322,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3795,(R Z7746 u94 94),(R u4 Z548 4)⟩,⟨Z1347,(R (R Z4944 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2225,(R Z5564 u62 62),Z2225,Z2225⟩,⟨(R Z2910 u128 128),(R Z6542 u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4120 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R Z5039 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2407,(R (R Z5781 u62 62) u106 106),Z2407,Z2407⟩,⟨Z3087,(R Z6839 u94 94),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3446,(R (R Z7286 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1087,Z4491,Z1087,Z1087⟩,⟨Z1945,Z5228,Z1945,Z1945⟩,⟨Z2668,(R (R Z6100 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z3671,Z7600,(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),Z4692,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2083,Z5409,Z2083,Z2083⟩,⟨(R u53 Z2763 53),Z6374,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3840,(R Z7799 u110 110),(R u68 Z587 68)⟩,⟨Z1418,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1418,Z1418⟩,⟨Z2248,(R Z5669 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2938 121),Z6630,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z901,(R Z4182 u62 62),Z901,Z901⟩,⟨Z1735,(R (R Z5055 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2456,(R Z5816 u62 62),Z2456,Z2456⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3260 u128 128),Z7056,(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z4274 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,Z5130,Z1815,Z1815⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5845 u62 62),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3538,(R (R Z7433 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1128 u94 94),(R Z4567 u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2008 103),(R Z5319 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2705,Z6190,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z427 65),Z3729,(R (R Z7672 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z4905 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2147,(R Z5484 u91 91),Z2147,Z2147⟩,⟨(R u117 Z2834 117),(R (R Z6445 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3962,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u78 Z679 78)⟩,⟨(R Z1495 u94 94),(R (R Z4999 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2290 u106 106),Z5699,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2981 121),(R (R (R Z6697 u64 64) u110 110) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,Z7122,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z4330 u91 91) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z5162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2582,Z5958,Z2582,Z2582⟩⟩,⟨⟨(R Z253 u14 14),Z3581,Z7501,(R Z253 u14 14)⟩,⟨Z1163,Z4599,Z1163,Z1163⟩,⟨Z2030,(R Z5361 u62 62),Z2030,Z2030⟩,⟨(R u53 Z2727 53),Z6266,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,Z3763,(R (R Z7722 u64 64) u128 128),Z493⟩,⟨Z1328,(R (R Z4929 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2207,(R Z5544 u106 106),Z2207,Z2207⟩,⟨(R Z2884 u64 64),(R Z6494 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4096 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1588 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2342 u110 110),(R Z5768 u106 106),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3037 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,(R (R Z7201 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z4409,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5186,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2639,Z6042,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3620,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u4 Z340 4)⟩,⟨Z1186,Z4674,Z1186,Z1186⟩,⟨(R u103 Z2062 103),(R Z5395 u62 62),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2747 117),(R Z6334 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3805,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z557 4)⟩,⟨Z1359,(R (R Z4948 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2234,Z5571,Z2234,Z2234⟩,⟨(R u57 Z2921 57),(R Z6562 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4134,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),(R (R Z5043 u15 15) u79 79),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2428,(R Z5787 u106 106),Z2428,Z2428⟩,⟨Z3094,(R (R Z6855 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3472,(R (R Z7306 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1098,Z4502,Z1098,Z1098⟩,⟨Z1950,(R Z5272 u106 106),Z1950,Z1950⟩,⟨Z2678,Z6118,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z378 68),Z3691,Z7618,(R u68 Z378 68)⟩,⟨(R u96 Z1223 96),(R Z4702 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2093 57),(R Z5413 u62 62),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2783 117),Z6390,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z595,Z3859,(R (R Z7807 u64 64) u128 128),Z595⟩,⟨(R u96 Z1432 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2256,Z5675,Z2256,Z2256⟩,⟨(R u121 Z2942 121),Z6646,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z913,Z4190,Z913,Z913⟩,⟨Z1750,(R Z5073 u91 91),Z1750,Z1750⟩,⟨Z2463,Z5823,Z2463,Z2463⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R Z7081 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z4289,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z5137,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5855 u62 62),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3546,(R (R Z7449 u94 94) u110 110),(R u65 Z202 65)⟩,⟨Z1134,(R Z4574 u106 106),Z1134,Z1134⟩,⟨(R u103 Z2012 103),(R Z5330 u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2710,Z6213,Z2710,Z2710⟩⟩,⟨⟨Z436,Z3737,(R (R Z7686 u64 64) u128 128),Z436⟩,⟨Z1296,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1296,Z1296⟩,⟨Z2157,(R Z5494 u91 91),Z2157,Z2157⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6466,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4064 u15 15) u79 79) u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1499,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1499,Z1499⟩,⟨(R Z2294 u106 106),(R Z5703 u62 62),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z6708 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3375,(R Z7128 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4352 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z5168,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z5978,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z269 78),Z3586,(R Z7512 u94 94),(R u78 Z269 78)⟩,⟨Z1169,Z4608,Z1169,Z1169⟩,⟨Z2046,(R Z5376 u106 106),Z2046,Z2046⟩,⟨(R u53 Z2732 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z517,Z3780,(R (R Z7731 u64 64) u128 128),Z517⟩,⟨(R Z1335 u94 94),(R (R Z4934 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2216,Z5552,Z2216,Z2216⟩,⟨Z2897,(R Z6517 u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4108 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1638 96),(R (R Z5030 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2347,(R Z5773 u106 106),Z2347,Z2347⟩,⟨Z3061,(R (R Z6805 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3424,(R (R Z7247 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1065 117),(R Z4415 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z5191,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2659,Z6058,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z347 4),Z3637,(R (R Z7545 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),Z4681,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,(R Z5401 u62 62),Z2067,Z2067⟩,⟨(R u117 Z2751 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3827,(R (R Z7775 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1394,(R (R (R Z4952 u15 15) u79 79) u91 91),Z1394,Z1394⟩,⟨Z2238,(R Z5582 u62 62),Z2238,Z2238⟩,⟨(R u121 Z2930 121),Z6578,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z882,Z4165,Z882,Z882⟩,⟨(R u65 Z1694 65),(R (R Z5047 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2435 103),(R Z5800 u62 62),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3101 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3489,(R (R Z7352 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1103,(R Z4508 u62 62),Z1103,Z1103⟩,⟨Z1963,Z5288,Z1963,Z1963⟩,⟨Z2684,Z6142,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z392 1),Z3707,(R (R Z7626 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1235,(R Z4716 u62 62),Z1235,Z1235⟩,⟨Z2105,(R Z5424 u91 91),Z2105,Z2105⟩,⟨(R u117 Z2787 117),Z6402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3866,(R Z7819 u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1438 96),(R (R Z4973 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2264,Z5681,Z2264,Z2264⟩,⟨Z2946,(R Z6658 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z922,(R Z4214 u106 106),Z922,Z922⟩,⟨(R Z1763 u106 106),Z5085,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2472,Z5827,Z2472,Z2472⟩,⟨Z3211,(R (R Z7008 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3331,Z7089,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4301,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5152 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5860 u62 62),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3563,(R (R Z7467 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1153,(R Z4580 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2021 103),Z5334,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2716,Z6224,Z2716,Z2716⟩⟩,⟨⟨(R Z461 u14 14),Z3750,(R Z7691 u94 94),(R Z461 u14 14)⟩,⟨Z1305,(R (R Z4918 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2162,(R (R Z5506 u62 62) u91 91),Z2162,Z2162⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6478 u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z5017 u15 15) u79 79) u106 106),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2313,(R Z5755 u106 106),Z2313,Z2313⟩,⟨(R u57 Z3012 57),Z6719,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3382,Z7140,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4362 u62 62) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z5172,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2609,Z6006,Z2609,Z2609⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3594,Z7517,(R (R Z303 u15 15) u39 39)⟩,⟨Z1177,(R Z4642 u62 62),Z1177,Z1177⟩,⟨(R Z2053 u39 39),(R (R Z5380 u62 62) u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2738 117),Z6306,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3786,(R Z7736 u94 94),(R Z543 u91 91)⟩,⟨(R Z1339 u94 94),(R (R Z4938 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2221,Z5559,Z2221,Z2221⟩,⟨(R Z2906 u128 128),Z6526,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4114 u15 15) u62 62) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5035 u15 15) u79 79),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2359,(R (R Z5777 u62 62) u106 106),Z2359,Z2359⟩,⟨(R Z3074 u64 64),Z6827,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,(R (R Z7271 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1077,Z4480,Z1077,Z1077⟩,⟨Z1935,(R Z5206 u62 62),Z1935,Z1935⟩,⟨Z2663,Z6082,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z361 68),Z3645,(R (R Z7577 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1212,(R Z4685 u62 62),Z1212,Z1212⟩,⟨Z2072,Z5405,Z2072,Z2072⟩,⟨(R u53 Z2756 53),Z6358,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3833,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u68 Z580 68)⟩,⟨Z1403,(R (R (R Z4958 u15 15) u79 79) u91 91),Z1403,Z1403⟩,⟨Z2242,(R Z5665 u106 106),Z2242,Z2242⟩,⟨(R u121 Z2934 121),Z6602,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z890,Z4175,Z890,Z890⟩,⟨Z1712,(R (R Z5051 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u103 Z2444 103),Z5806,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3105,(R (R Z6900 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3498,(R (R Z7391 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1115,Z4512,Z1115,Z1115⟩,⟨(R Z1972 u110 110),(R Z5301 u62 62),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2694,Z6158,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z402 1),Z3713,(R Z7633 u94 94),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z4724 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5448 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,Z6422,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z631 78),Z3881,(R (R (R Z7829 u64 64) u110 110) u128 128),(R u78 Z631 78)⟩,⟨Z1450,(R (R (R Z4977 u15 15) u62 62) u79 79),Z1450,Z1450⟩,⟨Z2273,(R Z5691 u62 62),Z2273,Z2273⟩,⟨(R u57 Z2954 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z938,Z4242,Z938,Z938⟩,⟨(R Z1788 u39 39),(R (R Z5100 u62 62) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2480 u64 64),Z5834,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3233 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3257,Z7038,(R u1 Z8 1)⟩,⟨(R Z964 u91 91),(R Z4254 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z1802 103),Z5111,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5841 u62 62),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z175,Z3531,Z7417,Z175⟩,⟨Z1125,(R Z4564 u106 106),Z1125,Z1125⟩,⟨(R u103 Z2004 103),(R Z5312 u62 62),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2701,Z6178,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z421 65),Z3725,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z4731 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2141,(R Z5476 u91 91),Z2141,Z2141⟩,⟨(R u53 Z2819 53),Z6438,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z644,Z3886,(R (R (R Z7845 u64 64) u110 110) u128 128),Z644⟩,⟨Z1473,(R (R Z4995 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2285,(R Z5696 u62 62),Z2285,Z2285⟩,⟨(R u121 Z2976 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z7117 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4310,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5157,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,(R Z5872 u62 62),Z2576,Z2576⟩⟩,⟨⟨Z228,Z3575,(R (R Z7487 u64 64) u128 128),Z228⟩,⟨Z1160,(R Z4586 u106 106),Z1160,Z1160⟩,⟨(R u103 Z2027 103),Z5357,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2724 53),Z6242,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3760,(R Z7708 u110 110),(R u78 Z472 78)⟩,⟨Z1316,(R (R Z4923 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2196,Z5529,Z2196,Z2196⟩,⟨(R Z2880 u64 64),(R (R Z6490 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4089 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1571,(R (R Z5022 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2321,(R Z5762 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3027 121),(R (R Z6763 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3412,(R (R Z7187 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z4398,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R Z5181 u62 62),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,(R (R Z6028 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3601,(R Z7525 u94 94),Z334⟩,⟨Z1182,(R Z4665 u62 62),Z1182,Z1182⟩,⟨(R u103 Z2059 103),Z5389,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2743 117),Z6326,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3799,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u4 Z551 4)⟩,⟨Z1348,(R (R Z4945 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2228,Z5566,Z2228,Z2228⟩,⟨(R Z2911 u128 128),(R Z6546 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4122,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5040 u15 15) u62 62) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,(R Z5783 u106 106),Z2413,Z2413⟩,⟨Z3088,(R Z6843 u94 94),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3469,(R (R (R Z7289 u64 64) u110 110) u128 128),(R u4 Z158 4)⟩,⟨Z1088,Z4492,Z1088,Z1088⟩,⟨Z1947,Z5250,Z1947,Z1947⟩,⟨Z2669,Z6102,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3675,(R (R Z7604 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1218,Z4696,Z1218,Z1218⟩,⟨(R u57 Z2086 57),(R Z5410 u62 62),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2780 117),Z6378,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3841,Z7801,(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2253,(R (R Z5670 u62 62) u106 106),Z2253,Z2253⟩,⟨(R u121 Z2939 121),Z6634,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z905,(R Z4184 u62 62),Z905,Z905⟩,⟨Z1736,(R (R (R Z5056 u15 15) u62 62) u79 79),Z1736,Z1736⟩,⟨Z2458,Z5819,Z2458,Z2458⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u128 128),(R (R Z7067 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),(R Z4275 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5134,Z1818,Z1818⟩,⟨(R Z2505 u128 128),(R Z5848 u62 62),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u1 Z188 1),Z3539,(R (R Z7443 u64 64) u128 128),(R u1 Z188 1)⟩,⟨Z1129,(R Z4568 u106 106),Z1129,Z1129⟩,⟨(R u103 Z2009 103),(R Z5322 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2706,(R Z6194 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z428 65),Z3732,(R (R Z7677 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1290,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1290,Z1290⟩,⟨Z2149,(R Z5487 u91 91),Z2149,Z2149⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6446 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4056 u15 15) u79 79),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u78 Z680 78)⟩,⟨(R Z1496 u94 94),(R (R (R Z5000 u15 15) u62 62) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2291 u106 106),(R Z5700 u62 62),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2999,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3359,Z7123,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z4344 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5163 u62 62),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2585,Z5962,Z2585,Z2585⟩⟩,⟨⟨(R Z254 u14 14),Z3582,Z7507,(R Z254 u14 14)⟩,⟨Z1164,Z4600,Z1164,Z1164⟩,⟨Z2042,Z5362,Z2042,Z2042⟩,⟨(R u53 Z2728 53),Z6270,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z503,Z3775,(R Z7723 u110 110),Z503⟩,⟨Z1329,(R (R Z4930 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2210,(R Z5545 u106 106),Z2210,Z2210⟩,⟨(R Z2885 u64 64),Z6498,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4100 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1594,(R (R (R Z5027 u15 15) u62 62) u79 79),Z1594,Z1594⟩,⟨(R Z2344 u110 110),(R Z5769 u106 106),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3039 121),Z6795,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,(R (R Z7214 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),Z4410,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5188 u62 62),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2646,Z6046,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z341 4),Z3629,(R (R Z7538 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1189,Z4676,Z1189,Z1189⟩,⟨(R u103 Z2064 103),Z5396,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2748 117),Z6338,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3806,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u4 Z560 4)⟩,⟨Z1363,(R (R Z4949 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2235,Z5573,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z859,Z4142,Z859,Z859⟩,⟨Z1680,(R (R Z5044 u15 15) u79 79),Z1680,Z1680⟩,⟨(R u103 Z2429 103),(R (R Z5788 u62 62) u106 106),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3098,Z6861,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3475,(R (R Z7319 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1099,Z4504,Z1099,Z1099⟩,⟨Z1954,(R (R Z5275 u62 62) u106 106),Z1954,Z1954⟩,⟨Z2680,Z6122,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z379 68),Z3692,(R Z7619 u110 110),(R u68 Z379 68)⟩,⟨(R u96 Z1226 96),(R Z4704 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2095 57),Z5414,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2784 117),Z6394,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z599,Z3860,(R (R Z7811 u64 64) u128 128),Z599⟩,⟨(R u96 Z1433 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2258,Z5676,Z2258,Z2258⟩,⟨(R u121 Z2943 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z914,(R Z4194 u91 91),Z914,Z914⟩,⟨(R Z1760 u106 106),Z5074,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2465,Z5824,Z2465,Z2465⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R Z6991 u64 64) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R Z7085 u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z4290,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z5148 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5856,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3547,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u65 Z206 65)⟩,⟨Z1135,(R Z4577 u106 106),Z1135,Z1135⟩,⟨(R u103 Z2013 103),Z5331,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2713,Z6214,Z2713,Z2713⟩⟩,⟨⟨Z440,Z3738,(R (R Z7687 u64 64) u128 128),Z440⟩,⟨Z1299,(R (R Z4914 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2159,(R Z5498 u91 91),Z2159,Z2159⟩,⟨(R u117 Z2845 117),Z6470,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z4066 u15 15) u79 79),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1505,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1505,Z1505⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨(R u57 Z3003 57),(R (R Z6710 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3376,(R Z7131 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4354 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z5169,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2606,Z5982,Z2606,Z2606⟩⟩,⟨⟨(R u78 Z274 78),Z3589,Z7513,(R u78 Z274 78)⟩,⟨Z1172,Z4610,Z1172,Z1172⟩,⟨Z2047,(R Z5377 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2735 53),Z6294,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3782,(R (R Z7732 u64 64) u128 128),(R Z518 u15 15)⟩,⟨(R Z1336 u94 94),(R (R (R Z4935 u15 15) u62 62) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2217,Z5553,Z2217,Z2217⟩,⟨Z2898,(R Z6518 u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4110 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1640 96),(R (R Z5032 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2349,(R Z5774 u106 106),Z2349,Z2349⟩,⟨Z3066,(R (R Z6817 u64 64) u128 128),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3425,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),(R Z4416 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5192 u62 62),Z1924,Z1924⟩,⟨Z2660,(R Z6062 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z351 4),Z3641,(R Z7553 u110 110),(R u4 Z351 4)⟩,⟨Z1209,Z4682,Z1209,Z1209⟩,⟨Z2068,Z5402,Z2068,Z2068⟩,⟨(R u117 Z2752 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3828,(R (R Z7781 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1396,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1396,Z1396⟩,⟨Z2239,(R Z5584 u62 62),Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6594,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z885,Z4166,Z885,Z885⟩,⟨(R u65 Z1700 65),(R (R Z5048 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),Z5801,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3102,(R (R (R Z6880 u64 64) u110 110) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3491,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u68 Z167 68)⟩,⟨Z1105,Z4509,Z1105,Z1105⟩,⟨Z1966,(R Z5290 u62 62),Z1966,Z1966⟩,⟨Z2690,Z6146,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z395 1),Z3708,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),Z4718,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5427 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6406,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3868,Z7821,(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1439 96),(R (R Z4974 u15 15) u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2266,Z5683,Z2266,Z2266⟩,⟨(R u57 Z2948 57),Z6662,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z926,(R Z4216 u106 106),Z926,Z926⟩,⟨(R Z1764 u106 106),(R Z5086 u62 62),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2475 u64 64),Z5828,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3230,(R (R Z7015 u64 64) u128 128),Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7090,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4302,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R Z5153 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3566,(R (R Z7473 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1155,(R (R Z4581 u62 62) u106 106),Z1155,Z1155⟩,⟨(R u103 Z2023 103),Z5336,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2717,Z6226,Z2717,Z2717⟩⟩,⟨⟨(R Z462 u14 14),Z3753,(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z462 u14 14)⟩,⟨Z1310,(R (R (R Z4919 u15 15) u62 62) u79 79),Z1310,Z1310⟩,⟨Z2189,(R (R Z5508 u62 62) u91 91),Z2189,Z2189⟩,⟨Z2859,Z6482,Z2859,Z2859⟩⟩,⟨⟨Z758,(R (R (R Z4082 u15 15) u79 79) u106 106),Z758,Z758⟩,⟨Z1553,(R (R (R Z5018 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨Z2316,(R Z5756 u106 106),Z2316,Z2316⟩,⟨(R u57 Z3013 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3384,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4364 u62 62) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1881 53),Z5174,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2610,(R Z6014 u110 110),Z2610,Z2610⟩⟩,⟨⟨(R Z304 u39 39),Z3595,Z7520,(R Z304 u39 39)⟩,⟨Z1178,(R Z4644 u62 62),Z1178,Z1178⟩,⟨(R Z2055 u39 39),Z5382,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6310 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3787,(R Z7739 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1340 u94 94),(R (R Z4940 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2222,Z5560,Z2222,Z2222⟩,⟨(R Z2907 u128 128),(R (R Z6529 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4115 u15 15) u62 62) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5036 u15 15) u79 79),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2401,(R Z5778 u106 106),Z2401,Z2401⟩,⟨(R Z3075 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3441,(R Z7274 u110 110),(R u4 Z153 4)⟩,⟨Z1079,Z4488,Z1079,Z1079⟩,⟨Z1937,(R Z5215 u91 91),Z1937,Z1937⟩,⟨Z2665,(R Z6086 u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z365 68),Z3647,(R (R Z7587 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R Z4686 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2073,(R Z5406 u62 62),Z2073,Z2073⟩,⟨(R u53 Z2757 53),(R Z6362 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3835,(R (R Z7795 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1404,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1404,Z1404⟩,⟨Z2243,(R Z5666 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2935 121),(R Z6614 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z895,Z4177,Z895,Z895⟩,⟨Z1720,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1720,Z1720⟩,⟨(R Z2450 u79 79),(R Z5809 u62 62),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6916 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3501,(R (R Z7396 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1118,(R Z4556 u106 106),Z1118,Z1118⟩,⟨Z1973,Z5302,Z1973,Z1973⟩,⟨Z2695,Z6162,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z404 1),Z3716,Z7635,(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),Z4726,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),(R Z5450 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2807 53),Z6426,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3882,(R (R Z7836 u64 64) u128 128),(R u78 Z632 78)⟩,⟨Z1459,(R (R Z4978 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2274,Z5692,Z2274,Z2274⟩,⟨(R u57 Z2955 57),(R Z6674 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z940,Z4244,Z940,Z940⟩,⟨Z1789,(R Z5101 u91 91),Z1789,Z1789⟩,⟨Z2485,Z5836,Z2485,Z2485⟩,⟨(R Z3234 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u128 128),Z7042,(R u1 Z11 1)⟩,⟨Z966,Z4258,Z966,Z966⟩,⟨(R u103 Z1803 103),Z5112,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2502 u110 110),Z5842,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u1 Z176 1),Z3534,Z7418,(R u1 Z176 1)⟩,⟨(R Z1126 u94 94),(R Z4565 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2005 103),(R Z5315 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2703,Z6182,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z422 65),Z3726,(R (R Z7659 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z4732 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2143,(R Z5478 u91 91),Z2143,Z2143⟩,⟨(R u53 Z2821 53),Z6440,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z645,(R Z3914 u91 91),(R (R Z7847 u64 64) u128 128),Z645⟩,⟨Z1485,(R (R Z4996 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2287,Z5697,Z2287,Z2287⟩,⟨(R u121 Z2977 121),(R Z6690 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7119,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4312,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5159,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2580,Z5947,Z2580,Z2580⟩⟩,⟨⟨(R Z249 u14 14),Z3577,(R (R Z7488 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1161,(R Z4588 u106 106),Z1161,Z1161⟩,⟨(R u103 Z2028 103),Z5359,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2725 53),Z6246,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3761,(R (R Z7711 u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1317,(R (R Z4925 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2198,Z5531,Z2198,Z2198⟩,⟨(R Z2881 u64 64),(R (R Z6491 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4091 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R (R Z5023 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2334,(R Z5764 u106 106),Z2334,Z2334⟩,⟨(R u121 Z3028 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3413,Z7191,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z4400,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z5182,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,Z6030,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3602,(R Z7526 u94 94),(R u4 Z335 4)⟩,⟨Z1183,(R Z4666 u62 62),Z1183,Z1183⟩,⟨(R u103 Z2060 103),Z5391,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2744 117),Z6330,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3801,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z554 4)⟩,⟨Z1349,(R (R Z4946 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2230,Z5568,Z2230,Z2230⟩,⟨(R u57 Z2917 57),(R Z6550 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4126,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1668 1),(R (R Z5041 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z5784 u62 62) u106 106),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3092,(R Z6846 u94 94),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3470,(R (R Z7291 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1090,Z4496,Z1090,Z1090⟩,⟨Z1948,(R Z5256 u62 62),Z1948,Z1948⟩,⟨Z2671,Z6110,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z373 68),Z3677,(R (R Z7611 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),Z4698,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u57 Z2089 57),Z5411,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2781 117),Z6382,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3854,(R Z7804 u110 110),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z4965 u15 15) u79 79) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,(R Z5671 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2940 121),(R Z6638 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z908,Z4186,Z908,Z908⟩,⟨Z1738,Z5057,Z1738,Z1738⟩,⟨Z2459,(R Z5821 u62 62),Z2459,Z2459⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6966,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,Z7071,(R u1 Z15 1)⟩,⟨Z970,(R Z4276 u106 106),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5135,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5849,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u1 Z192 1),Z3540,(R Z7444 u94 94),(R u1 Z192 1)⟩,⟨Z1131,(R Z4569 u106 106),Z1131,Z1131⟩,⟨(R u103 Z2010 103),(R (R Z5325 u62 62) u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2707,Z6206,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z430 65),Z3733,(R (R Z7681 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1291,(R (R Z4907 u15 15) u79 79),Z1291,Z1291⟩,⟨Z2151,(R (R Z5492 u62 62) u91 91),Z2151,Z2151⟩,⟨(R u117 Z2836 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4058 u15 15) u79 79),(R (R Z7852 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R Z1497 u94 94),(R (R Z5001 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2292 u106 106),Z5701,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3000 57),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R Z7124 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z4346 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z5164,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2598,Z5966,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z263 78),Z3583,Z7510,(R u78 Z263 78)⟩,⟨Z1165,Z4602,Z1165,Z1165⟩,⟨Z2044,(R Z5374 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2729 53),(R Z6278 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3776,(R (R Z7726 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1330,(R (R Z4931 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2212,(R Z5547 u106 106),Z2212,Z2212⟩,⟨Z2892,Z6506,Z2892,Z2892⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4101 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5028 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2345 u110 110),(R Z5770 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3050 u91 91),(R Z6796 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3420,(R (R Z7226 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4413 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5189,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2649,Z6050,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z345 4),Z3633,(R Z7542 u110 110),(R u4 Z345 4)⟩,⟨Z1192,Z4678,Z1192,Z1192⟩,⟨(R u103 Z2065 103),Z5397,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2749 117),Z6340,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3823,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z561 4)⟩,⟨Z1364,(R (R (R Z4950 u15 15) u62 62) u79 79),Z1364,Z1364⟩,⟨Z2236,Z5574,Z2236,Z2236⟩,⟨(R u57 Z2927 57),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z864,(R Z4150 u106 106),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R (R Z5045 u15 15) u62 62) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z5790,Z2430,Z2430⟩,⟨(R Z3099 u128 128),(R (R Z6862 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3477,(R (R Z7331 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1100,(R Z4505 u62 62),Z1100,Z1100⟩,⟨Z1957,(R Z5276 u106 106),Z1957,Z1957⟩,⟨Z2681,Z6126,Z2681,Z2681⟩⟩,⟨⟨Z387,Z3696,(R (R Z7622 u64 64) u128 128),Z387⟩,⟨(R u96 Z1228 96),(R Z4714 u62 62),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),(R Z5417 u62 62),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2785 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z618,Z3861,(R (R (R Z7814 u64 64) u110 110) u128 128),Z618⟩,⟨Z1435,(R (R Z4971 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2259,(R Z5678 u62 62),Z2259,Z2259⟩,⟨(R u121 Z2944 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z916,Z4198,Z916,Z916⟩,⟨Z1761,(R Z5078 u106 106),Z1761,Z1761⟩,⟨Z2467,Z5825,Z2467,Z2467⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z6997 u94 94) u110 110),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z7086,(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z4291,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5150 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5858 u62 62),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3548,(R (R Z7460 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1146,(R Z4578 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2014 103),Z5332,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2714,(R Z6218 u110 110),Z2714,Z2714⟩⟩,⟨⟨Z450,Z3739,(R Z7688 u94 94),Z450⟩,⟨Z1300,(R (R Z4915 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2160,(R Z5500 u91 91),Z2160,Z2160⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6474,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z4068 u15 15) u79 79),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5015 u15 15) u79 79) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2299,Z5706,Z2299,Z2299⟩,⟨(R u57 Z3010 57),(R (R Z6712 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3378,(R Z7135 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4356 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z5170 u62 62),Z1871,Z1871⟩,⟨Z2607,Z5985,Z2607,Z2607⟩⟩,⟨⟨Z277,Z3591,Z7514,Z277⟩,⟨Z1175,(R Z4616 u62 62),Z1175,Z1175⟩,⟨Z2050,(R Z5378 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2736 53),Z6298,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z523,Z3783,(R Z7733 u94 94),Z523⟩,⟨(R Z1337 u94 94),(R (R Z4936 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2219,Z5556,Z2219,Z2219⟩,⟨Z2901,Z6522,Z2901,Z2901⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4112 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1649 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2350,(R Z5775 u106 106),Z2350,Z2350⟩,⟨Z3072,Z6818,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3427,Z7260,(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z4474 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z5202,Z1925,Z1925⟩,⟨Z2661,Z6074,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z352 4),Z3642,(R (R Z7556 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),Z4683,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2070,Z5403,Z2070,Z2070⟩,⟨Z2753,(R (R Z6348 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z574 68),Z3829,(R (R Z7786 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1397,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),Z1397,Z1397⟩,⟨Z2240,(R Z5586 u62 62),Z2240,Z2240⟩,⟨(R u121 Z2932 121),(R (R Z6597 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z887,Z4173,Z887,Z887⟩,⟨(R u65 Z1703 65),(R (R (R Z5049 u15 15) u62 62) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z5802,Z2439,Z2439⟩,⟨(R Z3103 u128 128),(R (R Z6882 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3493,(R (R Z7369 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1108,Z4510,Z1108,Z1108⟩,⟨Z1969,(R Z5296 u62 62),Z1969,Z1969⟩,⟨Z2692,Z6150,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z396 1),Z3710,(R (R Z7631 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),Z4720,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R (R Z5429 u62 62) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6416,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3875,(R (R Z7822 u64 64) u128 128),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1444 u91 91),(R (R Z4975 u15 15) u79 79),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2267,Z5684,Z2267,Z2267⟩,⟨(R u57 Z2949 57),Z6666,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z928,Z4230,Z928,Z928⟩,⟨Z1765,Z5087,Z1765,Z1765⟩,⟨(R Z2477 u64 64),(R Z5830 u62 62),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3231,(R (R Z7021 u64 64) u128 128),Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7093,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4303,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5154 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5864 u62 62),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3568,(R (R Z7478 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1156,(R (R Z4582 u62 62) u106 106),Z1156,Z1156⟩,⟨(R u103 Z2024 103),(R Z5353 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2718,(R (R Z6230 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨Z464,Z3754,Z7700,Z464⟩,⟨Z1311,(R (R Z4920 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2193,Z5524,Z2193,Z2193⟩,⟨Z2865,Z6484,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1564,(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),Z1564,Z1564⟩,⟨Z2318,(R Z5758 u106 106),Z2318,Z2318⟩,⟨(R u57 Z3014 57),Z6736,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3385,(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4366 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R Z5176 u62 62),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2611,Z6018,Z2611,Z2611⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3596,(R (R Z7521 u64 64) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨Z1179,Z4648,Z1179,Z1179⟩,⟨Z2056,Z5384,Z2056,Z2056⟩,⟨(R u117 Z2740 117),Z6314,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3789,(R (R (R Z7740 u64 64) u94 94) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1342,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1342,Z1342⟩,⟨Z2223,Z5562,Z2223,Z2223⟩,⟨Z2908,(R (R Z6530 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4116 u15 15) u62 62) u79 79),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5037 u15 15) u79 79),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2402,(R Z5779 u106 106),Z2402,Z2402⟩,⟨Z3076,Z6831,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,(R (R Z7277 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1081,Z4489,Z1081,Z1081⟩,⟨Z1939,(R (R Z5220 u62 62) u91 91),Z1939,Z1939⟩,⟨Z2666,Z6094,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z366 68),Z3649,(R Z7588 u94 94),(R u68 Z366 68)⟩,⟨Z1215,(R Z4688 u62 62),Z1215,Z1215⟩,⟨Z2076,Z5407,Z2076,Z2076⟩,⟨(R u53 Z2759 53),(R Z6364 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3837,(R (R Z7796 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1409,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1409,Z1409⟩,⟨Z2245,(R Z5667 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2936 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z897,Z4178,Z897,Z897⟩,⟨Z1729,(R (R Z5053 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2454,(R Z5812 u62 62),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6931 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3505,(R (R Z7397 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1121,(R Z4557 u106 106),Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z5303,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2697,(R (R Z6166 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z405 1),Z3718,(R (R Z7642 u64 64) u128 128),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),Z4727,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),(R Z5451 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2808 53),Z6429,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3883,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u78 Z633 78)⟩,⟨Z1469,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨Z2275,Z5693,Z2275,Z2275⟩,⟨(R u57 Z2956 57),Z6678,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z941,(R Z4246 u62 62),Z941,Z941⟩,⟨(R u103 Z1796 103),Z5103,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2487,(R Z5837 u62 62),Z2487,Z2487⟩,⟨(R Z3235 u64 64),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36486 ok36486)
