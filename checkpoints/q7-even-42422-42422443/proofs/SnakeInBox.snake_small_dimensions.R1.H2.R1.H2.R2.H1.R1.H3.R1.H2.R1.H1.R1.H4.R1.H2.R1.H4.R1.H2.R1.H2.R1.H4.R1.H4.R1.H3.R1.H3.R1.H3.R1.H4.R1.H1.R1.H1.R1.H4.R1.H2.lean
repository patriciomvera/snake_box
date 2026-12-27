import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s35068 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244301) (lf 8560009908611962896406) (lf 155655)) (node (lf 127005875314855) (lf 1035953267681312868) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093574) (lf 9298194941127789690934) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144037465621479630) (lf 1022424879901212728) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 122891) (lf 3342663) (lf 8117459193125526880288) (lf 122891)) (node (lf 103915460010125) (lf 1135007169977434140) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1026932872743518284) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407277777095) (lf 7969660049559096819724) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013723795) (lf 3391869) (lf 1044931877553029168) (lf 12013723795)) (node (lf 103915996995749) (lf 8412535047308448284716) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832836819) (lf 9372081019704308629600) (lf 14832836819) (lf 14832836819)) (node (lf 1957999) (lf 666610814337318926) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521677) (lf 1026920779524898870) (lf 8117540284307098763344) (lf 51129505521677)) (node (lf 12685107381) (lf 1035923579323858990) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961290) (lf 1022418280549646358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 7986667575) (lf 8191345238716696985614) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597579) (lf 3211553) (lf 828744798969462806) (lf 1597579)) (node (lf 3825606697) (lf 139647037456496) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 8486430117691059191866) (lf 15638012103) (lf 15638012103)) (node (lf 53332555735073) (lf 1044959920737026108) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112711552868493) (lf 3408215) (lf 8117360116132747804708) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 1026932871938015260) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 8486484171881704013902) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584161865) (lf 7674566187574735667212) (lf 7584161865) (lf 7584161865))) (node (node (lf 118207768879251) (lf 102263507337244) (lf 1044936275599540280) (lf 118207768879251)) (node (lf 34638441930775) (lf 8412679162496524402732) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269854691524) (lf 1022413881831981068) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129856913457) (lf 6789122473134578204686) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 188431) (lf 1026922978682372154) (lf 188431) (lf 188431)) (node (lf 4228309039) (lf 9371783757939645825076) (lf 4228309039) (lf 4228309039)) (node (lf 68725987057693) (lf 137999447212064) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072827) (lf 7674566191972782178324) (lf 2072827) (lf 2072827)))) (node (node (node (lf 319495) (lf 3457327) (lf 8560181045397803286550) (lf 319495)) (node (lf 3959791659) (lf 1144008871808172060) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 9298167921729048674362) (lf 13758980235) (lf 13758980235)) (node (lf 1013431976714764496) (lf 1022438074980466758) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 927820697673220230) (lf 3514795) (lf 7674674288259443916838) (lf 927820697673220230)) (node (lf 11216124826914660876304) (lf 117655261069340) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 9371927891819419615318) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941731) (lf 8117360102938608271372) (lf 1941731) (lf 1941731))) (node (node (lf 5972959257) (lf 139646903238684) (lf 1044938474622795836) (lf 5972959257)) (node (lf 1107986675685277846) (lf 1144008871808729132) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610110881991) (lf 1022413881966198798) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 8117360104038119899150) (lf 2056439) (lf 2056439))) (node (node (lf 123156108083344) (lf 963883579015348302) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 9298194940028278063156) (lf 13624713411) (lf 13624713411)) (node (lf 53332690034775) (lf 1022425978070679588) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523604031) (lf 6936804515414115024916) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1384583) (lf 3473723) (lf 828750296527601696) (lf 1384583)) (node (lf 33538124849165) (lf 927840484519739420) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 8043744298613848326220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307766132933) (lf 1044959923018727518) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 3457387) (lf 7674674293757002055728) (lf 10805715087)) (node (lf 12282388643) (lf 1135032458745249820) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 9298185953719744233562) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389533805) (lf 990868890009976844) (lf 8389533805) (lf 8389533805))) (node (node (lf 6107389963) (lf 95665028186117) (lf 7674737355146901635140) (lf 6107389963)) (node (lf 1126003273486450858) (lf 9297996778346138517550) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9076770979996205891734) (lf 1022413882368851988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 936826793187852302) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229436579) (lf 1144031962157006934) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 9298086854736732602422) (lf 1630279) (lf 1630279)) (node (lf 6376054863) (lf 1044959919260631078) (lf 6376054863) (lf 6376054863)) (node (lf 8389533793) (lf 8191246162823429537812) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 548899) (lf 3178773) (lf 6936723451720333836310) (lf 548899)) (node (lf 8486285992611741450374) (lf 1144039658604183652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 9372080996614564446262) (lf 5436416071) (lf 5436416071)) (node (lf 53332690051153) (lf 1130524465097834552) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11476787339) (lf 3490125) (lf 8191291205416773091360) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 963872580610506780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1135019264605814860) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108608413863) (lf 5903633720499123699724) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 83417800140907063963435012) (lf 3506557) (lf 8117504237917893689392) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 8043618180232095678508) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832787605) (lf 1144039658134306916) (lf 14832787605) (lf 14832787605)) (node (lf 8523735143) (lf 5903633721598635327502) (lf 8523735143) (lf 8523735143))) (node (node (lf 51131384569877) (lf 100064484524086) (lf 8560280156475442823248) (lf 51131384569877)) (node (lf 139100906021037) (lf 9372080992216517935150) (lf 139100906021037) (lf 139100906021037)) (node (lf 1126021967399051466) (lf 1022435872735952918) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 16577781975) (lf 6124994653782087483412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8191183113528157863958) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 810742494416699420) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 8265105217603160948794) (lf 14564335817) (lf 14564335817)) (node (lf 6510288929) (lf 124809334456382) (lf 6510288929) (lf 6510288929))) (node (node (lf 918828891447050372) (lf 3227993) (lf 8191201135623248773156) (lf 918828891447050372)) (node (lf 96218744414351) (lf 1144026463994478620) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 8412724217184495861838) (lf 122609439662223) (lf 122609439662223)) (node (lf 128108541542568) (lf 8560009903114404757516) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7896026202252887867526) (lf 119855693643804) (lf 8117459206319666413624) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 981879284283686956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 1022424876948422668) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7583965233) (lf 7969714093854136991758) (lf 7583965233) (lf 7583965233))) (node (node (lf 778255) (lf 1135009369739460666) (lf 778255) (lf 778255)) (node (lf 12685090977) (lf 8265069185507607035956) (lf 12685090977) (lf 12685090977)) (node (lf 15101305051) (lf 1022435873407041568) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 8560009907512451268628) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1368199) (lf 3309873) (lf 8117540252421261557782) (lf 1368199)) (node (lf 12550774955) (lf 918829986595848220) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 9371972912422530613306) (lf 14698504387) (lf 14698504387)) (node (lf 1013430876934635680) (lf 1022435876628267088) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187857) (lf 3457381) (lf 8560118003799113007142) (lf 1187857)) (node (lf 11879686313) (lf 1026940568519524380) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461298454544) (lf 9371954913417183887446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958115) (lf 828739301411323916) (lf 1958115) (lf 1958115))) (node (node (lf 12416393367) (lf 837764097616855084) (lf 8560262131081817030716) (lf 12416393367)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1022425976594284558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 828740400922951694) (lf 2056419) (lf 2056419))) (node (node (lf 12013838499) (lf 113258624057422) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 53332690001999) (lf 1130524463755657252) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204511772910) (lf 8117396136133673811988) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1384581) (lf 3424579) (lf 846764695037116448) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1035926877187244060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 9298122895628379537484) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474179749) (lf 7305550241306580729868) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3482023) (lf 8560118009296671146032) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 1144040757645852700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151171) (lf 1135026961187209306) (lf 5839151171) (lf 5839151171)) (node (lf 7315693645) (lf 8560181039900245147660) (lf 7315693645) (lf 7315693645))) (node (node (lf 4093911069) (lf 1144009971790233646) (lf 8191291225207982391364) (lf 4093911069)) (node (lf 137451504287914) (lf 927837188266770478) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510288983) (lf 1022424877485293588) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 1044913185855356942) (lf 16980549813) (lf 16980549813))) (node (node (lf 8412490009117514285188) (lf 119855828041818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 981884781841825846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195727) (lf 1130506872374657072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3416479) (lf 8560226080294565445652) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 8560036930209727168534) (lf 1335429)) (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 8265060181606887161914) (lf 5973286981) (lf 5973286981)) (node (lf 53332690018337) (lf 138001326260284) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42333143965709) (lf 3457359) (lf 8560262115688654241824) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1035930175722176540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 8265105228598277226574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9076870067985174806694) (lf 7674521151578461880332) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147925139) (lf 3473791) (lf 8560280138883256778800) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 9297996777246626889772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836757) (lf 9372081023002843512934) (lf 14832836757) (lf 14832836757)) (node (lf 8523735087) (lf 675618013592076302) (lf 8523735087) (lf 8523735087))) (node (node (lf 516129) (lf 1144014369836744758) (lf 8560289170271767347292) (lf 516129)) (node (lf 139100905971885) (lf 9297978767246163886132) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555817037) (lf 1044959918186889238) (lf 53332555817037) (lf 53332555817037)) (node (lf 860217) (lf 7969669061156398088212) (lf 860217) (lf 860217)))) (node (node (node (lf 565253) (lf 3227943) (lf 8191201127926667378710) (lf 565253)) (node (lf 12416524453) (lf 927836086473162780) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 123710025212065) (lf 1022425980218163268) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 43433863553039) (lf 3391835) (lf 8191345250811324891172) (lf 43433863553039)) (node (lf 1071953480082866318) (lf 1026933971449659420) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8191291231262545068174) (lf 1026933972255146062) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 128108407095464) (lf 8117306059743079727116) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1677910037) (lf 125353386082332) (lf 8560226100085774745656) (lf 1677910037)) (node (lf 101717107957911) (lf 9371954890327439704108) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 1022438071088152588) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 6789140487533087719438) (lf 811091) (lf 811091))) (node (node (lf 6375858199) (lf 1026932874152804428) (lf 6375858199) (lf 6375858199)) (node (lf 12617973936) (lf 8265123228703135580212) (lf 12617973936) (lf 12617973936)) (node (lf 16980353243) (lf 1130525562998865952) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 6789149498030877360148) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 335889) (lf 3408183) (lf 8560027928508030550048) (lf 335889)) (node (lf 11745452171) (lf 1008901980485435420) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688581) (lf 1135009369001164858) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892579) (lf 1044959922079203408) (lf 1892579) (lf 1892579))) (node (node (lf 5435957263) (lf 3408231) (lf 990883183661137958) (lf 5435957263)) (node (lf 3691421747) (lf 1144034160575987740) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 1144031961552912470) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859787) (lf 846753699920838668) (lf 1859787) (lf 1859787))) (node (node (lf 14563877013) (lf 94566926385196) (lf 972891874627551294) (lf 14563877013)) (node (lf 12416639157) (lf 6863008546213539004462) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 1022435872199081998) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 8560117990604973473806) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 1144027564110495822) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 837769593765707830) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8523620447) (lf 1022418281623388198) (lf 8523620447) (lf 8523620447)) (node (lf 1040509) (lf 7674692292762348781588) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1646737) (lf 3260741) (lf 936836688792502304) (lf 1646737)) (node (lf 95119232770189) (lf 837769590141796380) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 981896876469731404) (lf 121510062301325) (lf 121510062301325)) (node (lf 8707908163813707907236) (lf 5903624713299868942348) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202705) (lf 3473779) (lf 7674692308155511570480) (lf 14027202705)) (node (lf 33538930286613) (lf 7895990184446622285868) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794259) (lf 1026943867859796064) (lf 1794259) (lf 1794259)) (node (lf 7315497005) (lf 8560226075896518934540) (lf 7315497005) (lf 7315497005))) (node (node (lf 6241361941) (lf 981883683739484212) (lf 7969930297422576746566) (lf 6241361941)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564384921) (lf 1022438071625023508) (lf 14564384921) (lf 14564384921)) (node (lf 1040503) (lf 7674737325460087685134) (lf 1040503) (lf 1040503))) (node (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 1008906379606097974) (lf 118211393167559) (lf 118211393167559)) (node (lf 140202833862863) (lf 1022431476434206768) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 8560280123490093989908) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 7674638250666331865110) (lf 1335431)) (node (lf 7046766631) (lf 138547525812336) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 9371864826031473524794) (lf 7047159881) (lf 7047159881)) (node (lf 53332555800657) (lf 1022435875286089788) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 6789149506826970382372) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 927853678659469340) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945543) (lf 9298122896727891165262) (lf 122609573945543) (lf 122609573945543)) (node (lf 57731273498665) (lf 6789122472035066576908) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5838675991) (lf 95666571690012) (lf 8560136028093227171896) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 8412643133699505373228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482309) (lf 1022399588180606988) (lf 16443482309) (lf 16443482309)) (node (lf 16040911023) (lf 8117243010447808053262) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375612439) (lf 963872583899070522) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705591) (lf 8043618184630142189620) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398229021) (lf 1022418281220735008) (lf 51133398229021) (lf 51133398229021)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3440941) (lf 999881586957074454) (lf 1613957)) (node (lf 15637881001) (lf 1026915279751708700) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 9298140900131284402234) (lf 6107553867) (lf 6107553867)) (node (lf 123709890961617) (lf 1022439174357893188) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96216999387275) (lf 3195229) (lf 8560081975002093977638) (lf 96216999387275)) (node (lf 62125695688749) (lf 1144027563506122780) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092016033906830) (lf 9372081009808703979598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811051) (lf 6789194529629104635916) (lf 811051) (lf 811051))) (node (node (lf 2214797333) (lf 7516422151) (lf 8560280143281303289912) (lf 2214797333)) (node (lf 100617327796375) (lf 9371972904725949218860) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1022399588314824718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8117315068041846112270) (lf 2023669) (lf 2023669))) (node (node (lf 53328528777241) (lf 112159246647372) (lf 53328528777241) (lf 53328528777241)) (node (lf 103366442483872) (lf 9371954894725486215220) (lf 103366442483872) (lf 103366442483872)) (node (lf 139103322218701) (lf 1022418281489170468) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054572732) (lf 792714902438805524) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 598057) (lf 3309881) (lf 7674638256163890004000) (lf 598057)) (node (lf 24741897609229) (lf 1135002771930857500) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 8412643151291691417676) (lf 51132727140365) (lf 51132727140365)) (node (lf 57731139018789) (lf 1044959922616074328) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 3539303) (lf 8560262118987189125158) (lf 3288604689)) (node (lf 12550840499) (lf 1135030259721961500) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322191048) (lf 9298167939321234718810) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1663147) (lf 8191201122429109239820) (lf 1663147) (lf 1663147))) (node (node (lf 483357) (lf 837765197128482862) (lf 1044953867785797694) (lf 483357)) (node (lf 12416622745) (lf 9371765740242601426990) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 1022399588717477908) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024117) (lf 8191201123528620867598) (lf 1024117) (lf 1024117))) (node (node (lf 88255274378863047984037892) (lf 1035945571099918422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758963909) (lf 918834387058524214) (lf 13758963909) (lf 13758963909)) (node (lf 69825364451407) (lf 1022431475763118118) (lf 69825364451407) (lf 69825364451407)) (node (lf 1040481) (lf 8560136008302017871892) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7379454317793767374980) (lf 3211591) (lf 1044923081460006944) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 981884780365135900) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1008918474234003532) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 57731273252903) (lf 6789068428839538032652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 172051) (lf 3449251) (lf 8560136023695180660784) (lf 172051)) (node (lf 93091568025198314593337380) (lf 810742498443296812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 9298194964217533874272) (lf 14430134467) (lf 14430134467)) (node (lf 16980484301) (lf 8560280119092047478796) (lf 16980484301) (lf 16980484301))) (node (node (lf 18143888187405) (lf 98964972896308) (lf 8117540278809540624454) (lf 18143888187405)) (node (lf 33538661785629) (lf 1008901981559586862) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101272217) (lf 1022405086409916438) (lf 15101272217) (lf 15101272217)) (node (lf 8523800679) (lf 8117504219226196017166) (lf 8523800679) (lf 8523800679))) (node (node (lf 88859811084653856798556166) (lf 1135030260460388448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1026920778115612726) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699579599) (lf 1022439173015715888) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155659) (lf 3260685) (lf 6789140491931134230550) (lf 155659)) (node (lf 127005338427555) (lf 125353251962980) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 9371981917422762115126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144037465621446862) (lf 1022425979412856888) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 9597722763) (lf 3375437) (lf 8191246169420499304480) (lf 9597722763)) (node (lf 130303739076749) (lf 1144014369366392860) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 9371972922318135263308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407277777063) (lf 8117234002149041668108) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 3416479) (lf 7969876242132420296752) (lf 14161207443)) (node (lf 103915996995733) (lf 819749697698054188) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564352197) (lf 9298194966416557129828) (lf 14564352197) (lf 14564352197)) (node (lf 7584211047) (lf 7674512145478718750734) (lf 7584211047) (lf 7584211047))) (node (node (lf 51131384602653) (lf 1035927978779656246) (lf 8191327260602071187536) (lf 51131384602653)) (node (lf 12685107373) (lf 9298194936729743179822) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350227) (lf 1022424877619511318) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783975) (lf 8560280120191559106574) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3244321) (lf 7305739397988488773654) (lf 1335443)) (node (lf 7046832169) (lf 1144052852743716988) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 927843785336537146) (lf 14027399365) (lf 14027399365)) (node (lf 6510321697) (lf 124807723647038) (lf 6510321697) (lf 6510321697))) (node (node (lf 774698310208405636) (lf 3424599) (lf 8191147092427720228900) (lf 774698310208405636)) (node (lf 97318524510351) (lf 1035940071326973980) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439695047) (lf 981897975981359182) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161833) (lf 7969714092754625363980) (lf 7584161833) (lf 7584161833))) (node (node (lf 118209782145171) (lf 112159246352412) (lf 7674728341350577111096) (lf 118209782145171)) (node (lf 31339772698647) (lf 8486466138791496826924) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679371776148) (lf 1022418279878557708) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7584161873) (lf 720654009865863182) (lf 7584161873) (lf 7584161873))) (node (node (lf 516119) (lf 102263507779642) (lf 516119) (lf 516119)) (node (lf 8523341879) (lf 7600977391653600460852) (lf 8523341879) (lf 8523341879)) (node (lf 68725718491165) (lf 1022424878290599968) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211)))) (node (node (node (lf 581639) (lf 3522863) (lf 8117504223624242528278) (lf 581639)) (node (lf 3959808043) (lf 810743593928343580) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 9371954898024021098554) (lf 13893198019) (lf 13893198019)) (node (lf 1013431976714764448) (lf 1022439174492110918) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7600842263877932630150) (lf 3375461) (lf 7969822193439333613606) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 1135024762163740700) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 8486511197877514797142) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 8191147079233580695564) (lf 2056429) (lf 2056429))) (node (node (lf 5973155865) (lf 139646432673799) (lf 8191237177614407335996) (lf 5973155865)) (node (lf 9076626847213796245654) (lf 9372080991117006307372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 1022418280012775438) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 8191147080333092323342) (lf 2023651) (lf 2023651))) (node (node (lf 2617548835) (lf 981897977524863054) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1135006070466281524) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 1022431475628900388) (lf 53332690034767) (lf 53332690034767)) (node (lf 115457101795695841518534718) (lf 828743699457835028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1646727) (lf 3522875) (lf 7305739403486046912544) (lf 1646727)) (node (lf 59926403915789) (lf 981883680853491740) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307766132901) (lf 5903597691702104670220) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11879456911) (lf 3506539) (lf 7969822198936891752496) (lf 11879456911)) (node (lf 12282388627) (lf 1144039658134208540) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 9371972930014716657754) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194637) (lf 1044912086343729164) (lf 7584194637) (lf 7584194637))) (node (node (lf 10404369013426366857226) (lf 95666438012974) (lf 8191246189211708604484) (lf 10404369013426366857226)) (node (lf 137451571470514) (lf 9371783754641110941742) (lf 137451571470514) (lf 137451571470514)) (node (lf 9076798002144061472918) (lf 1022418280415428628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 972855590743687182) (lf 7852564533) (lf 7852564533))) (node (node (lf 99517413531813) (lf 1026940570734198874) (lf 99517413531813) (lf 99517413531813)) (node (lf 56629748359235) (lf 8265105215404137693238) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523604055) (lf 1022418282294476848) (lf 8523604055) (lf 8523604055)) (node (lf 925793) (lf 8560181044298291658772) (lf 925793) (lf 925793))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 747680005676646422) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 1144039658738401380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286983) (lf 7600977394952135344186) (lf 5973286983) (lf 5973286983)) (node (lf 6510338141) (lf 1022439173552586808) (lf 6510338141) (lf 6510338141))) (node (node (lf 13624270987) (lf 3359055) (lf 8560226086891635212320) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 981886979388424220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1144026463994773580) (lf 52232238784527) (lf 52232238784527)) (node (lf 9076870068535266394310) (lf 6124994649384040972300) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 8191291214212866113584) (lf 10182728842672787832836)) (node (lf 134702591025317) (lf 8412553061706957799468) (lf 134702591025317) (lf 134702591025317)) (node (lf 14161584277) (lf 9372081021903331885156) (lf 14161584277) (lf 14161584277)) (node (lf 7449927759) (lf 6124994650483552600078) (lf 7449927759) (lf 7449927759))) (node (node (lf 51131384569869) (lf 100063074762759) (lf 8560289163674697580624) (lf 51131384569869)) (node (lf 12685058221) (lf 6863008549512073887796) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820241098) (lf 1022438071759241238) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16577781943) (lf 6789077440436839301140) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 106501) (lf 3309861) (lf 8560117995003019984918) (lf 106501)) (node (lf 12416524455) (lf 819749693805658140) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 8486466146488078221370) (lf 15638077641) (lf 15638077641)) (node (lf 6510223393) (lf 138003473989694) (lf 6510223393) (lf 6510223393))) (node (node (lf 918828891648401540) (lf 3277145) (lf 936838887815757860) (lf 918828891648401540)) (node (lf 792729753094504590) (lf 963883575726948380) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131405532684431) (lf 1008919573745631310) (lf 131405532684431) (lf 131405532684431)) (node (lf 1049465172316979368) (lf 6936714439023520940044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 963870386017198214) (lf 123151744991239) (lf 8191246182614638837816) (lf 963870386017198214)) (node (lf 93696104703966975552176150) (lf 8412724198492798189612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854576788) (lf 1022425976460066828) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 111225344864161882050265136) (lf 8117288046444081840142) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 778303) (lf 1144016568860000314) (lf 778303) (lf 778303)) (node (lf 12685025441) (lf 927840486801653812) (lf 12685025441) (lf 12685025441)) (node (lf 123709890977997) (lf 1022438072430329888) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389566557) (lf 6936714443421567451156) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1630343) (lf 3424565) (lf 8560262110191096102934) (lf 1630343)) (node (lf 11611234443) (lf 927837185984806940) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 1035930176393625658) (lf 14698504331) (lf 14698504331)) (node (lf 827491) (lf 1022438075651555408) (lf 827491) (lf 827491))) (node (node (lf 1140973581) (lf 3506533) (lf 846767993571999782) (lf 1140973581)) (node (lf 11879686289) (lf 1035947767908483100) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461164236816) (lf 1035945569556414550) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056431) (lf 7231952416195958210572) (lf 2056431) (lf 2056431))) (node (node (lf 14563877015) (lf 918828890909671468) (lf 8560289152679581302844) (lf 14563877015)) (node (lf 3825655861) (lf 810743597954924590) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 936826794463068174) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 7305739393590442262542) (lf 2056403) (lf 2056403))) (node (node (lf 11476983971) (lf 113258758275150) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 7896044233139708969014) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510338135) (lf 1022439172210409508) (lf 6510338135) (lf 6510338135)) (node (lf 140204511772894) (lf 8191183112428646236180) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1646725) (lf 3178821) (lf 7674692299359418548256) (lf 1646725)) (node (lf 97318390292645) (lf 98963563118620) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497435301) (lf 7674485122781442850828) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940557) (lf 3506545) (lf 846773491130138672) (lf 14026940557)) (node (lf 1482805) (lf 138546787516444) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1144034160576168026) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 7969930265536739541004) (lf 7315693613) (lf 7315693613))) (node (node (lf 6241394717) (lf 1144009971924451374) (lf 8560226106682844512324) (lf 6241394717)) (node (lf 1548349) (lf 9298086850338686091310) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438467608) (lf 1022425976996937748) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007269) (lf 7305793436785970806798) (lf 2007269) (lf 2007269))) (node (node (lf 8412526037914533249156) (lf 1135026961925505114) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 9298140897932261146678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202833862875) (lf 124806381420592) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 8117540251321749930004) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 6789194535126662774806) (lf 1597573)) (node (lf 2751782949) (lf 1135033558995271782) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 8412634134196832010298) (lf 7047028805) (lf 7047028805)) (node (lf 6510338129) (lf 1022424880169648188) (lf 6510338129) (lf 6510338129))) (node (node (lf 42334217805837) (lf 3490127) (lf 8191345248612301635616) (lf 42334217805837)) (node (lf 1433647) (lf 102262098051100) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 8412679181188222074958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1908841) (lf 8117243009348296425484) (lf 1908841) (lf 1908841))) (node (node (lf 12147957909) (lf 3506559) (lf 8560289146082511536176) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 9371783753541599313964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449541) (lf 1144052852273938544) (lf 16443449541) (lf 16443449541)) (node (lf 7449731119) (lf 7305586271203111387150) (lf 7449731119) (lf 7449731119))) (node (node (lf 778273) (lf 1144014369970962486) (lf 778273) (lf 778273)) (node (lf 1135011022429913260) (lf 9371765743541136310324) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057755) (lf 1022407286104293408) (lf 68725987057755) (lf 68725987057755)) (node (lf 729145) (lf 8117243013746342936596) (lf 729145) (lf 729145)))) (node (node (node (lf 1155205) (lf 3309863) (lf 936831191234363414) (lf 1155205)) (node (lf 15637749925) (lf 963864884028997660) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 8412697184591615311930) (lf 5302231115) (lf 5302231115)) (node (lf 123710025179345) (lf 1022431477776384068) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 43433863536651) (lf 3440987) (lf 6789194543922755797030) (lf 43433863536651)) (node (lf 1071953480082833550) (lf 1035941170838618140) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781587041621250719886) (lf 9298194954321929224270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 893027) (lf 8191093036038052151308) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 126450682527751) (lf 8117540271112959230008) (lf 2214797335)) (node (lf 101717107859607) (lf 8486529189186280128556) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1022439170599796748) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 7674584203072756809742) (lf 811059) (lf 811059))) (node (node (lf 6375858191) (lf 1026932874287022156) (lf 6375858191) (lf 6375858191)) (node (lf 12617973920) (lf 981883682330198068) (lf 12617973920) (lf 12617973920)) (node (lf 139103053766861) (lf 1044959918857977888) (lf 139103053766861) (lf 139103053766861)) (node (lf 139104127525053) (lf 747678906165018644) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598033) (lf 3424567) (lf 6789149504627947126816) (lf 598033)) (node (lf 12550758563) (lf 1026916379263352860) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1144016568390123578) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859779) (lf 1022438076188426328) (lf 1859779) (lf 1859779))) (node (node (lf 2214731789) (lf 3424615) (lf 999890383050096678) (lf 2214731789)) (node (lf 3959857203) (lf 1026943867054456860) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 9372081014206750490710) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859755) (lf 7674692288364302270476) (lf 1859755) (lf 1859755))) (node (node (lf 12416458905) (lf 1135001673023848492) (lf 1044949469739221054) (lf 12416458905)) (node (lf 12416639145) (lf 7896026214343152943150) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 1022438071222370318) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 846754799432466446) (lf 1728691) (lf 1728691))) (node (node (lf 55528357437477) (lf 981902375571374166) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512800755716) (lf 9297996782744185028662) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 52232909938767) (lf 124805710331942) (lf 52232909938767) (lf 52232909938767)) (node (lf 8523849841) (lf 7969840197942238478356) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1384601) (lf 3293509) (lf 972865486348337184) (lf 1384601)) (node (lf 103915460059277) (lf 918834384642424860) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 9298140910026889052236) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7674638256168252850316) (lf 3506547) (lf 7969840213335401267248) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 8412499018511429255212) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 9298185957018279116896) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 8117540246923703418892) (lf 16980484325) (lf 16980484325))) (node (node (lf 4093878285) (lf 1008905281503756340) (lf 8117504250012521594950) (lf 4093878285)) (node (lf 33539064438813) (lf 981880383795314734) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709622509769) (lf 1130524462681915412) (lf 123709622509769) (lf 123709622509769)) (node (lf 974951) (lf 7969885230639977381902) (lf 974951) (lf 974951))) (node (node (lf 56628003282983) (lf 1035951068658057312) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610245099727) (lf 1022435874480783408) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 8191147084731138834454) (lf 1597575)) (node (lf 3288670245) (lf 139646433361925) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 7896134307331279798330) (lf 13490512069) (lf 13490512069)) (node (lf 6510321753) (lf 1022438074309378108) (lf 6510321753) (lf 6510321753))) (node (node (lf 81000834017453136398098436) (lf 3293521) (lf 8560036937906308562980) (lf 81000834017453136398098436)) (node (lf 34637770711055) (lf 963882476215304220) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 9371909873022863589454) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161895) (lf 6936696424625011425292) (lf 7584161895) (lf 7584161895))) (node (node (lf 5838921751) (lf 98964972404764) (lf 936849882932035640) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 927836088755142700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832672917) (lf 1022405085738827788) (lf 14832672917) (lf 14832672917)) (node (lf 17114718415) (lf 8191029986742780477454) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228128783) (lf 981886982274367546) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 8264979113515059462196) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605853) (lf 1022420480244023328) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1044917583901868054) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1035922479140667420) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 9371927876426256826426) (lf 13893214411) (lf 13893214411)) (node (lf 123709890961569) (lf 1044959921273897028) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 113811198713999) (lf 3277149) (lf 6936804525309719674918) (lf 113811198713999)) (node (lf 62125695672361) (lf 981902372551442460) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 614443) (lf 6936768482219049484300) (lf 614443) (lf 614443))) (node (node (lf 3825410069) (lf 9060614172) (lf 8560289150480558047288) (lf 3825410069)) (node (lf 135801968320663) (lf 9298194935630231552044) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1022405085873045518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 6936768483318561112078) (lf 2007267) (lf 2007267))) (node (node (lf 10625756950164750401552) (lf 1135019265209892940) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 8486529193584326639668) (lf 4765294659) (lf 4765294659)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 7674638249566820237332) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 79791760605869320014184452) (lf 3359035) (lf 8117360113933724549152) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1144009971319816220) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 927853680941187148) (lf 51132458639373) (lf 51132458639373)) (node (lf 107598678076773038304280644) (lf 1022439175968505948) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088337) (lf 3359083) (lf 8560289140584953397286) (lf 5436088337)) (node (lf 12148170915) (lf 1144037459110920220) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 9371954915616207143002) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9224444023323630321834) (lf 8560136003903971360780) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 745501) (lf 918829990421299246) (lf 999920069864292414) (lf 745501)) (node (lf 833265998702641304) (lf 8043618181331607306286) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798002144061571270) (lf 1022405086275698708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 8560136005003482988558) (lf 958565) (lf 958565))) (node (node (lf 88255274414891845003001860) (lf 117656670568534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 9298077847537477845046) (lf 15369576645) (lf 15369576645)) (node (lf 6376087631) (lf 1022435873809694758) (lf 6376087631) (lf 6376087631)) (node (lf 8523751521) (lf 972858889278570516) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1138699) (lf 3227975) (lf 7674728328156437577760) (lf 1138699)) (node (lf 103915728511117) (lf 1008906378532012060) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 9298167931624653324364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214782563847118798918) (lf 6936642381429482881036) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3187075) (lf 891809487940730928) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 9297969755648862617644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 5534689832924518449166) (lf 16980484269) (lf 16980484269))) (node (node (lf 33537319477269) (lf 1135006071070359604) (lf 8191327255104513048646) (lf 33537319477269)) (node (lf 68723570810925) (lf 9298167915131978907694) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008925627905540248) (lf 1022407285433204758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 8560226076996030562318) (lf 8523800663) (lf 8523800663))) (node (node (lf 88859811120682653817520134) (lf 1144037459580928096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 9298185933928534933558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9371954918371161194702) (lf 1044959919931719728) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286731) (lf 3326221) (lf 6936714444521079078934) (lf 286731)) (node (lf 127005875364007) (lf 125353386180708) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1135007169977909302) (lf 1646665) (lf 1646665)) (node (lf 1144036915530088654) (lf 1022431476971077688) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11476770955) (lf 3440973) (lf 7969930276531855818784) (lf 11476770955)) (node (lf 130304812884109) (lf 918836583665713180) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1035940071998275660) (lf 1695823) (lf 1695823)) (node (lf 135805324288199) (lf 8191020978444014092300) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 945853788350218387) (lf 3441021) (lf 7674737344151785357360) (lf 945853788350218387)) (node (lf 103916265447589) (lf 9297978762848117375020) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352149) (lf 9371981942711529554020) (lf 14564352149) (lf 14564352149)) (node (lf 7584211023) (lf 8117234003248553295886) (lf 7584211023) (lf 7584211023))) (node (node (lf 33537050976269) (lf 1035927978913873974) (lf 8560262142076933308496) (lf 33537050976269)) (node (lf 16980091067) (lf 1135002771931398190) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1022425977131155478) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 8560289127390813863950) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3178789) (lf 7674674279463350894614) (lf 1597587)) (node (lf 7046897705) (lf 1144052852877934716) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9298086856935755857978) (lf 14564270277) (lf 14564270277)) (node (lf 6510288977) (lf 124808529051710) (lf 6510288977) (lf 6510288977))) (node (node (lf 918813498284261508) (lf 3473751) (lf 8560081973902582349860) (lf 918813498284261508)) (node (lf 97318524477583) (lf 112157702848540) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 9298140911126400680014) (lf 122609439694991) (lf 122609439694991)) (node (lf 128108608659657) (lf 8117288045344570212364) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 819738705199775878) (lf 113258757996572) (lf 7674737348549831868472) (lf 819738705199775878)) (node (lf 34638307581975) (lf 9298122878036193493036) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854691476) (lf 1022420478901846028) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7584161841) (lf 7305631307199385174030) (lf 7584161841) (lf 7584161841))) (node (node (lf 778263) (lf 102263641997370) (lf 778263) (lf 778263)) (node (lf 8523341871) (lf 8265060178308352278580) (lf 8523341871) (lf 8523341871)) (node (lf 12839366271999406604316) (lf 1022425977802244128) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2056411) (lf 8117288049742616723476) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1171591) (lf 3211569) (lf 8191291199919214952470) (lf 1171591)) (node (lf 11745468587) (lf 819750793317302300) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 8486529196882861523002) (lf 14698537163) (lf 14698537163)) (node (lf 1013431976714698912) (lf 1044959921408114758) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 927837190414786694) (lf 3391845) (lf 8117396146029278461990) (lf 927837190414786694)) (node (lf 11879702697) (lf 1144031961552699420) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 1008923971792142422) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941707) (lf 8560081960708442816524) (lf 1941707) (lf 1941707))) (node (node (lf 10268893333) (lf 139647037456412) (lf 7969930291925018607676) (lf 10268893333)) (node (lf 1107986675685179542) (lf 6715425586424339398702) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610110881943) (lf 124804099719182) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 8560081961807954444302) (lf 2023635) (lf 2023635))) (node (node (lf 11208532131) (lf 1008919575289135182) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1144013269855240244) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 1022435873675477028) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388959) (lf 7674674278363839266836) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1187973) (lf 3350935) (lf 8117396142730743578656) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1008905279020367900) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 8486466156383682871372) (lf 121509793849541) (lf 121509793849541)) (node (lf 134705812644037) (lf 6124958620587021942796) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14026940559) (lf 3539307) (lf 8117396151526836600880) (lf 14026940559)) (node (lf 12550824099) (lf 126451354222620) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1035947768579670106) (lf 1728595) (lf 1728595)) (node (lf 7584194605) (lf 8191237151226128269324) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214830101) (lf 95666572230702) (lf 8560181070686570725444) (lf 2214830101)) (node (lf 137451571470506) (lf 918829989012013102) (lf 137451571470506) (lf 137451571470506)) (node (lf 9076798001593970114710) (lf 1022420479438716948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 990869989521604622) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229502117) (lf 1035947770123173978) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 963870383332311094) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523604047) (lf 846773493613166640) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 8117504222524730900500) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 7674593214670058078230) (lf 1138821)) (node (lf 8486322024707362447494) (lf 126452763590758) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028807) (lf 7896125300132025040954) (lf 7047028807) (lf 7047028807)) (node (lf 53332690018385) (lf 1044959920468590648) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 909820592747806859) (lf 3408207) (lf 8117540257918819696672) (lf 909820592747806859)) (node (lf 8707709976289488486540) (lf 1008908577555300380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 9372081008709192351820) (lf 52232104501263) (lf 52232104501263)) (node (lf 9076870068535266394278) (lf 6789077436038792790028) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10182836929063844724740) (lf 3408255) (lf 8560262124484747264048) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 8486340038001930223660) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832836805) (lf 1135033558256975974) (lf 14832836805) (lf 14832836805)) (node (lf 7449927727) (lf 6493929531958414721038) (lf 7449927727) (lf 7449927727))) (node (node (lf 270359) (lf 100064618741814) (lf 8560280160873489334360) (lf 270359)) (node (lf 16980091061) (lf 8043600170231632674868) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 1130524462816133142) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577650871) (lf 675621312126959636) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 172037) (lf 3162407) (lf 846759197478977558) (lf 172037)) (node (lf 15637749927) (lf 837764092583575580) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 963872582355566650) (lf 15638143177) (lf 15638143177)) (node (lf 123710025212121) (lf 138003608223806) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1171471) (lf 3342681) (lf 8560181053094384680996) (lf 1171471)) (node (lf 1071953480082866342) (lf 981897974504865820) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131406606491791) (lf 9298167932724164952142) (lf 131406606491791) (lf 131406606491791)) (node (lf 1049465172316979368) (lf 7231862344203410636812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 963870385950048390) (lf 125353251864604) (lf 8560181064089500958776) (lf 963870385950048390)) (node (lf 93696104730988573316399126) (lf 1008900882047959084) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022431474018287628) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 8191075022739054264334) (lf 958547) (lf 958547))) (node (node (lf 4228046863) (lf 1144016568994218042) (lf 4228046863) (lf 4228046863)) (node (lf 12416589985) (lf 9298086853637220974644) (lf 12416589985) (lf 12416589985)) (node (lf 139103322218715) (lf 1130524463487221792) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389369917) (lf 7231862348601457147924) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 139271) (lf 3473717) (lf 8191345243114743496726) (lf 139271)) (node (lf 11745452195) (lf 963865983540641820) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 9298194943326812946490) (lf 1679437) (lf 1679437)) (node (lf 843875) (lf 1130524466708447312) (lf 843875) (lf 843875))) (node (node (lf 2214731791) (lf 3539301) (lf 936839987327385638) (lf 2214731791)) (node (lf 797232803100295312) (lf 119854284357660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573325) (lf 9298194958719975735382) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958091) (lf 7674674273965792755724) (lf 1958091) (lf 1958091))) (node (node (lf 10805780629) (lf 981879285692973100) (lf 936857579513495614) (lf 10805780629)) (node (lf 3825639449) (lf 9297969756748374245422) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631495) (lf 1022431474152505358) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 7674674275065304383502) (lf 2056371) (lf 2056371))) (node (node (lf 12013854883) (lf 1135020364721520718) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 8043618185729653817398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825498701903) (lf 1044959919126413348) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204511707358) (lf 8560117993903508357140) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1253521) (lf 3195205) (lf 7969840204539308245024) (lf 1253521)) (node (lf 103915728511147) (lf 1135006070465789980) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 8265123241897275113548) (lf 114912724033677) (lf 114912724033677)) (node (lf 9003074085041039229124) (lf 8117206980551277395980) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3391859) (lf 7231970450385677025328) (lf 11879587985)) (node (lf 29140480991253) (lf 139646433361948) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470404365078690807826) (lf 9372081016405773746266) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389501005) (lf 8117504218126684389388) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946329101) (lf 819754097153851444) (lf 8560262135479863541828) (lf 1946329101)) (node (lf 33539064504365) (lf 8265105211006091182126) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272279) (lf 1022431474555158548) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 7674728318260832927758) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 1144034161046044762) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 9371927874227233570870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025162959) (lf 1022424879364341808) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 8560262109091584475156) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 6936768487716607623190) (lf 1138823)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 8486421110491804434490) (lf 5973352521) (lf 5973352521)) (node (lf 53332689952801) (lf 1022425979681292348) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 8560280130087163756576) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 1135009369000722460) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 8486466157483194499150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454243941) (lf 6125039685380314759180) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 810731505810817156) (lf 94566925828124) (lf 846777889176649784) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 8412634126500250615852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564237461) (lf 1022395190134030348) (lf 14564237461) (lf 14564237461)) (node (lf 17114718439) (lf 7674521152677973508110) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214780943) (lf 918836587625283642) (lf 2214780943) (lf 2214780943)) (node (lf 34638576148527) (lf 7527109350565335220276) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555816989) (lf 1022408385615937568) (lf 53332555816989) (lf 53332555816989)) (node (lf 7047159865) (lf 8559964871516177481748) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1220741) (lf 3326247) (lf 972859988790198294) (lf 1220741)) (node (lf 12416589993) (lf 981879282806915100) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 8486484160886587736122) (lf 5167996995) (lf 5167996995)) (node (lf 123710025179297) (lf 1022435875822960708) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5301985295) (lf 3473755) (lf 6936768496512700645414) (lf 5301985295)) (node (lf 1071952929991475342) (lf 113257214492700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 1135020364117442638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007725) (lf 747674508118507532) (lf 1007725) (lf 1007725))) (node (node (lf 3825410071) (lf 126452897726492) (lf 8191327247407931654200) (lf 3825410071)) (node (lf 135802102669479) (lf 1026915280557473836) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 1044959917515800588) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 747675607630135310) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 1035940073541779532) (lf 1318945) (lf 1318945)) (node (lf 12617908384) (lf 1008905280094470196) (lf 12617908384) (lf 12617908384)) (node (lf 15101305037) (lf 1022408385884373028) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 6789194534027151147028) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 335897) (lf 3473719) (lf 747685503234785312) (lf 335897)) (node (lf 12550758539) (lf 1035923578652311580) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 9372080998813587701818) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859747) (lf 1130524467245318232) (lf 1859747) (lf 1859747))) (node (node (lf 3288473613) (lf 3457383) (lf 1044926379994890278) (lf 3288473613)) (node (lf 3959873587) (lf 1035951066443415580) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 8412724223781565628506) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056395) (lf 7969840193544191967244) (lf 2056395) (lf 2056395))) (node (node (lf 14563942553) (lf 1135001672419213319) (lf 990910671452045374) (lf 14563942553)) (node (lf 12416639129) (lf 819750797209681966) (lf 12416639129) (lf 12416639129)) (node (lf 122609976533143) (lf 1022439170734014478) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 7674692289463813898254) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894341157) (lf 1008923973335646294) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 9371783759039157452854) (lf 13758931139) (lf 13758931139)) (node (lf 69825364451415) (lf 1022424878693253158) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523849825) (lf 8117414150532183326740) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1646745) (lf 3342661) (lf 990879885126254624) (lf 1646745)) (node (lf 103915728511141) (lf 927841584031383580) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 8412724216084984234060) (lf 121509793800333) (lf 121509793800333)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3252619) (lf 8117414165925346115632) (lf 1204243)) (node (lf 33538661720085) (lf 9371729710346070769708) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 15906676941) (lf 8560262104693537964044) (lf 15906676941) (lf 15906676941))) (node (node (lf 6241361933) (lf 1026919680013271092) (lf 8191291226307494019142) (lf 6241361933)) (node (lf 68723570860077) (lf 9298140893534214635566) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622509721) (lf 1022439171136667668) (lf 123709622509721) (lf 123709622509721)) (node (lf 974935) (lf 8191246159524894654478) (lf 974935) (lf 974935))) (node (node (lf 56628540203047) (lf 123154228707424) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 9371954895824997842998) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699612375) (lf 1022438073504071728) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 6493974572352735019030) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 8560081966206000955414) (lf 1204363)) (node (lf 3825541157) (lf 139646903238768) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 8043708259921224646714) (lf 14027399367) (lf 14027399367)) (node (lf 53332555800609) (lf 1130524465366270012) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 112709673787531) (lf 3342673) (lf 6789194542823244169252) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 981896874993221660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 8265123242996786741326) (lf 131406606508239) (lf 131406606508239)) (node (lf 7047274537) (lf 720652910354235404) (lf 7047274537) (lf 7047274537))) (node (node (lf 84023517546404981246148614) (lf 98959536390151) (lf 972878680487870520) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9298086849239174463532) (lf 1499191) (lf 1499191)) (node (lf 16443482261) (lf 1022407284762116108) (lf 16443482261) (lf 16443482261)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375612431) (lf 981886982408585274) (lf 6375612431) (lf 6375612431)) (node (lf 69823216705583) (lf 837768494254080052) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725987057741) (lf 1130506871300915232) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 6936696429023057936404) (lf 1007707) (lf 1007707)))) (node (node (node (lf 122887) (lf 3408175) (lf 8117459187627968741398) (lf 122887)) (node (lf 1400875) (lf 94565516541980) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8486511182484352008250) (lf 13758980291) (lf 13758980291)) (node (lf 123709890896033) (lf 1022431477910601798) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113811198697611) (lf 3342685) (lf 828753595062485030) (lf 113811198697611)) (node (lf 62125695672337) (lf 1008923970718318620) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 981902374027870294) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133264657432618) (lf 792710504392294412) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893717) (lf 138547391594524) (lf 990895278289043516) (lf 5972893717)) (node (lf 828762948696850582) (lf 9371981911925203976236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 103367511432038389123694614) (lf 1022407284896333838) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 792711603903922190) (lf 2007251) (lf 2007251))) (node (node (lf 15100813465) (lf 1135019265344110668) (lf 15100813465) (lf 15100813465)) (node (lf 97322144410151951708749891) (lf 1026919678603984948) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1135030266232520908) (lf 124805576114212) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9335178535360133824700) (lf 8117360107336654782484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1187975) (lf 3391803) (lf 8191147090228696973344) (lf 1187975)) (node (lf 26941055082509) (lf 819754091852234780) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 9298086866831360507980) (lf 59928551661581) (lf 59928551661581)) (node (lf 107598678076773038304280612) (lf 1130525567025397852) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219409) (lf 3391851) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 12148170899) (lf 1035953265466703900) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 8486529214475047567450) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941613) (lf 936825693676224524) (lf 1941613) (lf 1941613))) (node (node (lf 6107389981) (lf 981880385204600878) (lf 1044956066809086014) (lf 6107389981)) (node (lf 4228358203) (lf 8264979110216524578862) (lf 4228358203) (lf 4228358203)) (node (lf 8191327264458147414166) (lf 1022407285298987028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 882783596854099982) (lf 958517) (lf 958517))) (node (node (lf 88255274414894044227608580) (lf 117656804786262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369609413) (lf 9371864823832450269238) (lf 15369609413) (lf 15369609413)) (node (lf 8523604059) (lf 1022438072832983078) (lf 8523604059) (lf 8523604059)) (node (lf 1024113) (lf 990873288056487956) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1006739467) (lf 3260743) (lf 8117450185926272122912) (lf 1006739467)) (node (lf 130304812916909) (lf 1035927976698888220) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 9371954907919625748556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108203214782563847118798886) (lf 666609714825691148) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3219847) (lf 936845484885524528) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 9371756731943835041836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 1135030259722092640) (lf 14698569923) (lf 14698569923)) (node (lf 15906480301) (lf 5903624714399380570126) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129505521685) (lf 1144013270325116980) (lf 8560262136579375169606) (lf 51129505521685)) (node (lf 68723570810909) (lf 9371954891426951331886) (lf 68723570810909) (lf 68723570810909)) (node (lf 1794139) (lf 1022408384944848918) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 8117540248023215046670) (lf 7986798679) (lf 7986798679))) (node (node (lf 88859811120685952419553286) (lf 1144037459715145824) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 9371972910223507357750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926708973774) (lf 1022420481854636088) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178765) (lf 8117288050842128351254) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 6789149499130388987926) (lf 286739)) (node (lf 6715398561535624495238) (lf 1135032459349426276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 1144014369366868022) (lf 4899528773) (lf 4899528773)) (node (lf 1843297) (lf 1022435875017654328) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3457357) (lf 8117504229121800667168) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 927843783054671900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 9298194953222417596492) (lf 52232238784583) (lf 52232238784583)) (node (lf 135805324288167) (lf 8559955859918876213260) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1220629) (lf 3473789) (lf 8560181059691454447664) (lf 1220629)) (node (lf 103916265447573) (lf 9371765739143089799212) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832787653) (lf 1135032458745348196) (lf 14832787653) (lf 14832787653)) (node (lf 7584210991) (lf 8191020979543525720078) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237020685) (lf 100063074762757) (lf 8191345275000580702288) (lf 51129237020685)) (node (lf 139100906021045) (lf 1144009971320356910) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126021967399051474) (lf 1022431474689376278) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 17114783927) (lf 5903633724897170210836) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8117396137233185439766) (lf 1597603)) (node (lf 11342766245) (lf 783720896249823260) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 8043744288718243676218) (lf 15638012101) (lf 15638012101)) (node (lf 53332287299617) (lf 124809065988158) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 8560118002699601379364) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1135019264605519900) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 9371927887421373104206) (lf 131406606491847) (lf 131406606491847)) (node (lf 128108541542600) (lf 8191075021639542636556) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 963853893275631750) (lf 117656804573212) (lf 7969885253729721565240) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 8412697176895033917484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070428668052) (lf 124803965501452) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 62129454063665) (lf 7674566188674247294990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 516111) (lf 1135009369605242938) (lf 516111) (lf 516111)) (node (lf 12685090993) (lf 918833287546896436) (lf 12685090993) (lf 12685090993)) (node (lf 12839492374438441746460) (lf 1022431475360464928) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2056379) (lf 8191075026037589147668) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1237127) (lf 3244337) (lf 8560226081394077073430) (lf 1237127)) (node (lf 11611234467) (lf 837765192095219740) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 1026922977138868282) (lf 13893197963) (lf 13893197963)) (node (lf 1013431976446263456) (lf 1044943973456347206) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 927837190347636870) (lf 3424613) (lf 8191183122324250886182) (lf 927837190347636870)) (node (lf 11879702673) (lf 1008926169741606940) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 9298167937122211463254) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1941675) (lf 6936804511016068513804) (lf 1941675) (lf 1941675))) (node (node (lf 10805780631) (lf 783720902088310828) (lf 8560226102284798001212) (lf 10805780631)) (node (lf 1107986125593821334) (lf 6862999539014284247086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804250415303) (lf 1022424877082640398) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 6936804512115580141582) (lf 2023603) (lf 2023603))) (node (node (lf 11476967587) (lf 1026933973664432206) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338139) (lf 1022438072698765348) (lf 6510338139) (lf 6510338139)) (node (lf 1148555360443678942) (lf 7969822183543728963604) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1253509) (lf 3547567) (lf 8560118000500578123808) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1026919677798285340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 963882477960216652) (lf 121509793849485) (lf 121509793849485)) (node (lf 134705812644005) (lf 639588117061419020) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3285391) (lf 8191183127821809025072) (lf 10805715085)) (node (lf 12550824083) (lf 1135033558256893980) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 8389501029) (lf 8560172032700990390284) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214830093) (lf 1135002772535476270) (lf 7969930296323065118788) (lf 2214830093)) (node (lf 1126003273486450858) (lf 9298077843139431333934) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1777753) (lf 124804502372372) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 999877188910563342) (lf 2072821) (lf 2072821))) (node (node (lf 6641602578041397330052) (lf 119855693824090) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 9298122883533751631926) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025195735) (lf 1022420481317765168) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 8191291198819703324692) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 8117315072439892623382) (lf 1204357)) (node (lf 8486322024707295297670) (lf 126452897808486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 8043699252721969889338) (lf 5436416069) (lf 5436416069)) (node (lf 6510338137) (lf 124807186726972) (lf 6510338137) (lf 6510338137))) (node (node (lf 1155085) (lf 3440975) (lf 8191327234213792120864) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026922976333217820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 8043744299713359953998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8781695141208057757862) (lf 675616914080448524) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10182836931263069331460) (lf 3441023) (lf 8191345257408394657840) (lf 10182836931263069331460)) (node (lf 134702322458773) (lf 837764096207568940) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482329) (lf 1144040757645934694) (lf 16443482329) (lf 16443482329)) (node (lf 8523735119) (lf 6936651389728249266190) (lf 8523735119) (lf 8523735119))) (node (node (lf 270351) (lf 1135007170581987382) (lf 8560289168072744091736) (lf 270351)) (node (lf 16980091053) (lf 819754095744565300) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1022439171270885398) (lf 1810525) (lf 1810525)) (node (lf 860249) (lf 7674521155976508391444) (lf 860249) (lf 860249)))) (node (node (node (lf 303109) (lf 3211559) (lf 8117414151631694954518) (lf 303109)) (node (lf 11879653541) (lf 918828887084204060) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 9298122885732774887482) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123710025212113) (lf 127558583386174) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 5301739535) (lf 3359067) (lf 8560226089090658467876) (lf 5301739535)) (node (lf 8781442908838841073806) (lf 1008919572671741980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297862) (lf 9371954909019137376334) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 128108541313192) (lf 7674584201973245181964) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1253401) (lf 125351036682247) (lf 8191291218610912624696) (lf 1253401)) (node (lf 101717107957927) (lf 9298167914032467279916) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 1022435872064864268) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 8560009904213916385294) (lf 974899) (lf 974899))) (node (node (lf 6375530511) (lf 981896877879017548) (lf 6375530511) (lf 6375530511)) (node (lf 103366442483872) (lf 963869283820683316) (lf 103366442483872) (lf 103366442483872)) (node (lf 14832853197) (lf 1022439171941974048) (lf 14832853197) (lf 14832853197)) (node (lf 114852565098911132447113276) (lf 8117306064141126238228) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204817) (lf 3522869) (lf 8560289131788860375062) (lf 204817)) (node (lf 12550791339) (lf 981880382318559260) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 9371981919621785370682) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876195) (lf 1022439175163199568) (lf 1876195) (lf 1876195))) (node (node (lf 3288473615) (lf 3359079) (lf 972868784883220518) (lf 3288473615)) (node (lf 1466419) (lf 1135026961187029020) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 1135024762163953750) (lf 114912858316945) (lf 114912858316945)) (node (lf 1958059) (lf 8117396131735627300876) (lf 1958059) (lf 1958059))) (node (node (lf 12416393365) (lf 1026915281966759980) (lf 999907975236206654) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9371756733043346669614) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976631447) (lf 936826796073680910) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 8191183109130111352846) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 1022413883576811558) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678942) (lf 846758097967349780) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1384593) (lf 3227973) (lf 8117414157129253093408) (lf 1384593)) (node (lf 97318390292621) (lf 1144013269854748700) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 8486484170782192386124) (lf 130306960662733) (lf 130306960662733)) (node (lf 9003074085041039229092) (lf 8190993956846249820172) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3424627) (lf 7305757426680649449520) (lf 14027071633)) (node (lf 33538930286629) (lf 1144052852273938460) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 8486529217773582450784) (lf 1761491) (lf 1761491)) (node (lf 8389500973) (lf 8191291194421656813580) (lf 8389500973) (lf 8389500973))) (node (node (lf 4093878293) (lf 837768495663366196) (lf 8191345268403510935620) (lf 4093878293)) (node (lf 33539064504349) (lf 963865985285799982) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564384969) (lf 1022435872601735188) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 8191237152325639897102) (lf 2007221) (lf 2007221))) (node (node (lf 8412526040113757855876) (lf 1144034161180262490) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848774) (lf 8412724203990356328502) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202833862871) (lf 1022425978875985968) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 8191345242015231868948) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 792716001950433302) (lf 1204359)) (node (lf 3825541159) (lf 138547391594608) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 918836586081779770) (lf 7047094345) (lf 7047094345)) (node (lf 6510338081) (lf 1022431477239513148) (lf 6510338081) (lf 6510338081))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 8560289137286418513952) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 1144016568389681180) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 963883577471844430) (lf 114912858300559) (lf 114912858300559)) (node (lf 7047274597) (lf 6493974566855176880140) (lf 7047274597) (lf 7047274597))) (node (node (lf 1237015) (lf 95666437472284) (lf 7969840217733447778360) (lf 1237015)) (node (lf 9002839869819446395028) (lf 7896134299634698403884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449493) (lf 1022398488668962828) (lf 16443449493) (lf 16443449493)) (node (lf 16040911055) (lf 7969669057857863204878) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128791) (lf 927843786880041018) (lf 4228128791) (lf 4228128791)) (node (lf 4228341815) (lf 7600896326860307644468) (lf 4228341815) (lf 4228341815)) (node (lf 68725718605901) (lf 1022413883174158368) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872483031964266987576) (lf 6125039689778361270292) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1351813) (lf 3375405) (lf 990874387568115734) (lf 1351813)) (node (lf 15637815465) (lf 1008900880973791260) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 981886980865081402) (lf 6107537483) (lf 6107537483)) (node (lf 123710025113761) (lf 1022438074846249028) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723237347941498886) (lf 3490139) (lf 8117360117232259432486) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 1135020364117164060) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1144027563506401358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 892971) (lf 8560036924712169029644) (lf 892971) (lf 892971))) (node (node (lf 5972893719) (lf 8926396444) (lf 8560262128882793775160) (lf 5972893719)) (node (lf 135802102669463) (lf 9298185928430976794668) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 1022398488803180558) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 7305658328797149446158) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830173) (lf 112159112429644) (lf 6509830173) (lf 6509830173)) (node (lf 12349472928) (lf 9298167918430513791028) (lf 12349472928) (lf 12349472928)) (node (lf 16980386013) (lf 1022413883442593828) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 6936768486617095995412) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598041) (lf 3522871) (lf 6936768493214165762080) (lf 598041)) (node (lf 1417261) (lf 95665028186140) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8043708269816829296716) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876069) (lf 1022439175700070488) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 3506535) (lf 8560226090190170095654) (lf 5435957261)) (node (lf 12282405043) (lf 123152819290140) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 1008926170815397978) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056363) (lf 8117414146134136815628) (lf 2056363) (lf 2056363))) (node (node (lf 14564139161) (lf 1144008872278605868) (lf 999917870841004094) (lf 14564139161)) (node (lf 12416622761) (lf 9297978763947629002798) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068439) (lf 1044959917650018318) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 8117414147233648443406) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 1026938371845161046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 8486421108292781178934) (lf 15369543875) (lf 15369543875)) (node (lf 6376087639) (lf 1022425978204897318) (lf 6376087639) (lf 6376087639)) (node (lf 1040497) (lf 8191201126827155750932) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1646761) (lf 3162439) (lf 999887084515213344) (lf 1646761)) (node (lf 97318390243469) (lf 963870381587218460) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 8486511192379956658252) (lf 130306960629901) (lf 130306960629901)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3408249) (lf 8191201142220318539824) (lf 1543675923)) (node (lf 64324987297813) (lf 6862999537914772619308) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698602707) (lf 1035951067114553440) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 8191345237617185357836) (lf 15906676909) (lf 15906676909))) (node (node (lf 6241624093) (lf 1035926879268028468) (lf 8560226107782356140102) (lf 6241624093)) (node (lf 68723570860061) (lf 9371927869829187059758) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272265) (lf 1044959918052671508) (lf 15101272265) (lf 15101272265)) (node (lf 974903) (lf 8560181040999756775438) (lf 974903) (lf 974903))) (node (node (lf 88858040197222780681601030) (lf 123154362925152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 8486529194683838267446) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699612367) (lf 1130524464560963632) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 720658407912374294) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335435) (lf 3162395) (lf 6936804516513626652694) (lf 1335435)) (node (lf 7046766629) (lf 139646433361927) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 8265069188806141919290) (lf 14564270279) (lf 14564270279)) (node (lf 6510321745) (lf 1022439173821022268) (lf 6510321745) (lf 6510321745))) (node (node (lf 112711552835723) (lf 3162451) (lf 6936768495413189017636) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 1008918473160097820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 8412697195586731589710) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584161893) (lf 7231844329804901122060) (lf 7584161893) (lf 7584161893))) (node (node (lf 100615582834835) (lf 98965106622492) (lf 990893079265787960) (lf 100615582834835)) (node (lf 34638441930791) (lf 8265105209906579554348) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443285653) (lf 1022408384273760268) (lf 16443285653) (lf 16443285653)) (node (lf 16040714415) (lf 6493974567954688507918) (lf 16040714415) (lf 16040714415))) (node (node (lf 6375858209) (lf 1008908580172857402) (lf 6375858209) (lf 6375858209)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 53332555702301) (lf 124805307678752) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007675) (lf 720657308400746516) (lf 1007675) (lf 1007675)))) (node (node (node (lf 188423) (lf 3440943) (lf 8191246163922941165590) (lf 188423)) (node (lf 3154485291) (lf 1135001672419213340) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 1008908578629353530) (lf 14698520779) (lf 14698520779)) (node (lf 123709622460577) (lf 1022435875957178438) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 783705509597364358) (lf 3318163) (lf 7305739406784581795878) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 1035945568885194780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 9298140915524447191126) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958125) (lf 7674638245168773726220) (lf 1958125) (lf 1958125))) (node (node (lf 3825475609) (lf 138547525812252) (lf 999902477678002236) (lf 3825475609)) (node (lf 1107986675685277862) (lf 1135001672419770412) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610110882003) (lf 1022408384407977998) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 7674638246268285353998) (lf 2007219) (lf 2007219))) (node (node (lf 15100813457) (lf 1144026464598868044) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1035926877858742324) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1022424878559035428) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8560081965106489327636) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253511) (lf 3440955) (lf 8560081971703559094304) (lf 1253511)) (node (lf 33538393350157) (lf 837768490630152220) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947140) (lf 9371873843126332932172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 107598678076771388835266596) (lf 1044959922884509788) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731956877) (lf 3441003) (lf 7305739412282139934768) (lf 9731956877)) (node (lf 12550856883) (lf 125351842578460) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 1026940569324912730) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584194661) (lf 972854491232059404) (lf 7584194661) (lf 7584194661))) (node (node (lf 745531) (lf 1026916381478387758) (lf 1044957166320730174) (lf 745531)) (node (lf 94905178124558541550665770) (lf 837765195719196718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1022408384810631188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 891790796243058702) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413499043) (lf 1135024762902249558) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 927841586313281590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364418639) (lf 1022439172344627238) (lf 69825364418639) (lf 69825364418639)) (node (lf 1024097) (lf 1044916484390240276) (lf 1024097) (lf 1024097)))) (node (node (node (lf 106507) (lf 3293511) (lf 7969885240535582031904) (lf 106507)) (node (lf 130304007577741) (lf 100063074762780) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 8486529206778466173004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108203214782563297027211302) (lf 7674512144379207122956) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14161191059) (lf 3375485) (lf 990888681219276848) (lf 14161191059)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1144037459111051360) (lf 14698569875) (lf 14698569875)) (node (lf 1135037413527748780) (lf 6124985643284297842702) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 33537319477261) (lf 963870384875814966) (lf 8560289158177139441734) (lf 33537319477261)) (node (lf 68723570745373) (lf 1026916380069101614) (lf 68723570745373) (lf 68723570745373)) (node (lf 6376104027) (lf 1022413882503069718) (lf 6376104027) (lf 6376104027)) (node (lf 7986798647) (lf 8191327224318187470862) (lf 7986798647) (lf 7986798647))) (node (node (lf 100617059377319) (lf 1035953267547095140) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 1035927977370370102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144037465621479638) (lf 124806918291512) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 8191075027137100775446) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p35068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b163ce879f18714b0e37581d504c94b06025855ca57f1c343bc87c2a57b195436981eb051542c68c890b10cb245ba94dc021088e4a6a95dc4ef0a4d3f9e7f3817d03023a127f3cfef02f23bda7f0c061003207aa783cfe71e0e12247f052b99ffa068479552b7873a0e544c8485b8c9a1c343bf81f50cf91fbe3f7885a853b487414e483b91d220ea74bcf9902da3a5a8d1c96f0bd6057c4b84f978486468a74ace9502da3e5a448c8e911214ad60b2816d1d354ace6b38d2702f2367a174c2e90ea94ac63cf8243072a0d7a957c2f911932324474884ca55b099441cc8c711f220e2955c84110c14a5647c84e525294aa61098de0a53b4a7402d52a780b64a7404d52a5849e0ad2951c8d311f2223a505c8e911911fd647a87f500b513262648a0b00b54a860a48078902b23ec40a528b82a64a2a476c90311da1cda94fc5331381202e47e880aa5274a4c0dd4b1395fa0dc4589529da51e1fca8fbc82303751ffe8fb87fea5370ffc25c529985a60b545c8485391f2214a94bc8f9252b23bc39b48a991ea22a2403c8fb100d4a4e45488f5104549969499265197d4a4e2ea85df19494a469378860a42b1df429c92150cf54a3e47e87fea51b0554945c0ed00f14a260778078a50f0dc4570528582aa0ee23fbc05b0fee22aa941c05b0996282e50587f4a50322a4505c8f5113128265048a0b00f149fe0ab8078a4cb176464c452b9cba1f0471545238a461cf429545898f4a16242c386cd24c949f61e283bf0a41471e3d191c6a4f71e8c3c187150f91497e3c0925ea41b1e94906520b8f42482a1b0c3610f91228e47c88a286cb1b1c361838506c91aa627886a8a4f31c1425f86bd11ba123a93bc8c11125218e4338862a4eb0b0c156527385860ac2938c85524df23a446a526d8d861afc3e6526b87260ed2934c79f05aa0e5c1af5267a38223fa932c7450f9d170627385c10b01222e485888aa4c7038c06052618da21d3c2c5525f82360cb292ec3e70cf546fe2cf86f1012646fa421c7a71085496e7ee817b20e9496621d8478a4af109c03c5225887e13c42d7858aa3331e9c27f836723320b941739224903f23ec40f52558fee016a27fc7a70db2094c12a84fea4a708cc35748dd91ba240c4464859917e2162923c56d248d494634486ac8fdf1fbc41b43618e8e0d82927c5b711c70e1447148e191c21af2471c7a70f761ee436388e2a4470f9c7ba49018f4e1d4c17282e7244616321b4c7a70b0e1d4c1b447e98fd22402926c7a7049e0d92925c24f0db549261ee8478a48f13bc2af52458e7e1d4c292524380e201d40e0524187f2465a869c1f521a548fe3b38524a47b1e9c16f8360a4771e9c16f8362a47313cc27a8028a46f1e9c1b4523582360e840fa900a8ac71e9c3e6455d8ac61d142ae467f8c9a19fa919c6510e2e0fe43c48690a4631e143e3522f845a089c337522d8ca2195410448b7916e1af246dc7ef11b61af2915c6bd11fe242c46d52298f4e0d92913c7a70f6e238e39f8360916f238c2c087eb8fd622da458c903116148962259223889200a221ec441087a00a2910c6530caa00a2443c8e9110d46b62dc91aca43f193c3b286f30cdd210e16f83688fdb1fb4421521d907e486e47c88d2a433090c14e5217847e0ae414e519da33a1af290ac8d511d22292909c6cf0d960da2908c6cf0d960d82907c14b024948363b385b10f69482e2db87670f6922be2c08461115e242c44152098e521c8c8895207831a405a902c8af121623fa420c8e91081480e3cd8243073a0a843e1884111d22442900c0c7018a00740368126a3ff038407183b6a3fb081c38c820a8fef239c3fb51fb85c61d540818340a3f30efc1fe431b806e089c0e281ea86230c4439f831a814700cc13d80a2a3ef23f441051f589ee161a8f9c0ff01fa1d528f8c2d906c147be092878d024d47b616b8340a3d700d416b82e30229465e3c59196a3d31d1c3a9855aa3cf14fc2a18754a3cb00d40a78078a3c71db418a51e1838a07a28efc76f0629477602583c308760fea8edc64f0ca60f7a8cac229044e0a22251c4a3232a10041ff8499077e11e28cac41b083a11e2251c4a32329154e0248552a3b3012411580788aa7082c01383fe8a9b154c2a68754a3af012c2108078a3ab1c94394908aa3a719443d187830ea947468e780a50dfa0a228e7c0330145209e47e8826a397089c8e551cd875a0ea487551cb8092071410551c9809208a4106487791f621da26ac4d500f1471e38e87c8a38b1e8437987650f6d470e21580788d6f1acc35b873706be23bc47c885ea35713c42d487a50bd246aa8e0c90b10b5137e3d284f10b09136626c807109bd46fe25e843308c113f627e858ca37b1e9c124838306c9469637891a48cbf192c3b186eb0cbd46ee3d383850f6e1b1c1b051b98f421bec3b3838f0f6d46de16c8318a36b193c33651b38f1a1d528d8c7a5087e162a8d7c7a10df210fc3de873d0b1546b637c87ba8be71e9427b85f3235711142c251a98c9e0f7433a51a7921a2176481885ca34b024c13451a385a60d7a8d0c7d91a1d197e0ea865ea33f109c357519d920623728cdc7a30f99244e3f58912a333162c3a9836689ff162c27ec4fd09fe00a28cbc6510e32081434851958786100a8c9c7870f9d1aa62d885848b93172421983e7091d1a9e35380770d51) (ReplayFast.packedGroup 6 0x7de02081f6821f00b408743d380620f4a0eec02f03b907f602081fc821700b408543eb80860faa1f6c04307d90fa602183e887df010c1f7467d8c9a19f245ec903118921f648588ce8017239c005487191ce21c2414c8e71051200e473880290f7239c43e486f91ea21ba418c8f51061206647a8818901b23d4406486791ea21ea42bc86710ad213e433884e914f230445348899182222245cc8e911c10ef647c83bc909723e442548ad91f2231a432c865117921d64328874913f2194456489d90ca2272440c8651101212645f8848906722fc419482b917e20aa3f2c8fd0fc921b647e88b890d323f443644ed91f613b2416c8fb10591cde47987368ff723c439b46bd91ca1af23fcc8df0d7913b644f84ec877b21a41de405b8ff6016a3f9c7f900b51fc63f9805a8fcf1fc402d400b8fce002a3f2c7e500150d7e3cf835e8f5f1e643d747c38f361f0a2c0c79d0b011976325865ca3eb011496351f1808e483a8f7c04524c5158e38e8562a3c31e8c91851db808e47ba8d7c04923f9028e07480a2a35b193c9175193809647e2886c7a12359441e3d291f4a1c31e9c8f850df844e4782103c049040d0826024820884170124105420f8092083a1ffc04b07fd100e025840287fb012c1fe43fb80960fea200c04b08011f2e3d187ca8f931e8c3e447cf8f461f3a86bc7a323250836024820c83d300dc0f445878f4a161a2c6c7a50b1916163d285848b171e942c546a98f4a1aa285fc5b3235d1ee63d087b8815300cc05440a5806602920e7c655039d0f1e32983c6822b00d408a40c3808a030a063c045018d1a463288690824f011c0934129808e04a2096c047025904ae023812a818b011406240bf808a02fa060c0450181029e01980a6815700cc0554125808e0492337c64f0cdd19ce32786728d1f1944347468d8ca21a32345c6510d15079e01b81e683df00dc0f741eb806e07aa0f6c03703d90f7e01c83de86c71e9c1b143678f4e0d9a338c64f0ce119d632786748f7b1e843de47bb8f421eea3dbc7a10f6d1ed63d087b4a0231e6496250078f4a48927f0c0371fc123763d2926091a7012491647cd8072476a1ebcc0507ae360436e86c50d861afc5aa8bff0e1a19343cc8be511a61f7c34b8bf117f2401c37a86f717b22c0c11f87cd17be02d42f08433092a237435e47cd8be21f32469cd810d8a1afc5ff8be50efa2d54386864d02561f7c5f890070cf6234c47c888f217e01bc0df90110d5e417c80e9107033210042f89112a17f2ffc5f2900716aa1c34582840117be03142f080b5092a10e47ba85eb17d12c162f883c3160a12ba808c06f2021401e1f083e717be17c42574d818fa2301a1ebcc0507ae1b343658b5517fe1c343268be50fbe1f445f88c070e362f7c2f083e70a6a1e443c9921509ca139c5f485eb0b52161229acbe517fe1c6c5ef83e716aa02d42008f4b0cda03841db43d787ae30144c4853500de2d545ff870d0c9a2f943ef87d117e2301c3e3840117be19b406280b50bc20f9c3c98f75242a17ac5c8c4e717d11f1e3d185f10f8e0f0c3a188ee93170374264466d96aa2f945ff840117be031405a83e71e950f5e5c88c05131204ac29a8bff0d2e2fe4327869d0d262f944c589870f221f7c3b583d7245e437a1ebc64f0ed619b491783d72182401c1ff80dd0232435c85f4b9183e21a4c86f8b55180a0a543c8878f0fbe1f445f88c07076e44743d186350f992c1605f802107fd14d635785350fba01e48708d81160a2e442bd4d818256083435790df0f2242cc8098d8103ea443286fcbff0d2e2fe43278791216619e496a90dea1c34a64808812b041a1abc3c892d125a636065c090e10d2e19e46c08b7f20464b563b583ff077e19b2969c1f5052a332c08d9020a5a3401c87083a12179404680892998fbe2e445f850d787ce132620484c8a02304ac10686af21ae4044864832121a9443608d8ccaa1c3046c5b750d78fbe435c0fa82951996046c81d50d796f22e460df83b691df02fc04488d581161b6a29ac20d0d5e235429a8d0d170a301447781f502962e443c8878f21852e46864879321b114d629a90d702aa052c5c88c010d364a6480e50d7960a1e4439190e0960b43a43c9910c8a6b4b445ab8c0105721a6c58290d7052a14d40a383b907062f4c0ac8a808a6b0ae45828c010d362f9c96c81550a694b469688b83199a0ae408d8b3b25a6051c1dc8383189a056457352d3a5a60d2c5e0838b077206f496a52d18d364b440a592d891ab0834357812b00f223bc46a8b9118021a6c80e87e317e606fc94cc18d20bd2e465c8869b199a046c3919018972342e48748323203923be6868b85180a333c0fa811b20221e4480348d582564b5c5ab8c0117ce0ae434d8b0521ae0a5496c857b037e14d61dc836b07062f4c1c5879f0d361df4326870717221d7494c8f9710c2217c47488f911aa23bc33d87370e5214d482352d98e5246143c99130a5af4b445c18ccd0572046c59d92d306962f041c583b9037e4b563f18cf8a5a71ca481252d18d36435c0fa8b7102361ca482350d78e52435a1e1c4b7096a0f0c1ff52cf87fe194c1e28754a59b1d5408292c8a59713e427d8028a28b4514835862520d94516315862922894b2636986d1011a4882489d0b521ba0c8c80a48938f361c3c24887c31226224a963c08b0181)) (q (ReplayFast.packedGroup 6 0x4afc5ef840117ca2fa41db83e70c6a18c453f859b22521e4c8bc52d597b210dc2c092d38b3229fa95fc2c7058a01e2481c11912064afa968c6f311f917062c884370b814b1e2d784dea58b1c748f052bf97e24af63ec8c07254f1c748cd529b8e3a1f3a481cbf1253248045f8890325331f64603528b8d261a5c5fc92798dea1dac8fec3dd236944b637c85b30f69240e5ff8bdf0e162fc446781190cda2f9420083e70af61f7c2b49127180a1e448e388e522fa1ce448186a70de61ed2336c785238d046608c85bf119e2fc48968bdf0a6b14d460385e30bba2f943368be88a6b233c5f885bf244a2f942eb8534a25b16fc2ed85e10bca2fa43e3cbe5180e478436687c6919f16fc2e885cb0b9e301c5f2922517bd10c6379920a823344b408c8431099a2f645ff8b550e1a19348fe8c070f360e9446787d11222301429a843724161b7437d88b9047e2c0a8fed12d086247f4931c71b2335498622285ad0b0947f62f491fca4471d9c3dc4431823249745ff8b55097644b45ef8431180e02d4386888f1e9e1e4c7bf926117ca100491152618ada44b292ec0e5018948c644888b4911f1dcc32685ef0bd62f945f483e709ce124c44788a3243614e43c788e0a45f1be43db52258e364782896c119225a2fc43ec87df180e301438d922523c22f942bd88fd0ad21bcc89a86a7245b1e448c7522597e2485e3ec9201180d47e62a0857aa25b2fc43ef8c0521b71d9c26c88938df216ec3da477989ce165c21b858088630e94467891111221de438680b51126124c218843908660f9c5f48bd917ca179c27b890b8b5616121e1c71b0be21f3a08cc11907861e1448585bf0f9e1b3438d8bdf0bb6173c5f48bf109ee431e2d48584a18708bc0f74f4b846e1aaa485c1190786242c6c0cc050f0a23f45c8c6bf0f912c1621c8580930f0b2c1648078921704641e1878516aa2ffc3ef8bf10bde1f3c38d8bdf016a242c3538bf90d2e3e1406280c701c2007484b8125031a413a485c11907861e143ef8bf10bde1f3c36487a309de15b43b587550abe040409247c789ee16321e1c119180e0f0c2df85dd0ba217945f48bf117be19b622284f70b0a16b43e88c0485831fcc42482c08993038403c444f8aba156c27d812487af179c27b858487872d5460383a517fe233c488879b0fa21f646028bf1089e482a08cc3d707861324602890b242a2ffc5aa870d02321afc36286dd0de61be437d8b9082330f5c1e184c9180a242c90a91c917fe046434b879117f219b43e387650be246d42bd90c282330f5c1e1890b242a2f945ff8b550e1a04640f98bf10af615a48c2862b212203b40e0411987ae0f0c485921517ca046430385690af6463a485c3d7078613246028bff16aa301c3cd890a87872f944c685bf0bc6172c2f085d7180e2fc45ef8be90e360f0c22280e3160913261eb92151b022ffc4c687df17e2132434b879117f219b438d85f107861f1c07186c5160919b65f28b5517fe26342008bdf0cda0f9c05a80e31e951f1e8e48bff23f2431c39c8679236a444c89544c997e20f5c90a8bff16aa1c340f9926d023107ce5f28bff0be217ac2008bdf17d20f9c273912d0f26239208ccbf107ae48548e48be502562ffc5aa870d21b6462c89d904f03e61e4c08c84c922fe239420084e70a6913265f88be517fe26344c383e717be132438d80c90f8d485611b86aea41f1c6c3e75203911e228c29c51f997ca2d545ff87cf0e3610045ef83e7016a3dd4723c0e3018912c636684b087af2f941eb85cb0bc2175c5f8898b97be14d68d58be887af26341eb898b17fe2d5438685350d7e1b1436e86f30df21bec3538b9197f22f645818697047e2e445f28bff0c9a10045ef83e711c210cc72391d097232f9432688b7227612bc3c983e111ca1aa45c84535931a0f5c5ff85350d261a5c5fc8765236a1ed433791cb0a1a430e889878f0f22430c33c9126a2270efc1ff4535931a0f5c5ff8b550e1a14d45ef80b523f114d64c683d7131614d488992018bee47f65f4815b14fd444e24287a117ca2ffc5aa870d131a261c3e783c30e721d0c47787b500de0384481820d0d5e425c86d918b2276444c315813f03e61e4c47a88e48a6b2ffc5aa870d131a1c6c5ef80b523f21e4429a51f997fe2f941f3864d11c2235c93b8495087248345f451d1a33a234245bc5f70be22fa45f8879d09ce10dc2c888b69f2f1c6c3e4490389ce240a4c5c98d07ae2ffc5f28b55180e1e6c2f1890b874a233c488844f11f9114634b8bf8889f282c5ff870d0c9a1b7437986f90df61a9c5fc8bd916061d6c34b823f0cb622e4228844f086e4624481c5b117d123f63b388fb8f6e23e61c28a7f02b22f4247ac0431315132602184c891e700ac95348f1886649e2457c79d115d23be02288ee91d3193c95e48e7802a4a6a472c64d242913f63d284fc8d6f00cc8e846b58d6a1ada470c77d24b90d863d1836091bf1c4490144a38096128a2e4c70b0b91233e3cd92be918f1e7c7cb48c5846a4a2a2e0c79d0b8123063839216917f011c900465b8c96196a084c02d021119ee326867a83b300bc0ec41db805e076a0ebc02f03ad0f3e01883ce879b00c41e643d180620f4204cc02b013102560158094812f00ac04b409b8056026a08ec03f02390436016810c816f00f405b41f9808207e20fdc04103f5) (ReplayFast.packedGroup 6 0x46446784d106b215dc2db8640911f14e41ac87d1204514e64678bff0c9a2f7c38585db0ee6223c5f283e709ce2fe445b8c0511c21e3c4508538911f233c8af888ea2ff233c08c857317be0d6403a8071258a1e145aa80c5089e02d48bac4211efe1e3c7c2515f86b21f448948c06a2570df43d748cf919e2fc41ac87d92047498c60348cf97be2fc44678359023201c45ff92bd16aa031405a915f17ca0f9c2b48f75083e3dfa6c0c3cd10ea016a5fcc3e70e161df432688b720452f6637987650f692f4647784b286b30d644c5cc070fb21f444478bf088a316c43dc43598b7e2ffc1ac85ef0bd617c45f28be917be1df427384390e160f9c45b867b0cfe1e3c0f88539114a224424a80ad016a057c5aa8bd10e3a4a921acc3592402114247ec7eb0e6d11465f887df180a17f45ef8bf1023201d40388bff0ece483444986f317b213645fc86a7097a1a5c53f81c1036e422a1accd8117e1046647e835922ea2f9408c85e10bae262a08cc8fd11f22ffc08c835911fa26348ba912b180a114490787390e8a49845f48893241616dc5ec86f317f21a5c969919088a32f944c68bff17be10041f3845122fd44ae1ac926317fe04641ac88fd131a45d45f28bdf08021c2c1f3917f0f1e45ec8958be9231f16a42c3c4f10b0d45d647c91298f0a1f2a7b9c149024923f61ac811917fe26345f888cf0fbe1f646028c0711fa1afc37991e117f22f9434b8569231e055c2bd4b8f84721aaa4c6c2390d5d22de21c84e711ae49dc4538495034214f21acc8b706b223e660387d1111f30142db876711f10d6608c88b722522f942df8bff0bd617c45f48bdf0802139c38583e706b230145c78f730d5e223c036814f131a471c39c874522e316dc2924b8f97ca159c22888e486b32ffc08c88b722522f942f88bdf07ce1c2c2f58be90872139c20085bf0eb244ac7b986af111e01b40a78359131a2e3c8e387390e8a14942c785b50b022f6453f87eb0dda0df448487ae9ee701bc11a822b0472263438e82ad05660944060498d97be2d5406280b51ee61e3c7bb488f8be22f7c5ff898d131201e40df888f015a02d45aa871d257e22c615882b3049a082a447c5f117be1c2c2f58be9087216fc44784950976223432488b10b1e160289ac539114622ca895cbe509ce1df42b3853911ca2286450928b11621de45ec48f991f21ee2894c5ef180e1f44602856d09de482c2db876711261bcc29285210f720c1c1ef8025224f053c08a507f849e0d9a45bcbf1242e046483f815702a601b45f88bff17be13848af8be508020f9c2b488b722e141fe5f8921717e22ffc5ef915f17ca10042fe83e70af61f7c2b48c0520fe44b43b28bf90d4e1a5c8be507f97be2fc426c8bd9097a45c245bc62b0c4a41fa2bac6f523f914d68f9811483e71fcc42482be823315d40f988b70a6a07cc45b811900e61abc892857920c544963c9878f2275418e91691349ee30794189457583e622dc08c8f7117be01b42ed85e10bca2fa45f28c0709ee15d43c291e10abe1b340a385850c8e16ac26e4f71823201cc45b81f30d5e2f7c0368bff1ee2418c5f2840107ce44ac3c8917ea0c701b42ba92c5180e1f4460281bd0c8e190c2dc84dc9ee32f7c9248b5483e722dc08c80730d5e07cc2f885e9180e2fa43e88c05037a0ecc1c2912883e72ffc3b985bf0c9a2f7c385912517ca10040f98c070fa230140de8f710f862444937902391c21146218845083e72ffc5f283e70e161dcc2df85eb03e62fa43c7879109ce10e429c9127114a05540a5889120c6408c0ca8494a24b1dcc2df85ef180e1f4460281bd1ee21f0c4888a0b25bd3dc61cf92d907653c9690287ae960713c42d783dd0a4122de8af8bf1119e046403688b716061f7c3ec92bd180a301c38d88fd0d8a1be427184af096a0ffc01080be96072f945f8806d17fe2f7c20084e107ce45d43158625210605548bd48b797e21f64603920117e21f64603811922be22dc8e387390fbe301403986af17ca01b45ff8bdf0bfa100427083e7225a2f6425e91250f2245da45bcbf10fb2301c3ef8c0517fe2f94467864d16aa3c94386876711fa224c36e86fb17b22c0c11f88b69e4b2d545f28bf100da2ffc5ef840109c203141f380b51ee218ac3128f2502aa3dca970c11d102a1f9a96dc76b2369492606280b51e9e1e447c2515f97e21f646038d818fbe3602894c15f17a1441e37a924892071be43da4119920604644c689892252457c8838be5254e301c3e88c05257e4b6c2f18bff0e121dcc3e1891124de46ac5f28bff0c9a2f7c20083e711c21e4489552d18d8a1ed2883d2c5180e1f4460285ad220d457e894811917d2457c2ee85d7180e4b145f2515fa25204644c68989254e301c3e88c05257e4b6c5ff92d117f21a9c34b915ea5af1b1435452d5899a10ec2575129920604645ff864d131a26242df87732252301496a85e70bd617a45f28c0717be1c2495f92db0f86244493788e10d2e4b445fc52d58232240c8948c0517fe1dcc2df898d13122fa496b8c070e124afc96d87c31222243450588b125be2f9427392d50df223f296fc4ef0ada482c2db876725a2148436e8bf907921d6c96ec6970cb54b6e1cf83b125b30e145e852d78b7e2ffc2f885ef17be1c2c90586f317f21a9c34b81f2a2532ffc4c689890fa2301c2f885ef0bd6))) (q (q (ReplayFast.packedGroup 6 0x1bc27053a5881a1fd29d1c7870f9511ce3c58719040a1a32231c6c50db20a221a2c46308e61b6a19ec3450e8e0cf29d0c239267d4e7e09e80f70a6604729cec1c300a220cc41581fb27371a5c0ed53998a06144c3aa53978936030a9cad26f0ff54e4e17182dd06b547ce07b810a839307240f5430f8466008c8f9830f2723199c0f5538f8212000c04a538d80de1aaa9c5c6850d594e2619b83310ea90ce619c8754a70f039426e5385893215541fd46658cca1ac29c1c82b10214e063c287c8a6ff01f405b537d8106037c060537b8ea21d0c1a15379810a03ac0525377845e07aa9bac23103d14dce2cb859b153d495e01c9256a6e31dbc91c8526a6df033c0669058a6db036c0688f1ea20710542079102a6d700b4018802f1f594da620a8e50a6cf38fc6ed86791cb14d96965855ea227106c88953638386075a98ac27703d11ace6bb82f51b990cae35985b106551bbe03881c086571acc2d4832b0dde4c529b0c24f1085132626482b0a6bf039c055530d828e04aa195c32b2612344a97cc0e10189226e38b86da8d67226c2db86b3065633ac3ec8cd691371acc674832b2619222e1d288838e221f0a377c32b261117260d08f2285f7212c17d432b86c217242f592130655172644d85f50bee163c90981190b9233f456b8cab198a46f43c0927b26b22cb467b83810dde0f9c3858bb52256241c937867f03ea24245bc45c9913617d42fb87df196a333c57591bd24f62cfc68685af191212f48df85c91116220a44dc6b311361acc97c489b99d217f444d935d8e364d3297cc5f525f14d6e3ef8cd6a6b30d8c91487470d9e1f229abc803101d4d561279236a6a72ed467881d516590ca61688328a6a308fc14f534f984612f460b534d8f0e1f229a5c6fb0f6d4d2616f8754a5c707441e486748e5b1dbc3aa46b38e5a4b8c35953478df64d161c787b6a5c716dc971815b0fb22b5a9a1c7170f120fe43455341870a48ea99fc42d0d61229e0ea87630cb91ace39686b3114d4cf61a8932b85ae477a900c38324011cb6396932aa6771da43db53398df64c1e3b387b68e5b0c742be872d260e0d861c292e706c21eda99bc787238d4cd63b4838d0f6d4cce1708208a6574cac9835331848a0ac2997c2450db54cb60ea82f8a6570464909c2df0f0e484c3e45329974e12f45d553278fd21eba98fc4390e261252987c1f524bd4bbe05a843305421fb435e4f718eda3dc244dc119263e163c3968acd261a226c97783a10ac62dca977c777227e0e041c18bb316520b441a5930f120a214c977832691370dfc1be8b2922fe2eca424c84911354c7e3e8931ea4231f2c8cd874724214c961bb8aeca63f4c7c97153238eda46d2987c7610dde4c3a98fd31f260d4c863768c78a63f1cb498ec7cb23361d1c90950d38742434a98dc08300514c661c0919b0d9e4382986c7d119d54b8e0ad8aec8e5b0cac3968ceb0fa233a2895c76122551cb639688a782b62baa396c32b0d67056c3e88aec86574b8c318858f023217bc2f8832b19d2333c65a811b0f02139c21c85811166228c29e83e724f63432195c1190d6632f41958c3702b22b32195c7810236328c2c7927b19ca1c2c1f392ef0cfe234446b88d90fd2229c42b853d0e5a1cd419583490b6a0ecc638836b0dda1eba977d27b19ca07d45b98909a38e1fae12792ee8d670464983858f0d66139c0ad8ac08d6749ec3f589090d661d1c94bc38106c53c963768f24921349ec3e486b30d9e2ffa3f5c5810872056c55a46b3a6321e6445987eb1146242498d82d10ec24a5c98686b322562b9298dd31917562ebc5df811b07ce14f298cc77f0f02332a98bc14502494c563ec8cfca627079433753118efe07d442d9271a4e20c9a987c37b0f5d4c36326877f252d4c2e1cb8c52a6131f7c3e88cfea60f057c0ad8a92a60b09549145303849e2ffa14fc0b50e260a7a980c18d032240d297fc12d02020d8a39bc7df187d14ee39b853aa5fb1b6414652fb887202d43898490a5c74b8c97cccd70fbe33a297bc14b02554bd61d0839716bd4bce073847ca5e34bc45e1836f18a14bc61be837717394bbe3a39236a5db10ec2fe52eb84560832974c06f00e607021b0c6bf0d8e0d82973c7390e7e48443e452e596f21f7c5c252e382b64b4e9698ad6a5bf1c741278360a5b34b641be8379167d4b665e1837f15f14b4e3ef8aeaa57b054c0e0806f06b54a9621686aea5171dac1ef524980da138a916c2d90629485e0a38124a40b079437b8674a40309241b351fd85b21d528c8c089018d45fe1248bfea2eb094c8afc2552471408e04291ce921710fc4854bff870243825fcc6a90d8a48325efc7830e2a1f3a5aac43f0dea0f74581863308f1262e2788520823304644c549038392079a08cd27b023123ee1df83fa8aeb16bc2788b030aea0f74216857b02a214a247cc18d0a751cde4538736919f16e448148a18e2a1e0c20f842d0d15223e38a87830d221a2c11686b08f8f13bc29040b984a202e4158453987be1482227c5b70f710d6611682068233233c29c91ab0a720d645ef81190bc217943e3411997fe2f7c46783590232113c5f283e7111e4a9c47c488f97be01c45aa80c5016a3dd420f9174889f14e44678359023201d427b857322fe301c3e88c050b5a161432086c5083a23ec39c844e8a732fa429c888f180a) (ReplayFast.packedGroup 6 0x52f6020840d0cf21fcc419c83303f552ee2a78103024d52e625291f4a96f0874190834ea96b12a41fd41db8426070c0ed54b3883612a447d51c381e2470aa58c03108224952a57c16502d239ea9a2c6fb0e764d12a56c5331b2152ae1a0820aa787034c9e146119cb2184473054a78da6529a9bdc04700924dea6fed48d1b7237f417a8d62a95303346a654a7851e4ddc14654a58e9e1cec1e48526a9130c7c1a74bbb8c9e19445dd869b17795216a428e3b081e3942954d48925523732a51c2f526c5525e0a081391add465636994970e9e1d4432786510caa1cec024919504160c6c910831506660412a50c3330415527e92a880f0215527606f949b810602faa4cd4691aed525e01b8033051d5256069949380fe02529bbc64f0caa4ddaa48c0dd019e3532a47c5bb07bd5236a468d6505de3572a46c2f105e636eaa45c4710149522610f82191b69521e018802f1b7d521620b84131c654e3e0b481651ac92a8e405938e95432a8c34b8aa0a8f351e469281791ac951e60bd9478a907005402e80a4a9030a24184c309283551fe72886271cb151f6020803d1a7d51ee04180c2a8f305fc68b4dcf9b9e37ec10a8de09b9f088c10c8dcea877107ca1d5477a8ee39243088e4ea8ef189c30a8e56a8eb35bc3138d6ca8e705946d15471852e355aa37c7271be951b60be8d8aa893193c3289448a8d704cc09c8d8928d235ba6c7c63d0f69323e36486d1097612bc3a785851b1e3614243852f191e15fc6c55449a8922b7634d869f15b951a60a280fb0229506e32786552835519e327865128cb2b5434b8ad2a8c75184677869f19ed518634b869b19e1517e00e80a4a8bb126c1fe545b8cb2368aa2cc8711035515e06c82c0a8ab010c01f8d84a8a70294a28c01d0229513e3148db2a89b1d0c3a786510ca615842af849907f9512ea25878f0f22381aa25ce0d0f263962a24c64f0ca22b9434b8adea88f511c31386211ca5511e725861d1c9150f648f943ca88b193c32a823303d55106a208da2a887127c9be47cd91261f32a20c62b1c6550fe3158e50a87b369c3128da8a8771944329854107fd247e314862b1c91246648d891f00f1245e48b891900f150e6234842307bd50de37d87b4a86b0c8c6bc54338e861d441a054319b9a35dc1798e0ca85f193c3288a6b14d21a54533542d8c9e194403180610d5550aea158d3102f235c2a15c17d0302345aa14cdb90cb23802a12d4251b56509e0b38d30a84b05d40b58d1aa84705ac72f542184160ab2a0fce510e5237eaa0ec31b0559506e11881eaa83336646c982f31ab5505e7218e570a66363aa0ac229041123d624488f4a82701d403986aaa8231cec3da540f81e21382989c76d2625156621085588fef1fdc2b548ab8d7e1b1c158487b90f622aaa06c6f723694946405810c8ab308b492845518aa215643aa51db8456082a19cd1db06720492a05c1c503cd224e3b38892a81303a48e7540785be1e2c1a043598d220d6434554058cea08cc8da4fab9d5605b47d554038dfa0a3aa00ced92152097487b52f381de4bca9ffc0e708fd240621f85ab09bd13f63a9890084ab1b64129825509f94ff621f858494b7296c52b53fb8ca21e24396533b8a4e11d42924f25870e4cea396c4ef0e591de63bc85971e49238632688e0a693051c09351f78ea6160c27f9236a35305240954a5ba352296c1b087dd14b124062c6844b120146a63ed8a51089e1f4c52c4a4d8fea47da524c5bb0f75290e3d39348944f1dac8d4475784120cfa227c76714ae113c4678a490dc629343ab920b0d8a1bec37987b3144e294c34f8385148e0e3452193fb09ca162c0af8a4ea7f71e7c32582d327ef07543fd8a0b0cb929363b98a550eea1dc45268a5b0bde2f7a465c8b90ff5222644488caa7eb17ac3e747578eae4fdc52893f514a61d7c3b18a59148616dc9fcc38d0f714fd63ac8a590de64fd29fbd3f714b21f8452b53f7a7ea1bcc3ad8a52a7eb1d7499a8a42a7e71e8c3c392e385ae1d52132c8871076117c971826491d7222447553f184820d7a9f7c241144d4fb63499278a7d71e2c3aa53e9838a081a8afc75327a6457c1b35259899a49629f3c74706254f96148828d03be092c01453e387ba14a2989c6f7262546868d08cf6865b216c0fa88d910ae0cb29f0c4d909c6039425c4121804600740909364a7bf0a6c0fb51dd85e6075a44dc3ff07f6477444d53dd820604043aa53db8106037c8e780a526fa02fc21d871f2759219e06880971002219c24483e88407093410193d98e320ab29ebc0f70219120e35f86cd08f911ee24186c508f54f5623b84670db54f4e172825306cd4f46084834f10b220429d5c4070776042c9d583cc90e720ac43953cf8cf207e29e6c0db11321314242937c91030524115833306b520d633c81f907de220441a53cb905a07dc9e4c293017d1a0601580d70fcd11ae21384970db6198423583de89571a0425583fca78f1a142a383fea78b034c015803f01ee1fc440593c0a78705e404d53c182f2042a9dfc0f902ca042a949c05900aa0144949856a903b220440e44b787760f32258c4b1096d4ef61e6887510094eee35793b980e615ea9dbc0f109c54ed6036857aa76703ac27052c7887e4b1a9d8c7390e8a14929d7c6bf0d9a11fa9d6c6fd265d4eae43a8812a75305542bd53a780ee)) (q (ReplayFast.packedGroup 6 0x1b406487f510020bfc0f29057094203bc0708ebb21e23cec04c825703ce07a416e91e285ff007400b800f0046379c6f492e12a360c7496582ff06b521d600791d70957055482b81e5884200940cc90f70a8252d4a93405b9bd2379c05790ef0cd243b42108fb7004643cc9b8865703ca079c25590dd00b6198c32b8421026200fc016805901ea00740128de71bd24e2c1e9886b10d221d440a87f110264f5c9cb8271014a226c296952f869604729cbcebb051a035c065824521e24e5c79d538b884200fc02c801d089a029475d845721e2137424c849b21ee3cec307853101961fda02dc131007e00b402c80f5002e032402d949f10ea54bc1e944ab8046079c32b8421026200fc016805901ea005c255805b293e21d41e9844d271654bea2c94d1a9da415aa2cc06d094203bc75d845721e14e2e0988059003a003c8eb80a502a63aec9e290568957108400780251bce37a406491d702a6415c06980db019a3aec8788f3b04e2126c255834509b907969b886670cae3edc6f48de7015e43bc33490ed026200fc0168059003a003c17582dd03ca4f5c18a880f10e249541e980c9089a475c05381531d76034c82b5371815e43bc7db8131007e045c0168059004607ac17582dd27ae203c92a9371062a1cf40825371801e03248eb802303d610840128de71bd2054c82b86ad01b6033434290f11e760bfc24d84fb07f5206e00e8017001e008c9b846698842007400b800f004619a491c81eb05ba1dbc9c58754815f3edc098803f005a016407a801d002e003c0118025250a206c87980af21da109c33494d1247207ac175876f021a149499d880f08d23aec92a93fb81ae43c2057c533026200fc0168059003a008c1dd939327ae0bac0f5865707a221ac4348877015e1fc29c9c533007e016400e8809101e21dc92a80af87d2032424280af2a19206e942881b1f6e008c216939321da54bca2c93fb03d554be00b800f019201e40ab90dd064243aaa2cc657077604c401f802d00b2016c43a83d0a50b102c20390f3272643b240dcfb7026200fc016805928b243cc216939321da0eec40d853721ee4a1402d88752a5e195c1e8552f804654bc0f55285803a005c00780c900f2055482b80db019a43c479d849f0181206e970842d007e016407a8017001e047440d925501924a1403c52e1885a00fc02c80f502ae537ca8d80c90a5a4b82a97cfb728b24fec879481d823a20741f653fb85ba10b46f4876f062a546c9fd86aca72710b40118de71bd219a40f582dd2732477c9c9878b0d59516609880f500464e7c40b880b28b243b433481eb05d60432a2cd39f102e202c098945927ae195c17581ea80b3016480a952d834643aaa2cc3bb273e51641e8552b82aa12829f5c023040e082417193eaaa5309c49ea80a48d071a0c3575527831e3cea9c9c4271bd2055ca8d85132a4a4e4c18c93fb0cd21ab2551c1bb15462082a92c15706b5548e344820aaa4306eca76c17929da3aeaa8fc16d29fd547621083feaa37055c2169519a9ca15eaa87c76b03d553c625480c0a4a3079ca0681ea866f05b475d80e708ea029202cc2111bce37a402c925121ba0ccc19b90b50432084c87c9391213d494602c92511bce37a410b821d044a42d484f90f9067653c202cc2112a1e43740a4805906b5545e00b800f08464a22a8ac44d01ce0292a88c52d0255543e10880231bce37a410b821d044a42d484f90f904161a1c9ee94c18ede5302a85c80b277d53c6a6093dca4a303ec02c810123bd0166a8890f92a1608446f38de900b20ccc3c590b52722084c84f40598292542c0818de71bd2016485a82132a1e427a02cc05929e2415a02cc14901f6544487c950b0d1243bc33b82eb1f6e016402a80f5003a4734a8a80e1018204ac242852d07de494443c5515834e3ceaa89c0e7239d5446a8581031bce37a410f8219044a427c85a90dd06660524a87c2ff0f1204aaa85c2110046542c87c8219044a42d4a5090dcaa1b030479d550b85d603ec7db82110d5e016402a80f5003a01c4210842b084e43bc87890ed021a203c43884b72a13113422b9507814a3aea9c8c10300464f7417f9390aa0b082c85a5503a66e1c7493d91db0559540606b8457012d53fe03f8096a9fb08e403c54fb89e2162aa7cc45908ae43d428690eca6bb17f49ae85fea9ef1b1425c54f5a7ba049aa79c15723b153c60c890eaa9df20840dd54ed9bce37a40ca94eba7b63ceaa74c08301be0292a73c46d014953961da83b10aee15b42bc94e5202a06fc093812b06a6537aa72c63521ee06c48e654e3885218fc2bd54e180864e92a6fc00f002e01e2185c00d002a01e217fc30b05fe1d52a6ec409090e1312551d28f1545536e9ee94be87830f041ef54d991da234433f54d7885212642a083fa9b03010c1dd8d80a77f04e49df54d5810a021c36d54d3805a06ec410882310161fd4000810aa9a319a41ef45a78f5a169aa05c2272815527e016949ea50f00b409e8415293d299e547928714cd533e1dd867907d5026603e8457013153362db9222a997037c8e744a18066039c03c4497892e128436d54c9880e0eec1f483cd10d221e2a4dc4b1087612bc9d7871f293548962fc922485470a8c15386daa98f03e40b893aaa98b03e41798108a913085ca4454c38c620702a60c667063552fe0a58545024d) (q (ReplayFast.packedGroup 6 0xa467db805b03ae415c00590f901b600b402c94e11046075c82b80db00b63edc315952083af002c87c8017001e05540eb9015052243dc31a82ff00f2038479d81ad239a0fae3c890dc85ff05543774291852243bc0eb9015007e002c87c809921e2105c0aa805b1f6e00b402c8de71bd214dc24382ff084a43b41dd83e910ee0ef63f3868101a24b2a17fc017001e01e407093788523075c80a8155002e003c20f807901c23cec13281af21ed099620f81550a8218d42bd41d782aa005c00781d721de107c2a4807901c215ec79d863504c706a487b41d7801643e404c90f1082e055402d8fb700b203d400b800f0086075c8768425250a01e40fcc0c9293d075e0218417005a01640eb8ebb02da01fc06b929d2a01075e0aa801d01ce5454a6390f502c718ec0e0405b9f6e04bc02b8139026204f482b901521e6016c75d816d00fe075c87681e521de0eec0b190f1013310a404c41e5883e09620ebc1011bce37a421293990a9654620b1c457277a540202dcfb70262405409d90dd027a43cc09c9057009e015c097800b21f2007400b802301ce128420f8425085243bc87690f1023e545402d8877112a1c8c263405b8776533c1f590b50cee5282005cfb7002e002c02d8139027a415c88190f280b7002c0eb805b213e3edc00b800f02c643cc216910320ae079403c80df2a4d079607a814b02ae405486e82f30212204442c92e082c7002c34481d71f6e016407a800f02162024407882d10e20794131844d02c643b420894b1096e0f4c1e690ef0cae002421091d70ab21ab485a867703f207ec149826520ae033406d8f3b21e2126ca3d4265828e054c48942639f6e075c344800b28be079602c80f5019203ac94390f082c703d40858813113e1a2402c801708ea11b487a90f1250e105406886190192036c79d856b24ae415c2968147202a14c429990f7296643ba005cfb703ae1a2475d800b03ca43cc09e829101ea042c407805904ca098ca6f90f3027a034c06b80cb20ae43c40b18f3a8523016407a840508564feca4f426581ea04f4085880f0d1201640648263a962199487641e58d12016407a8017001e10b428990ed03ca4054098826300f25464064949f080e103c87790f10a820bfa131c13100b20554255905721de101c9e241e5885a1a2402c80f5002e003c0a5807901920794a4f840721de09662a4951883cb01fc007842d002e052c03c8057027204ec82b90dd01325164070951b21e23cec296854921de0eec433400b9f6e379c6f4800b026204f409d901521e643748f193dc80173aec0eb8fb701ea005c007810b0016032406980d70196415c8788f3b0856026403c90f302c7051c0a981e502c643ba0f2d0150856202440a802d003a00946f38de9273e0a4448983bb018202fc34182a908d643b20b1c01d09360302005cebb03ae03d47db810b101e200c404881f102a1a2402d909f005a016400e8017001e008c0128de51bce37a4a4f840526e211340f28567250e104420590f121da43bc1ef92390a4a19842c7854d27ba1d5480a82e32a4601fc85a80950386098c12c800b086a117c132888510c20ef427484eb023a49a40b1454d9bce37a43a3868507fe0ff42a8854d0936405487b9379835e3cea0f2cfb703ae3aec9b8868901ea0164a4f84050216202c41090f303ca43b4a7c850d21e243d404c90570c4606ea0f2c405004a379c6f48407081e43bc87893c701324f7482b81e520290f2e22684050cae0f2c1ef90eca6e303d4085880f100653fa970d4b721d51a2601f86892029440e216952a8cd303ac23893790d6d075e7db8669250a4054a688fb70cd2016c0eb909e8523102c9c94287850e1b1c14841d7a50a40540988059003a005c0b681711d7643d425080e7239e0294238833702aa054c12b844d21e243b486e910305e64f5c407882910e2075c00483cca50b005c0b2816d20ae3aec0a384a08cd301c42028421085610b421390ef21e243cc876813d015d047e24284892a1902be0168059003a379c6f4816d1d764f6c0528f3b089a4b8202dcfb7005a016400e80171bce37a402d9015015e047c82b8147250a19a40b681711d7643d425080e727b60294238833708423cec22690f121da43bc970c0d11b0119a67db805b202a4a14344811f20ae051c057805901ea007400b800f0cd2527c87680c900f2475c21590ef21e24eac06b844d2a0d4a166f38de9027a04ec87990dd2722478e2a5951a8d13008c012804300824a1487790b50246108434483fe8cd3016c80a811f20ae051c0578fb700b203d400b8de71bd219a492b90ef019221d6021949e823f3edc02d901502ca04e4057805901ea005c00780231bce37a443a91e321e210ac03c811f250a527c06980cd259753ac75d52858086010487795232169478e43a80af1f6e036c0b2813900b203d400e949f008600f40c990ef11373ceca7890f690eb3edc02d901502ca04e4057805901ea009403880c9293e010c01e819321de3cec87b8555296902be02d9015004a379c6f48405250a43bc33490ed0822103c87990f102961524a6f83fb09a615ea02dc0251bce37a405790ef084219a4876805b0822103c87990f129ae0bfe87b80990332415a04cc15501de537a02dcde91bce02bc877866921da10847db8131007e00b402c80170046009402d93c710ea) (ReplayFast.packedGroup 6 0x1661f3869711c9015e09891f280170204296800b00ee01cc27580570816026487740578102015ca96901501f63edc005807300b203d402d90ef0a5e43dc0539511063a0d4c86e93d10f1e0bcc87c8233213d029ea96901501f63edc005816502e2415c87a863125d1016e040852d00ae54b480a80fb1f6e00b4005807700b203d401283fb07fe1c5c02d80a71e7600f4a4f925502ca0fac4079057213e043417981a7239a4372053c05b0016015ca96901501f63edc02c80f507a2527c02090b5045608b486e879521f1016e0058077004a020429683ff0cee015ca96901501f63edc039806f00b203d400e805b21e2034479d812b07a202fc18e820102160a4c85a8809105a07f202dc025001601dc040852d07f6126c79d80252a5a405402d82628103002c04090ef014e43e411c80af21ba1e4c87940a7886a020405790ee813354b480a800b00e601dc04c90f9083209648794099804a54b480a810302020264878805300ae03ec7db800b00de016407a801d045a08cc11c90b5213e437417980af21e60434407880310524d8c0ed82570796547c2088ebb21da11b405340afaa5a4054005807300ee0962040d52d202a002c03980771bce37a4040840b080e43cc87685132a32152c9ee408180ae54b480a80fb1f6e002c037801d010242d4113811f02ca05c40b6905721ea3aec19b866921da02bc878411faa5a405407d8fb70016020485a822b21ba089c84f82f3045a43e402b8059298a202440788771052047c87b83ef001601bc00e8485091a543208fd52d202a03ec7db802d00b2010c02b800b010242d4113909f04564374a62880f24aa01bc00e81d720ae154408f81e521e11546a96901501f63edc02c880f1052202443b800b010242d411590dd044e427c179822d21f20fbe1f783e900124e6a1e8d52d202a03ec7db8de71bd205b49ed8eba81030f4486e80572a5a405407d8fb7001603d42a88233213e0bcc086800b0aa208cc84f81c307a243740408f3b00de007405f829300b2202441681f7063e43aa2a8c3d101023cec005806f003a030405f871f090a07c487c823b0cf20fbc43c880b07d615422acc25703d90faea96901501f63edc0b683eb1d75154602b952d202a03ec7db80f502150f460408f3b003a002c03780bf052603042428059046208e484f90f9038620d2040c00b00de0074040811f091a43c487b81e5031e415a0f2c00b0c6e4ba2040d52d202a010c02b80fb1f6e00b402c80f5010200241f4887910ee202c3f380cd01a2415c878810b2a5a405407d8fb7001601cc0378171038218f487a40818086015ca96901501f63edc016800b00de016400e808107de0fa433c83bb21f243b41198239213e43740f292550fe6203c41594c507a215360b68eba83cb002c037801d01a2032c0f24081aa5a4054040804300ae03ec7db802d001601bc02c80f5003a21e443b87e50fce0eec06880cb21da079687894e71d75015ea96901501f63edc005807300de01dc02c801d00ae04f409d90f321ba08ac0f28231047242d4877909f21f2070ca8c852d0a8a43dc2a681a91e75153606080bf090a0a4c41a44ebaa3243ca255c07d095513a635384c78dea289a17fc29b05fd12ae065809687d7002c037801d1bce37a40b891cf2a5243d21e8c2f326c6095c8e74291802e003c0a8842900f107e620f80788017002c1da4099880a105c20490f921de379c6f4840f082a43b414890f28017002c0a6809903f2537a148c513278e1d520fcc0fb202a03840fc4099852243cc21690f907d60a44879842d21f2109404c90f10016053407f80fd0046379c6f4811129ca144428b835b21ea1d5492886730f161e1c391861f077b51848d0429180e2002c07d9015003a0a4487781a50342226a148c00b013243c414890ed084e1e3c87c429181f64054299840500e200741dd829110ee047c1f44291806203ec80a8137007e01646f38de907790266005814d01f6405400b800f013203bca8b90f300f243b409b84050856107487c90ef0a660eec148886b07a10a4600580fb202a03d40118877102a0fb408e831d05210f46005802307a2195c32c909f022207aa0ebc0db019a034c8788f3b28863aea02dc55503ad002e00590f900b610d63c790f283af075c20e90f101ae034475d8f3b09524df2148c6770cf254120fccf3b035a43aa0ebc3fb093252d487880d11e75016e0eb905700b643bc20f802505220fec0fc9526852315242a09015033243da0fcd0570952064c87b405b83ae415c02d800b21f23edc02c80f5003a010c206829121e210a42558435202a052c0fc94de886b075c82b8291086a43c2255c17902fa3aec87a846b81d6522a21ac01d0332063c87b8f3b079f127c07280c085ff19e40fe42918086016400590f9081a016c7db81d720ae036c07a829100da052c80a82ff21da527c0be850d21e90bfe7db802d0086002c87c840d00b2016c06d87f110d200741dd950905fe0f3a148cfb7005a010c00590f9081a016402d81d720ae036c3f8886924aa203c07a801d00460a44a6f842521da0eeca8483cf0cae196484f81eb05d6059408442ff8086016400590f9081a016c7db802d01b6495440780f50046195c32c909f03d60baca768108852301c40218059001643e4206805b1f6e075c82b80db01ea0a4480a9285293d))))) (q (q (q (ReplayFast.packedGroup 6 0xfd41e341e5a6120794680553182a6070217dc2fb120954b639e8584aa5707d442f8853064d54a69ee812ca6f34de445255278f220c9a26dc42b09b54c263ee9308a4ff07d493f53e988664fa2a91c22d041943860fa867c9e4b1a6c33d4387870e43843638f24aa431f5c56d551f8dbe0ae4453883990724b0aa6cc78d29b123261c691c485fb075445388c905f923e62f188f8aa371bac9fb55198fae335aa8bc6d905614fde169836d254a075494447718ee21e6c325869f27ed545616b8351067d236e389843311b554363c395098f921f2c38d85fcaa0f1b3c14655058d2e229a9dac381247533be34f8cee815f10fc0575397848a0b0c9da539383ce4e4c9cb550181c20302a7cc229059932b639d864f144e0c4a5d4cc7b195a12fc67e4ba597522e92a3dc2e128f50e463b486fb07221eda5d4cbb5097e2ea2a78c0a9010e162aa76c7850ea948ae326870b245553ae01b803506314c560a2931486b30fe43c4871706b132ee2f18cba8d731e7c42e86b8a9cf089c10454e5a9ca17942ee8c9ca9cb336c2ed8caea4971e8c38e924aa9c71e14a6cc5f50f95535e2fb920ea9a71cec3db46b98d7223b27bfc0b50bc23dfaa68c43b08f9533e38a868aa65f1bec9a2932ea99700e401b8674a98f19343858439117113ee09184fb02095316a6a80a8a97b1b443aa46b98d721ccc1af51f182be056456842e5849e48dc17282e727561b34225844923e2012401454b7a53a12aaa5ac73d0b1552ce0b68ea4a963198c37f54a7886622e27c0c1a11f01528e024804b0d21528636c828a918307d44605495838a082233ec7030d361dcc33e548b888a17a426f42e9804a009c17443cb897e0f2aa3dc2e300514dce102833e9d9b11cc9b991969d973b3422a8ecaa8d701d403986b08ff322b43fc424785b6091aa30c7150f061a329e6c7f527994b2e1f388b711c1091e12392caa8b300dc0198286a7f705640af8ace920317ac48053f1899a3ee621d847e84cf024c37882669d7b3ee40b68ebca7d73f5476b817920dd4fa637888b8a7cf06140c3906ea7b33cac7fe81af21253a267c38fa7035e3bf2731cea71cc606bc74453d78d362b9a9e8c19d1e1913f612a84fd06cd4f3e68386971a194f1e3a2858c90a319343bf81f510a141061f390409d9f41940b38ecea78b5354052505b81d202aa5f6c6bf0d9a11e25bbcbed03ae2dda7ccd05b02e205ac7cc505ba0b605947de53c19f9205b476743f780960fdc01453bd845608225e8c6cf0da61b645e853bb8296049a9dac20527b1341634d8d04a6630a34a74933086d30da436c84dea7571d4c2c551f1855a47bc15a51e9a3d247c42b2539b85ca48da9cbc6af0cdd46d6a0286af23694e4e9bf8077084e4e4a8d6d1ad04114e4e0f3866e8cff1c2c1f388b70cfd4e468d6938b8cde467c33a538584aa13f491b537f8cea50140f35379a4de19fa9b9c23908421ac29b8c84110a94dbe39c93e6a6db05240935363849e4382991c0c701120d9a98ac0fb024d4b162f792c48cbb1b9c3af865ca597077c0e744d589ae135214ec1f5053a4b2a374c6e90c96075411f837911b620dc8d2527183ea49c434b885aa5f7465c239842107f54bbe3dd87b90d7e4b8639c87c89d57024c1bc8eaaa59f02a40429228a44f1bec1249226a5971a5442d52a585a60db49f852898ec6218442f8a0b109619743c882f8a50b0d241d8527f8e264bba934c64d29b1498609c94d29b03101c6c05205843252f28cac6c1232947f609d93d0916f176c45b51f380964b3a478c6e311e122be21b88ae8fff10643ff42ff84320bfa8f1c8d327d504860338120a3bb04cc9e251c384724a92892c42d27750cb63bf832c96ab16d45aa45758ed615d2831d12520c523a636088e892270b5448948bb8e2a22ea340c4230d0110d60238434a34304eca6251938826533a8bdc213294543de0a0946aa1eb04e49e050f384324f3a877c21d23b90cae2df832aa1db164c9b950eb82aa538a40dc1111035437e1099362a1bb1b04a5350b582ce5252470c70b11c1427e20e9384a0af032c9bf5015845e4c5279dc0d126dd3aee06e936c960717a49304a5b8ed62c0a523ca5b148d21ee06f887a9bd3020ca654de5844e4fa23b6c76d2409292637c8a4891f7106c47d4c9b8836464a513c03721bd244e120839906bd22ee3c18358913f176c97d489b8f161a4244ac23524fd221611781e690a323b4428832690e703ac05543d38ed619ca0ecc4130cb202948e7844d04ae0f4c43981d890f7020c9be88718e3e02fa434c87b0ad5219e01f81370fe920d60f3932303d1076610c865903860762416d0070b6a1802415c6c50969207e38f84b28fff08940a1c1430fe91fce3ff81ba8ddf200c45d468982aa0702342c88f0d4d1a0e35f86cf05111a0601c80eb08da01e4334c01b07bd199611b91c28cc303bc271461981d6539a2a8c2370d6113ae07884dc88bf127c07284da886b051c94443ef8f4e47f21f5c2a307a3038c47743cb8866117a19bc6530ca21d3c3a1855b056710741fe42ab8556326c2ed8cc0855717842eb8ca684c701c49da425985661b3c155420197c217c45f941e58fae33f202dc05b08f1076e16f920083af0b7c83f411fa976162a057c4f70bea1612053c35123d90266125808c81033dfc8c1848922f5016e37e91cf08f5) (ReplayFast.packedGroup 6 0x267c2b6805893431ce439e957a80b32654384899f0d1e006400d806100c6266481e85b711264b5c9058bd9133a1bec4d083df0d6201640f490b0a07b177c2e989ad0b5a26724d4c6bf29ed26564d487dd134923e626684b091cb13dc9fe468f8d1e267c384c7e313491a3e347958113391a3e47c89970e1218b42df856d00b3012c024806100c6159c4cc84e711ca26a45ec920b13421ac435f80590d1e22ba472c4e70b2e26543e889ad1efa22bc1f3870b00b223949f689a09efb1c543c194a291f317c447c47098c6a18b4319804b008a159c7be89970bda17a42f88999133a26b42738709115e1c5c25986c524161f444d44f7d8c6618b481e8635009601142b39081031a3df2ac0c5eb11f323e44d65081832a42042449086a07b012c0228047207a410c2448f1891f31f5c4d247098efa16fc02280470be226b495c870903221f0c48788a311f155fe20f8429095d55f62f892a68ddf061c04b86ef0b4955ee023804b0ac955e64e589c9005147a63a391e8aaef024c64542e18f1a0b843aa5575854623ba98bc0fb262d07e602581f8aa830384aa0529785b24a5aab9d13d1dc206147ee5371a4be4dc415051bb8ece46eaab8c38d299955be11a82ccaadb55b436685eb233555b62f590c6a60b17bc3e55231887254b49188494a50b4c1405f5219831e3d9a193c39505aa48645d38327056e0dac942556b883a0ffaa5ec6fb241916363d294bd0b194fd63bf93f4aad3194432786acaacf49ec104556587221e1c3b7838d06a2545418991c5144d558e07781c0a4eb091493a556184720d6aaafc23303d15576a6a80a2aab73b240b39060aab303b4166512b8b461bb489552758e3a49d2aabc38f244555563b78037006a0c5a625ca270d22312c34655538ede435c36493f280b31c2c02c55518bd61f2a9fcc6930d3e4fe49e7554f8d2e2382aa6c15b15dd552e1c08366a9fb1b6423c4f7d9e5618d47be4ca78b9e329a9bccc0507ae31429b9c58d0c62162a965d3790a79313e39c91c68a771e7c16a811b0f0214ea626c77d2595312e21082330d6130f639f873926e530d63eb8d0698571c6c2574c21895e305620f83fe915f22bcaa68c3c888b11142fb8584961b1e342b04a91885653f2457cc4d115e4b5c548815b186922be2df920b0df62c344498c151896552c62785ef0b5a17c46158c351842139c25f8a910b3222ba96bd2d7241522be3788093115d55363f18c4a989b553462650c789e2431aaa6c7dd1895552e3eb8c4aaa9310ac5c75543912212528e8c42500720114071889494b702a4055905b26be007403681151f3115d6963864f0aea479c52d485ba3a2216a47ec01d00da04522e0c79d0b82139c47e553b86f24aba75bc69703ea3adaa96c4e70ba62c12a95d53b051954662e98778aa0b148c27983dea7cf03dca4f539b8dd65412656c75119592c6e0bc93e684a7094c9cd412180be04822bac5750ed62c6a997c77b2a85489e3d0932e914f1bac45343898712489a486c2c31219533e03786b0a55f1bac45381d5255d3f9e34b8d089f4f2dc45c183e716d53a9e7f390931f4e061c7535291974e4a4487053f585aa54ac5d345ad8bd616b4a6787b52a321ce436693f4a99f17ac35f86c527ea1d142c254cb8f06471aa53c6bf23c150363e5919b0e721afc3db53ef84864fba9fcc783299d4fde2f5890a98b301d462c53e98396083a8a8c39722a14ac62f592a68ed31da49fc52898de6532a057c5b3015d32c605a8f6485f30e5c17c47ef8fde469262cc06d09b92ef634f8ae297634f740924baf86ae47925d3c2d525610d7e121835e877f0efc1ef4ba38ed65032089c76f0a4214941ec811296ab1494294857707bd2cb637694a696372d549634b038d9a120217cc75b05aa0d2c0ea92a506da0be442f48b98f3e090437288b895f313042618c589227130c5d147318f4254b235cc4250a51044e089807887af1f5c1eb87d10d711c3e3878af906de28f2387c36d06e629aa1ebc7d70fb20f5c39894cd0e1d243612282888e630f5c228c76708a11b7664d856087af0f5c3e887d70d73056457546a98d3623821ebc7d70fb20e341eb875b0eba1aa42d885b70d711aa65ec8bbc87af0e3c3eb87d907ae1aa438746b994ca05745d846a9871a1f5c35485b724162f6436e86b88e1f335c0ae8ad68d731ae4594815d14791ae63eb839927ee337c0ae8ade8d5329ac0ae8bb287af0e3c3eb87d906d60b541c683d709ca1cc435487d706d616b45818bd90d722c6c387815914791c3e38785ad17b21f5c1b582d50f3e0904489928910c2224c9f48c808d731e7c57c8bab11260904489870f174e4fa443043d7871a1f5c3ec836b05aa0f5c354cb2d176a244c94485b117b233c21ebc36b05aa0e643bb86b9121a0e342d6920d17b21b141eb86a923561f5c1cc877716362eba354c70f0f8616fc3544b1b8fae0b5458d954919612ebe5d7954317555526489928983aa1bac94455478fae33a2aa2c7d71651550e38785df0f855506a9c83b8aa7f1f5c5e1553d86de2d32a9dd4e9055d54e6037806d06b554de7cf81831f9d4d4615c9350aa6b0514094432986960ca2a96c71f265d5466a9687b4a78f546466d52678bee11149e394d690970d7c93387ae85f3212c17c43f787ee1a42939c71d24e549fe1d0864d24fd54ce03682cc9a03)) (q (ReplayFast.packedGroup 6 0x74468293ed1b6b3834a18832128d236425c9c655268a193c0f68b3d160e1b0439d87b503a207fc6828b9329461f8c2db8bb8995b1b2436987510e7632b4189959d0559300e706831f1bc12e4e6dc8dcd063e2bd46da4b0783fe193c5fe9435268a2c1c3758c032a560adc360873b0f6e4cd41b58385289e2e4c5ea88a704824ab2a1ac1ff2869300e0ff86511806193c34b8bfcaa5707fc3288c030c9e2ff434b81d1076e301c35387e3283e512c31f8bf4a89f07fc3278bfd268a0e3458381d5172550d660481ff0fba301a59ec64f0ca2341459e52d1a62e36426e9c6510caa08a4105465d8cba36626becd79034234ea59ec6a71c5d2c4e0bc8d1c95eb194432a822d041525ae4b5837d06de31524b5caef06e22a5a47bcd7d1b2219e46c247978fba2e1a32ed4351b2907460ff92d102ae074411a835b1ba64fb46828e2125a207441d68db32b0e1d443698367046a07fc50a8de10e761b043db815729d61974340d5a5148119760ff865105860b2c415896b0aee01e20e8cdd327da3414710873b0d821edc9688567069207fc369864f1bf62bd41ab882b16260a240e886811a12344c3af865d117a23dc60387770f2d1a0636086d305120c24146835702ae1d3c327873b283e18e434085289627193c32a81e91b9a096cadc8b4095eb4fb46828dfb1ba638840ff8a151bc21cec36087b70da61d44327865128363734144825b16262cf4583907f03ea2bd26e9c1ff142a56d41d393ed1ba634146f08dfb1c5e0a545c387dd1711374e36093352416224ca0d81ff142a56d46e983a927da4b440ab8d052a720d6c6d9807709c650fa968c1ff142a4fb43608d051bc24b44a9583a7075256d46fd944f1c5e0a543ee8b7d24162e22a95d2d127da1cec68281ff142a378436086510f6e20aca9587dd1a2230240fa8b88aa574fb471081ff142a56dcad2958d0b6a54acadcc7dd168554ae36486d30d820b0ca95558da7da388472f87ad2b1a2d0a968d3ed0e7634140ff8a151bc21b043288d0f180e07d45c395b718a64b44adac6c90da656d2adbc6c90da61d4483f95b5874e0ab2ad9c99f15d9513ea278e58ab5f56bc71e55adab5a36927f3c48519353416682864f0ca23f9c6875369a6d2106420b8e48a6d34da472c55b1881a102c72c54398c9e194ca1c55af9ca219e46ec55ad9b2a19e46d94dc18826106471a4a158ca219548ed49939c6219646e0496b932628540fa896aab572d3c6d9545fa24e16d4a2f55a98d82482aa51cd0929462f12ad3c64f0ca255226e9c1ff0ea2193c3288cfb19ea2df45fa8bb903ea374c6da839503aa310c9008b30ab4b569462a837f152d56961ba837315dd568e18591ceab4310b4acf559182ce5642acfc2372ad15676327865529ed563e69484591c652c4e589958f178d2c4e589837b06ea2e82acdd33b07bd56666928e1308ae385aacbcd1b1b2e09746c9559583d20c1414642ef9b2636641778d9aab2305b46ad460b8c1653926e3cdf51b8e09746984dd19ba219e4701558b88da0f7aac2ce410c4238f2a4cc6510ca615241ff545b9b6a19646ea523d8b6a0f7a5a7d45b1b2507fe0ff8d052b224fb45a782eb0e861d443278341067e0c6ca349430969f4fb4ac887430ea248f4ac2838d14de2d3c1d58db306820594a4c4b4f8caa56149a2864f247a0e340f68dcd15fa07fc36486d31bf60ae412e8b4f1a6a37a41585585a47a56140ff86c90da6193c5e3838b1686562c6fd82b917120ab41588a271bd2373412e8d34ab17561457795910ea21cec1d582751b660c5ca1194d38a22512a91ed4d32b0a1b4c91e8c552b163882ac9c0fb01064882a69c6c129a55646ac281ff0c9e1b04328873b06a21a9c6829591178e1edc9a28afd2836373439d83a7283e37ec3f1825d177234d44678872ab2307fc68286510c9e1a9cac88e2f075206446d955918ca2193c35381ff1a0a0d44a0d8dcd2b0a1b4c360873b247a56343db958f9a1607545a1558d9c424d1462a958b86ba38baac4c2f323f9561e0bd81831aee144472f55858fba07faac1c0df00f151bea378e5eab0308b4469538d8c9e1944038938c9a0b1a7c32786511a09547e3a18751054a0cfa13ac64f0caa09d4a7bc22f03d1528e0ea8b40a8e3371c32c8e36a7fb1d3c39d92d7884a14928d9c00321e907fe328864f0d4e07fc3278d090ca2343c34b8db3032238ba50dc229076d07fe3278d09144228743288d0f0e861b4c3a881b523664b5c1d58341067e051c9f68697289638347178a1b099207fc5c392370736314a264c6c90da613244694a1f81c20ac250dc3ab0ca2343c3278d090d2e37ec1108a1b143e01dc202842911a6394414980dd03e604ec6bb93150ae6490a9f6c64f0ca21a9a992c42d0d554b5e369923d18a6193c68486511a1e1b0439d86970d4e4b4671087b7264a344a8d9c64f1a12194468786d30d820d44353941b178a1a5c6e68db303aa0ea41d6828916814606a388de0a2e310a427050b1847e547a846c42b2ad140f681e862b0c524602840c7df0fc64f3a81ed08d0c4a421a4d6c4ef0ada26963b39170933f1f745774997932a20ae984882b03c926563ec81e490571f8c68947098d7e20aa17dc2fb0f5d1a3ea3d91b280b30114025868f0e12267c4ca8059132e12c431c89a50fae26b438d83c309721ce496840598e12) (q (ReplayFast.packedGroup 6 0x2bd46ea400183ba38cc48e8001101e200c0048e01027600b4327865514d237b459e8dbf01f2042417582f1063651140f68e131baa38ec12b82812b7234a4947882e967b0004407800923423802534c0091c02041ca2791a11b7d24760048e0101ba50d46f6400183ba38cc414800101ba03444228ded1a8e3754413c229054a234a000c02d03ba38cc40180091c0204ec0009254902f53a469440018082375400080091c02193c40b831b1b7e0bcc48e4817820e1d44328873b05d60c5c8fe831d2395200e2028415081254ac71a41dd81f20024700813b03ba0bac084881110b2041c3a8873b062e205c32891fd063a472c6ea94891c4507760048e01286a2e3c6df80f90012380409d88270212203c4018ded03ba34a412e882e83bb041c3a7873b03ba21cc238852883bb2e3c6df80f90012380409d88270212203c41488170ca2095c0ee90df1baa29a434b8b3d1c752e3e0048e01288a35f2417c07f01aa0252413c0091c02205c09d8107005a1d0c3a787510e92193c32886550ca61cec17982f11b7e384c01b944f03d651147f081ed06360a046f680771c76095c6ea8d2901aa0104a4988010fea53846e08e3128ba4b3240bc64f0ca208441128e3b08561aaa0c2c22329c1002640b8da300124a3c0c28d2902da209c1d68dec904f03546789492902f06146948009251e04e485a882719e220bc7094185830a205a423c0412b6e28546ea4185875a37b40c28db5104f03e4004880b02de042417582f5283636fa0c2c153030a03ac0198009104e04f40988e351b0610a48ec84351baa08c46df83a91c26096c8bd482f874e37b240bcda3171e368c0c29443032638e20c2c009104e00b4719882f102e375442281851bda42346d181391c46085402087f5108e0a540fd508d830a37b440b8dd51c460a5436486d3055a38cc3a886c10e760ea470983670f6e1ca45c28b5f06ee295a6dac3a91c2533c6327865504ae09749ba8dbe830b0614ad94cad8c6209920c2c185171f351c0cd8e22830b002441388171baa21144058045030a36fc1d68da302722e3c0198083244203d46828e1305ea05ec0844b8f902e37540048827108a06146df8d29171e0e9c7094185846a0024947864f0caa506c0f49015060a095c6948e13030a524a5c7c26122f52116719864f0caa037406880d71bda351c6948d05202a36d47098dbf04ae45ea40bc82f1c6608ac469881701ba03446f682a51a8d20be202882e902f205c50a83331b0604c411588d3052656dc01687f5108e56f40fd8dec902f08ac4698a151c460ccc6c188171bda0a94add48178c9e194411186a71c75002608386c90e9e1b4c39d88170012285411583332b7a0c744698d831c4647cc15881b1032e38e46d180e1298614a2417c64f0ca220ba004ce230012068c6c140098012388a417cb8f2909002600482bf074a074215fc74303fb1b243e440099baa21140fe8ded042a002471981fb81ba1ca415f40099baa1b240a481fb0e86193c32887c903a21f0471c80092a9238ea004cdc1105e21e4329909f1c6219e487980092a220fb20fec7430d9207f41ccc7c903a107f66ea882f10421b4c3a886510ca61f0471c83ad074e368c7098367027205ecada83992b4e427c0fe8e3a873338cc06d944083fb38c433c81fd073222ba0fdcdd50e861b249cf8e2303f633c2132ce391c461d0c3648cac83f7388c18e882f0c9e19440fd8055027204f46d18e3504ca52fc718801d211a38ec2168b8ea11b0bfc33c8d4703fa03849e441fb9c460c74417802d0c9e1954ac695b5211a38ec6e095b903f6070c6df941b046207a4182917f1c264f7c6a380cf019656fa9efc6510ca60d7445786791c6212a42aa840283f74f7c0fd81f71a8e19e414980c5095238c2846d58d1c460524023831d008220bc11c908d1b7e070c9ef81f71a8e0a4c14a80bf1bda0034041830b1a521014ac387f0a11b08e43278655006e01e484684051c661fc406b80dd2b7f34a480a8decab6b193c32a80510426085410c8dbf1bda38ec13a90152b4e56d4694558d8c9e194403895bf04325632adfc0c900e2010432786510fe23704ac6539f8e861d441a351f3826203dc08e852d0e861d443a486510e7601d40ab91f31c6a4e7c71855bd846a194432a820b11a60ccc1528e231b0656ee0d68d46ab73010410c87f0ab6f010401f8dd50666360aadace13030a2084a2095b3875a368aac6cb8f1c7551060da94410375561e06b80cb1c66351c02286649b8310146e0840d2a575264718544f8ea21cec13a831526ed50d66be959f085a4b463c98e34a55b0a046f44db5810650226bec7911c75341604180a299e338e4656c7cf0f820742624c6c90da60ac4ac04c35819a03646a04c038fae1f646784b938fa230d259ec22d21192c1e6be81ff831a063c69c41d1a7da193c59e8b07195a31245c981d103fe19441cb83a116c62e844578c031b6a1a546294c49872e3122656c6d30ea248da601c6c90da619448e5937705592e4e9f681d1167a194432a81ff1726083c5838d0518052e4e0e881ff0d921b4c3a886510e762e4c15691cb062e07fc3648b3d0da60ab457a8b0703a23414706832125a12e4e5c981d103fe1b243698dd305860ad465683ab1bd234149f68db32b66059c69a4b938d824cd45c98655268a193c0f68b07167a) (ReplayFast.packedGroup 6 0x369c3068dab0b1605dc0b88d9b1ab620b42598da5091205640ad8b07183a0e04a34482d815a1b2436886511936444c25a8555160d1836286851b15422272090cd1b2b2205d428d8daa8213000447a81210a360004056812112fe20b436894390d9212cc01c87430e9e1d443a4864f0ca61cec60d860d0c620424966806307be401c2fd460d800250e42868c8f02da34bc696860d1a65323e00094390a1a35b46ba8d6f0c1b12243064109815a323c090882d0756051c3a1875125d204ac1d48109067d20b636894390d9225fc259850d0e861d3c32786530ab618c492183df057e20b2647cc8f02de05b46924c8f9a2e05cc6b24c1b9a5605b46b5497fa87200e436486d10e9e1d44328804b1936444c96484b50a361554082460d8a5e183460d4121815a00e40908063084e10949fe92c901f6323c423c8471ca5048609086d10c9e1b0432983df08fe03bc4bf89998c7e13824bfc74f015a00e439d852512fe018496480fb1332323e0ba81a11a3126660d08d8a92ff1d3c39d85250d821b44327865307be11fc0778af50ca2048464d858b007210d46508079289a25fc7208e531b1614cc64f89d302ba26624bfc04902ee05d46928d191a5634bc68f83070a66348c9bd832312fd2bd601c874f0c9e194c03a807300be01b40aa8d6907bd048605686c90da2193c32981210966108c07783df15ea05546c14af58da21b240568121096612e431b956282431b4401c87430c9e1b0432886530096106c88992c907be11fc26684cf093207040aa812091eb02b400086c90da2193c328865301ce325447a8c9b0836444c25a83df0bda50ec23a8d83038123d647a80010c9e194c57a863108ea490c1ef4af581ce2bd431a868895eb1b4464a86c9015a12cc57a8d29191d17ee3e485fa9b0700e43a7807300be35a60898ca09a534fb4073874f0da61cec1ec8525029a512c18483a9075a1adc00e830b06ae0452650c74f0e760f64292814d29be045264fc6d30ea2552a647c74f0da2162c073864f0ca60f7c0558427268a327c62bcc8f18ba166c62b4c9f82b6397c3278651193e1a5c6504c8f8b32168c65248f5800206a43a8873b0e861d3c2c68c9501ce390c7278d291c3e323c6ba802d02e2396c28684751542395c0558e61027a4d14140827b0b7a372c6fc860704361c9c47a4c8f992a393c3a1874f0a2a146c2ad8e5703424c546474d2982de05dc6ba851b1cb52bd664a8651090a326c0048c950c9e194c57a8d2907be109c2128e490f1e3942694cc9508ea392c0b88d6d0a2a34a49f68e509a531e3c7244af58ca2121464d848915ea11d472081711ad6145471f93ed0f1e391257ac0e70c9e194c1ef80ab014a01d4212801d15ea146c08a8e4102ee0e2c70a4af581ce1d3c39d8af4992b193c32984232b15324e3e89264992318fc69440098012393c2448e429837163c64895a9183514c6298941698371b4c3a88c9919260ddc1b58367183514c664a852f0a62361264ace3f0a6e3622649c64f0ca2324c64a8c990dce1d7c3d7890714164b726a3c64f0ca6108ca1c83df1b5611b40c38d1a9a5303bc3444cad8c6218d42924b3d81ce070257ad4c30a492a863a7864f0ca61cec213959a913b36cc3c78da8908f1e3c72f482f829a558a40bc0ef09c109963e781d08013122c2468e3c800300046a388471542099431a8b3c8003211c55080011b06002471c8635031a368a004c82f00121b043688af508f238dc0ba8816905f002471b857f0d821b4457a84790e9e162ca74958f1539000657a8e33008a00046b48847001238dc5508607006a03ec41792211c7201ec0418d292b1e05d406b8097100a2274a6e8e3118f7107ca4c4af5908e2a843a186c90c6636d2423c1dd00132a840048cad1b4500260048aa10c0e00046b482650c5e18b47198e35082a036c6e092d11c02211c0a783091b7e521c63d8d8301f651a4183856b1c2614b40b48129149a0ccc57a4c7b9b822a84303856b0f1e31ec71d4dc19542181c0008d69006a22a441181bb02ce34a40c6818f1b06351c02395929b6b38e43e781d10f82388a004c001001235a26bec7430e9e011c025856099e3011498d4c7b8ca2194c29685332a3a38c25c7c151085215ea59ec18f1b452bd61098dd495430afc327865103a21a9c71d87d914d3193c3289462908b03ec9104591a1da21142c84a1f8c9e1944550491d8c42060454f48458b2a166463d4591a1da2b642c88aa6905f03eca5f4829829a070240ac47110e51676567859d1539203e2cf85a118e5200e360941083bb1d3c39d8520823b1944329956a81ef039ca9840098282144471a400181ee04740048001195a05c471b411d823a34a407381070e9e1cec0e081550a4d0476004816d0001042636486d30ca2195410588d3143e1d0c3a881c1028e0d0207bc00928e60002004c0091c02041c110821d1bda513c6df400183ba38cc0048e01027600046c180f7100634a440a8109101e047441480dd108a37b46ea94331ba520560048e010c9e195417582f305e236fc709828103d9200e0008d8301ee00fc0ee8e330012380409d8107005a193c32a80d7023a042417582f31b7e513ca2281ed1bda38eca4282570e4e0b0208ec0f7007e38cc0048e01027600b432886531012203c40a9255080a52142048e3107fe14b408e831d0646)))) (q (q (ReplayFast.packedGroup 6 0x194c062924307be401c8e386008243042436481210e861b443e781d103ca102c25789950d821cec3db83ab156a5124a0f44358e861b243e781d10c9e194c1ef87cd258e074a205c0e10e861d3c32891130abe0f860a381c083cb1d0c36487cf03a21b4432786530c820794257841b24790796ad481210cb5050e00087430d921d3c32786c10ca6108ca1c8c9507be1f340a193f10c6e242c17f41438002108c07784e103ca127c3a186c90f9e074400084230f9a2652090c64f0ca61214090842301de0f7c3e6814327da401c27084850e861b2431b82ff866e1f3c0fbc1d103a71f449328e570f1e39820a1c1d30243121436886c10286145428688f508fe4fb409041e5a892355a0a1d3ed0286042407094490d8212143a1873b1ca23964312944b018a0ea48e387b703c9050e328848519361d0c36886c12b52050c03884272892355c7288e45090e39843188e5f26fa031423f8d35238e11640e887d1154d050e24286d10c9e1b04328865307be16d423f86a7024351249be8d568213355c3c78d5080fb0004084807d024200040a18651090a326c32786a7289239442448e44828700040a1874f28721cec29281d3884603bc24289988287000464a80ad0072050c02380fb2591050e00085150ca2121464d874f0e86158421186c90d821cec0a1853103a6363c3e781d10fa22b0a0e9c0ef090a13820a1c637105d0486328848519361d0c3a7864f0ca63694244848d1b4e36bc2119439192a0f7c68d844d0056032c2558801101a048428a8da90816050c6bc85610a66219c55f82110d3a55a46d941439062346c065802b007a02b40e993171b660c74acf8c491b2e365414b821503ee02dc0e18d990612364a090c7430d921b443a7873b1ab6149402b86331af215142c585fa80fb0424000807d024236944168da50ca2326c24c8daf0366367a090c0010c9e1b0432886530242108ca1c80ef192a0f7c17f814327e24fb41f042ff8c9e194c21183df0ca2326c26682fe826b512469a4121815a000436486d10c9e19440908427026a326c88984b50bda4ba435641358da21b2405684b30002048409a8001084e55a209ac0ad0d921b4c11b822d1bde375c15782971495048605686c90da2193c3288135024212cc1f0c2651c8904d605686c90da204d42598e450c9e1944132413580721d0c36486d10e9e1d443a4864f0ca2194c39d804b1936106c88984b507be50ec2aa933b2599048636486d10ca2326c25a91130c9e194c20d83df0bda1b0428d93ff028501f608480ad00021b24368864f0ca20f84090807d27da04d42598e5104cb2acc44b8ab0826b1d3c39d943901de22b43ff864f0ca6108c1ef844d09561ff440390570e861b2409a83a5073104d609a82651bfe0eb46f542658a2a1ffc327865308460f7c22684ab1002032c01583e10072241421a8264920b00f410880b71c4d04d63ff864f0ca6108c1ef844d09561ff4403905705262004406928f019600ac01e80ad0ca2195414c8297026a4604104822b044e08447068dcd016e468472c85151aed04d6077943907c21d3c39d840d04461fc409a8107115b149431f8142826b325401c8135008e4b2407d8d66826b04d428a826588465134327865307be325407794390d82050c9f8863704c904d632886551abe3564104822b026a358a098c13127cd1ffe64a81a71a4d0bfea1c80ef02872bd40e040b78816050a03ec64f0ca2194c6d38423287232541ef8d1b089a00ac03e80cb012e20043fe8807016e0a4c17f95811b2a0a5c7a58d9685ff203401e8db3081a074c6d485151ab6015c6bc82ff1b3204ec11287f485ff0bfc18ac33314290bfe6ca829b1b3d074e2068831007a1d3c39d85670ffe14946cc83091b26087c4338d79262e0c741998d9f05fe3652090c10909761b441f086c9015a12cc09081d3000236ac286864f0ca60c5421383df0b6a50f455743158ca22acc3278ab1112e36ca0e9c6d107c21b2405684bb09660424000874303a60c543e481d10d821cec3da865b8fa22ada297c5ef03810c5607387430d9211d454c80ab268a2adc18a86310f9e1f440e84315955e130c55a41d3821204840e942658a622aaa0e9c6d107c21b2405684bb0966000449280390d824b2432d81d308fe23d20e9c00107c21b4436480ad097612cc49280392592196c3a1874f0e761d443a492cd062a28c407a80d1007a14340e98d2f0a5e16342ad8e57155a2aac2ea82648a5f051c3278655298618c497480ed03d237cc12e8dc483a7000428681d30c62189455741d39462193c55883e10e861d3c32a855b155614bc6ba92870422074c0f48dca8cb70f843a1874f0a2a03ec2b08aab0a36394c2998d8a862b1b4436484b3124a000401c92c90c9e2ac49a28ab70dce1d7c18a865b115a24143d7836b0222437232dc64f15624d1455b875f0dce194432d8ab2862b193c5589345156e1d7c373865115660c541b587af120e282c32dc8970cb50c5636987510d821cec86e828d075a0c52090c109024123d63a7864f0ca61cec96b83de912f1a5455a486d8f5a366a090c61f0da20f8436480ad097612cc090858f0e9e1b442c5860d156e56a4557460d8b2e2ab2090c3e108120344262889710da1b4436480ad097612cc2d2815f0da61d4491b8a86821302b400086c90da21d3c0848121192a) (ReplayFast.packedGroup 6 0xf7c22688ad0072194409a8005012e444c03d944d0246488252ac74f0e761494327865504224aa46e7830903d650cc02380f1022500160158097095600146ab8d3f240a3522497c74f0c9e19544974933a7da01f403f81410c9e194c000840508460f7c226874f115a00e432a804501ca04d40698a53125f0844954811303d51ff69f68651000210143fe865b112e1d3c39d84230a4a20c403e80d900fe0504327865307be1134456813514a6010c49789330d2e3912529c02b11531fd440094fe8ffb1d3c39d8001080a108c29293ed106201f406c807f0282193c32983df089a22b43fe88f3026a201c454491d8c9e1b0432893f128c923ce3278651007a24bc4998d570d2a24e2403c419100e355a454c02b0c9e1fd4479880104ae09742558a271a7920c6111821b044237341848e0c900f000403e8651112e106464d8499033a39823fec07d01b20adc9f6807f0282193c3298001080a108c1ef844d115a373ca3e856b00561ff46f08d3f083252da3fec07d115a101432786530002108c1ef807f27da15ac015947d056e373c06c8141089a1ff46ab8d530832187452647fd80561944255829710021ff43fa8807112e3f9c82b456b8da61b2415b82af0c9e194469a8d151a3e0a5c5298a550d2a295a03fd3ed00fd109e11c925680ff1d3c39d8001080a108c292864f0ca60f7c22688ad1a5e01f406994ff251e109c0158e5900fe225c9b38ddb2b7234bc36986c10ca243dc402830706120a3c70c8dc504c228ea03fc405115a34bc21388971cb238fc021807d01a600ac32786530002108c1ef844d0e9e1cec2928039009222a46a880e5104e37cc03f8223012e20c440094690ad6044a454c19b1c4d15ae108822b100a5382213c00100fa194464d865b093235440ce8e56880b22b403e81b50da21b0423f8a87080a394c69784590c922472202c07d150e000432786530d8222b4368847f07be1014a238141084e15ac4548823156605aca134ab381b606ea213c0010c9e194c36088ad0da211fc1ef841b084e23d4296878f262a0792550cd1d0612348a543c0010c9e194c36088ad0da211fc1ef841b084e101447a807d288e39246968e511c7a050401580d300862a8454387f69543089410f8e050612370a543c52d0a664c546c34a4ba8923942456c74f0e7622b4292499982d605946b849259c9605f46b6490b82d605a470d4845808e2112456c00127da01f401c86550ca6211c4569449008e03ec0148083120b063c6ab484780fa4fb40b58846915b5124205807c85fb1d8c17e47cd882a1314940856a8bf701f406686510002108ca269113112e219ca2a8c950f9a17ec69a8d2f1a6234646958d1d0c3a14cc10f87f68bf7000464a87cd00fa0334327865308460f7c22680390d92195425588010fea084495485fb009200a403c80f1017120be328800108465134889889728aa193c32983df089a1d3c39d8525192a01f401c865506121f34417804501ca00a48f2807b042208d4418889d81b2034c690483190ce20c244bd5b11c7e10647224867828204cc6c448318fe24a3c04b818d1a3120be3e694551aae35446a98d3d1a2a34e46a484190282187410f80d30a661fda416c0430082375a402c141027e381a3e6c02f005634722fdc21111a64aa22d7c0db2951169e016802f1ab9102e0c68d9084771d0c3a886510caa52aa0f2ce59295a3912090c20f0475042653b83d7151102de3288bbb0d2e1a7c5df409b808a00e4368864f0d82194c212850d02ae0f7cac1847e80fb01f400081091a76048404d8db3192a346ca1c8dab02ea512204dcc951a3600ac327865308460f7c22694391b560394022874f0ca21cecacf8d9701aa079404d8da90a4a186c0ba94931002201443285a70b4a366c2bf8daf093e326c6d280430816364c10d80b71b3210d611c91e488170c34a22409b992a108cacf81e51a36365c06a864f0ca60f7c22685152b4e356c6cc8d470276026c400880d021e0baca22941883cb193c32a82572abe565a090d3ed0242369c02280390da21b0432a86531b6622743918515084a14346ad88f51b5611fc30f80df010600a407a81e51b2e474417fc7911b3107962268da71b66105c32880dd09962264406810b00ae04bc09d8d7900f23664a4c822b2b5a2b92090d3ed113a14542868d5b02e236aa084c00102420bfc41693ed0f9a17ec3a186c90e9e193c329810901c2102c0f29243038212a41ef81470b5e15843e485fe881717ec08487430d921b443a7840b0ab612bc9218434905b000409082ff0f9a17ec3648001105e1d0c31887cf03a256a4368874f0c9e194c86385b507be106c2ad882c905f193c3298427247920b625781d28f9b17ec3e693ed02111f3607087cd27da020c6f480bf05861b2436986c128960ea41568289061246523ffc723283d1f3636086d10c9e194c23f83df084e211c0ba8d2f0d3b1e3c69a42ff800217ec3a186c90da2193c3298423287203bc1ef87cd15ea0704266863727da431c17f4121800204842fdcc910bf5196e24d8c9a8bf710943e6850d0a2a23d436486d10d82194423f81430c6a15b48639113095e4df43a186c90f9e07446498d548287039c3444121a7da00040a18109024217ecad486312892397ca2583ad0752507c71087ad15d517ee07095312895079607087430c9e)) (q (ReplayFast.packedGroup 6 0x51204ac001000a143428a807d0c4635c203fc001000a143428a807d192a04d403f8d710c4235b203fc13500020014286807d00fe02543108197831e354a04ac07d0002325409a8095000901fe03e8139026a03a40008c9500aa001428684250a2a00e43a78751008a020c413922101ea04140a5949900f220b4ac28211046e01fca4f8409081a394203fc07d027201540008005008a00e4041922101ea042c408885923a219543279015192a036c03f8dc305e6381209ac0e90caa193c80a8001192a0154002850d0a2a23d4226842500fa00e43a78751026a036c2d78e4b1ada370c0228083104e47449df92211bb238144088813020a0bcc432814b0b4a01e42bf82371c9e39442a2939d063a04aa09ac001000a145403e8135080a195432790150002001428a81351aba32546b685a70a1a23d4226842500fa00e43a78751008a020c41391d12442357c6b181050082084c09f94991ad610249e6413581d2000464a8005084a145401c86c90da21d3c3a88135008a020c8e89221020a052ca4c80c1017e12bca8f8545025504d607486550c9e40540008c95000a109403e8039026a22540cb818f00fa04e40008005084a350c6a68d3d1a720874a4c8d4900861024047419780fa045c0ff413580fa011c0ff40958a1a188c725407f8002325403e805101b616bc7028827069e376418f8e2480f7065469b4055800200142868515133201f2002d3ed00fa193c32a809500f6001472c81350446087c6f990150691001604a821100fe0004002807d0d921b4c32786c10ca2195402a821f066611d42058209062a065ca0d81e9202a0c1499841979b7a065c6bd440b8c9e19546e7901525510cce03e807b012a015410f807f0422088c1998349a89251e413a8b131ab90cce369864f0d8219546db95952835015603d809500aa0144108807f00020014a1c807d0c9e1954a3f8d770692506c0f482eb060a095c710817b06662a8c69a433380f635dc03e800500fe0254000943928fe0d24a0d83051c4205ec32786550ca611d480a83df1b9e106c50a9293066607921a4c07d25522854199840a826b396410f8dc4812b0004002851b012a35bc03e949700fe04d40918001000a50e472480db26d2023a09ac4d700fa00040029439012a392406d807f06924da432786510ca6326c20d848507be146c2da844d08ea525c6b784c51a5e04d40bc889912561fd226bc001000a50e448f807c880b063c69b40958f1e02520a2c16729fd04d6016802f00562a8468b4123905a0c54a2a409580fa050400080052872193c32886531ca251fc06d80951936106c889848507be14b422687cc812b3914021807d00020014a1c8e5101b605049b4851b1aee023e016813480ff0004002943926d201f43278653100a023c03f80951ca234d406d851b08ea35dc1ef802d0836048c722409580020014047807f00fa2014a1c93690c9e194c28d80951c0a348c6b180db08ea00b41ef841b1c06048e0218134812b000400294390a36048c047807d100a4da404a80050002146ca1c807d0f2a39246b780db026b542c3f84123805a1e546b7409580020014047807f007a1e546978d5108ea53a2047c0950446089410f8de3011e36e204ace0d044208746fd8dcd011f146ca27407f80fe01f40698001000a50e49b4808f012a146c9308d76812b01f400081790a3635da047c00500fa000404a808f02f2146c6b1408f80020014a1c809500fe01f4069802b100a4da40478e030086293204ac001000a02543ca851b1add025603e81792891023e327865308360f7c2da946680ff01f44028001000a50e49b4865128ee51fc03d947500fe381c112808f1c7e444c2aa91dd1b11023e112807d02f2034c015864f0caa010ca7087f11002202c87a810f2342000c1758dc50ab2025203fc07d00020014a1c947f00f651d440293690c4e3814112807d02f20004002943928ee034c047865100fe38f464d84a912fd01fe07c887480f7000428d8005908e4fb4002807f0c9e194c000840508460f7c456807d0ca2195409a806f01e20394091820b00f615aa09ac00500fa01fc0a0864f0ca60004202842307be113445686510caa051444e84d70416084409a85fb289a444c44b945514a517ee39d800509ae194432a820b00e61d3c29280fb0249135e0a288ad026a01ee6e7807d115a2274002807f0282193c3298001080a108c1ef844d0e9e1cec2928651005601ea0a2c00500fe22b432786511ba6135c023804b1afa24d4498892711ee07942998699028a34aa26bc0051ba6000420284230c9e194c1ef88ad007224bc09a8145800a374c03e807f0282193c3298001080a108c1ef844d0e9e1cec29286510056034c03dd317289a444c44b882d1151001603f874f0e76000420284230a4a193c32983df115a01f401c87430ea24fb43fe807b024604d4069800509ae08a48f28079028a0d0226bd4491bf5048e327865101e2135c6fd8df50c3a5192002c00100721014211864f0ca60f7c9f68a5500f601f403f8141115a194409a802b0246196c4798005100e4a72091c07d115a101432786530002108c1ef807f27da00e403d8135005629540a08897105a24cc3fa8801000901ee9f6874f0e7610142928047002e017c9bd882f061217ea002d3ed063a01f403f81410c9e194c00084050846) (q (ReplayFast.packedGroup 6 0x350c6e98d3f064601fc0fc822f1a7a19645f783ab0f6e420203fc0010c9e00dc086898080ab0eb403f80052866374c47b80550262355c6a486791a7d01566e987510c9e00dc01a9555024601546e8897507565232091c7512aaa00d401b8de128623834191896c80ff001421487510c9e194403f83ad2866048c0988037006a27fcaaa898312ee50c400083c90cb2516ca1483231af504c602284290e861d3c94693a90aca127c9d34123a866000432786511a72355c69f8d43064626145fb89830cb24a341178d3c80ff00043278651104e01fc6ab803713fe043632c8d3c81eb10a404a80d50196000c06480010792193c3288d3b1b2e011403e8005104e56b407a8895006e56ac4ff40f585fe36ca066c09501aa032c001800107921b443608651019a15b407a863f023a18e43198d791a76365c6d28dab1b5e0014413853708b656b42408c6481eb035c00187430d92369c31a8e4f0f9e07443e08e24819b025406b800300020f243a1874f0e7603d42b0855f0bda01340668da681eb025406a80cb000600041e4874f0e76043407a8135028a04c40918d78828b00043288da91aa237cc31b863d000a209c2988e5326ce116c632413580020f243a186c90da21b0424084cd0b7218f431785ab1b2e1f3c00281f68263181c06a80cb0006013c0298001026234ec6cb8da5000a209c1dd85332b5a21a41f6413180020f243a7873b024718f429040f5812a035c0018da71b0e043c31880f4821f00041e481dc821b025406580d70ca2194c08e84031b0e353425480f5834a393a069c41f0ada0ffa066c6310a4102de20e944c813752940004097829a530a04acd190346349a001c00301a60644693400381b6000c0c88e24811f014406483252795000e06680030322351203fc0491ba62254a19407d8936013203dc74f0a51015600083c9132619e4a2d404d8ca2194c1594003810601348f78002809b1954001864f202a001404180450066488407a8485093e126c0c987510e761d0c3a7858d0006209c026800100621b4c32786511bbe372c7218e6103860eec32c86792326337443c87e5246e058462240058856567a001c0d9113a30d406d8df12886064c6fc400180fe0004002850d00fa145447a844d00f607fc0008c95000601f4002850d00aa01fe0a2800280ab18ac725400380fa01ec09c802d00060004002850d0a2a23d42268055192a2274a15808f012a025c410882300fe34840c28d2a812f01f400080050a2a143402a8c952856000c44e807b027206ea04ac08f00aa0004002850d0a2a23d43288c9b099a29a2047c07d0002001428a850d00aa3254a158003113a01ec09c8095011e53bc03e8001000a1454286942b0006227403d813911ea1134405807f021e348c17582f3288a3472047c07d0002001428a850d00aa3254a158003113a01ec09c88f5089a023a04ac07d0002001428a850d00aa3254a158003113a01ec09c88f5089a569c047cd3529de01fe947880b2366025a02ac003012a4fb404d80551ca237ec04782211c19015604d800300fe015411282231bc501fe04d80010ca2105c20680b71c7a208c025807f1935015602a809500f6498403e409b80064fb404a8001000a143428a88f500fa01ec09c802d089a1944086809b011e105c53494490ada05f4889946f02464a0a047c13100861024047409b8006001400086c90da6194432a82111b9e026c1588208811f01f403d8139011d04c60008005084a01f4722943b293204c2086c00527da0004286851500fa249452540b7812a01f403d8139000200142868515124a06ea04ac00300fa036c06c8df080ff20343608001000a143428a88f50da211fc03e807b0272109401c86c90ca2444ca1d94990a5a12d4041922101ea042ca36807d00f604e403f81991c1501fe40688192a5e043203dc001000a145403e81911acd000e00080050a1a145447a842500721b44360807f08fe03c4acf80031aee01ec6b58095044a08646b194f31abd01ee03f8001000a145400186c10a1a23d4368847f00fa194432d807b0269025603e80030002001428a80b71ac604fc03f8d1701a600ac212959f1aee025402a8043081a293205bc07d00fe000400285150006345c069802b084a1b0428688f50da211fcacf8d7701e20154226803923a2225469b80470076012c2558d591ad6200409993a48007000400284250a2a01fcacf807d0ea21cec00180d3019a34d468a91d1289e0c5c6918d1d05e602da001c055000601f409c80950fe504d604a8001000a1094360850d0a2a23d4368807f08fe567c3288c9b293213345348d908007025400080050a1a145447a807f00aa19441098003026a34ac48e8c9a826b01f400080050a1a145447a844d0269084e0008005084a143428a88f500fe567c226807d026a34d2098ce6103323642001c04300fa04e401686c100020014286851511ea1b4403f847f01e2015422684250072103410981310fe2527c4058003021e025c1758d1926ee011c68e88952342348a109c6c100020014286851511ea1b4403f847f01e2109401c8225043e08641098d2329e6347a109c001000a1094286851511ea567c02a844d00fa12ac9e182572b3a4aa44138d3c812b01fc00080050a1a145447a844d00fa02540a281ff826a34c20a2c62300f904d606993bf26ae) (ReplayFast.packedGroup 6 0x25421f4c3cd06660fa43788039006a16dc3b3852909ca148c4d68349030a55c4927840d13c6279c4b8899b0eb60b4c3b8440d8fae280c4ed8979126e17540ea8093077d0fa619983e9112610163eb87d1142d0fa619987d7136d0f3619987d90fae27d2199c333143a0f341a489ed0fc627ec92789ab02ba25021e6c33303bb077450e43bf806600dc01c8eb11d5a3acc22a86331d5d0d26278803500721d9c1a4434f84be428a199c333238e0c560338035007201ac39c8314869316c429443439f4605b47514333806a00e48e392a70e721d14148862d0a4d0c563a287850af6149a182c1a903423ffa17fcf2d034a3c22177c62d0f9d0ace3a98528852300d401c823b8e721d1429442138b923fda0ffd4b31f4907e673d81671f3907de15a927b041506ee01b80390dea06ea0eec7dd14450766453836d107106ee3578670830b1d94944416185ae0d44aaa41458bc617944e041358bba17944e1413181c653e2091c41b077d04368779383234103d6393841703e5035e037807328a2473a068c2290679033628285170ea9032e3c383c2816f0f5c540409784de408a04aca9301231f8c546408f80ae1d9c54a40578fba2a4a029c7e31525014602891690912458a028c48d09164582003d3ed00a6014400380571b0e034469c8de9268a364403ec64f0ca24204534405780a6000c0288d79000e032400083c90e861d3c3a8873b00ae11c49af93450b7a163434480970a4d015e0288053000635e4064807c80a7000c0288d7900020f243a7873b011e014400380031af24fb46c8800107921b443608d8701a234e4a7484790c761e3c6c4405180020f243a7873b00a2014c02b808f8c7a023a02bc00700a6015c43984710192014403ec00107921d3c39d86890a41015e02880c90d12043c0298051000e032400083c90e9e1cec23880a5003a1a242938057029a0e2c08a4057800e014c23880c9014a00743a8873b0e9e015c02880010792193c32a8527029a045418990150761015e02980510192015c31e953080af015c03e8050811f18fc290407d80020f243a786d30d821cec1d483ad05120c24294405780a2054c0298007019200041e4874f0e76473c4398015003a11c42948521022a10a45d7405380a6015c03dc07b0001015e0298051019200041e4874f0e76149c02ac15502c5014e028800700a61b0436880010792032402a801d014a11e432786510a221a9ca254055829a1d4432786550e76013c08a8055202a0eac189405380a2001c029804f075a0156a488d4101a237c2029c30900a2001c06486d3003a0ea41d686b680a3001c00180c900020f243a186d10e9e1b4c3a8864f0d82195402b80511b4e034406e8d3b1b2e01140418827009e53a46f490151a0a3654082847904ae364c6cd836700aa14446d48053046a47940ec8db30842367c1a38da50ac20d7419285331795014e6cd943305de19745c5837714b901460018057000e03243a78751011e005c00e8105239e02dc04a842b086a000c0038057011e1d3c3a88105019200748e787a90122365c0678d3b016e364c00b8095019636540e1800100fa36941dd80a5089a014c028865d279621ac1e64095800600041e495ab0129032e215822d23ca08ea05bc01d08d636ac140886c812b000400180070f521d3c3a881050122365c0678d3b0da20074235858b1b56032405283c90c9e1b0404a85a10b36335492c937c812b36ac00083c90e9e193c39d8ac90a4215fc2c98daf0c662b4a048c01d08d636ac00083c90da61d443278655202a001405195ab1b360d9c0bb811114cd023e047800680f70f2439d807a80af001c02b808f809e2c1a026c4990099015e3a786d1000e015c00e8751020a11ac2c580031b5603248e79345002e00041e487430c9e1cec290811105220244047828106120c6c6cd83430cba05dc540408f8192001c052844d239e000c029805100020f246c9808f04f6365c0678d3b00fa36941dd83cd10d656acad3822d0cba36540e193ca8123193c5708ce10b2a15fc67986331b5d023e21480c90066000c36986b71b36001444a81771b660bbca1740578006001c3a186d30ea2369c06880dd1a76365c4138de91a0a36549a28d9b06ce367c1a3832506ba2f4a02ac0031b26209c6ca81c305d6437c412808f1b3d013e01986550ca633c2003c095019a015400380d50006365c06488290135001e0018091000e0c746e983ad1af236541928d9e800f024404a80cb0006001c41383ad1a75001e0488057000a015403f811d0006013c0298051000202dc1d68da91b2a56b46d283bb0a660fb440e887f000e20ca05bc09100060eb46bc409180ae0154002944a80ff1d0c3a780b70ac1015e02a809501aa035c0018da71be20eb470287931c91015604a80d501ae000c02a8da71be20eb402b841f012a035c02a80d51be23814acf87911ca1015e04a80d700aa000c6d380d51be20eb4ad0809501aa035c6f880cb1a9a209cad7809501ae03546f880cb1a9a209c6ec8d8700020f2436886c108fa1944702943306462f5c0488a7c80ab0334064842909c2000402a809501aa032c6a0807d1bde0eec6bf8053090a127c6fc853707d2532443c845b0122202c6fa80570a22358202ac0f502aa033404a80cb0192000432786c10ca21cec002805500fa34e46ab83ad2866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1014006805102c200d400789ab05aa2642007c00d006a0b3caaa876f29d60e9c03483330022058410380130cae0144019803700d649ec356800f05aa256424d88af0d2e07d475b909b04ba42e2007c00d02c201940074035801a05840078065006a06140068161001e004c3af86e7080a0ccc0dd8969256e090c4258377128106ee01a8185001e004c3af86e7066606ec1ba824110961f741ca8962837700d40c2800f00261d7c373833303761ebc47f87dd23822e9c4b141bb830a003c1b58377122a00343b794eb0e8e00cc01b87c900731afc367828e806b003c3d6800d02c2003c032858f001e1f7426b81850eee003c009875f0c961e64006876f006a00e45d3829110bd0616028800f0fba268a032c7dd1311004e007800d02c21f740ee8a03001e00343b783330022004c01b803900d201ac33986af0fbe22ec5ef89f5079a17c41fd405189560032007c00d0956003c0c281bb13760ccc4b389a7048601944c7829d174e218441d805112a60bac133893c85d70614007805112a60ccc4b382b9142d0146028800c853b06144d3800f006600dc1b5828712a60dcc49e406582c20032007c185001a00e4007833300ca01a4166400f8eda003a0ddc185001a1dbc24c800f942e06141998967001a003c15b82b912a601461c59458801f0614503806900d61ac40c2833312ce1c1c2028a23001a004403484ab02c2269c103898f04860e54a30829d142100360c28333001e0bdc00687dd001d003618a806b03ba49ec0348333001e0144006806501860bac0c289cd137628440dd8a070d561a542458953099a269c058c0b507363da2007c00f077e280c0ee927b0ab1003e0c28a17077e280c373864b002200340078315002655e4199896303ba01a4035845d0c0e49ec1fe86ab141a02c44ed80b38f0a4c12058c77305d61d843cc8051001a01941998315018600d4019803711c20f9c468926f1dd23f8c7bb90ad0fd20bb417a80b301621fec3d784e70ddd11760c28a170fbe27d21dfc051136e00dc263405180a20c544e481850fba2732028c0510666258c0c282f78fba259a033d27b0d5d01460c2806700a225443ee895280a30bdc032833300d2019c166806b062a113426e81dd001a030c0098039047e2f7c1fe8051090e164c1df845d221612348824593806600dc7358f3304ba3cfa243c6f108660bac0c284bf08aa285c50687990ec20dec91587ae85ef019c17b81dd05d6061425f84bd142e25444fa876106f617bc2f589db2a32279a17bc5bf016a0bda22ec0370532097485543bf80663afc14c8edc85ef0194199806900ce0b34389843300d60c5422684dd001a030c1758185006a00cc01b80391eda39ac7998f03077e3cfc248845d04ba0bd417b888d264e254a033c713086601940358315089a1374006833301860bac0c28035006600dc01c8487016a353c7b68e6b1e663c0c6a583bf08ba0bd417982f71eaa3d3403385bf092222343f4919d0f5e090c1c189a680cf07749d1806700d20d6a243c4bf097a27d40c28a170e26077405a927b090e28342df85ef0bd6276c4f383e70b2e48c2243c06500d60c5422684dd03ba003419980c30066004c01c8bdf07fa014422b8e6f090e39a21dfc03300723db422d8e6a83bb10140ee4315880a0c540eec18503b90c5638d83150be2466a18ac3151f2d0bae4bc81850fba25ea148d2950a5106161758185052225cc3f18978830b0efc3b7818529d61d1c2b542eb85d606141df806700d21d9c3db86bf0b264d341ad4593830a1d9c3db86fb00ca0ccc03482cd076115ae5c887b6830b0e340c243498ec64cb20c2c38f06d60efc1b0806700ca01a40358349030a24644b7815d12e106161df836106920a4418a88930ad606140ad899a830b06142c9815d13c5164e2c9879f077e0a44199864b02ba25744a689af0dd607548d288370f92236c38d89e70fc632722c9c333048609044a3456b877e0d241b0892902be24822b2c7750b81122e1998065006e01a412b82b903aa0b3485243bf880a0a444fd87e3143901460288f6d1ede121c7b54291830a0efc496833312be1014034806700ca01ac50480331406224c4d8920b0b6e0a4437d83c3059a253c4e384dd0572024c25f8ebe877f0614199806700ca01a403583bf122e1ac4245889312b5122e19989630d3e10144b485ad12ba00cc2cc920b0b6e1bec77c8093128d0efe202848b11260efc50e8767299a55c434f934706d625f48588956891724dc34f8767299a55c49a3836b123642c448a43bf877e1bec90543bf80d201ac0c286b10666019416683bf136e252c2db869f0572122a1dfc5ad06c20efc4a4815d12990efe1b080350072024c90585b70a460a44ab886bf0f9e16fc1df81d52345156634f86971419122e01a80331d8a3efc0c39110880b10143eb848b23722542272c37303aa1fbc952448b830a13942458a0289cb224c4db448b926e0d2426b848b13ce05744bc84ab1345122e4498349047e1c443cd81d50dd20de48d28437106e122c8e0839d118d135e1998962899b00cc01b82490706500a255c035006e1dbc1c091b689370e2c1c08948893300dc01c86f50ce9122e0198037135e266c1c28eaa881b1e4c3c8918c879b00d401c84ef0ada149a199c3cd080a0cca1f4c4f10b52162a1e6c3cd066616dc1f495570fae) (ReplayFast.packedGroup 6 0x10d214ed315053a4c5a495d3dd269124a61a58118860b063c182492780e654ca374c6e9146523ce4798a62924b41d40b28fdc92430734105491f822e063495c491da0f6116c750491b80ee138a48cc5b1241a1b14a7d491782da059c7cf491581c601e247fc8ff151a056c61848ff82b223360af8ac690f321e44668cc90bae336a47bc8f71dee05c474248f782da05d47f748f5808e012419e48f3955a293c1cd935125564a92478c049045a01e2474c7ef076d134ea668a8c89a3134c268807891b71b1435f8045009612e2466c5dd19750d3ea00834f04b60984761434f869e3aca462c5d50bb22aaa45dc62b0c52460a456d4cd038122a626184bd1569227656b8a9f097e2aba43ac39f10e9225e13088958cb202c2444c07100ee0b32443c013269e30fa009c0131822130460548839612056c516487f8e4a442a33dc3e70cf521d643a8bf490f317442e585c7198121d61cb8c4290db0e8c1d28b4490d70e6c1d28bd490d32d8c1d18b50909f502c0f782c505590aae1f3914c826b04d4155484d97920b445ca476397320b445e645818b0210dc0ad8a84892b0e945a340b181622ce43eb8b34870f0b6c0f440b181622bcc336884d16420e1c59385eb092a2caa1c3c84d092a2cac2f88386892b1f8c59a40b1909e02c424a8b00816302c43b18b0a81631e1c3e4871b0d921afc93d8b33166a4cdc42687a30d4e1a6c58c8af3073602c492e831522a61ca4880484d909a4e8c580484da54e2bcc5ef8b33092b1d8c5858b350fc64a443ee8b2b06d6533459b43879632213457980b50e2610e42ed8387116a22444348494870f0e1c58c484d963221341c3d52d070e28e2426c84d1166228c3ba84e70bb6046c29e886987ce213e93d8b32909b4cdc58047638f7e00d459b87dd166919763aa85210acb0f2400043878b36166459b8893162900d69278361070e00d45dc84618fc62f1201ac385238a00d21c4c7e317e900d61c4886906c20e1443a803519c62b441bc884f19d500d601a83611a120d841c294cd10d900d6230887506c20e14a668a4905a20d2c01a8cff10d62b6a01ac34b0ec6192c16887e319162bb42b283790cba334401a86930d2e21346878887268646fc65b446186c211849a08bfc88c321d4471858f06c20e14375924f26822fd45248bdd150610dc60380930d3e130c453888908c121d61b08875249e2cc243ac3610fc62d02436c7e319e9213e34f88a7119a213c01a90b116ed21ae34f865c90d30e14228486580ea492242fc7e117891ae635c852490b30c1ca34484b846a08c4143484781f25622422c83706260b6c103429d853a51a2175c58f0b2231b422682eb0b46132241cc64d07ce23c241bc2d7062503d611180f48aeb1e942ba4833873a220a417c3b1045e0c4a416c38d14d5209e1139494904b0ae40ec48238ece149a410c6872395207688984b2878f045401181e6805f1dc41e3402b805600bc018802d1f5e39cc23a8fac903303ac26e481381d20b32408c3e70bc23dd2407c2d12621123e3be83e70e16174c21c84e72406123a264c5910c4e3362006c00d0991203600688448d1f00343474807801a4e12089c00d02250fde00683f689fb003427e4805801a51ea172c00d05c9135600684d49003003444a4255801a0952332c00d0cc91ffe00691f68ffb00349f247f5801a45d23f9c00d22bd1fc600693648fdf003495f47e9801a23a23f2c00d130d1f36006928c8f5f003446244ff801a13fa3cdc00d233110f6006843c8ee3003491c475f801a4882377c00d23ad00a6006802880f3003403c46e9946228ec30e8a348dcf1e8ca7646df8e9e1d143a5873d2a511ab638e871504111aae99b95668d33038caa046578cae4fe234ac3a1261d0a460aa829089cb0904272467b8ba648c2339c5e7231d19c63a991e88aeb1dac2ba465d8ec654ea17ec6eb05f916be36b85ae80d312fc03441d98482076225dc4bb0ffd196e3df89948c4f165440742e18caa0b8230ec70b189918661ca93f48067111c0194131854a04c2053c787014d17ee16b956489f313e468044fb85c613ea2e4c76f24590fbe3b783ee8b831dbc9f943138ede0c4a18cc76f063116be3638bd08b571dfc93845a78f322cb22d2c763255d164e0188d8087971b8c1e54559848a49ca26bc00d085a08dc94644cda9760ce2256c37f06f629ba255c4e70a7a4c7c44888a482070d1c19f810326d9126e3e989f8893347ac066448b831e3c62243c7e11449117635f86c50965066e0cd81ad1ff1101639c873d0ac10ff6752908708ae41f21e8d03f091241120e1c04b008a42247968489210504360e1810c879b12b425286da862f1dbc18b43bf82ca46821a4c54525ed0cce0a494bb27120494095855727b90c5672384ad07a10a7616b829c853f02d4383849509261aec394829e85ef003454842ed8afe05d422c8a9c85d71644a7d8ac6853b1e343964291a48615ea09fc6df0dc22fea06dc40f0062036c09f87f084cf1864235852283bb21cc052827f29a906ee038806f0d5d06163ba870507ce1a6c0b0c67b2546123a046c33d26660d02035c40f082e4592034c4330e0a123a032c0dd0fed014614c829721a100de7a08f39052a3d9201ac2d106960d22019c251017a0232009c4c3097e307a008c6fb050e0a340e381ea801f003402392a0801b)) (q (ReplayFast.packedGroup 6 0x5b477646a3a3aa2642175c4c905d516760c6904c8b232d6450a86a286030c0448142eb8b2216741754b77a6aa16bc91b4ae18e361e8c1ff88ef017e1b14010957f182a2b825acc191031a40ea5a8d07103463fe25a2c43b220d2cd659a8a4a9673452c0d48f5a966f05a40b581671dad24868e58921062d2cd62cd85a30d3631ba599c16502ce39da598c8fb07ba223a596cfd902da3b6a0cfc19f144528265048b2b82ca059c73f4a099d4205b45044b278d821b4423c49598d821b442404387870e477a21ec50d275d00be21e8959005d0e1e1c38310964316442ce8ac68c4f0a6c85b44c98c4e13242d1859b18d91d7e3a8874f0ebd2aae80081a5212d03ee07d953487f700fc1fd410d9f7a4284872810d216d1ab60e286ac941b0634506496782ca059c741495f82962aaa0fcc96712be07e258dc07727712c660b281671d0d2c56ac88d1b02ce059468b4b0b96160332589c6f723692c2e1818a5c9603444c11d4af9846e245257ac1731d492bce74981791f2529965328ad906e22a32570c71b27c230aa569cffd034641d2564cdab02ee366a028c051006d211e00f81ea851f1b04369828e8d473ea43519051108e419a137c26f04fe1b6a55fcaf919522be425f8c7495671b04369828c825351a407d955302512aae3d1812725ee1e1c9ee405b80b60292551c1651fa10bb684b8ea921160bb484a4aa18d8a4bf2548c6bf2a0d05ee0bd8a91154239c40c58fa482f72a8c0bf817b03063a0a551d3eb02fa060473d4aa183122c6c7524a919d362c6c7ce4a878d3e1a6c63f4a7d82ca3fc250ad079142a400244ec89d1152130454c4a5594aa299e7d4816d1d51107e20f840094c705b47504a5d82a214d223fc6fd08fd29560b28ff102fa06047434687a7221a1c0e687548113007c044942091631c7445849af935e3cfa529d01f222a0c9485d4a519ea20684815496d8d8a5282281c50305d20f7a469c96d03523d32017c02f00510d7652588d322a60d748a34a4faa1e4942179d131215e0bcc7f4413b8276527a525c69b0d3e340a469c8af185e30942478c388083010c020803d1e6d1a862169252865f0cbc3aa86d311a501ae350806b22ee101c8b543fb80860fea524c191240d291e2fe94b929f5244e5d284c11225260621686b10d0a01cc512419f93023e140cf8199207529160c68193209d0ffe258841f07fd28eead59597016128e600082871a42379c6fd88971b6d288e7978a232001289620f91f8944706b483c48d38562234a035c40900d5287650e911b20660c8c8664a1d943a409418f900c943b0c8419290c0942f0c8419290c4942b0c84192905285671cfc15949ff8d8e53f2351c6a713fe1a8c8334a118f0e02323afc1050ebd0ba632982e894072224493857a932b00fc50143ff8e3612d4258844307fd036606c8994819f033c4ca4a0d8326406a067c0dd019d28267d08511210d281e10e82252149280e020803d1e1527fe10e822520a127ee024822900f127e64fa900305ea407a4fac2f105e6401245dc1a70342405a30bc617117527b63ee87e316f5279e912882a89371f6c24d49e3a38e1f2c3e486bf0629276e13c94b0922b011448a49cd809201e24e4ce7f0e463a1a4e3cea10e463aa24ddc9bb031e063477d49bb9f0e068477e49b7872e2d62334c5290d7219a403c49b18e4640724d7c1a1203126ae11782350621269e76287231d7d066e793819b20e1268e0ca81991e85266e7d087231f51266602280df00f1265679d8ebb1e7d264e34d8cee93234164391905e931f3efc3918fba931308bc11a8316930f3c7c7fa81af20b92356216857a855f1f743eb8a2481e73e847c781951e0502ee05d80f284a3094446a82ae819f033c7934985881245f24c1c04b083601e21fdc03d1e25097612e8894878b23ec1fd83c50a5126060ce8195209d202e14a82991dfd036e40580da92ff1ca4778482b8fae20aa4bec7291fd125ee3c382d7067d152620f8549029615ea4bcc3ad0626405413b801f2a2520be1ab882e92ef1e9436a86c30f4216f428692f292eb171c65349738f461e942ff49718d821b4423e496f82e63a8a10bc21712de088c10a90c892df085c859821921d1085e10b8225044242e24b6d0e7225e1c9c89d496985ce19c24b3c1f902fe52ba4b1c7890ac1009e8cb92fb11f6009c9bf495f82de05cc73841f9a56a07e2109c213034e06440d18f088427084c0c7818d1e210c1617f8305031a064c78d42ff860a0bfa4aeceb902da3ed24adcf8b02da3a324a6c3d715d9134e16c809505b2253454a8607071a134a4a6c2d9129a1f4454b495987aa00a2153c1f50bc20f9c153494d85ae0b64538894905b60b744a68a4712b22a3493d80b3115e083c0968a8903ea046c805495985b21f84549456b8e8e1cfc1c6856a92af1f5c54b49538fc62b024a8c7e314f5253e52b87e314a1252616b8949129e0e7c1cb8a82929f0b5c4a4894b129b1d1c8e3494b87360e5c522494985ae0b643a38a7107420e8c52391c7152d251e27391352a592506074956e927b17c493149378ede19443c592e285ef054c07782f68d770914301c64f0dee1b6a222c4f10b621112153c0b50e26497c9b888550d76550a138ce470c060a9c3e441e784e2071c0f349338e7e1d4c290492f8da21b24259492d803a02fa21ac04b0842) (q (ReplayFast.packedGroup 6 0x23ce22c84551d3d22fe62e8c6918e6187464341959d220654735488f84164cdc104427184e2406237bd27b085a48545eb46698e461ca487c451388aa11643918ee689d31bdc42342a787420a9a009c9bb0a2618b431986350be2004c274937d15e913a698a8212846710b4357823309d1144e4dd85f10cd218b43198635002601ec9be89af0a26223a458d27b266e22c2334c9bb0c5a18cc31a85f10cd2004a342c8f3151519a623d83c9000223ec212851307ba2cc44af86850cd222fa590c43f25d92c0e37e82730db528565998e968e4f1a8c50a81650e4d2bd628a847a950b05ac0ff475f808a4f6c041875e88ff1bf423f850d08f927260b6817102de3b5a4ddc013200e224c93d950d25ee449493c9125052226ea4e3c49f042526ee3ee8a4b137526be5f68c34922b2cb40b781731391036635f8b02819f0364067443d8d9a1afc07780e7087a4bca0cdc19b031e063478a4627922a189c78a4915834e0684819424b849626ba1e9c7e318810f163ee87e317e5092e392817b8342411a009c01302f618b412583c507a6499c2de950d238a4bdc4c0927b117f2b744dd43d3878a092c0bd862d0a1e17f448c927b224a0f4c97b8787117d0f4e4dd87dd27ad0f16125817b0c5a098c288801303f253a4052801d2776084a125c3c502f7004c3d18567244630740bd85eb0be218d42bc857704960ed448a8047297e4c5497b87e50046040403d933d24261e1c93d888527320ecc8e183d3123f1f745538ab7097e0d7248ac3b3122a084a306c60d11ab2a9c25f8ab68c1b180c25f860c8c072a140af8a9c849705ec2bb85790c6a17c42f58c1d0026488c57a820712fe271c62b87dd097e056c6394207a9061f9482d417b983a004c91187a304c6081ca7d88dd05221b1436693c5179a05ec48f815111a9081e0099223179a004c91182910cd62c6c1318c1d0f4625fca7480a50156008400f824b010e1564a8685fd040e1c6c2598603182a2604a304af580260ed2523d04303423de24e3c97f166e3a840c5906a93633e64394899b97162dea4bfcb3715ea41ba4b3d34d0d92170245fc1fd12bd228639489b0802722842bb86350be2004c98a88bf02a2306c109491f92ce1c8c4d389c702ea4252450c01302a215ec92188a1144a235413193150a22145445f8c1d0f462ff45e587470e861f144bf926716ee266c5ec89bb15ba247c4b349bb96b241e40d19000923f23fc0ac891e934f059c0b58ef89337084c252827d0dfe0e4c18683d292ff291c109496792ce059c0b58eec92cf421c0ba89c6917f004c60e88bf0c6a259c2168bd692cf4c5452448bf8026307458d8bdd117d25464d3872512fd22fe28b8b1b02a21e8c58582910f0e0edc183835a8cd7132459042718e4a411a08fd3371421004e3d1811f0c5a098c138801312321ecc2fe871b0cd612943a19508911f257c109484f938e05b44cd4013823e18b4131866b04e20eac2c78c1d17fa16f42fb80c512124cdc15292f7074e004c44e8a1d12a1004e0098a088cd7047c316827107562c6c1d38213297e4bdc01181010f0e1aac19f459180c6017c2bd43c58c5a490c60f4271823e18b42878b1b04c630741488271149249ec892411f878a01ec1d5811f0be216443b38bd92416257c35f821323de00843e4874516a9164608f85770af217c403d83c50cd6306c2c8466b808e4bdca5d87e5242617041c94591878a0eac109411f878a0eac03d8c1d16362ff408f89190ece2f642fe895f0f6a4cfc38d86c70df6280c8e383a70ed21e0c11d884f22261174098866915ba1642334c1ff17161c8c52a41f7a66e1c740fb411f84c60f141d586690bee291c5e683c513764bdc3c3811e8cd30f143358bfd04c60eac03d87a30bfa19a438d8b21094a122ca8692f6894b1294aba466b84fa280c37f8909238e0e9c1c98747047619ac18b4669899207fa1e2c8bf0ece2f643da86bf188a0f141318b1b17221d146158668878b01ec60e85f10aee0f144af888f0d0a2efc351816b15ba06344b3872920392e4645f876717221ed2622cc1f084a30d611d87c8917f01ec60e88bf0e721d1435c8c1f12be2f5c524ca490d4530ae0ab83b6983f18d49d44c1d885218cc5fbc8650af52f5e93d898d076d2f2e3e49509131f1b34a7d48bf979617c431a86330aee471c45f497d931e1c944be48bfa4f60edc4c686a30322063c52488bf17a22fda524ca490e4a2d625e5c26317de2f2ca7d8291089602945d38bcd8fba1f8c56c4bcb84c62fbc3e4927b0d9a44941758bbe922b08d448a4bbf979a2f2a5ddcbaf177e2eea5c5cbd71715306e48a82c51c8d2ff613d905a97ef1a8c0c78bd4979b1ca45e64bef8852138a5eec6510c9e4c9425d4271a97e052c4af94df085a12ea08fc2710bfa1f2410986cd0296047a5ebc16b16f52f5679f87251ef52f463948f3c979b1c8c8884bcba2121c948c44bbf831e06343948f1497771ca40cd4baf975e063c0c68f0c975f3c7c0d08ff4974f3e645d78729174d2ebe3948a08974f05ac5c5c1711f4126ee24581711375259e0c690468e4f263c393897c83ff259c0ff4b7b9fca0594843491f82b6130c607448b923e122c95c4a158d4628540b287251fd1189e0d18f6080a32274009c159002500de02880370c4e43fa25dd41f09761c946f84a159f76059482c49919fca) (ReplayFast.packedGroup 6 0x27f2282d20910fe462a26fc4df177d13ae38f9517103d137e4be818712a113763b593e288df11bc8c38ef708ae45ba1fec3fd118a2ab42ef8aba87fb2b1456885d315710bb623d83fd150e0bb223cd37d293a53a46f4843b0e610ffe32986510da21b2461043fd87fe0ff222ccecb08b2116c891446f88de3b9422a8eee88df116422d916888db1afc36382ac884b502c481833e87ff23cc48e435d86ba0ffc0bb81691f490ffe0b7835d86ba3e740b58fd486bb05c40b2906e86172c9c58586c30daa11e217fd1bd204648da16dc16902d63872125cde5041e0b6c1894233913a2afc34f89a6840f401c26c41ff83fe2a140ba81711ce1078e223809883970e1c0f741b39e0a05b4736417b803e072c35b4129a37a408c91441218242064c2ce41219ffa069484940f382b2056c61c401381e6004c93140f3802603cc094817b024206769be8212824304a407985110a2a0484009815121d606742bb82ff040d06760a88b3c82f74e8c07d412982f603cc28885050a2a004c0908151025206740d98aaa833b05ec07985110a2e14540098bdf02420774579819d254e280a0cecba3286e24520bdc0f30a2a1444875847b024214140098bdf03ba05440948af305220eac8cd94cd0d7e1b3496d84df02f606543918a46832b3e0c0d3915c82f706543ee817b0a2622fa0cacb3515b904860ca801317be08cc090824b26fa06740794121849603cc98a85110a2e14540098bdf02a243ac59e92a70aee0bfc07380a526be007c00e830b162604541ab86a7014e078c09042ff97da466a125c0f30a2214540098195036703648cd4195802603cc2888bdf049643ac0ca81b3033b4c540ce424b80264a9c07993150a222f7c12581b30c8a098c062819c8497004c07985170a2a2f7c125926d0331092e00992a725f203cc98a824a836710b489281bb0a6d066621691b50d4d06562149386821b1f94a0440f380260664079801317be04340ca81b308e24a9ca4e823305fd06ce0ca80f300262f7c0d98a5508da0ffa0eec42d242906ce079810d0366065448f80e9290602ac2bc85770fc9065607981b301d2004c5ef819503ba109490741dd802606cc0868af30609065607981b301d2043400987a306ba483c38d81950e8607721aec01317be2bcc2758645224a0bfa0eec1dd0c890656907874317be2a2c95381948367043407981b306ba004c5dd846da4c64df20d9c0f30026183426e920f08da1374009920f0e861c6c306842901e604342378bdf0f464f6c0d944dd8c1a10a400980f3021a11bc5ef937d09ba08cc0ce460d802603cc0868bdf0f461914892807b27b60672212c42508db11b411d44259602526a1aec47114a906ce47380a482af29f484a410d821a0eb41d580130f961d1c8ef8bdf24c6466c36686bf254e43ac3a29211281a03cca4e81550ace0a4431d858502ae08cc23c8425220e06cc3f2860d0fba0d72306c7230c1a1ba434287dd156e2b0c30e8ae68c1b1c8c59c81770cdd06ce4c8805982b201620abc1550aee081a086c013021a2f7c95391c321d6055a086c01317be043411990eb254e055e4d180f2821b004c5ef92a702ae43ac079949d01ce0554052829126be021c31d82572aae06bc26f8ae10d2610b435088f10c4e1ca40d9860d02192b860798013254e43ac4d1d49d0495257e620836f176d19be3918b3902de3fc2237c26301d619120cfc97d02e22efa079c0130f4603cc0cf92f727761e1c08087cf0d92257c36493990a1e03620d7c3832421067e079819f00264a9c5ef82330f46224c93c85b504c60a4448a80c5017e483c38d843b00421d0c4778c1508de12ba0cfc01317be03cc119889324f2067c3ee8a4b1489067e079801321d64ebc8cd40f3802603cc0ccd3a325ed03ce009926301e506561318ae082af1c6c87583ff01c202fc0108447184103ce0ab866f0332247c275801315e62f7c2868577242a067c39181af01e606540bc8af4923f004c57992a717be4494501850d0a1e4d1c5d189158fba292c0cf41998cde055c275801315e64a9c3228a032aae19140cc8bcc8cdf055c0aa80ed02c6004c0ab919b0d9a1f2c3a28585075a0eac35f8bdf254e4e8c8e48739281a484427585670d72485448a89910f9a08bc337891e93231f7449f4915922a1c8c50e89911656268a29bc4dd0c89055e29b86f70a6e055c52a8a4895eb2f7c8cd86bf25b62b740cf419d833a1c940cf41578a6e004c95387cb076e1ce43a281570d7215ec322925d042514de0098bdf083e4a9c87592f9052218ec2bb8af523862f7c3538bd90d5e08b434992a70f964e8c8cd87450d9a161429b87dd15862b9c567861d156d14de0d98a1d13462cac01b9173230e410c29b8b529657168c2cc8bea83671ca45958f41221e06cc87f4b2b98ae12fc3ee88be95eb4a9c97c897d12a22efc0c387cb23361ce43a286bf0d9a1ed42c2931d0c1a189a275c42909d52bce9538e46955719142bb84ea948b29145554a8b88522fda0bdc17b1ef5092e545824b17a92956214863917ed268e3ee8bda835f3c9c84481af1ff1261e7cc872514a906764c389a327a2406a0cccea7033a4f640cc8af2833b2bd40ce819902fa3bea57ace63030e3a22545c7230e52482480e81af1e890bfe17f819b0e462912531c723163126ee0b381651cf126be5958a631f41)))) (q (q (ReplayFast.packedGroup 6 0x2bb22a0c7df02b2314229bca93129a29fa017c09f005d140e7ee816d1dc102de05b8aee89bf16842ca8ce887db310c5dc8bf519f60fb45be44dda4f6047c50d833c898733fc61f83d717e113062ca859f18e1066e1cf819a8533130414c42158446086c10a909a8533130c14a82991cc9130e29b8e66898305b425ac80b1f660a5c780449b8002116c22a8d2c88ff0394270445f9f024132220cad3031a064481b443b8002104c2038e4487db0d2c30c43c1808a011c58342ed8b8e173c651427185aa0b4c5c6422da34e20ca0cdc3a516bd0666629839b170d04864fb8a210faa2862028c0510e861b243e4822c80a309c43b387a100a206642a191e7161604841f682b2833309c40cd81990242224c3b384ef0ade1ed41e086bf0d8a1a842a384ae824309c4028889317fa066c91283ab0332163c288812105da2824531884e85db1f5c3f18ada8337066c17685430a8a09c402883ab0f42278c10942ed8336150c29f82710f4201441768767019a14a41f6c7670ae215bc2a085430a8a14fc3d083a7071a0e145ec87b51126140c2a886bf11ea0b8419e868b0fde5052176c19b04e216c430042338fc631f20eed4a70f69066e1f682710ece15c42b7819900a20e9c1d5838d11262fe45ec912917fa15440ee86a10a2a51a408a878905da007411991ef033507760ff81dc87db44a40cc82710b7614442d88051074e04840ee8bfd0756163c50487d707d907762e1889d225e1e448c541218a1a1d9c277856f03ba04842a842a3a3ea0a8a1fac3f5005110b621d847e8187110406143ed87da23cc2608c5e84e30144138882b0f461e144f1427180a20eac1388545042509c6894882a8333014421493b71126014421489e7281d02360d48f2280a309c40288199097602342dd87d709b248940e8427180a21d0c36487c9105508b63eb81d083330234028850d0e761b04328819880a3023428684ef0a1e09c4028868925d206ec99f878924f608b21f6c4c311e50c2e45d88e684e3023428684ef0a1e014437b83b710564e848e181218f120482116c82b02431e843d9838f071a1d54a0289030ce9032643b83ec80d710ec8fa405180a215c4ab184ef011a143c028806b17de136407289e70f4203242a585450a924f743aa867106620eda064cbaf0e4a09c40c6822c80d702342dd806b0a9615143e5882a80d7014404685bb0426279c3064051885a0234288897d024215242a2854b0a1a15c4277850f061625444b686890192038448e83a909624f743aa83390ec2085c020806b00a203e40b6813b11a50486090896d0342068c34480e117a2189a185c30b085b050c4b6430b811a254428885bb12fa05b45e6422582ca422a10fc21f044a085c18d909c84e329142408a22845b09c40c78725045909c65d78481141908b652284811e390486450827081b323946d881ab1b41023604686510c9e036435384ba81b30234401842913ce00041e493b312b21362046c08d085a03640aa8121105649ec0dd81c082432f6497486b081b3023406c830b045a20ac5e68785024226c2116c4ef085a2f6444987670f6a1ac435386bf045a1e243488121024614a2185c99117b220ac9128bdf037645c206cc08d08be15042a184ef085a036409089b106162f345ec94cf0d09048628b812101990c2e2168ba7179a2f641c287670f6a19bc35886a70d7e08b444d40d98616036222fc5450902084a185c5170a2a0c2c3a0878909361bd435340d98a7e13744bb8981103d023604681430ade25b407593b30d0a279a046c08d0a9215142a5857109de15bc06c845f09be558c4c3445f853a145c090c6a10f4620aa06ccbcd11261d9c4ba86a117f20f044b48504811b048406c83a90d124ba4070808d179a20ac26f87a30f0a0332046cbbf0ece1ed435f86c5115602342828bf923c212d4305408d8ece1ed435f8893070a1e84277856f0a861504066866f0d160232090c0d90ae2558a06cc96d08be269c37489a30242145433580d923c220aa4d3c4ef17b2224c3b389750246151c350852888bf120422f848a8903127c306445f88be150c4d18515019a1b543d2848105d5268e4c38bcc88bf15bc449845f042525de5a2897692eb224c3b384d912ea2fba4bbd33f12ee1a9a4c8c6a7267e4e9c4bbc22d246525d63da80e5135125b63518a49032615142824805900a0d024b4c969155e176c56349698b8e173c556449b8a2a2c2c3c48198819b126c06641038ea6040a24dc73f0935092e975824a923f06d4542491d8c7625da48ac79d298d1d8616f896881a30d4c068467f8efa19fa110c221140d1c2e0a68b3c8d5b089c35644f9888613e20b0c70b02c103d606e80f485f71d8417d43f78f120fda479ccaf097e31f2478d037034a456a473cf3d03463c32472c193032238b2462cd7302ca36b245fc7e118a921fe1d2839f10d11746a7285d112e9207e29f91b10c011cc6365868a8dd317cc47284d88d431e844018b0a8d0b224c1c780aa89031b0c36a848087831d9c5ec87b50a520f0435f8123095d19be3d0876717b21da428185288c8b28b41eb8a2a8c1b03948b845cd8da21b2425a45c58dfa25b424045c38c1a170c55c85c51559170e2e185cd15a1183656d8aaf0bb22b1a2cec321063e403a29bc2971d69144e3a187411606473a24dc74d0ea22c2a243c49b090e) (ReplayFast.packedGroup 6 0x2c2c5ec8f991336186c3949343098222541de8156961718042ff87a10f622c2c1094b31876a2c861c7899692e7470c1ee86a689d343741438617017e13a4477426f84fe03a44b993c5164209ba3abc1270256008c08087568d6f091435b4b198ee200a499d873f02092a16978848702310886542822092c318644b441f392c207ca589c5bd09920dbc375496387f2258a03fc07f0d1e171a066c54301992c2e2aa892f066517160f585c4960b24a408c8b03872e2e72197c51d23d60cbc1a34b018cd2451c39290f095fb224c3b3934726bd2bde9a286fb0d06535257acc890fa2322a09ec13d027205047f6413da12204f47d44af391260e4a577c7670f424c1c360868f06b608d41da4011a38a0042570cfc302da3b2256ed0e90f1e438a56dcfc70f1e3f32402c78d10092b4e7e781712279298e3f187d71886057466d4a538c3222549a98faa890f298c529902d0646432a090c48702412afe9f6944a87bb0f743b5852689bf057467543ed8fc60fb21a1c4df19fa166c66b416582ca0d0a261c4c3112b1f64675815d18a5118623084c28c5718ac31481671dd5145e3d085170a22200c44a446188c21f641a58c0687db1f5c1f64a679632299a555c7911fd92a8e4498a4695171e849a28a5d81d22972091c56102461482542c17302de39e2532c16f02e63a1a531ca5306420c7c8044a5d812e4f1250bd25b2279246e0ba8ec88a5313bc29448958a8629720c3ced1030e3f3a2ceca170b3a409a411cf8b1f620c947e1434fa29642a48a1834f112919be0a79560887f1b4421f43af904619bc48d410d821a0eba511ca231d291fc62ae804b0fe11bae3758ed692ff4f040ba81711cf11d064bf8b3702ee1d0220cd07502ce3b82209c1711f3d102620a840922f10de61bc8419230a104c8b3416582ca059c7404a2382ca059c73a45bb944629921bcc41515090dbe1bc836f0b7511f6531906c81875344061847c950b103c20b916c8833104420c916a94fb3b540b68fd294cb2a8c8354a6382ce3b5252aced302ce41aa525cfd102da3b4a524c1731d4105ee0e2817a944705a40b78fa085e72d945b48b8116fe12f434b82f29227244c5d2491b90462eb2260c4c11235286e7eb816d1db1244e3038913265114d628e8534812f03a404b93d48dd705b47ea44658a4a119429341cd8f0e0cf41a081cd0d5514d60a685348a9b15347db4269a9aa099a0eac1d50dd609a2504c16d1fd511863ec8460883f107c51146938d26286a2ddc3770b75279e3038997006a1f8c629454b8a960df41bb8b4686f30dbc4f38b9e86df0de41b7837d162112b650484ad06fa2bf242fc3db0a4d177e78281651e55176642f8bc68bab177c2ec85d5192d177e65185df1979291e05488fd015528fe767816b147d2916522816b02ca3f22522d06502e23e6a51fc1751d31288e93e8402943749e45014a0d8fae3222504cbc706f22d0a503c7190561280e52593ce93fb2e243eb8b8493cf0dbc1b98afa93771d14293429b85364c7a4dbc28b072526c63ee8c2c90c3169c430422d86de08b24d4c7d71969269e3ee8cb693471f74675482386fa0ddc5cb43df91260f7c411499189ce1dd42e983e7160a251c45a926f0f1e23823facbff0fea0fba4c3c6ad062d2606a908ad692ef4ef41a349758d3e229a0b0c3e702c125463c78791223919763a1865c926f1e94278893691e726ec47940cda84a0332463d38f1b3508b61ce822d118d05e66d78d7502f234ca48bc9171d3a059473e48f39f3605b474c46a38d46059c4a844b98ea623ca08ec6c9023a12e24b8d1af017125b61c2899692d74ce44cb49699f9e05b4768495fa60e265a110cec702da3f0210fc221043e429c10d90e8877b264c1de494d9232265a48ec97d02da254248dccd70b3231e2481d23707251e2614c8ebc8def335c5bc8cfd0b3600da21fc7a50d8a1b3421f93c484471bdc3c49076843f088c10f48f580020f244b848f38fea48da3ffc7ff0b15239ea82923e8cbb1cec3a8874f0cb9202e4058b5091cb234c7b281a1206d234e0d381a31e3122ee92692848acb1bf49d6856508f92286980907303463fea309c613206a06847b146138346069c78b460f8c1e184a43bc87710ea068c78d46bb8f422a845489345244e23ba30bc6bb048a5072307c6170c1d184e30b908f0c2642120e3c1c729ed207e40f8f208ec71d8c8398763034e3ca243bc1a710e91bde3c486f690eb3d9c0d0903890d741340d188f090d30e84435486583224862427c6e12641183e312860f211120ce0d281ab1fed207e0d39060901706440c690328f1306440c690388ec706440c78f6284e309c43b1476194ca257c532837706fa2e6a3a0c1751d35077e1a881df106d1c3e43a8c4307462f3a1a2c0eb10e6408c1a246f783463ffa37ac7410e9a0d02374c7450a411a8654a8a6d06da28fa33ac70f152518663878b0f06f22e72306c60d0c3119c657784ad148119be1b78c248c8b25ac5d08377178d187e9788a6b15d60dc4549461b80e2533a30cd30b023118361d181188337081419e419983360662305c76f25c5173e4db88688b8f2194a9c891b06b5170e1aa835300f116ee1bf8af686eb0dd4322437b86ea0dec52f4571ab4a2d0a05bc0b7152915be1cf83a516c1152e52c953d16c1152681e861f0c46186c84245478fb2)) (q (ReplayFast.packedGroup 6 0x1ab44b98a2314ce49e414a872521022de2072c09f0f4600ac006802f007e0ea458a8a1503fe245c05d87b1066603944d788930b8d0396a9c89170e520464072819502ca18941cb8c3e832b2c6ca9240e5a44a19b4067c0c5042502ee05d83c50fba0e5c1e940bb82320e5c39b8c50813f00ac006802f007e0ea458a81ff122e18042ff89970f421ec4199807f06aa027c05d80e5042502ee50a80bb135e1ca40cc409f932e1e8458a8333138e245c03f84fb132e1e8450a81ff135e1ca40cc8033013e05943c7862514ce27dc21392ba813f289429f850d09d60b8427c8045005101fe30687e30e1d00fe006802f005607e4a9880ef2a724d743c6803f24f61f240dd86bf1522247430c8b2d0f1e29f421e9307162500fe02e81f901c203bc9748601132e00448e2861b123a027c4b0400d805e00aca349127004a008c00b801d09ea03f400683a9007e01bca9c935d0f1a0a641a38601132e1e8444987670a2e478c03f80ba807f00bc00683a9224e03f427a8023029e51a401f829906b601dc06788930ece171c0fe857b1016065445040cf805e51a4893802301fa003401f829924f6476c1d4801d019e0e4a14cc35326ba1e34105c6ab068d03d68ed80cfa4ea02fc109403f805e00341d4912709ea007400b802528d200ac2ff89970f42224c3b3851700fe00fc3378435161900fe2ff86010d46084c25485610f1a130a006c02f224e03f400b814f28d20ed4974924306b64d743c68347001a00fc3d08535244500fe8938023029e0d6c07e9469068e1aac4cb402f805600bc01f807100de01b406783b107261e8410583b701de038415f88b124f606ec48e88930ece03d4a86811f09f61e1c21292250a8a133490f899b0422257414c8b4b05e62de2108c7910f2605b477a40f5a4f60afc10682110bf24ea498680f484230e4c3b3811924f608343d085fd0f0a13bc17486e70602487c1ef94db143a244c4438929072e2b82105c02f005600fc06783b107261e8402e86010bfe0edc07780e1041606ec30d938d0e2e48cc1fc86f30eca502c27584b30886111c277868f0d0e0d62105c09f15c21e447ef816d1dc5027e48e809f0332183401982b109d6093427d83f4819f00fc036806f00e200bca348115004613d407e83b107261d9c06791d3111e0edc07780e103fa047c9d480f502af0c2c394862681eb04641088a1c819f00fc036802f07620e4c1b5811509ea0074011802500de51a402e86010bfe145c4b183b701c22014105825900cf0fb4261403f805e00ac0ab80670f460edc974924307c21a240e0812f019e138c1988393057e49ec08f86af123a04644cd8767005a0f54570897f12ba256c3d9803f064a0f7438d846111de0f3414982a901ea2872230cae112b60c9401f895d24f6047c458820d143a0a6407ac0f521910f762fe878509de1b7495d43d5960a1e4c3c891588663138c1108b13238a1ac448e8619043f1e4c53e40cf805e2bcc1d8406782ae00ac30085ff076e4ba492183e10d12019c271821f095213bc4b180cf0ac21abc570878d123a118210fc6270423184c0cac62511fd033e4b185610d5e1e3448e860c80cf224c4cb402f80560284067802f0b7a1324033821103fe25fc070879124f606ec0ca421180ce00ac050802f099216f4a3483b701c22392033c02b014200bc26485bd019e055c0ff897f25d2490c3448067081900be067802b0dfa00bc198807100de0edc07780e107aa49ec0dd9279043e08449d485430f910cc601786fd019e00ac1db92e924861a2415f927b0d5e0cc41ea88170bf24ec4a8443d59f724ebc9c085fc86631a2492192e90dfa1e8c93c82730422087ca5c856511dd09ce23488170bf25424133c7391375087e93d82110f921ce43a2878508ca149c40e85fc84231bf436787c509060a2ca8485190a0e07240fe41cf8ee20f72017c0cf0056055c037806d0fd20454017802309ea03f42fe86e70a3a147c3b585c482af20a41db40cf8056265c050c38f00224ba41dc409f8e3e127448e8198805f1bf42678fb90a365342015c1570f4600ac6f48adb072600bc1d4809f2a721e1c3e486c904261d9c199409f95b600ac032c685072500be0158adb07262bf41db402ba3722aac56d8065075200ac2de84c929d224940d385de80572b6c03283a904e60a0455581570f46028404f802b00f64f6c2ac821306664b843d1807b27b6084c440804724f61f1438d9509019e13ec2aa8331039e00ba067d2eb042605242a2835b04724e9c39385490ded00ae0ab83a91556163c23a847108ce00ac26382110e3a055c3e29509155649ec353949d019e0d4c10985450aaa10bc00742118a261f22067d27b25d6033c39387c52a1214b410981490a8a15541ad83790ec6010410885410f1e04f43fb406595b609cc1408aab02ae1e8c1db92e901ce0afc34483e103824f6c93d88b1023e083403285bd09922392032c12f00be49ec04f84c704ce504c10f8065248a148c0e783d5163101963d193db132a163c23a93d500560de43e295090a5a184c18586270c4a019256dc3b101ee0ed2555c70b15562a8c9354aab8e1651a40ab8aab04e62b6c89380232a06527410941fd8f0a07f43734adb8e160eda555c70b0769266e56d87931555055e0ab8afd132d055e2ff8601076a2cc41c98de915460edc57980ab10e6) (q (ReplayFast.packedGroup 6 0xb407683e100e61d7c34483ab075a4ba4161809f0bee49ec08f820d297a039204fc00d297a265a039c041005a03b434483e107560eb49749243001a0884039894d24f6047c3578169042e09bc8e28a650fc6264a039c02d00820eb41d580ed0d12003403982170b6203d2039c02d00820eac07683e1075a4ba4aab899724f6047c10f80bb0ec20282020c00d008207e403985f7200e027a07ac21f0ec1027e1ae81f30b7605644434073801a0844020c00d005a01040dd406591262fba020c3a70f4a09ec16182c904fa0e3c58a88f3122e265c18a80bb0bea1e1c93d82130eae052c04f402d80e600b407b8041001a401ca3491270046053c015835b01fa082c0328996808301cc016800d008254e407a9007015503d60168041001a2cc42fa91a900e617dc0ce40eb80ea01dc1ad4041825e04f4039800d0bee4df412b87870bea00b41aa8353076a49ec3e48281050a1b3436482070b0603ac10a82690e4e1e1c3e486c924f61e94109876311024e24093878f0a3200941bc936b0806010407a82c102c909a63d2850f29ea084a10ac6a70ed64e2a103c58b2976084a09ecb31025f04bc00640eb8f4a03ac23881f317de127404d826881eb440483c813d042a515a039c02d00e6081ca349127029e008c07e80f525d2082c1ad40f5801a01cc0168207224e03f400e8023123251a493d83b50726082ca9c80f484170d4c3c3820a840f003403985f7005a081c97492432a620ea440b953924f61e1c35787c9123a2a4430c89690582292a103ca15122e081c4d787290583401c48c888701760e6c99b92e4842311444cb41878c8a08442a5412f923249aa050c187227900b61db80a1001a00b4a89935f010e0ec41c985b3296a44b2016c3b70142039c0e0812f07c2003403985f726fa1c2c92188170bea4ea497482570ab20ec493d838f0d5e1004508820d005a087c3ee81591881087e3f1854081430034160800d043e01cc1db92430bea4ea497487a501421fa493d83010e3a1f14198811f0a6a0b1a198c1470ead0c06921927b25d21abc05093a90f921e1c98682c710520384179c0bb05d3184c170c78f0f264482163c0bb04d9087e006821f058306ec1d8421f801a263caab800d00e617dc1db92430bea4ea43e487450f0e162c986844b2a02239430980bb0f26246a10bc21f044107ce23884d8832b031c47e80c4805b085c1fd8119143a065401683d515b900b606e81f3058200b425a42bf880e104471f42a9a3c60ce2137c61914fa1e54596426d84de09b214cc49d102d0a567a981a1205909be3c98ae084db3b7c0b68fda844b05c40ba8e7a84230e742b7837d092906ee48c8392832b105c20a898482cb08947f441498ece2f6429c4073929a0032032d4bd001d00ae037807328a5003e8038a46801b003401583ad074e08d400781f90e82449c0a780670a12009400b801d0bfe2bbc4cb400f801a00ac11a83a7075a03a4032927b00ce05248e780ab003e2214007922f189e2502007cde9001d0526006802b074e0eb411a806500ce49ec07482c304ee09fca4e9307001f0d742de84c708ea11c435382130292003c1ad935d0a8a15542174067a8d2449c0a7802301fa0a641ad4065801a03a401583a7075a180403291cf01560074893835d08ee265c3d0922f0e76297438f894080cb003401583a704fe257a015c00d0056019492183ab01da1a24033822102ca49ec90a8211133505a61b780bb12d105960338065001a0eac0158165132e47148618a6314a505960068065075625aa033c00d00ca03b497480670f4649ec15f93db02ca473c81182cd003e1c7444782b482cb019400680ed07c24ba4033927b023e0afc3d193db0d120eac16191c902ca2bf407241658e3617e413740e5950a490c40b83c50c26189c3128761090d019e032800d01da1a241f083ab25d2180403391cf204602ac16680870e3e265c3d0922f0df21cec36d40678bfe180413f89970f764d1c54584a708090196015806511e6019c3c981650a8a4d741a440678766019c0158065122e23cc26e8b050f260594066c0510025030e3c9876280cf00ac03288f3076600342ff8997071e019c2a2809f8f260592033c91700fe0cf4098821280cb0ecc006803f81d209ec032402b801a00ac017c0ed105100aea34800d076600ac01783930f4200fc26e8067147e027c0668893002613045828418813f51a447f8549138e436a033d469007e0ecc01783930f4200343d887b300ce471c336871d058e1d0c2fe84a50425019e3d09469124e045428480fd03fa54243a18315042500fe1d9802f072651a430085ff0a2e00fc47f89c70a9100fe2ff860128d20ecc01783930a2e1e8400687b3007e0b1c38f8213157e129201fc5ff0c0213bca3483b3005e0e4c28b8963001a0dac4938115004a005c00e880500cd00be00683b3005651a416582c305920e3c13e826d132e1e8c93d8a11005e02ec20c82130992391c24f83cd085a1972017d4690b7a146c1098e47093e030a015c27b15460e4a010c47d02d225ba006c02b005e003401f83a9122e07fc50a8b15013e1e8c93d80e506a64d743c69337244a1f240ca838f0f620ccc86d86bf24f607fc48b89af0e52084c06280c700e2008400f9393111e523c5118483052a221c0ae8b72832b1b3c35f8a1503fe0e4c2de828b09de) (ReplayFast.packedGroup 6 0x41e4864f0ca2194c35380bb0fca0b0c217949d0b9a100a05dc6d30d82520455f409d8056013e1d48abe80131d3c3a1855f0d921f3c0e887510ca2194c082804f0b9a100c29880090fa23262015c02b012f065404d402b82d223d401586070002026c04e80cd2b3a025c9f694490292394469a8dcd04c2115c5174097813a567404b93ed017605fc0a4c8f500020f2432786512b3205947108a87190103361478309157d027604e8007019a000401886d30c9e1b04328828d157e1a9c18484bb017628e40a48831033a24e4526419d8ca2193c353809702ff05fc34e4169813605a40cad31728d20d4455f41698056026c0b493ed0c9e195480a800107921d0c36486510f9207443e88b9314062d64ad541698da61b0455f8309051237a4583402b8056026c0b483a7157d05a636987510d822afc051c309060e028a015c09b0b6a1d0c364874f0e92193c3288bfd29d21a9ca258307029e2164a2f802b065e54e2058c6d30c9e1b041458dc7016105960008dbb0cb238820a5c64f0caa0a0418681ec81770a3c000864f01750526000864f1a4a36ec12e8e2081ab000c6cb80d51a3504de00083c90d8219541188834821b0afc000409d90ce0272066c001081e104472440c392162b2205ece5b1c9618546d540bb9b26366c68d88971b65025e04b8da8814748dc4db409f9b961f046de4009801217946aa409d9b5204dc6bc40979a5e05fc70c4089918e4e3c0b78d5a80e30b6c6d681771b3901b68f68837067a1e2ca73406786a220da020c9f10d2e27ca017c02f001a0e34067402f801e1e8404e400f801a00bc1d4800f00ce1dbc020878500e201b4181872c80e3051c5d8406da4f619b400683810bea1e143e485f9071a1dbc1ee868900a210f40738125068616f428140678f1a182c2a791ec801f00bc1d483ab001a0e041c6800f008249ec03880e124864ba414883e11052029c03386af00da4be4a80871d011101b693d800d124237a402285f70e36542448e806d0e8e0d0c05e82ad062e027c12685bd039e07a2038c02f008249ec1d483ab001a0e041c6924325d20a444588071014e1abc179407186621e1c986406d923a0494136402f805e00341c6809c805f00343b7806d06060e3401785090eaa144404b830700e20e0414e80410b821f149ea80a2805f00340368307076e0e34007829d132e029c0868a3f023e084c098802e812f00341c68097013b1e8c4cb4097801a01b41838381071a025c5fe800d053a02742888997014e028e05d88a10f26556a04ec29d013a1324220409d853a265c2fb94fb089647bc1094097801a0274036c00f00da37a400680410f46030c0a48bfd01d2028c04b801d0e3a0b34493898905ae0332061c00f00da37a40a483a70146291400e8213297e030a0a4c0410f4601b40078de9001a1dbc1db8333042501b60068381071a01b2092d2f5023101b64cb891700da02ec1a882d7130e25ea07dc55701f5047e1e28c050fbe2fc2038c0710dae1b1c367955d001a1dbc08f8333076d047e0078071021b37a410940718db21b3c36b86c700e20a7408683eb042504360068071013b0c1c1db4071801a0e041c680410d9e01b648b87c90f0e02ea033c49f08fd0106006838d132d00b65048ef2801f0e2c006c11f005a003c1c2800c801f003c016c02d001a48ec8de812900da4b3a007c997008200b4006838300e21c2c523800f01ae119c23b924b1026019c1db4071801a00b40208383102a1e9c9ed807101ce0eac1f08157065501c6006802d132e0e0c909804124f6205403883b701d62634393832a80e300343d3802d132e0e0c909890927b60494051406d80e20174036809d01ce54e40864041808200349ac8996808300344cb8383005a1e9c9ed89092426010405183ab024b249c00e80cd824a084a020c00d0f4e00b41c1899724264f6c020870b01ce1a2492282fe80830edca9c91cf003a3dcc109402f805e0c8418f8e8b02ce3fca017c14906463ad40b39054805b00b4a34800d008200bc0a68829022a558c07082e706c6189c1859237070a1b64394832b29f60d0c4724041805a51a40068041247649341098699250901060169469001a010410989092426065438d849f09521f243a392370b5e54e48ff402d82964ba4006802d2476493495e91bd2ab20ec2016c14b25d2490c00683850756010493d86af005a0cac066891d0cc2205c2fb8272805b00349098909248600b436786cd05321c6c91b93ab275e4be417382eb242e234c281402da48600b43e4414b801a07e40ff83850656265c48b8909242627b41d083c482933fdc0b38e8e827b4644109412f92ee0d0208fc7510da600341b38385019f1b243a187c9132d028619e94070411027e20691330f1e44e2020c96d001900b63c287390e8a4ea429240218b263852006c00d12320104050800d013e003c016802f0e821444083836f132e17dc80380210e82163c26c80cf14aa2ea43c98913110e213c16982fa81eb03943c9911881cb1e443c79116813f003401682cb058652f404f40cf8042451431586251491027e020882928d2003404f8996814300340dd802d00820eaca34800d05860b2c590809f8bee033a039c8930291010600687a5005a010497483ab01da0f84039875f013e416c8e79023059a007c0fb90bf132d027e00687a50082))))) (q (q (q (ReplayFast.packedGroup 6 0x18240c58daf005e366a04dc621030234b2044c0050d821cec46e866b268a1ef4055826300a21304a24404f8086000c02780891b660014a118001012e34d422d8623153d025e002887311ba4d1433540898012001403d8003009e2e3c021938d09b6200c2f9866a809f010c001804f27da36ca027c00500024fb4a118e5108aa188454f40438012000c0028001079236ac03d8043089a2c9c4ac8b8f009e06346c5404f8a5a0014000854518f6203472d8e41010653242468d52808700140048dab0006010c04b8089009d025e21493b6809f0014021800927da397c001804f012e01bc5f74097800a01ec32786c10caa194c0f581e902220c343fe4089800a53a40cb404f800a00041e494710161010e00480051c964fb472f8dab000600043278651011202f4a1d8043097a115c69894e9009e24bc1324043800a010c72f4089800a29a472f40658c9e194463a869718ed013e002802f121501363278651136a1a5c4d94003800a200c9f6804d0012000c02780010792001436092590d921d0c31987cf03a219442b680650fa21a4a032c6c90e861f3c0e886d10e9e00142c28c931cc1013e36487430c661f3c0e886d1085200042b680cd08b6013c40c94e90239013e327865101d234d2026c6c90012000c3a186330f9e07440028e5b0f8238a2001c0090ca2194c06993ed009e001400083c9164e000c6d98da708aa010e328864f150e320434b8c848007000c9f6804f000a00041e48b270012193c32880650ada0224026849b08aa2ff472880431c2d013600083c9290a001459385670c0e1d0c32880cd03a20f0c0098c5b009a31c4642848f18cd022600288dc80cb4fb43648001079252140278005164e181c3a1864f0ca212ec0268e5114061f441cc404d8002193c3288455009a320464288990d2e21bc25b8e44809f1d0c364802b0731013622a84ca80871eb4501402b8ca2193c353800501d2397a004c10f000b001402e805f0056058c004802b000a017c02e81c0801316dc00480050e861b243e48120801300ac00287430d9218c43e782af001100f6a16804b0092011c3a1874f0c9e1944abd85910a6227544eb89d90d2e1844ad6402b87820012004cd7d285a012c023864f0ca227745028a0f0d2e0792002c009000a00043a186c90c9e1b0432a8089268a1f3c0e893ed266a07b404f80bb0cb2300a004c0090d821cec3db8088801300ac1d5802b27da00241d394d28013002401e802b000a03c4032809a807b001401793ed00560004a24803d1b66394469a943f11ea115c54f403d8002341413a9449074e35dc6d98e511b9a355c70683bf007a087406d402b8112013c00286c10e764fb43db802f289200ac6d983a929a500aea248dfb1062025c288804d1cb2043472281410c52010c0154097a89212eca1f8ad681130014067404f800a1b0439d804f01121edc3a186c9005e1f240e893450c9e1b0432886550d4e51241d4933503da50c43eb8a6a8113013c360873b0f6e013c002809b005e4d14a1d864f0d82194432a86a7289210ec6bb8dfb1b66391409c8043266a07b46e6821b005650fc2408904809f002404d8097000a193c32886a70112013c0a18ab2809f1d443278655009e07b204bc0090769022636987510d820c64144800d289237ec7108dcd0d66096c5144009800a00bc5e692d2800b002404e863d07660024360873b013a1edc0448097000a1b243a1862f0f9e074431c814f046a134419b85a903a502760048097000a18e41d3944a812f002404486c90e8618bc3e781d10c7218f4303800100620f24369864f0d82194439d86a7012e035404e87b7051a0ee41848a39147605943e88831033a280c72c8d350822050412f8955149902762db86510c9e1a9c31c863d0c5e025ca2586d30ea21b0405140978da61b0440a809705120c241dc4097902a11ac041838b28d20c12044c0090c72026a004c0090a220224004809d012d03a63e88a02819b1f44506409d8d9256843a182ef0c5a18ec0e8809d289202ee73087c11c5d025e04487430d920024177862d0c7607443e88097013b05e43e092b2812f194432786a7097616dc57540898012144400486c10e76025c3db87430d920bbc0e887510c9e195404e9015063202246fe87d12a7d022600487430d920bbc04b809d2b4203a4316863b0da220042b9957f0e861d3c3a8873b0b1a0224a2483fd1cc1027604b80090c761d0c36482ef0d820ee4328864f0d4e12ec39d87b703a21b4c3a8809d026e0c640b283670c3d027600480970c761d0c36482ef0d820ee4328864f0d4e12ec369828928360d44369875106ce022429b4097801214443698751012e09d45fe827b074e0c5c2dc8902812f00249f684bb0d921d0c17781d10c5a18ec3a787510e7616342b685b507fe1754a748daf031e3552027c13723bd00ae000803100062932004c5b7012e00ac31880090136013c3a787430abe1b243e781d10da61d44328865306ce027405d959d075a0d0418980cd06de0424a25951d0a61033636487430f9e04140e840bb8d921d0c3e781d10c9e194455f86a7061228e425d8149013e1f4412d8b3e813b013c066400980561d44327809d0012026ca34816912f202ea0b2c64f02ca2e4a082ce1f0f82383a004c02b0c621d3c3a1855f013a00240b4814d020905a62da935e820b) (ReplayFast.packedGroup 6 0x7d4047409183ea2a94047c67d243a230203dc053238e4a9c336873900f6023c0488893153502468e387390122233cabe8aa51532065634d861c8123224c55287e3153d023e04781950b5a02420cac8931539024689685f7154a2a7c26c889d002615a48a8408f957644b454d407b8cda4a9c02982410f3e057c03d808f12a6014c3cf92a70cda01ec047844d238e1ce40488acd0b6217dc20f8ab509b222a41cb82aa81231e7c953866d00f61f8c047c5bf15ae2af456388390bee2aba03dd2a70b7e19b42d6957d15762b3441c8aac80a70d8445783611526014c538934d0d7e482c048405386c2023c9a38a2d15261a6c0298a8d299a16dc3b4843106d6297c547834b00f5014e1b080528113253c227808881f70cec07d4193852e432a0c6c35100d9060e6f28844815315b42db84310ece1ee43da86fb0306493c1c686c507d21afc0c6815b0152056461d40a98ada16dc21888930ece1ee43da86fb0306493c1c686c507d21afc0c687d702b633ac61b8c7116522ecc0548cde831b004c9a6811902b630dc5948bb305f2337a0c1c5b70ece1ed435f84310ada159c0c185ad00262b345608adf09ce192c3ad924f269a2a4c53f85d70a75060e0c1818b8b6e1d9c3da86fb0f7210c492787d7105a28f456f8a93073e546a0c1c5b70ece1ed4362803507d206068f88a96821b27f43e88796817702ec35040e3a3e22a5c0ad8c3a81b318b40b1404191f221c496a403182c618b40c085790a1e14042bb80410062049c00e818301c60edc06c810c8307170c47480be8303058c31692f7006105fe43485ce82f31cfc19f400387ce000a0b4d3172352477a0b2c4bf079623ac39540db8eee0ca2045c08b01b5058e2db800e829702d42f08f7f0f263d3a02bc0571529022652c87dd14ad003e0a58089001e16d431792a724ba316405993a302560c120a5c0890c5e498c007c1630296003c2d4954682c7052c00785a919d9058612a8842829f1f444d1414b8fa2003c2d489a282931934121885a801f056c02140018002003a0a1c001055105060008498827b00043fa413980020d1209bc001298904ce00089e282430004128411d800224aa088c0010539043e0008314821b00049c4410980020fba082c00129a9040e000849681eb000452140f180024f6a077c001061d03a600088ee81cb00048fd40db80021b6a06ac0010ea902262da808881a70e84067c34b101d03365c28b831f4e013a064c6e10dda2a92061c13d246d02f61c085c8800b1cd400240bb86f628b41b88a288163550c48340a9873e1392051c2e112a2456204fc0e501ea452204ec2d1054d026e89380fd06c5025e6758be907ae30da044c0890b52025c56680430c8e163c2f885ef156a2b044c8927b15c9025e04485a902b6191c195808d82b230da044c5a90b1e02243ee8acf00862a9c21b86470b7e17c42f78ab711aa2b0c0c2952d15ce22d43c18891238e227c52c404f8ee6013a044c5a90c8e1f740ad80890bde0232044c5a902b631cc3238cbf011202363eb8cec811316fc2f88ca5097e10cc0c2927b19cd01f60ae858080f70b442d2406580ca2b142eb8ad080cb17742f18aba80a3000407182a2809f1c0c792404d8f7e21fa00fc0ab20b601bc00f40318062088a024c433097e0582021c04315da1f4457540438fae267a00fd4e9015202ac12c801f12e1010602081ab008221940d38f2c808301040c9808c8083219483b403d84fe416a01dc7ff06d100c60c9883280571d1408140218716077a004c26b038d001e2e984aa800b1df496540038ba6251a000c0051006000c0048007000203bc8759171244a265a000c005000e000c010807b001200041e486d10e9e2c9c335858505221c2c2fa849b019a0742010c00527da397c003880300f9001e0038003000a00041e48b270c7e0022003c0070006001400087430d92193c32880090c6a18fc9f687cf10060744066845501d23942003c009000600143a186c90c6a1f3c401802b03a1000e00280010792193c32886550006010c0308049009650b40038dab2b5a36cc4f98a01169e07a49a28a130b4224d2003c0430c9e194401d800712621a5c49a400780860124a1680010792001400187490cba16442968031007619443278041009a2564205844d008e001c01e804b030606e40178020809b01740258049002a0004328804d014a167c22d8d1f1a5619e449a403b8086011c003942d009601240028001079236447228133007611344ac840b0b2500ee02180030e92001432e85910a5a00c401e85bf285a017400a8001014a34d404d845b124500c6a16804b0876011c00380490076001400080311b1637747208e5f026608641dd867901921f9a021c00501124fb46d9804301865122021c08927da36cca248001079202249f68db300ca0014027895902962d3c0048b2700062e3c02888dd012e010c327859519bd025e04493ed1b66000c53440898112000c021862314d1022604486230085022600280010792013c001800900862c9c0328b8f27da001446e9423158e06342bf8d910a8a3982032c00500f5013e00280030086013c0008065012e022468d845b284a287a044c0030086013c03280970c46022204dc183030234940178d328113000c002942528cd019602780430012000c044849b00ca287c04d8da71a36)) (q (ReplayFast.packedGroup 6 0x2a44d24219a26e4364191904a842f1cfc39c8340841716fc43c878d0fe107a61a89515067a1e3498a41e58166029a0efc7872a29077655380491551014602882b4802b00540f24101802a04020b0c01502c100c600a80308387005417b413d802a04f20cec015097100ee00a803a82e300542684145802a109a09ac01509ad044e00a8806818300540894081802a13f203cc01509a9018e00a84a080c30054881405f802a199202ec0150fe5016600a9256809700543f74047802a1f92022c0150f99010600a84fe805300543cd401b802a1dc200cc0150051005e03c801580be017400a81c1042d005610b80190c6218d400d8063002a005c2f585e709e227844ee8073047d005e0208019002e18140608058802f082c00a801900ba017c297815b13a5005602580610a5a010400c804b0c0a005410580170c6218d402e805f008a011c9ac8613252e46f41d48115239e1e4c4bf404b8032006c31a80630c6217ac278807300b1010600c8631008a011c47280190bd217c431b804500961174905804113d208d44f74041803217c431b804500961174905820b0b36094200cc01900be0174022804703820c1200cc0410032236c9058058808324f400cc04b008e01042ae805f00ba018c00c81c109c2020409a860f13a904d62f085cb1389020602e80630032138402f820b0382012c02380410aba070c0db89d50102271200cc019008a011c43b40818082012c0228047010207a42998f75035a088a00cc04b008e01042ae8145026a16b400c89dd0fba277a00cc04b008e01042ae8135028a16b42f089cf0036006400a80170fba55e209ac1350bae17844e141359382176c4e940618416056c0ac899c80b30abc12a8a208083077496381dd00be01740258015008a011c18281c10082077c025801503ba017402f8047008a0c140e080410c7618fc0ce813508be0164105804b008a056c0b88f0713850166031820b00be017403081dd008e011418281c10c7e18ec10c95a3002e04548bf8058843311ec28a88f683bb082c02f805d0096005402280a503ba09340e0863f0c7612c412b8219033a04d447b851508dd086612b80450096093402f805d038218fc25881df9efa4a9c98e81df0ada004c10c4257849a017c02e81c10c76161a12ac7d104a30abc50c424d808a011c18241dd808a011c18289b900be01740e0863b0fae1f744df89bd002626840ee421993ba259410c89ca828b05144e885e113c1070e025804721063ffc84781c3253d08fe3e989de846b1f4c4f542238096011c10fd14f207214cc8ab421d8f3208fc93f4219816a012c02288108417082c49f8049128a1f5c49d419d8ada067210bc045008e084a105c7dd1275065e2f287d1135106164d48cb883030e2c989876d1ee20d5c8cf417f8bc206120b4c705086612fc2484123848605a2090c5eb2639036631880d8820b06ac0d2902c81831d9c06088cf018210c43d080c1135a041408885b70ece02a42f7891902461e34927812102b61f5c8f88c3a8243056c04b41058182493c0608767119e03042db8767015217bc4d687a1020a10c408885370f1a048a082c0c10bde24643eb81808183030402482110fc6151a060c2171232030408287e31129041610b820a809b01340bf40c1801a15ac0cb4033820a00ca029c0530242030210bd1bb05b2238c01a800d04221f6c195412389de048a0d0d02103423d22108c049130108361b0820b91fe081e5fc81fd15ae07f4024952083fb00bc22841f78e721ba20f9c4a711f507b61438a911542185a0f5c2390ddd07a61e88f1a83cb06fc0de807883bf27940af88ae83a71eb454041d18236036a05dc36f0175073e0068048838f058c32141bb8fba2d7a0dcc7dd0e6d060e1148182801f18c4316800e833b011c960419789de1d9c0fe41698efa0672080c719040a1a3444d819b047210843d781530dde038412c408b98ce022c3eb8c6a811704046348361181a022c2d6815f18c104063ee8c66814f029c3c3934d2a2a0b5c1a89315130d031e096810102d1024699e8111014d022e63387e318c501ee2fd800d2745014e8c8808b018d012693d804900f62b2c0af805280f72b942d687e315a901260298361009201ec12b82410ee6024453f85fb27464d3499b8a6b0cea16fc35f87010e3602243ae82d3156a065c560819d241a2b320cec3e70c9a1e7c273843911da49a4465888d05361ad20cbd4d9015f057c566409180a601ec12080490c9a1e7c38186e5012248943368089032e29d44a5815f26a229e441e80af233a10cc5394197816653643f188cc81231a6c03d804900a602440cb85fb269a4cdc38d808914c20ae40ec8ab117b216dc3f18aae832f29d43f1893d14f5024603d86e50e06014c12080490c9a1e7c0488a770d5223448ce8433112629ca048c48527464d3435f920b241a17f203dc0910092014c8dc879f14564e8c9a693370b7e1c6c9f78a3100f628cc2fa815f146901ee41c8893145d01263bf807b032e02248e392a70cda1ce42df9347147a28cc34d8893145e06740248a30833b24f43f18a36832f01ec02981f50e1a1dfc048867d11a2236442e87ed10ae0c9a048d1b9147901ee3bf864d00a61e7c120807b01121c340fa839511260244378808f032e1af421b8433159a111455a41978fda215c4318326811f) (q (ReplayFast.packedGroup 6 0x11c2bb80212656477c188874705ba491413b921701b21f2c0218221020a1e44532402181da06f402c83ad0066011c2bb842308360f648bf931305920f241d594cd0012146c28586410042060c98b80f30086027c49e8e4700a2074c47240218ede00840f4806d0412050c07d873081e719041d6800907560adc0c193170c0e014408c813f0fae1f746048bdb17f62d5c2f582010cae1c1c595816480a328740288723024a2542028c21905c21e4c8648325205500ce07681bd00b20eac1d680330a2a03cc00a89fb105e07a43a6874705b24c5c098809f075a0eaca66816d04c204cc02841318756005441787470e9a25241d683ab299a010c09982e881e7002444440c1816e0dd434040518c261e4c3c78a5080670eac1d683111356072c1ed80148013097c0048033008500260de804b0aee097c098876f05860b141d580ed075a1e8c49e871d238e4a9c0f2927b0e8a4dbc06c80c10a42472c1ed86ff00120142019c25f075604c49b180330b52038e04680e30fa603ca019c25f075604c49b182c300660786130816c80670eac0de804b0aee04c416180ed075a00cc04f80590d4e24cc0fb871918960c4a019c5770ede0f6c40d898b0f8e24cc290934906261d2c2798105013e0784302825700321c7c0194263805a069c7ab42618fae1f742b8425f87565332098c3ab299a04c212ec6190ce904c61d5824d04ba51a409881fb81b20412098c2c3037a097408a801d2a2603fc1d5924d28d2093407682c503f61bbc02f8059026a0eb429081f708f6085c3b591c70d4e1c6434881310c260a54472860d0f261f5c3ee84591919097612680ed037a07ec02c813505860eac12e8267238d0976291804301b209740d581a912d237a47a9425da27e286c0d38de91eb104160829031034644fa126c2c3075609320fdc2c3075607ec126c0bb25be089e021821ba5b21f5c25641fb837a012c2bb83ad0756027a0b9c7dd01e505b60b6837706e62cfa0b6cb0f06fe314206fc177177d03763838703170501c62f7824c805b00b4a7480831bd2113403892ad04f603c4a4e937d0f461e947158dc91bee0a4c242821b02e605b406f83cf095217fc31a8e4d0c0e037420484c5109207ea06fc7a70f4a1e8c06f80e282db00b40788e2b02da23120b9c02d01e211e43d387a501e61e8c071937d02e617b43ea88fe82e700b407887a70f4a1e8c29580e281bf1f0472e4071805a01c40788e2b03463632038c02d1bd253a437e80df01e2527443d937d0dae01c4161890d028e0ab411381c113320f6492c41678e521832046c15b01190536868859d206e0c8c88f402d805a05347708e2b02e6059c89e907501c2044441483a9223e23c431a879322a906460ac8882829b0534016816d888206446d68110829b00b40b6814d0346409c74983a902e640ba0a6c261029a0384414825f01c624f406292a70c6a068c12e426181c220a4a4591f507d1097e3e081a310d618d412ec79320910536070814d252e045400e82e726aa02fa0b6c0e1005a20a498a946902224c5c2b683511caa1e4c704402d83fe09741d4897f02da1e4c016416d83fe038428181a302da051c0e08635035623da12ec6eb139205cc741416d9f2605b4749425b8c7a558a12bc2790cc6557a12ac335104109363c29246831308bc0224059846e01620bed53702fa062483441a590ea06a40d28f108423064440f41b3aae6069c0d9419b820e1e1427794e32252003408488fe827b1e0c09e410795ae1f7408340d58f160b8c06a417f83f2010c093c7dd042207e4093843303361f8c08385ef24f605fa108c1f9179a07e4093843303362f7c059821084470a9c08d85e107ce0012108c7dd02ff2b9c0bf8ac283f307e4a66824c83f31ea40fc87e3020d07e62db812700920e141c7838d17b2255c21987050dc61f5c3cf8a4114de2b8c120864b0ff225d2093c1270fba012455b419b8fba12fc55b87d700922ae2093c7d71571041e1088ad881cb2b0407287dd158503960728049158903963eb8ac0812b11cc3c58ecd03364904a358c3d01ca049a03ec5d91771007e1c28365260d0006000807d04b64a9c2f582548003041c2db810704ae113404a87a3238e4a9c024800124f61ce48e2934b0d4e007a04ac095254e1e8c00091c504c2097200fc52d266e1c743d1919b003e16dc10680010ad207e48a481731de907e6288829103f1041e99b844d17b2471c953955700921da493d801f25de1d1400688af0d4e0dac2d68223020e098412f8599161230cc13882fd1731098634b869b188d097e77c80931105096e3d4807d256206e203ec07d18721f7461b425584aa310203ec25709ce1dd412d9337089a175c12f8bd3184a046c54a859900fa22cc451853d07ce097212fc25704b61f742cb91c70f0622bc4c88c2284bb532c457425b84b60974abe8c3084bb0974abe81b884bb056c54a425b8fbe095212bc66d04ae096c61441fd83fa2fe212dc7e31859095e12b92c5185e16b4613815b1511095e12b92c51361095e3ef866d185104b698a92f7025a04ac36f85250a46009403a928a84ab1f8c628425182360d2c81241bb837609545ae41bb8376095c2f5825116c506ee12d81bb16c1096e5fc82578112056c5ad42558fc62d7a128c7d716bd09363f18210847f1bec23c86ba846b24940b584128447) (ReplayFast.packedGroup 6 0xeb401c91df0b920e1c3a388c9238e0e5c38780670c1900e602680390746017417a82c3063a0eac1d6824d238a00d4028930d218627e419281ad21320a94798405d87460eac004805d0fc62ee41cb92df173501765e292df1605013601c800907560eb4026805d05e2019405e92df074600d403e4065875a0eac026803900ba0bc40048065238e1d1c8ef839717361f8c5ce4065875a0eac026803900ba0bc416182c5063a0024387860d00ca0e1c464839700cf1f6c45f406587460e5c5d0405d809a0c741d5805d00bf4c34926805080bb0eac0268321075a121c15281a71e1d01361908039063a0eac1d6805d05e201344fa8de5090d017618e8009075a016405e886d006a0e845a68b490fc22d2a02cc397074206ea028c0090cda01fa01cc039009b002407683e0807300e41d6804d1f163e4409a87911f2901360d1804c80730eb401c804d0ace017402c899b00a2017a02ec0390012189408340599f8a0c847c74051801201d408383a3072e485493d89e6807300e4026c3ad1f86002407686890f263f6a01cc3ad001203b401c8f8b0d121e4c7c84039875a00e418e80090642013400681b11f950136114800907560eb40c1831112420b0c513927b1192265a01cc82300723ecc1918f8c80730c8418f8f88806716740a64021a68e556200dd1c50d4d002600d81bd075603b401c80150aee0144a34811501fe017402c804d24f600240fd85210ed61a9a004c039002a15dc00d8051075606f408a80fd06c60134ab6927b01da017402c8009003a02fc07f9469299a00cc30f86a70ed6148406c8173004101361d594cd003601440de811501fa0d8c004803328d203b400e80bf0099017600d8051075606f408a80fd06c603b4004801d017e00cca3494cd00ba01360268295008a010a02ec1bd0036014408a8039002a15dc1d580fd06c655b41d680ed0012007405f803328d2533402e810300c901760b992f1013d014601c80150aee0eaca66803300120eb402e80f300ce0f642118111127a02cc93d956d261a47240288173024e180a088c039002a0eb4079805d0aee0eaca66801b0086011404f406780ba00e400a85770a46036413387cb0756533403340f380ba00e400a8577075653340de80ed00b2148c06c82670f96019e09f804280bb46f4004955900730eaca668033003600240de80ed075a0b24114823700ce00e402e80f280cf51a408a801d01fa02fc1b180bb090e046407d80b300cd03ce1d6823704520b241d594cd0066006c004803901e6044431a856d261a089c082411187560eb4004801b006653341648229046e00e40798111248a0d8a088c3ad0756002400d8033299a0b241148237007203641138105021f0d8c173921681e748449738cac807302ec01c80b3261a121c08c80678026027a01cc04d021d00ce00d800907560eb40798067299a04c401c8033059208dc1b78077021f44543c8914080731cf43a587530e8a13bc08e8340806700542bb8033026204441d594cd01e6006c00481bd01da0eb4099814301b21ae429193b1042e01644c183d90eae4d24087868b003a029401c414382620eaca66806701e604fe8c780e2826704c41d594cd00ce03cc33980e2821f0dbc9af80b68067044400d8009075a08bc01980150aee04cc087833f0ea6217c0e44133904e0c6c0e283db0d4a293a098c3ab299a019c0214111803600240de83ad28d2045406882170dea0cf407f91e280cf00240de83ad0f4602cc3c3806704520344087811c80cf1e1c033410f8e7205e203bc077021903ce1d5923a8183503406c92ee816f0894375407783320e6c1d287dd18a9019e059927b0eae0732019c01b00120eac07683ad0e721e343c58787104e0cf49a4923b004624b4442934b04ee00cc06c8043008f06cc0bb82248067010c0198969008b187c3eb86448067061c0d58a1a8043040c0d2401b8ede00241d583ad299a00840198067262e006c02280d90c6a18dc4c587c7126614840fb8313105e0d8c3a580150206011c099806583421e4c3094047816e1814023949d021e12a423d89db085d011e07d87ad11c90116033801b075a0eac0108033262e53340de80650aee01140238189105e4dbc16c84d30f960304082406580ce006c1d683ab004200cc98b876f001201dc4c5893303ee190441783630f960054081841d00c901de033801b075a0eac0108033262e00240de80ed0b524a5c08181a500ee2be40984077a52e040c0d292f9127a01dc032c55d00ca087c072407780ee06f437780f2820702244a583a114e103ce97c893d07e201948314067875a0eac01080330ede00240de80ed00ce07a411789cd104e07142bb878b031a044498a874b0f8e0fcc06c855a80370eb41d580210066006c2d492970c7a03cc98b80090306533407681030e8e20bc166876d01c649ec353817300a3014408c41038756006c2d4929701b2533404cc7cb01c5006e07983ad0756008401993170012060c3b7898b0f8e24cc29081f7062620bc3a5805d002a2224123827904ee09ac00d8099009a04fc97c8103021e190209fc1a503c6181204cc1330f921b3404c40fb809a0a52079c3ad075600840199317299a06f42bb80450c6a011c0c4882f26de0b643e5806d83c20412019c76f23be1d4c159863b0a4d00861d594cd037a03b41d680590066)))) (q (q (ReplayFast.packedGroup 6 0x1dc7a981932399008e00880f7016649ec0738015028a002c030801b06b61a9c9d1802b0cce003c29040158036004400580e7075204a407b80090046005402380390f4649ec059805501e20294458808700a6209c9b9802b06b5006e00583a9238a006a01cc0e7075204a402e80f6802b0024008800b075203dc011803901ce04a400a804700aa0176071843f07d1015607383a9025203dc4808052808f187c023945f01bd014e1d48b01011900e600880e701ee00541d4800b0046018c094800926be53a40528683003a02141588115007200f69a680ea8073011c01c86310079011e30f816f12f900f658081991ea606a489f4039833e4bc40cc8ad28047018c073825b00f2108c052801d022a005a00dc01101ee039c1d4910d002a211c0524011801600441ad400b875201bc11892e906a6006c00a800b04b6008c42580bb013622ec023402386a601bc11892e9002a002c039801b0752002409480bb0d06466c0224015875200243d08015221a4d7c57b80a480370d4c97483a900365334005401b87520d4c974806f0012096c039801b0252014c0118ad3299a0d4c09280770b1205ca011d49d0462035ca348683233603ea00dc3a904724ba4037801500aa026c8c7801a801708e4974823100de0ea4004800b0252014c01180bb0c3e1a0c06f8045001e466a011d49d003610fc9b9874509ee1b7caa880fa803705cc046400b86b608e4a9c83a90012212c00d8055224e51a404d801d0016014c05f8023024a0a52011c6690e4a451a00dc0bb25b2043c45d8156802b00441d4835b299a4ba2008c3a90012006c0368015299a0ea401e8353002247140f79531001a186c01189691f56286c48e87c12945008e8e2912728d2246491185110046007428d820b007100f6060807a802b006c1d48015266e1e1c93d93a3001a003c05b912728d203f4011812e802b0ea400d923b132e06fc07683530752006c4cb8015007a48ec00494690aee041414a8613001e098c03b878f01a222ac02e83c7042a05d476d406d8752006c12d807301de02da00dc3a924760d4c004801b152200449a68044803700f41d4923b001202ec12e87a100da449c07f94cd12324c1c3b39563001a01ec38480d500361744282406d875200f4036825b008d01b61d4923b0176471412e8009123a186c456403d81c20704036803d075248eca66804480db4cdc3c383c325f100f61d4835301c248ec004806d1522034411f803d00ee3842036c3a901c20704076806d299a1b141f480e281db0ea40e08009016e15344b4825b0c62292c50d87290f820564629406d8752449ca34920b003a01b4a8085e901c5015605b805514fa1e3c596405387520024037823125d208ac1a9825908da243408080ed0f464a9c38e85f100a503b66f4800901e6540400e811501da02da080d20b017503ce90580f281db096c07640f39bd203cca4580e281e7002412d863101da03bea34810481db15344b4816714950346122828d0d8607b205ecac1197a166c66740ab830a1f444d340a98daa1b2c0b884ae8133065c0c285e119a5005e29186350b0e148c159823b015215b400b863f0c6a02643d383670d8e1b3c4ff82490f9e04dc10d80b68133038c009808c802f148c31a80a90476161c04c85230aee05540df801706ae02f2054c5230ece02a42948290814716dc00040a1979a2baa04fc7df020d024653580910fae29ba049c7d9020d024653580490fba29b203fcaa702fe2baa012c25501de449a000d5571232056c000844d0ed206dc0da87a10ece1ed435f8025015201fc3248643123e51a404883cf093e007462c8114812306d40b5848a804b08349e34001812600949118385123202442cc876917b200040ac8b0880030e141b5800102b22e62000c00102b230ca000c15918761a7c00090b10375024e0129223070a246404887670f6a1afc2cc876917b233ac61b8b2919be2ecc9a684e5072e2fa2048d223070a00943b48bd90b3255142cc809101261f5c66f40938b321f5c61b951b176502461cf87d7186d01ce31b800c804b238c012809312320642012c159089a1da45ec8091013e4d7c0048ec10e4a1ca477c8eed085651acab1863f11ce1da408a802509ea01ca04fcea510e6296c39490868123238c3b387b50d8a056ca7d8c3680ff04e405580e70c9101f61c9802080cf1e8c0484065895a19c202fc17d142d00461c8801080bb1e2c080404d82a20502010c021076100f655084e880730a1c1a740218766002600480ed07c20eac0048039009a008401e83ad00c900f608f81cf2819008601c800900ce002402683ab132e471407683ad03824ba43448829028e51ac02f8217067a1edc917934b0042081401e805d020e0ef4532809e80bb01743f18619013d01d6083805d80ba151a026c009075603b41d6804d10524caa026c0390012013408f406780ce4a645f8404d81da00241d683ab10520132033c7d70711019606881cc80bf4f4c0eb80a0809b26ac026403981da0024414803880bb1f8c083404da38a0e441c340398012490c01c805d009a485202ec3ab238a154201cc0ed00121a2401c83ad0145013693d89968073002401c804d07460e8401a805193da4b92026c0590073013418e83ab075a00e4028805f203d014608b81ad090e0a947a3403985860b1418e80090756) (ReplayFast.packedGroup 6 0xe600980e2804f497497c8648804b00040a78023802633a200fc0131a25007654c817f15690056abb8b408027007c48c801d00020232001c77d0005004600080af00ad003e2f593a2800b4e8c05380148003001401c87d700021f7401e8ced23561f5c00287dd0002004c5e38027007200f4676867319a6046c0558099001e004408683a101b621544488169200e3232008c0250fae001400087dd007a33b401c811301b20b92007c027063a00e43eb800500021f7401e8ced0ce602640558013178e0d2c669811b015a003c021802300120044986901320521ca403982508047009c3eb80050fba00040098bc70696008c013831d00721f5c00280010fba00f4676867319a6046c0098025249a093c07583a7235209645038baf0456154c688898d0e4a4102009c7d700021f74002804500263152022c7d700021f740028039007a33b41c085a90051009e3eb800500021f740138ced008a057c62a40458fae001400087dd18120114688878b276a4d8408680471a161dac0ce80f4804f00143ee87d7000230240228d110f1600e48d584f1126e009c086802501ea1dac68580478d3e011a012c0050fba1f5c000802518a9011e0008bc703b62d0c03290b0804f24dc27887a5272e1c642399197040a10840238ecd06aa07ac3b5804b01720354236820307ee009a023d39726c224dc03e4045800a1f743eb80011812009462a93b503b60b7c5a1803d19da1f5c00287dd00022f1c34d8039235619cc0558cd3013223841f388d111ae22f493b88a700d2342c2ba8c8c807b1f5c00287dd00025532012c7d700020014009c1590085002e1cd83e7016a3d7a002c039000a1f5c00087dd2ada4fea002c7dd0fae000401c800b0026015c49e87d700021f7400285eb00fe1f2c3a293f6800b1f5c00087dd121202cc561927b127a2adc06e8005032a2b9a002c5e10236339c5ba81f507ce0014153401381662b0c540927b127a4e8c2f59213115e00f4612400b80721f743eb8001004a02cc0058be7242630ba005c0390fba1f5c00080250166004c49e87e3008a011c2f593a3038e2f4c5f08b5725f206f498c800b0295011e3ee87d7000200940ad8beb242630e2022d2a70cda4cdc2f5820117ce49ec600819517d5009601c87d700021f7401292a70cda55f42f5927b121222bc6128c2f007b065461c40258eee00e43eb80010fba00940598b71127a49ec5b580dd019a3e9c2f088d7116e49dc5ba80690bd64b1c5b34025a4f60e8418e80390fae00043ee8025115e02cc666893d023632cc05a803d1782036c42a884126a246f459d403d85b20e0406393231e2100961d0831d00721f5c00087dd0d3607d4870808f11b2215c0128b11019e2e7c1c5824b007a0b3c0c086a721a900f61d0832d0d2a045c0388c2e804b438446b92770742023c3eb80010fba02cc49e8025007a0e0c0d7802101b2004404d805e807b2c74592809d15f500963eb80010fba45fc98c8b1d164a16fc1f3802480731f5c00087dd0fc620ac01c819b014e0f1401e8c4122fe4c0c09e8b2f13da33e41d0808e807b1f5c0008159179900e63f187dd0fae00045db882b24f633e434d803913da2f3400693a301a60f1201cc82b254e00345e64035914a14f2012c0b50e0e124c14f8723107e486c4704023903e08440c78f48802f265c00f8023002e23fa011c1fd003b0004049818b0001005e3ec80018002009400b86f3241601d200bc767006a00040128a97002e024401c802303f21e8400e934714810076571864b177a0b4c3ae879f12860db44ba81d9003a209417e85a511860aec15e808901f20d341a5887d0276042c5418809012a2ba43b9804f07c6057c3fd83e509d900e6000802515d9005eab88001004a01d2000c02301460004012820719b600d40ae8c428003008c00085b1002e0096024815b0092056401180010b6e009401a8c310fc630da012c0230b620002011c035004a008c449804902b2304c379920d02b6303a011c0251126320c2188022804b00d40128039183200f44f38c42807b1be49054039912600e460b95710fc6304201cc893007216b4607803d019649ec0598c17181622bc045869f0c3900f644980390b5a303c3ce875b0c9621345e48777016649ec49e808b115e302c27393952a9d00e60248893172a01ec006884d17922f7c9538059069622bc2d581ba805702d461140258f52224c0ac81dc8047224c1198c8a803b20ec505864b04820db432f88a72586075439084531171006e54e817f1599005e4f387e309bd00562f5800c8023054c005400f971202d465c400b8022039c07b800b003600540e1814503d6005c078808329d24df403580a9001e016a00bc01101ce00540a2800b0386018c1d480f70012008c00b803d0d064d7c2da8bec802f002400b825900460044073801503d6070c00d83a90252007405d861f030e152c341846309660ebc01290fd21f6122479e40258e523d8414b90cc803b0ea40154017804600440738015028a002c00d83a9025200240bd835b0d5601141d480e7025203dc4408017224e0a5400e80770d6e544a011c01101ce00540a2800b0036018c1d4812901ee00240f3802328160c6c0e294c111020a0c35291ad111e0ac43658025008a005e082800f002d008e00880e700360ea4094800904b2008c022802b821a)) (q (ReplayFast.packedGroup 6 0x2d489584330161008e0108cfe802f259c00b40218fa2001200fc7df000900263ef819a800b008c0028009003719cc00b4009a9c60016010804b009e009c022800903e2001400f877b0e220e942f187c31222210400d8047016a237c1508043047a210a00dc0570042012c00d8055276a0564021401b80ae009c0228005003e013c2f1877b00360164010804b045a010c01185e902c1006e3038017000b008402580032a1a0084025800500ad0026010804b0012007c00181df00564e8a004c04f0bc6013c3bd8027008a0084025802f0cee015c0168055045a222c1d280431222076c00d8a0b00761ce49cd80490042012c013804500ae0b7c0ed87a704a6210c36386cf272601bc1a982ff01d20cf498a891700121e22017c021009601043c595150042012c020878b0036010c0138045009e1dec02a822d00ad006e0138045074a008402582df067e0d1c91d83a9262a015c11a801b00bd009e013802126c2012a016c02100964ed40134021863a00b400f80270026242493d87c90e360082013c027008500b61d1804f0f7e00b402a81d110a6243c9978047002e46ac011402d805a0c749818064805b013c022831d00ca0e8c2f187811116243c42981d100aa008c1c0802c8047008c0ad8056805b00a419580808057003402b402782b2015a00ed35b0045004686b800d005e019a005c03d0016000c04f400b800601b2003c01329ad000e00191c7254e004c2f58001011a0042001d27b016624f4000802d0f0e4e8c2f58003008e013c0228041004602d43be83e70cfe001c0f88117068e0b7c0af80428007000c01693a301b217ac9a687010d7e000493d80b3127a484c00e86370016009c49e80b324f60004016934d274617ac06c800324261afc380801d0c6e002c2cd806880171afc61b8b731946002c1cd80b503e6128c7b28f611eba1154638401d803a009c61b8b7319460e6c658402782be06ec457802b184619ec616401d8b7e1eac3d6801d0946002c0af81bb115e00ac6118c2d04260f9c3be8117000d002e61b8cbd16e6328c0058ce4803b084c08b801d0e6a1ccc3978027186e32f45b98ca319ca31c412183e70b4e00d2013c59702be017200ec01d186e2dcc6518ce518e2090c1cd835f0c9a218200ec59716ca017462d8c850246022a001c02d0f0e4e8c06c85eb269a000493d80b3127a1e8c9be925d25f2009c9d78567009a07fc5668ae5158200740288002805b006c49e80b324f6000401980310232014c02d8119005a00842cd803f006e083c129808c807f2e045b4899116dd00c608c80c525f200c41db83b52a720e04183805b024a08d2019c009000224f472380610232084c0599315274603642f58033014e01ac0ff803f06b901ae566806982be2a4a030c001006649ec059893d063a04940188061262a08d402d40619c8e084a019c0130f9603642f5927b016624f490981190042472402d9359074e0e0c493812b0066166c016405b956a2b9456080690111014e2f58588804f009c97c816280a32b3402b8597154900b665e8b73194601a4672402180a6013a009c051005a1e1c3c187850e8e24f400087eb02420d8c91b931d27d2036402d930d0232014c1d4803300260084044405b8e8e48dc12480510fd624f43c3878500b60edc493812b0185016e0288787127a1fac3a387852352030a029c05b023100862cd8b728027014401083810e8e24f40098001005a1e1c08d83a11e22408405a89291755014601687870f0600040288053254e498c3ef806100b7011402380690081014e02880010fbe015c000878300a21f7c020878700c200b43c2800d005e4c0c97f824b246a0112028c78700c2014c3c28001005a1e1c3c1811b19ee014403483a103ea01ac6558bb524c6016c1c0824a80d70e8402c87590f3233dc1a582d10072214493185f709ce335a029c74700a641fa02dd00b069246a48678793217900b63c2874700e200b402d9201163d016e01687870f061e143a3893d24022c5c57f8b230fd62bc405a83a103ea004c79a92eb2a463d243c88f688027004c91b402d8e8e4d54016405380e64a9a016c0710f0e1e0c3c2802d17c6330c5b683a1011e3312016c78500a6022c2da87870f0a014c045874527ee24f4072800117ca325c5b7806b074202d40168f6480a701c43c2805b00a61f74662405b927a1e1c3c1878500ea016c3ee8be480eb0004378804f16de325c10e8cca80e700bc08340718fbe1e14000804e80d307d4386822280bb000460b4039995633dc5bc82a71989006e2d4801b004a056c01e401b8b6a16a4059800101b2006c1b5803900ae2b345528ac10eb2175c3bc403980024c74046401b81b2484493180010b5216d406c805d007201c401e8069003a006c549808917be4e8c064843904861c4c5728a7f122a1dfc0fa8149072a0b5442a952680e300042d4808c80734a9c01e92a70071004e12791908023004c008406d80260282035c01301790146009805080d3004c03f406580264de2031c01315e90186009811e80bf004c32d405d8026404202dc01317cd01660098cfc80af004c575405580262f0a029c013198d013e0098cce8097004c60240498026341a023c013196901160098b848087004c62840418026343201dc013167d00660208253007648dc224844b05ce006201ec0130085) (q (ReplayFast.packedGroup 3 0x9200ac009001e0c7400284f10b52005c09080190fa2334408d9007025a018c2d18029070653c400a8e928033000c01e4017800a000c3e880168013002400c800f063a006c566801d0f0a000c912819b001a094c5ef82ed2536339410790d316e5007600480248037002400c84ef02121e14012401980120064001801c80330024007831d012d0026004867326120012004c0050ce60022007c00f00220464a6c801a801f003c008c005004a000c9ad400f823200442d48019001e008400bcc5302b2002a008c01f198a041c2788017176a001401187870022535c00687010e3a1c5465592c716f233dc2f083e718f2) (ReplayFast.packedGroup 2 0x400380050afa0024006800300261f7c0cd800a801b002400280030372057c003400b80065422004c02115da056c003c0050fbe0054003800b02b230fa003c0050fbe004427880150012003c0108cff0026001c0848bb505a2041c006856317be00e200ac0150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35068 : (runProg 6 (evenMask 217) (s35068,get4 s35068 0) p35068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h60 h64 h78 h79 h95 h96 h106 h120 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35068 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7200,(R u1 Z9 1)⟩,⟨Z952,Z4676,Z952,Z952⟩,⟨Z1816,Z5501,Z1816,Z1816⟩,⟨(R Z2451 u79 79),Z6502,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),Z3651,Z7470,(R u13 (R u1 Z186 1) 13)⟩,⟨Z1119,(R Z4811 u78 78),Z1119,Z1119⟩,⟨Z1975,(R Z5694 u120 120),Z1975,Z1975⟩,⟨Z2645,Z6743,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R Z7658 u95 95),(R u65 Z427 65)⟩,⟨Z1319,Z5096,Z1319,Z1319⟩,⟨(R u106 Z2163 106),Z5852,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2806,(R Z6892 u95 95),Z2806,Z2806⟩⟩,⟨⟨Z667,Z4346,Z7833,Z667⟩,⟨(R u96 Z1527 96),(R Z5303 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2316,Z6190,Z2316,Z2316⟩,⟨(R u57 Z3015 57),Z7031,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R Z7239 u95 95),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4720 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5537,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2469,Z6562,Z2469,Z2469⟩⟩,⟨⟨Z270,Z3718,Z7508,Z270⟩,⟨Z1155,(R Z4843 u78 78),Z1155,Z1155⟩,⟨Z2013,Z5727,Z2013,Z2013⟩,⟨(R u60 Z2683 60),Z6787,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨Z523,(R Z3994 u78 78),(R Z7703 u95 95),Z523⟩,⟨Z1347,Z5159,Z1347,Z1347⟩,⟨(R u106 Z2183 106),Z5982,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2866,Z6935,Z2866,Z2866⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),Z4400,(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u15 Z1570 15),Z5339,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2364,(R Z6316 u95 95),Z2364,Z2364⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7076,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,Z7276,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4767 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z5570,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2501 u128 128),Z6638,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3763,Z7582,(R Z329 u79 79)⟩,⟨(R Z1208 u32 32),(R (R Z4872 u78 78) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2038,Z5795,Z2038,Z2038⟩,⟨(R u117 Z2738 117),Z6825,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4046 u78 78),(R Z7739 u95 95),(R u4 Z564 4)⟩,⟨(R Z1390 u95 95),(R Z5189 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2220,Z6054,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6978,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4520,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2402,Z6374,Z2402,Z2402⟩,⟨(R u64 Z3221 64),Z7118,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3594,(R Z7435 u95 95),(R u68 Z162 68)⟩,⟨Z1093,(R Z4788 u78 78),Z1093,Z1093⟩,⟨Z1948,Z5672,Z1948,Z1948⟩,⟨Z2598,Z6702,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),Z3806,Z7637,(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R Z4892 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),Z5826,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2755 53),(R Z6852 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u13 Z619 13),(R Z4237 u120 120),Z7797,(R u13 Z619 13)⟩,⟨(R Z1495 u95 95),Z5233,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R Z7003 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z899,Z4620,Z899,Z899⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u15 Z2419 15),Z6442,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u64 Z3278 64),Z7155,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3412,Z7217,(R u1 Z17 1)⟩,⟨Z966,Z4690,Z966,Z966⟩,⟨(R u4 Z1825 4),Z5508,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2456,Z6520,Z2456,Z2456⟩⟩,⟨⟨(R u65 Z213 65),Z3677,Z7476,(R u65 Z213 65)⟩,⟨Z1124,(R Z4817 u78 78),Z1124,Z1124⟩,⟨Z1984,(R Z5703 u120 120),Z1984,Z1984⟩,⟨Z2649,Z6749,Z2649,Z2649⟩⟩,⟨⟨Z461,Z3878,Z7674,Z461⟩,⟨Z1328,Z5107,Z1328,Z1328⟩,⟨(R u106 Z2169 106),(R Z5859 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u53 Z2817 53),Z6902,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z671,(R Z4354 u120 120),Z7838,Z671⟩,⟨Z1535,Z5312,Z1535,Z1535⟩,⟨(R Z2345 u77 77),Z6214,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u121 Z3039 121),Z7040,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7245,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z4752 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5552,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 Z2473 64),(R Z6586 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3727,Z7528,(R Z279 u78 78)⟩,⟨Z1167,(R Z4848 u78 78),Z1167,Z1167⟩,⟨Z2021,Z5732,Z2021,Z2021⟩,⟨(R (R Z2714 u120 120) u124 124),Z6791,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨Z543,(R Z4018 u78 78),Z7714,Z543⟩,⟨Z1364,(R Z5168 u120 120),Z1364,Z1364⟩,⟨(R u106 Z2187 106),Z5998,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u64 Z2879 64),Z6941,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 (R u13 Z720 13) 15),Z4416,(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R u96 Z1644 96),Z5366,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 Z2375 106),Z6330,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3158,Z7080,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3550,Z7283,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4772 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z5576,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2506 u128 128),Z6654,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z334,Z3780,Z7586,Z334⟩,⟨(R u96 Z1219 96),(R Z4877 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2055,Z5801,Z2055,Z2055⟩,⟨(R u117 Z2742 117),(R Z6830 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4134,Z7761,(R u68 Z580 68)⟩,⟨Z1394,Z5201,Z1394,Z1394⟩,⟨Z2224,Z6074,Z2224,Z2224⟩,⟨(R u121 Z2939 121),(R Z6983 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4538 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨Z2406,Z6388,Z2406,Z2406⟩,⟨(R (R Z3259 u95 95) u128 128),Z7124,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3625,(R Z7444 u95 95),(R u68 Z166 68)⟩,⟨Z1101,(R Z4794 u78 78),Z1101,Z1101⟩,⟨Z1961,Z5678,Z1961,Z1961⟩,⟨Z2602,Z6724,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3830,Z7641,(R u68 Z372 68)⟩,⟨Z1282,(R Z4897 u78 78),Z1282,Z1282⟩,⟨(R u57 Z2097 57),(R Z5833 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2759 53),Z6867,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u13 Z655 13),Z4250,Z7805,(R u13 Z655 13)⟩,⟨(R (R Z1499 u77 77) u95 95),(R Z5264 u120 120),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u60 Z2248 60),Z6138,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u121 Z2979 121),(R Z7007 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z913,(R Z4636 u120 120),Z913,Z913⟩,⟨Z1787,(R Z5484 u120 120),Z1787,Z1787⟩,⟨Z2429,Z6456,Z2429,Z2429⟩,⟨Z3331,Z7161,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7225,(R u65 Z22 65)⟩,⟨Z970,Z4702,Z970,Z970⟩,⟨(R u4 Z1833 4),Z5525,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2461,(R Z6536 u95 95),Z2461,Z2461⟩⟩,⟨⟨Z243,Z3684,Z7481,Z243⟩,⟨Z1128,(R Z4821 u78 78),Z1128,Z1128⟩,⟨Z2001,Z5718,Z2001,Z2001⟩,⟨Z2665,Z6758,Z2665,Z2665⟩⟩,⟨⟨(R u106 Z476 106),Z3884,Z7683,(R u106 Z476 106)⟩,⟨Z1335,Z5113,Z1335,Z1335⟩,⟨(R u106 Z2175 106),Z5868,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u53 Z2821 53),(R Z6908 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 (R u13 Z708 13) 15),Z4366,Z7849,(R u15 (R u13 Z708 13) 15)⟩,⟨Z1544,Z5325,Z1544,Z1544⟩,⟨Z2350,Z6226,Z2350,Z2350⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7048,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3501,Z7254,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4757 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨Z2484,Z6602,Z2484,Z2484⟩⟩,⟨⟨Z291,Z3735,Z7561,Z291⟩,⟨(R Z1179 u95 95),(R Z4853 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2025,(R Z5739 u120 120),Z2025,Z2025⟩,⟨(R (R Z2718 u120 120) u124 124),Z6802,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4028 u78 78),Z7721,(R u4 Z548 4)⟩,⟨Z1370,Z5177,Z1370,Z1370⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z6948,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z724 15),Z4490,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5390,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u106 Z2380 106),Z6340,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3203,Z7096,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,Z7409,(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4777 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1929,(R Z5582 u120 120),Z1929,Z1929⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3786,(R Z7601 u95 95),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z4882 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R Z5813 u120 120),Z2061,Z2061⟩,⟨(R u117 Z2747 117),(R Z6839 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4174 u120 120),(R Z7782 u95 95),(R u68 Z587 68)⟩,⟨(R u96 Z1421 96),Z5208,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6990,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,Z4552,Z864,Z864⟩,⟨(R Z1736 u42 42),(R Z5427 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u15 Z2411 15),Z6406,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7131,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,(R Z7455 u95 95),(R u68 Z170 68)⟩,⟨Z1108,(R Z4799 u78 78),Z1108,Z1108⟩,⟨Z1965,(R Z5683 u120 120),Z1965,Z1965⟩,⟨Z2609,Z6733,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z379 68),Z3839,Z7646,(R u68 Z379 68)⟩,⟨Z1300,Z5064,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5839 u120 120),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2763 53),Z6872,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u13 Z659 13),Z4282,Z7818,(R u13 Z659 13)⟩,⟨Z1507,Z5283,Z1507,Z1507⟩,⟨(R u106 Z2272 106),Z6154,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7016,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z917,Z4652,Z917,Z917⟩,⟨Z1796,(R Z5490 u120 120),Z1796,Z1796⟩,⟨Z2435,Z6470,Z2435,Z2435⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,Z7232,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z4716 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z5531,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2465,Z6550,Z2465,Z2465⟩⟩,⟨⟨Z251,Z3691,Z7490,Z251⟩,⟨Z1137,(R Z4838 u78 78),Z1137,Z1137⟩,⟨Z2008,Z5723,Z2008,Z2008⟩,⟨Z2670,Z6782,Z2670,Z2670⟩⟩,⟨⟨(R u15 Z500 15),(R Z3984 u78 78),Z7695,(R u15 Z500 15)⟩,⟨Z1339,Z5142,Z1339,Z1339⟩,⟨(R u106 Z2179 106),Z5962,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u117 Z2845 117),Z6913,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z712 15),Z4388,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1566,Z5332,Z1566,Z1566⟩,⟨Z2357,Z6306,Z2357,Z2357⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3530,(R Z7262 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4762 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z5564,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2491,Z6618,Z2491,Z2491⟩⟩,⟨⟨Z310,Z3743,Z7576,Z310⟩,⟨Z1186,(R Z4858 u78 78),Z1186,Z1186⟩,⟨Z2029,Z5752,Z2029,Z2029⟩,⟨(R u53 Z2732 53),Z6818,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4035 u78 78) u120 120),Z7728,(R u4 Z557 4)⟩,⟨Z1381,Z5182,Z1381,Z1381⟩,⟨Z2210,Z6034,Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z6967,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z771,(R Z4500 u120 120),Z771,Z771⟩,⟨(R (R u96 Z1658 96) u128 128),Z5402,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2388,Z6358,Z2388,Z2388⟩,⟨(R Z3207 u128 128),(R Z7109 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,Z7428,(R u4 Z157 4)⟩,⟨Z1082,(R Z4782 u78 78),Z1082,Z1082⟩,⟨Z1939,Z5657,Z1939,Z1939⟩,⟨Z2576,Z6682,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z351 4),Z3792,Z7625,(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R Z4887 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2077 u120 120),Z5821,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2751 117),Z6845,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),Z4198,(R Z7789 u95 95),(R u15 (R u13 Z602 13) 15)⟩,⟨(R u96 Z1432 96),Z5221,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6998,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z887,Z4604,Z887,Z887⟩,⟨(R u106 Z1749 106),(R Z5450 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2415,Z6426,Z2415,Z2415⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7135,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3644,(R Z7459 u95 95),(R u68 Z174 68)⟩,⟨Z1115,(R Z4805 u78 78),Z1115,Z1115⟩,⟨Z1971,(R Z5689 u120 120),Z1971,Z1971⟩,⟨Z2623,Z6737,Z2623,Z2623⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z3861,Z7650,(R u13 (R u1 Z392 1) 13)⟩,⟨Z1310,(R Z5084 u120 120),Z1310,Z1310⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2787 117),Z6879,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z663,(R Z4298 u120 120),Z7823,Z663⟩,⟨Z1517,(R Z5294 u120 120),Z1517,Z1517⟩,⟨(R u106 Z2281 106),Z6174,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3010 57),Z7023,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z940,Z4668,Z940,Z940⟩,⟨Z1808,(R Z5495 u120 120),Z1808,Z1808⟩,⟨Z2444,Z6482,Z2444,Z2444⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7204,(R u1 Z12 1)⟩,⟨Z956,(R Z4678 u120 120),Z956,Z956⟩,⟨Z1817,Z5502,Z1817,Z1817⟩,⟨(R Z2452 u79 79),Z6506,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3671,Z7471,(R u65 Z202 65)⟩,⟨Z1121,(R Z4812 u78 78),Z1121,Z1121⟩,⟨Z1976,Z5697,Z1976,Z1976⟩,⟨Z2646,Z6744,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),Z3875,Z7662,(R u65 Z428 65)⟩,⟨Z1320,(R Z5098 u120 120),Z1320,Z1320⟩,⟨(R u106 Z2164 106),Z5855,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2807 53),Z6895,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z668,Z4350,Z7834,Z668⟩,⟨(R u96 Z1528 96),Z5305,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2322,Z6202,Z2322,Z2322⟩,⟨(R u121 Z3036 121),Z7032,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,Z7241,(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z4730,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),(R Z5538 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2470 64),(R Z6570 u95 95),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3719,Z7509,(R Z275 u78 78)⟩,⟨Z1158,(R Z4844 u78 78),Z1158,Z1158⟩,⟨Z2014,(R Z5728 u120 120),Z2014,Z2014⟩,⟨(R u60 Z2684 60),Z6788,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨Z535,(R Z4004 u78 78),Z7706,Z535⟩,⟨Z1349,Z5160,Z1349,Z1349⟩,⟨(R u106 Z2184 106),Z5986,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u64 Z2876 64),(R Z6937 u95 95),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 (R u13 Z717 13) 15),(R Z4406 u120 120),(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨(R u15 Z1572 15),Z5352,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2368,Z6318,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3543,Z7279,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4768 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),Z5571,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2503 u128 128),Z6642,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z330,Z3775,Z7583,Z330⟩,⟨(R u96 Z1210 96),(R Z4874 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2044,Z5797,Z2044,Z2044⟩,⟨(R u117 Z2739 117),Z6826,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4047 u78 78),Z7745,(R u4 Z566 4)⟩,⟨Z1391,Z5192,Z1391,Z1391⟩,⟨Z2221,Z6058,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z6979,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4524,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5413 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z6378,Z2403,Z2403⟩,⟨Z3237,(R Z7119 u95 95),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3596,Z7437,(R u68 Z163 68)⟩,⟨Z1095,(R Z4791 u78 78),Z1095,Z1095⟩,⟨Z1954,Z5673,Z1954,Z1954⟩,⟨Z2599,Z6716,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z366 68),Z3808,Z7638,(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),(R Z4893 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),Z5827,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2756 53),(R Z6854 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u13 Z624 13),(R Z4238 u120 120),Z7800,(R u13 Z624 13)⟩,⟨(R (R Z1496 u77 77) u95 95),Z5234,(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨Z2240,Z6126,Z2240,Z2240⟩,⟨(R u57 Z2955 57),(R Z7004 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,Z4626,Z901,Z901⟩,⟨Z1768,Z5474,Z1768,Z1768⟩,⟨(R u15 Z2420 15),Z6450,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7156,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z7218 u95 95),(R u1 Z18 1)⟩,⟨Z967,Z4692,Z967,Z967⟩,⟨(R u4 Z1827 4),Z5521,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2457 64),Z6522,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3680,Z7477,(R u65 Z214 65)⟩,⟨Z1125,(R Z4818 u78 78),Z1125,Z1125⟩,⟨Z1986,(R Z5704 u120 120),Z1986,Z1986⟩,⟨Z2660,Z6751,Z2660,Z2660⟩⟩,⟨⟨(R Z462 u42 42),Z3881,Z7675,(R Z462 u42 42)⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨(R u106 Z2171 106),Z5862,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u53 Z2818 53),Z6904,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z672,(R Z4355 u120 120),Z7840,Z672⟩,⟨(R u96 Z1537 96),Z5313,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2346 u77 77),Z6218,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u121 Z3040 121),Z7042,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7246,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4753 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5554,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2474 64),(R Z6588 u95 95),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3729,(R Z7533 u95 95),(R Z280 u78 78)⟩,⟨(R Z1176 u95 95),(R Z4850 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2022,(R Z5734 u120 120),Z2022,Z2022⟩,⟨(R Z2715 u120 120),Z6796,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4023 u78 78),Z7715,(R Z544 u79 79)⟩,⟨Z1365,Z5172,Z1365,Z1365⟩,⟨(R u106 Z2188 106),Z6002,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2882,Z6942,Z2882,Z2882⟩⟩,⟨⟨(R u15 (R u13 Z721 13) 15),Z4418,(R u15 (R u13 Z721 13) 15),(R u15 (R u13 Z721 13) 15)⟩,⟨(R u96 Z1646 96),(R Z5369 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2376,Z6334,Z2376,Z2376⟩,⟨(R u64 Z3170 64),Z7085,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,Z7285,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4773 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z5577 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6658,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3782,(R Z7588 u95 95),(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),(R Z4878 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2056,(R Z5807 u120 120),Z2056,Z2056⟩,⟨(R u117 Z2743 117),Z6831,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4142,Z7766,(R u68 Z581 68)⟩,⟨(R u60 Z1398 60),(R Z5204 u120 120),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2225,Z6077,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6985,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4540 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z5422,Z1724,Z1724⟩,⟨(R u15 Z2408 15),Z6390,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7125,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3632,Z7447,(R u68 Z167 68)⟩,⟨Z1103,(R (R Z4795 u78 78) u120 120),Z1103,Z1103⟩,⟨Z1962,Z5679,Z1962,Z1962⟩,⟨Z2605,Z6725,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z373 68),Z3831,(R Z7643 u95 95),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z4899 u78 78) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5834 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z6869,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u13 Z656 13),Z4252,Z7806,(R u13 Z656 13)⟩,⟨Z1500,Z5266,Z1500,Z1500⟩,⟨(R Z2264 u42 42),Z6142,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7009,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z914,Z4644,Z914,Z914⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨Z2430,(R Z6458 u95 95),Z2430,Z2430⟩,⟨Z3337,Z7163,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z7227,(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z4704,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z5526,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2462 64),Z6538,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z248,Z3686,Z7483,Z248⟩,⟨Z1129,(R (R Z4822 u78 78) u120 120),Z1129,Z1129⟩,⟨Z2002,Z5719,Z2002,Z2002⟩,⟨Z2666,Z6760,Z2666,Z2666⟩⟩,⟨⟨(R u106 Z482 106),Z3885,Z7685,(R u106 Z482 106)⟩,⟨Z1336,Z5114,Z1336,Z1336⟩,⟨(R u106 Z2176 106),(R Z5871 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u53 Z2822 53),Z6910,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 (R u13 Z709 13) 15),Z4368,(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R Z1551 u78 78),Z5326,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2351,Z6294,Z2351,Z2351⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7049,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,(R Z7259 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4759 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5560,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2485,Z6606,Z2485,Z2485⟩⟩,⟨⟨Z297,Z3737,Z7567,Z297⟩,⟨(R Z1180 u95 95),(R Z4854 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R u53 Z2722 53),Z6803,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4031 u78 78),Z7723,(R u4 Z551 4)⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z6953,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z725 15),Z4492,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5393 u120 120),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2382,Z6342,Z2382,Z2382⟩,⟨Z3204,(R Z7098 u95 95),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,Z7412,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4778 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R Z5583 u120 120),Z1931,Z1931⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6674,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3787,(R Z7602 u95 95),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z4883 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,Z5816,Z2065,Z2065⟩,⟨(R u117 Z2748 117),Z6842,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4182,(R Z7785 u95 95),(R u68 Z589 68)⟩,⟨(R u96 Z1425 96),Z5213,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2232,Z6086,Z2232,Z2232⟩,⟨(R u121 Z2944 121),(R Z6992 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z877,Z4592,Z877,Z877⟩,⟨(R Z1738 u42 42),Z5429,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2412,(R Z6414 u95 95),Z2412,Z2412⟩,⟨(R u64 Z3266 64),Z7132,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,(R Z7456 u95 95),(R u68 Z171 68)⟩,⟨Z1110,(R Z4801 u78 78),Z1110,Z1110⟩,⟨Z1966,Z5685,Z1966,Z1966⟩,⟨Z2610,Z6734,Z2610,Z2610⟩⟩,⟨⟨Z384,Z3840,Z7647,Z384⟩,⟨Z1302,Z5067,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5841,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2784 117),Z6874,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u13 Z660 13),Z4286,Z7819,(R u13 Z660 13)⟩,⟨Z1508,(R Z5288 u120 120),Z1508,Z1508⟩,⟨Z2273,Z6156,Z2273,Z2273⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7017,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨Z1799,Z5492,Z1799,Z1799⟩,⟨Z2438,Z6474,Z2438,Z2438⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,Z7235,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z4717 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z5533,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2466 64),Z6554,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z254,Z3694,Z7499,Z254⟩,⟨Z1146,(R Z4840 u78 78),Z1146,Z1146⟩,⟨Z2010,Z5724,Z2010,Z2010⟩,⟨(R u60 Z2671 60),Z6783,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u15 Z512 15),(R Z3986 u78 78),(R Z7699 u95 95),(R u15 Z512 15)⟩,⟨Z1340,(R Z5144 u120 120),Z1340,Z1340⟩,⟨(R u106 Z2180 106),Z5970,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u117 Z2846 117),Z6914,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z713 15),Z4390,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1567 15),Z5333,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7263 u95 95),Z88⟩,⟨Z1018,(R Z4763 u78 78),Z1018,Z1018⟩,⟨(R u117 Z1900 117),Z5565,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2493,Z6622,Z2493,Z2493⟩⟩,⟨⟨Z317,Z3746,Z7578,Z317⟩,⟨Z1195,(R Z4868 u78 78),Z1195,Z1195⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,⟨(R u53 Z2735 53),Z6819,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4036 u78 78) u120 120),Z7730,(R u4 Z560 4)⟩,⟨Z1387,Z5185,Z1387,Z1387⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4506,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1663 1),Z5403,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2391 106),Z6362,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3208 u128 128),Z7112,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3589,Z7430,(R u4 Z158 4)⟩,⟨Z1087,(R Z4783 u78 78),Z1087,Z1087⟩,⟨Z1942,(R Z5659 u120 120),Z1942,Z1942⟩,⟨Z2581,Z6690,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z352 4),Z3801,Z7630,(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R Z4888 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,Z5822,Z2078,Z2078⟩,⟨(R u117 Z2752 117),Z6846,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),Z4206,(R Z7791 u95 95),(R u15 (R u13 Z603 13) 15)⟩,⟨(R Z1444 u124 124),Z5227,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6999,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z888,(R Z4606 u120 120),Z888,Z888⟩,⟨(R u106 Z1752 106),Z5452,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u15 Z2416 15),Z6430,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u64 Z3272 64),(R Z7140 u95 95),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z175,Z3645,Z7462,Z175⟩,⟨Z1116,(R Z4806 u78 78),Z1116,Z1116⟩,⟨Z1972,Z5691,Z1972,Z1972⟩,⟨Z2634,Z6738,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7653 u95 95),(R u65 Z415 65)⟩,⟨Z1311,Z5086,Z1311,Z1311⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2788 117),Z6884,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z664,Z4306,Z7824,Z664⟩,⟨Z1518,Z5296,Z1518,Z1518⟩,⟨(R Z2293 u124 124),Z6178,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3011 57),Z7025,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z941,Z4670,Z941,Z941⟩,⟨Z1813,Z5497,Z1813,Z1813⟩,⟨Z2448,Z6486,Z2448,Z2448⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3380,Z7205,(R u1 Z13 1)⟩,⟨Z961,(R Z4680 u120 120),Z961,Z961⟩,⟨Z1818,(R Z5504 u120 120),Z1818,Z1818⟩,⟨(R Z2453 u79 79),Z6510,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z207 65),Z3674,Z7474,(R u65 Z207 65)⟩,⟨Z1122,(R Z4814 u78 78),Z1122,Z1122⟩,⟨Z1977,(R Z5698 u120 120),Z1977,Z1977⟩,⟨Z2647,Z6745,Z2647,Z2647⟩⟩,⟨⟨(R Z436 u77 77),Z3876,Z7667,(R Z436 u77 77)⟩,⟨Z1325,Z5100,Z1325,Z1325⟩,⟨(R u106 Z2166 106),Z5856,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2809 53),Z6897,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z669,Z4352,Z7835,Z669⟩,⟨(R u96 Z1530 96),(R Z5308 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2342,Z6206,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z7034,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7242,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z4732,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u64 Z2471 64),(R Z6578 u95 95),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3721,Z7510,(R Z276 u78 78)⟩,⟨Z1161,(R (R Z4845 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2018,Z5730,Z2018,Z2018⟩,⟨Z2695,Z6789,Z2695,Z2695⟩⟩,⟨⟨(R Z540 u79 79),(R Z4008 u78 78),Z7712,(R Z540 u79 79)⟩,⟨Z1358,Z5163,Z1358,Z1358⟩,⟨(R u106 Z2185 106),Z5990,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u64 Z2877 64),Z6939,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 (R u13 Z718 13) 15),(R Z4408 u120 120),(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R u15 Z1573 15),Z5356,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2370 u42 42),Z6322,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7078,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,Z7280,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4769 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z5572,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2504 u128 128),Z6646,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z3776,Z7584,(R Z332 u79 79)⟩,⟨(R u96 Z1213 96),(R Z4875 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2052,(R Z5798 u120 120),Z2052,Z2052⟩,⟨(R u117 Z2740 117),Z6827,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4048 u78 78),Z7754,(R u68 Z574 68)⟩,⟨(R Z1392 u95 95),Z5193,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2222,(R Z6066 u95 95),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6980,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4528,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5414 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,Z6382,Z2404,Z2404⟩,⟨Z3254,Z7122,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3613,Z7440,(R u68 Z164 68)⟩,⟨Z1098,(R Z4792 u78 78),Z1098,Z1098⟩,⟨Z1955,Z5675,Z1955,Z1955⟩,⟨Z2600,Z6718,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z367 68),Z3809,Z7639,(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z4894 u78 78) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z5828 u120 120),Z2083,Z2083⟩,⟨(R u53 Z2757 53),Z6860,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u13 Z653 13),(R Z4240 u120 120),Z7801,(R u13 Z653 13)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z5254 u120 120),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2241,Z6130,Z2241,Z2241⟩,⟨(R u121 Z2977 121),(R Z7005 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z908,Z4632,Z908,Z908⟩,⟨Z1773,(R Z5477 u120 120),Z1773,Z1773⟩,⟨(R u15 Z2421 15),Z6453,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3319,Z7159,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,Z7221,(R u65 Z20 65)⟩,⟨Z968,(R Z4694 u120 120),Z968,Z968⟩,⟨(R u4 Z1828 4),Z5523,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2459,Z6526,Z2459,Z2459⟩⟩,⟨⟨(R Z225 u77 77),Z3682,Z7479,(R Z225 u77 77)⟩,⟨Z1126,(R Z4819 u78 78),Z1126,Z1126⟩,⟨Z1995,Z5707,Z1995,Z1995⟩,⟨Z2661,Z6753,Z2661,Z2661⟩⟩,⟨⟨(R Z464 u42 42),Z3882,Z7680,(R Z464 u42 42)⟩,⟨Z1331,Z5110,Z1331,Z1331⟩,⟨(R u106 Z2173 106),(R Z5864 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u53 Z2819 53),Z6905,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R Z4356 u120 120),Z7844,(R u15 (R u13 Z706 13) 15)⟩,⟨(R u96 Z1539 96),Z5319,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2347 u77 77),Z6220,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3041 121),(R Z7044 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,(R Z7248 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4754 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z5555 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2481,(R Z6592 u95 95),Z2481,Z2481⟩⟩,⟨⟨Z281,Z3732,Z7550,Z281⟩,⟨(R Z1177 u95 95),(R Z4851 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2023,Z5736,Z2023,Z2023⟩,⟨(R Z2716 u124 124),Z6798,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4026 u78 78),Z7716,(R Z545 u79 79)⟩,⟨Z1367,(R Z5174 u120 120),Z1367,Z1367⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z6943,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z722 15),Z4420,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1649 96),Z5371,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2377,Z6336,Z2377,Z2377⟩,⟨(R u64 Z3174 64),Z7087,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,Z7287,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),(R Z4775 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6660,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3783,(R Z7599 u95 95),(R u4 Z339 4)⟩,⟨(R Z1231 u120 120),(R (R Z4879 u78 78) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2058,Z5809,Z2058,Z2058⟩,⟨(R u117 Z2744 117),Z6833,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4158,(R Z7776 u95 95),(R u68 Z583 68)⟩,⟨(R u60 Z1410 60),Z5206,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2226,Z6078,Z2226,Z2226⟩,⟨(R u121 Z2941 121),Z6986,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4546,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),Z5423,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2409,Z6394,Z2409,Z2409⟩,⟨(R (R Z3261 u95 95) u128 128),Z7126,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,Z7448,(R u68 Z168 68)⟩,⟨Z1104,(R Z4797 u78 78),Z1104,Z1104⟩,⟨Z1963,Z5680,Z1963,Z1963⟩,⟨Z2607,Z6727,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z377 68),Z3835,Z7644,(R u68 Z377 68)⟩,⟨Z1296,(R (R Z4900 u78 78) u120 120),Z1296,Z1296⟩,⟨(R Z2105 u42 42),Z5837,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2761 53),Z6870,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u13 Z657 13),Z4254,Z7810,(R u13 Z657 13)⟩,⟨Z1505,Z5278,Z1505,Z1505⟩,⟨(R u106 Z2269 106),Z6146,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2981 121),Z7010,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z915,Z4646,Z915,Z915⟩,⟨Z1789,Z5487,Z1789,Z1789⟩,⟨Z2432,Z6462,Z2432,Z2432⟩,⟨Z3339,Z7165,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7228,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z5527,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2463,Z6542,Z2463,Z2463⟩⟩,⟨⟨Z249,Z3689,Z7484,Z249⟩,⟨Z1134,(R Z4824 u78 78),Z1134,Z1134⟩,⟨Z2003,Z5720,Z2003,Z2003⟩,⟨Z2667,Z6780,Z2667,Z2667⟩⟩,⟨⟨(R Z487 u78 78),(R Z3978 u78 78),(R Z7688 u95 95),(R Z487 u78 78)⟩,⟨Z1337,Z5132,Z1337,Z1337⟩,⟨(R u106 Z2177 106),Z5954,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2843 117),Z6911,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4376,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1564,Z5328,Z1564,Z1564⟩,⟨Z2352,Z6298,Z2352,Z2352⟩,⟨(R u60 Z3072 60),Z7051,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3506,(R Z7260 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4760 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),Z5561,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2487,Z6610,Z2487,Z2487⟩⟩,⟨⟨(R u15 Z301 15),Z3738,Z7568,(R u15 Z301 15)⟩,⟨(R Z1181 u95 95),(R (R Z4855 u78 78) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2027,(R Z5748 u120 120),Z2027,Z2027⟩,⟨(R u53 Z2723 53),(R Z6809 u95 95),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4032 u78 78),Z7724,(R u4 Z554 4)⟩,⟨Z1376,(R Z5179 u120 120),Z1376,Z1376⟩,⟨Z2204,Z6022,Z2204,Z2204⟩,⟨(R u57 Z2928 57),(R Z6962 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z758,Z4496,Z758,Z758⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5399 u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u106 Z2385 106),Z6350,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3205 u128 128),Z7107,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3577,(R Z7414 u95 95),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z4779 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,Z5586,Z1935,Z1935⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6676,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3789,(R Z7603 u95 95),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z4884 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,Z5817,Z2067,Z2067⟩,⟨(R u117 Z2749 117),Z6843,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4183,(R Z7787 u95 95),(R u68 Z590 68)⟩,⟨(R u96 Z1426 96),(R Z5218 u120 120),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6995,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z882,Z4596,Z882,Z882⟩,⟨(R u106 Z1743 106),Z5430,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2413,Z6418,Z2413,Z2413⟩,⟨(R u64 Z3267 64),Z7133,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3641,(R Z7457 u95 95),(R u68 Z172 68)⟩,⟨Z1113,(R Z4802 u78 78),Z1113,Z1113⟩,⟨Z1968,Z5687,Z1968,Z1968⟩,⟨Z2611,Z6735,Z2611,Z2611⟩⟩,⟨⟨Z387,Z3854,Z7648,Z387⟩,⟨Z1305,Z5072,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5842,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2785 117),Z6876,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u13 Z661 13),Z4290,Z7820,(R u13 Z661 13)⟩,⟨Z1509,Z5290,Z1509,Z1509⟩,⟨Z2275,Z6158,Z2275,Z2275⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7019,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z935,(R Z4658 u120 120),Z935,Z935⟩,⟨Z1802,Z5493,Z1802,Z1802⟩,⟨Z2439,Z6478,Z2439,Z2439⟩,⟨Z3353,Z7190,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,Z7236,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z4718 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5534,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2467,Z6556,Z2467,Z2467⟩⟩,⟨⟨Z258,Z3696,Z7501,Z258⟩,⟨Z1151,(R Z4841 u78 78),Z1151,Z1151⟩,⟨Z2011,Z5725,Z2011,Z2011⟩,⟨(R u60 Z2675 60),(R Z6784 u95 95),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z517,(R Z3987 u78 78),(R Z7700 u95 95),Z517⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨(R u106 Z2181 106),Z5974,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z714 15),Z4392,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1568,(R Z5336 u120 120),Z1568,Z1568⟩,⟨Z2362,Z6312,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7072,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,Z7274,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4764 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5567,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2495,Z6630,Z2495,Z2495⟩⟩,⟨⟨Z323,Z3749,(R Z7579 u95 95),Z323⟩,⟨Z1198,(R Z4869 u78 78),Z1198,Z1198⟩,⟨Z2032,(R Z5792 u120 120),Z2032,Z2032⟩,⟨(R u53 Z2736 53),(R Z6820 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4042 u78 78),(R Z7737 u95 95),(R u4 Z561 4)⟩,⟨(R Z1388 u95 95),Z5186,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2215,Z6046,Z2215,Z2215⟩,⟨(R u121 Z2933 121),(R Z6973 u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4508,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1680,(R Z5404 u120 120),Z1680,Z1680⟩,⟨(R Z2398 u78 78),(R Z6366 u95 95),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3209,Z7114,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3591,Z7431,(R u68 Z160 68)⟩,⟨Z1088,(R Z4784 u78 78),Z1088,Z1088⟩,⟨Z1943,Z5661,Z1943,Z1943⟩,⟨Z2582,Z6692,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z353 4),Z3803,Z7633,(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z4889 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u120 120),Z5823,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2753,(R Z6850 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u13 Z609 13),Z4222,(R Z7792 u95 95),(R u13 Z609 13)⟩,⟨(R u13 Z1450 13),Z5228,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7001 u95 95),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z890,(R Z4608 u120 120),Z890,Z890⟩,⟨(R u106 Z1755 106),Z5453,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u15 Z2417 15),Z6434,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7141 u95 95),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3647,Z7464,(R u1 Z176 1)⟩,⟨Z1117,(R Z4808 u78 78),Z1117,Z1117⟩,⟨Z1973,Z5692,Z1973,Z1973⟩,⟨Z2635,(R Z6739 u95 95),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R Z7654 u95 95),(R u65 Z421 65)⟩,⟨Z1313,Z5087,Z1313,Z1313⟩,⟨(R u121 Z2126 121),(R Z5848 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2789 117),Z6886,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z665,Z4310,Z7825,Z665⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨Z2295,Z6182,Z2295,Z2295⟩,⟨(R u57 Z3013 57),Z7027,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z942,Z4672,Z942,Z942⟩,⟨Z1814,Z5498,Z1814,Z1814⟩,⟨(R Z2449 u79 79),Z6494,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7216,(R u1 Z15 1)⟩,⟨Z964,Z4686,Z964,Z964⟩,⟨(R u4 Z1822 4),(R Z5505 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7475,(R u65 Z208 65)⟩,⟨Z1123,(R Z4815 u78 78),Z1123,Z1123⟩,⟨Z1982,Z5700,Z1982,Z1982⟩,⟨Z2648,Z6746,Z2648,Z2648⟩⟩,⟨⟨Z440,Z3877,Z7671,Z440⟩,⟨Z1326,Z5101,Z1326,Z1326⟩,⟨(R u106 Z2167 106),(R Z5858 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2810 53),Z6898,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z670,(R Z4353 u120 120),Z7837,Z670⟩,⟨Z1533,(R Z5309 u120 120),Z1533,Z1533⟩,⟨(R Z2344 u77 77),Z6210,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 Z3038 121),Z7038,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7244,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z4751 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5551,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2472,(R Z6582 u95 95),Z2472,Z2472⟩⟩,⟨⟨Z277,Z3722,Z7520,Z277⟩,⟨Z1165,(R Z4847 u78 78),Z1165,Z1165⟩,⟨Z2020,Z5731,Z2020,Z2020⟩,⟨(R (R Z2713 u120 120) u124 124),Z6790,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4016 u78 78),Z7713,(R Z541 u79 79)⟩,⟨Z1363,Z5166,Z1363,Z1363⟩,⟨(R u106 Z2186 106),(R Z5994 u95 95),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2878,Z6940,Z2878,Z2878⟩⟩,⟨⟨(R u15 (R u13 Z719 13) 15),Z4414,(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨(R u96 Z1643 96),(R Z5359 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2374 u42 42),Z6326,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7079,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z7281,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4770 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),(R Z5573 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2505 u128 128),Z6647,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3778,Z7585,(R Z333 u79 79)⟩,⟨(R u96 Z1216 96),(R Z4876 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2053,Z5800,Z2053,Z2053⟩,⟨(R u117 Z2741 117),Z6829,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4122,Z7757,(R u68 Z577 68)⟩,⟨(R Z1393 u95 95),Z5194,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2223,Z6070,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4530,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨(R u15 Z2405 15),Z6386,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3258 u128 128),Z7123,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,Z7442,(R u68 Z165 68)⟩,⟨Z1100,(R Z4793 u78 78),Z1100,Z1100⟩,⟨Z1959,(R Z5676 u120 120),Z1959,Z1959⟩,⟨Z2601,(R Z6722 u95 95),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3823,Z7640,(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R Z4896 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2758 53),Z6861,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u13 Z654 13),Z4246,Z7803,(R u13 Z654 13)⟩,⟨(R Z1498 u77 77),Z5256,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2242,(R Z6134 u95 95),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7006 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z911,(R Z4634 u120 120),Z911,Z911⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨Z2428,Z6454,Z2428,Z2428⟩,⟨Z3323,Z7160,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7223,(R u65 Z21 65)⟩,⟨Z969,(R Z4696 u120 120),Z969,Z969⟩,⟨(R u4 Z1831 4),Z5524,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u64 Z2460 64),(R Z6534 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z228,Z3683,Z7480,Z228⟩,⟨Z1127,(R Z4820 u78 78),Z1127,Z1127⟩,⟨Z1998,Z5717,Z1998,Z1998⟩,⟨Z2662,(R Z6755 u95 95),Z2662,Z2662⟩⟩,⟨⟨(R Z466 u42 42),Z3883,Z7682,(R Z466 u42 42)⟩,⟨Z1334,(R Z5111 u120 120),Z1334,Z1334⟩,⟨(R u106 Z2174 106),(R Z5865 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2820 53),Z6907,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z4362,Z7846,(R u15 (R u13 Z707 13) 15)⟩,⟨(R u96 Z1541 96),(R Z5323 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2348,Z6222,Z2348,Z2348⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7047,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3500,Z7253,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4756 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,Z5557,Z1865,Z1865⟩,⟨Z2482,(R Z6594 u95 95),Z2482,Z2482⟩⟩,⟨⟨(R u15 Z290 15),Z3733,Z7555,(R u15 Z290 15)⟩,⟨Z1178,(R Z4852 u78 78),Z1178,Z1178⟩,⟨Z2024,Z5737,Z2024,Z2024⟩,⟨(R (R Z2717 u120 120) u124 124),Z6800,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z546,(R Z4027 u78 78),Z7720,Z546⟩,⟨Z1369,Z5176,Z1369,Z1369⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z6944,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4482,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5386 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u106 Z2379 106),Z6338,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,Z7091,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3570,Z7290,(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4776 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6662,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3784,(R Z7600 u95 95),(R u4 Z340 4)⟩,⟨Z1235,(R Z4881 u78 78),Z1235,Z1235⟩,⟨Z2060,(R Z5812 u120 120),Z2060,Z2060⟩,⟨(R u117 Z2745 117),Z6835,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4166,(R Z7779 u95 95),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5207,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2228,Z6079,Z2228,Z2228⟩,⟨(R u121 Z2942 121),Z6989,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,Z4548,Z859,Z859⟩,⟨Z1735,Z5424,Z1735,Z1735⟩,⟨(R u15 Z2410 15),Z6402,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3263 u95 95),(R Z7128 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,Z7449,(R u68 Z169 68)⟩,⟨Z1105,(R Z4798 u78 78),Z1105,Z1105⟩,⟨Z1964,Z5682,Z1964,Z1964⟩,⟨Z2608,Z6728,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z378 68),Z3837,Z7645,(R u68 Z378 68)⟩,⟨Z1299,(R Z4903 u78 78),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5838,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2762 53),Z6871,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u13 Z658 13),Z4258,Z7812,(R u13 Z658 13)⟩,⟨Z1506,(R Z5281 u120 120),Z1506,Z1506⟩,⟨(R u106 Z2270 106),Z6150,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7013,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z916,Z4648,Z916,Z916⟩,⟨Z1790,Z5488,Z1790,Z1790⟩,⟨Z2433,Z6466,Z2433,Z2433⟩,⟨Z3341,Z7167,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R Z7229 u95 95),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z4714 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),(R Z5528 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2464 64),Z6546,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z250,Z3690,Z7486,Z250⟩,⟨Z1135,(R Z4825 u78 78),Z1135,Z1135⟩,⟨Z2007,(R Z5721 u120 120),Z2007,Z2007⟩,⟨(R u60 Z2668 60),Z6781,(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨Z493,(R Z3982 u78 78),Z7692,Z493⟩,⟨Z1338,Z5139,Z1338,Z1338⟩,⟨(R u106 Z2178 106),Z5958,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u117 Z2844 117),Z6912,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z711 15),Z4380,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1565 15),Z5329,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2356,Z6302,Z2356,Z2356⟩,⟨(R u60 Z3076 60),Z7069,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,(R Z7261 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4761 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),(R Z5562 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2489,Z6614,Z2489,Z2489⟩⟩,⟨⟨Z304,Z3739,Z7574,Z304⟩,⟨Z1182,(R Z4857 u78 78),Z1182,Z1182⟩,⟨Z2028,(R Z5749 u120 120),Z2028,Z2028⟩,⟨(R u53 Z2725 53),Z6816,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4034 u78 78) u120 120),Z7725,(R u4 Z555 4)⟩,⟨Z1377,Z5181,Z1377,Z1377⟩,⟨Z2207,Z6030,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z6964,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4498 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5401,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u106 Z2386 106),Z6354,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3206 u128 128),Z7108,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3579,Z7424,(R u4 Z156 4)⟩,⟨Z1076,(R (R Z4780 u78 78) u120 120),Z1076,Z1076⟩,⟨Z1937,Z5655,Z1937,Z1937⟩,⟨Z2560,Z6678,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z347 4),Z3791,Z7621,(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),(R (R Z4885 u78 78) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,(R Z5819 u120 120),Z2071,Z2071⟩,⟨(R u117 Z2750 117),Z6844,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4186,(R Z7788 u95 95),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z5220,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2234,Z6094,Z2234,Z2234⟩,⟨Z2946,Z6997,Z2946,Z2946⟩⟩,⟨⟨Z885,Z4600,Z885,Z885⟩,⟨(R u106 Z1746 106),Z5449,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u15 Z2414 15),Z6422,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7134,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3642,(R Z7458 u95 95),(R u68 Z173 68)⟩,⟨Z1114,(R Z4804 u78 78),Z1114,Z1114⟩,⟨Z1970,Z5688,Z1970,Z1970⟩,⟨Z2613,Z6736,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7649,(R u1 Z389 1)⟩,⟨Z1308,Z5074,Z1308,Z1308⟩,⟨(R u121 Z2121 121),(R Z5843 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z6878,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u13 Z662 13),Z4294,Z7821,(R u13 Z662 13)⟩,⟨Z1510,Z5291,Z1510,Z1510⟩,⟨(R u106 Z2279 106),Z6162,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7020,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z938,(R Z4660 u120 120),Z938,Z938⟩,⟨Z1805,Z5494,Z1805,Z1805⟩,⟨Z2441,Z6480,Z2441,Z2441⟩,⟨Z3355,(R Z7193 u95 95),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3441,Z7238,(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z4719 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5535,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u64 Z2468 64),Z6558,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z264,Z3697,Z7502,Z264⟩,⟨Z1153,(R Z4842 u78 78),Z1153,Z1153⟩,⟨Z2012,Z5726,Z2012,Z2012⟩,⟨(R u60 Z2677 60),Z6785,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨Z522,(R Z3988 u78 78),(R Z7701 u95 95),Z522⟩,⟨Z1346,Z5158,Z1346,Z1346⟩,⟨(R u106 Z2182 106),Z5978,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u117 Z2848 117),Z6934,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4396,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u15 Z1569 15),Z5338,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2363,(R Z6314 u95 95),Z2363,Z2363⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7073 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3539,Z7275,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4766 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z5568 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2498,Z6634,Z2498,Z2498⟩⟩,⟨⟨(R Z328 u79 79),Z3756,Z7581,(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z4871 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,Z5794,Z2033,Z2033⟩,⟨(R u117 Z2737 117),Z6823,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4044 u78 78),(R Z7738 u95 95),(R u4 Z563 4)⟩,⟨(R Z1389 u95 95),(R Z5188 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2216,Z6050,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4512,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R Z5408 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3211,Z7116,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3593,Z7432,(R u68 Z161 68)⟩,⟨Z1090,(R Z4785 u78 78),Z1090,Z1090⟩,⟨Z1945,Z5662,Z1945,Z1945⟩,⟨Z2585,Z6694,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z361 68),Z3805,Z7636,(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R Z4890 u78 78) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),(R Z5824 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2754 53),(R Z6851 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),Z4230,(R Z7794 u95 95),(R u15 (R u13 Z615 13) 15)⟩,⟨Z1469,(R Z5231 u120 120),Z1469,Z1469⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z7002 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z895,Z4616,Z895,Z895⟩,⟨Z1761,(R Z5460 u120 120),Z1761,Z1761⟩,⟨Z2418,Z6438,Z2418,Z2418⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7143 u95 95),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),Z3649,Z7469,(R u13 (R u1 Z180 1) 13)⟩,⟨Z1118,(R (R Z4809 u78 78) u120 120),Z1118,Z1118⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨Z2639,Z6742,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R Z7656 u95 95),(R u65 Z422 65)⟩,⟨Z1316,Z5093,Z1316,Z1316⟩,⟨(R u121 Z2128 121),(R Z5849 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2805 u120 120),Z6888,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z666,Z4336,Z7830,Z666⟩,⟨Z1520,(R Z5299 u120 120),Z1520,Z1520⟩,⟨(R u13 Z2299 13),Z6186,(R u13 Z2299 13),(R u13 Z2299 13)⟩,⟨(R u57 Z3014 57),Z7028,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z948,Z4674,Z948,Z948⟩,⟨Z1815,(R Z5499 u120 120),Z1815,Z1815⟩,⟨(R Z2450 u79 79),(R Z6498 u95 95),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,Z7199,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35068 ok35068)
