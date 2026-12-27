import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s29928 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 112161863598126) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 1022407284896333838) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 738672808569372694) (lf 1958115) (lf 1958115))) (node (node (lf 7379454317793767374980) (lf 131950321729543) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 1022421580024102948) (lf 62128917192783) (lf 62128917192783)) (node (lf 8892402629997261095088) (lf 7674638258362913259556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 810743599364210734) (lf 14161191059) (lf 14161191059)) (node (lf 104465954029718) (lf 8412553066105004310580) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691792317210438467608) (lf 140754334285892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072701) (lf 1153035866164822072) (lf 2072701) (lf 2072701))) (node (node (lf 12819112091) (lf 119855693643860) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969646010400) (lf 1144031961552699476) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 843875) (lf 6936723447322287325198) (lf 843875) (lf 843875)) (lf 3162391))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 3959808043) (lf 119858847760436) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 972859989193064470) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 688133) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1044959919260631078) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 6936768496512700645414) (lf 2007251) (lf 2007251))) (node (node (lf 98966046916740) (lf 98964972666932) (lf 98966046916740) (lf 98966046916740)) (node (lf 105016045559963) (lf 8265123232001670463546) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 127558583386206) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358887615) (lf 1153040264479834172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509830161) (lf 1008926172224684122) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 9298140915524447191126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 882783598598979598) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 139650460008506) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 936861435992506508) (lf 1022435872735952918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735143) (lf 7674638256163890004000) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706443) (lf 15436144742) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1026922976333217836) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 140749300326448) (lf 14430134419) (lf 14430134419)) (node (lf 2072821) (lf 846773493277622320) (lf 2072821) (lf 2072821))) (node (node (lf 3825410071) (lf 1026922978548154426) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 9371927886321861476428) (lf 8389107757) (lf 8389107757)) (node (lf 53332690001999) (lf 7674593209172499939340) (lf 53332690001999) (lf 53332690001999)) (node (lf 1157564759124345056) (lf 1153040265822011472) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88253503491431971867082756) (lf 1080989262411497479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 8855464099248444571744) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 6493992585651732906004) (lf 57731273498665) (lf 57731273498665)) (lf 3424565))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 131955220676686) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967751) (lf 1022413883174158368) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 7674728328156437577760) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 112155286667271) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 1080990361923141676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1022431477239513148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248755897) (lf 1153040263674527792) (lf 17248755897) (lf 17248755897))) (node (node (lf 14563942553) (lf 1080976068271767559) (lf 14563942553) (lf 14563942553)) (node (lf 12819325103) (lf 8855401038958056620110) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 882782499087351820) (lf 6510288977) (lf 6510288977)) (lf 3244301)) (node (node (lf 15503532199) (lf 11677319212) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 7969840197942238478356) (lf 16175145161) (lf 16175145161)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 119858445107246) (lf 15637749927) (lf 15637749927)) (node (lf 5302214667) (lf 1022425976594284558) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 1153018271696814102) (lf 1859787) (lf 1859787))) (node (node (lf 5033271307) (lf 11677319173) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 126458467762266) (lf 7583703087) (lf 7583703087)) (node (lf 101553310987325458780586000) (lf 1022431475628900388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 7010591500505180471332) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 95666437783598) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 8855355988668131672116) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384921) (lf 1044959921408114758) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975724) (lf 855787289602146364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10403111055) (lf 138547391594580) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 1135026961187029076) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 7231916388498450808846) (lf 1859747) (lf 1859747)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 138550545711156) (lf 12550758563) (lf 12550758563)) (node (lf 5436448837) (lf 1022435872601735188) (lf 5436448837) (lf 5436448837)) (node (lf 7315497005) (lf 792718203121172506) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 14362001413) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353681) (lf 846773493613166640) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 1153022670817132582) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 1008905281503756340) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029082) (lf 9372080998813587701818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107603021) (lf 7674485122781442850828) (lf 6107603021) (lf 6107603021)) (node (lf 1153061709118554302) (lf 140750239809598) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 123156108083344) (lf 1135026961791287386) (lf 123156108083344) (lf 123156108083344)) (node (lf 918844288368394372) (lf 9371954913417183887446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 1153035863346249742) (lf 57731273252903) (lf 57731273252903)) (lf 3227943))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 26941189349391) (lf 119860458373196) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027648652) (lf 140754333909014) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 1153018272367902752) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 113255335444524) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385285) (lf 1022424879901212728) (lf 5973385285) (lf 5973385285)) (node (lf 16980549813) (lf 855780692532379696) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 1135009369605242938) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 9298167931624653324364) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 7969786150348663422988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 140753058463838) (lf 3416479) (lf 3416479))) (node (node (lf 125906229469349) (lf 1080990363332509798) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 9298240000213807661152) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404901) (lf 6936768486617095995412) (lf 132506789404901) (lf 132506789404901)) (lf 3211577))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 105015240155279) (lf 14630469716) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 1022425977802244128) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 7969930276531855818784) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 119855693643820) (lf 14026940557) (lf 14026940557)) (node (lf 12416606375) (lf 9297996778346138517550) (lf 12416606375) (lf 12416606375)) (node (lf 118211661586583) (lf 140752723607612) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864687800) (lf 7010609525898806263864) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1270064576834265106) (lf 963883578881130574) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325167) (lf 8855419053356566134862) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738332016672) (lf 936825694615896076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162383)) (node (node (lf 15503581351) (lf 13825065004) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 1022424876948422668) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 891794096388620308) (lf 892971) (lf 892971)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 131953073193006) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 124804099981326) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 7969840199041750106134) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 12080685108) (lf 11476770955) (lf 11476770955)) (node (lf 132503030849705) (lf 125359358771296) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595533) (lf 140754334023716) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 846766896207855652) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 1026916381478387758) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622761) (lf 1026919677798547508) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 124808529166416) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 1153029269363392572) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771900466610318) (lf 1008923973201428566) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13624729795) (lf 1144037459110920276) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 7674674275065304383502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244315))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 12482936890) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 140754333892628) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 936833391197290522) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 14630469639) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 981880382318559276) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 1022425978875985968) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1126034062429536434) (lf 7674674293757002055728) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1253527) (lf 1080962875541815348) (lf 1253527) (lf 1253527)) (node (lf 4094124085) (lf 981896874993287244) (lf 4094124085) (lf 4094124085)) (node (lf 8389402709) (lf 7674539165976971395084) (lf 8389402709) (lf 8389402709)) (node (lf 141304359002337) (lf 936856480941473860) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013838499) (lf 1026943869269082208) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649892996) (lf 8855446081551400173658) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108608413863) (lf 1153049057485979662) (lf 128108608413863) (lf 128108608413863)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 25841409253391) (lf 138552156323916) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784527) (lf 1022424877887946778) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194287) (lf 1153022670414479392) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 17046741118) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 1008926169741606956) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974708232082422267924) (lf 1022435875017654328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986798679) (lf 7674728336952530599984) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 112159112200268) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 7674674273965792755724) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3178761)) (node (node (lf 1026919682161262724) (lf 1144040758115811430) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093574) (lf 9372081021903331885156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 792714904586289172) (lf 132506789404841) (lf 132506789404841)) (lf 3359035))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 16107044948) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656526) (lf 1044959918857977888) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507057856689) (lf 972865486751203360) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7674638256168252850316) (lf 126452763508780) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416508055) (lf 8265069182209072152622) (lf 12416508055) (lf 12416508055)) (node (lf 118761685827734) (lf 1044959920871243838) (lf 118761685827734) (lf 118761685827734)) (node (lf 1024123) (lf 7674701319752812838968) (lf 1024123) (lf 1024123))) (node (node (lf 12550627467) (lf 1026933973664432206) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 8855446074954330406990) (lf 4228325425) (lf 4228325425)) (node (lf 141302345375905) (lf 6493920524759159963662) (lf 141302345375905) (lf 141302345375905)) (lf 3293455)) (node (node (lf 3288670247) (lf 15033172012) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 124803965763596) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 1044916484390502420) (lf 811051) (lf 811051)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1022405086275698708) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 882787996645490710) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 13691314252) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 139653010145376) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 1022424878693253158) (lf 123709085573265) (lf 123709085573265)) (node (lf 679987) (lf 7969876235535350530084) (lf 679987) (lf 679987))) (node (node (lf 10182981059645284720644) (lf 1144009971790233646) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124558541550665754) (lf 9298185932829023305780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 137453652033738) (lf 124809066037336) (lf 137453652033738) (lf 137453652033738)) (node (lf 14093884496544902529086) (lf 7969930291925018607676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 104464343285902) (lf 1135024762768031830) (lf 104464343285902) (lf 104464343285902)) (node (lf 1613893) (lf 1144046255204073556) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 7969840194643703595022) (lf 134705812644037) (lf 134705812644037)) (lf 3244321))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 90671650296583557193433100) (lf 125356808634426) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1022420479572934678) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 6789194540624220913696) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 15301910628) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 918833285130780716) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1022435874480783408) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 7010609521500759752752) (lf 8389566517) (lf 8389566517))) (node (node (lf 1761431) (lf 1144013270459334708) (lf 1761431) (lf 1761431)) (node (lf 68723570860085) (lf 8486466156383682871372) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489043020) (lf 1153009474932572172) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 17249050865) (lf 936857580453101638) (lf 17249050865) (lf 17249050865))) (node (node (lf 8338730055520019054755) (lf 1144037459580928096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9371981937213971415130) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1044962122311188646) (lf 6789122476433113088020) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3359023))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 91277957943850287122137102) (lf 119860592590926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 124804905287706) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 1153024869437767712) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 98964972404780) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025317) (lf 1135030259721961516) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 1153030368069730352) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805780629) (lf 1008918475643289676) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 8043744299713359953998) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 7969840193544191967244) (lf 6510338081) (lf 6510338081)) (lf 3293449)) (node (node (lf 88859811084653856798556166) (lf 1144046255673950320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 1022401787203895308) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 7674674278363839266836) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 123159664394326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 1022413883442593828) (lf 53331750412365) (lf 53331750412365)) (node (lf 132506789224625) (lf 1153049058693939232) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 138547391594540) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 9298167915131978907694) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348809) (lf 1022435875822960708) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 7674728341350577111096) (lf 2072827) (lf 2072827))) (node (node (lf 120409073868939) (lf 1135020364721520718) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094107681) (lf 9371972923417646891086) (lf 4094107681) (lf 4094107681)) (node (lf 140752589553824) (lf 6493974567954688507918) (lf 140752589553824) (lf 140752589553824)) (lf 3227925)) (node (node (lf 3825541157) (lf 16912449580) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 1022398488803180558) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 6789122477532624715798) (lf 1941731) (lf 1941731)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 113261375242286) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 1022408384407977998) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 747680007824130070) (lf 2056431) (lf 2056431))) (node (node (lf 1138699) (lf 360453) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 139652339056726) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1022424878559035428) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818464107209818288) (lf 7969786163542802956324) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 837765197128482862) (lf 10403111059) (lf 10403111059)) (node (lf 104465551376534) (lf 9297996781644673400884) (lf 104465551376534) (lf 104465551376534)) (node (lf 12691792317210304249880) (lf 1022431477910601798) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088513050675347516) (lf 1044936275599802424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805764239) (lf 125353251864660) (lf 10805764239) (lf 10805764239)) (node (lf 1441185969645944864) (lf 1008926169741606996) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876195) (lf 7674593210272011567118) (lf 1876195) (lf 1876195)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3277151) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 123157382692916) (lf 11745452195) (lf 11745452195)) (node (lf 5436448843) (lf 1022424877485293588) (lf 5436448843) (lf 5436448843)) (node (lf 7315693613) (lf 1044917583902130198) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 1089620) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 140752723427366) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 8560081975002093977638) (lf 2007219) (lf 2007219))) (node (node (lf 98966248267908) (lf 98961684070407) (lf 98966248267908) (lf 98966248267908)) (node (lf 103916399648923) (lf 9298140900131284402234) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510305365) (lf 17181925470) (lf 6510305365) (lf 6510305365)) (node (lf 140754603163886) (lf 140750105591868) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1297089471455625232) (lf 1026940570734198874) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681079912863791333380) (lf 9371927891819419615318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1153029266276384782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3457387) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 113263388508236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 124804636852246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 7969786161343779700768) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 16107217008) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 1135009369000722476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 140752723509296) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1153024870511509552) (lf 2007269) (lf 2007269))) (node (node (lf 5972893719) (lf 1035930177937129530) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810925) (lf 8412724216084984234060) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 6936768482219049484300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 1044949469739335760) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 1135032459349426276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 9371972933313251541088) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227497) (lf 7010501419716539875348) (lf 62129454227497) (lf 62129454227497)) (lf 3473717))) (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 138552290541646) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858267791) (lf 1022418281220735008) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 8560172043696106668064) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 113258623778860) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1144040757645852716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022435875286089788) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 1044931877553291312) (lf 15638143161) (lf 15638143161))) (node (node (lf 14564139161) (lf 1135019265209892940) (lf 14564139161) (lf 14564139161)) (node (lf 140200551866543) (lf 9298122896727891165262) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288929) (lf 8560172032700990390284) (lf 6510288929) (lf 6510288929)) (lf 3260685)) (node (node (lf 11745419427) (lf 12080021548) (lf 11745419427) (lf 11745419427)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 846758100114833428) (lf 16175145129) (lf 16175145129)) (lf 3547567)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 123156980039726) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 936826794463068174) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 828744801116946454) (lf 1859755) (lf 1859755))) (node (node (lf 1812062219) (lf 11678031918) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 131956025983066) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 1022435873675477028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 8560118002699601379364) (lf 958563) (lf 958563))) (node (node (lf 14161240211) (lf 963865986695086126) (lf 14161240211) (lf 14161240211)) (node (lf 1515701) (lf 9371864822732938641460) (lf 1515701) (lf 1515701)) (node (lf 15101272265) (lf 140752723689542) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131196) (lf 8560145037491505184828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12819062935) (lf 139646903238740) (lf 12819062935) (lf 12819062935)) (node (lf 13356277955) (lf 1144034160575987796) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674638246268285353998) (lf 1876069) (lf 1876069)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 139650057355316) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 124804502634516) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 1153018271965249562) (lf 16175177957) (lf 16175177957))) (node (node (lf 918813498284261508) (lf 14362386518) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482931) (lf 139654889193596) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 1022420481317765168) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 7010609516003201613862) (lf 1859795) (lf 1859795))) (node (node (lf 1252047977019793414) (lf 1026919680013271092) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 9224218816401005428890) (lf 8265069198701746569292) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389353557) (lf 6493920523659648335884) (lf 8389353557) (lf 8389353557)) (node (lf 140204511707326) (lf 7674737355146901635140) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 2617548835) (lf 1135026961925505114) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 8486529212276024311894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 1153040261392826382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260711))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 34637904994343) (lf 123158993305676) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 1022405086678351898) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 7674674284960909033504) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731791) (lf 16912449543) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593222676) (lf 123151745450028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385237) (lf 1022425979412856888) (lf 5973385237) (lf 5973385237)) (node (lf 16443547829) (lf 8560145030894435418160) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 3825475609) (lf 3825475609)) (node (lf 138551150198964) (lf 9371954907919625748556) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 792710506539778060) (lf 69825364451407) (lf 69825364451407)) (lf 3514795)) (node (node (lf 810740302977712260) (lf 1080990361923141639) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7896134315035445444742) (lf 9372026976508780085344) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 7010555462912068419604) (lf 15638257893) (lf 15638257893)) (lf 3227961))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 15033172052) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656582) (lf 1022431475360464928) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312604388730732592) (lf 936836689732173856) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 123154228576300) (lf 11879587985) (lf 11879587985)) (node (lf 12416606359) (lf 7600977388355065577518) (lf 12416606359) (lf 12416606359)) (node (lf 118761685926086) (lf 140754334220348) (lf 118761685926086) (lf 118761685926086)) (node (lf 134155989614776) (lf 7674692312553558081592) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1270064576834265098) (lf 963883579015348302) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 2089151) (lf 9298140911126400680014) (lf 2089151) (lf 2089151)) (node (lf 141302345441489) (lf 1153035863212032012) (lf 141302345441489) (lf 141302345441489)) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 688172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 1022425976460066828) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 8560181044298291658772) (lf 909411) (lf 909411)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 138550143057966) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 846759199626461206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 12080701492) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849681) (lf 126458870415456) (lf 132503030849681) (lf 132503030849681)) (node (lf 114912858316945) (lf 1022413883576811558) (lf 114912858316945) (lf 114912858316945)) (node (lf 974931) (lf 1153024869706203172) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 1080959577006932014) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 1144013269855010868) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1044959922079203408) (lf 6376087579) (lf 6376087579)) (node (lf 2089087) (lf 7969885255928744820796) (lf 2089087) (lf 2089087))) (node (node (lf 87971266216078) (lf 1026938371710943318) (lf 87971266216078) (lf 87971266216078)) (node (lf 14161600707) (lf 1144039658134208596) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 828740403070435342) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277083))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 117660227125306) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082829) (lf 1022401787874983958) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1153035864151556122) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448974183116652550) (lf 14630838362) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1532083) (lf 1008901980485435436) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 936845486160740400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007157) (lf 828759094768107568) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 1135006071070359604) (lf 14429659287) (lf 14429659287)) (node (lf 4094124077) (lf 1008918473160163404) (lf 4094124077) (lf 4094124077)) (node (lf 8389402701) (lf 6493974566855176880140) (lf 8389402701) (lf 8389402701)) (node (lf 17249067249) (lf 8560226106682844512324) (lf 17249067249) (lf 17249067249))) (node (node (lf 11476983971) (lf 1080987064797626464) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9298167939321234718810) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5903633724897170210836) (lf 131407143297191) (lf 131407143297191)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 34637770711055) (lf 139651667968076) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 1022425977399590938) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718439) (lf 7674692299359418548256) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473613) (lf 17046683655) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1080983764853276716) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 124806918553656) (lf 1761367) (lf 1761367)) (node (lf 17248985305) (lf 882802290296651824) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805780631) (lf 112155823800327) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 963883575726997582) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 828739303558807564) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 1026919682362613892) (lf 1144040757645852679) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 1022395190134030348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 1153018271562596372) (lf 15638257865) (lf 15638257865)) (lf 3391803))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 16912449620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 140752723378208) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057660081) (lf 1153040262600785952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 126450682658823) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 1135002771931168814) (lf 12819259559) (lf 12819259559)) (node (lf 118211594469526) (lf 140754334236734) (lf 118211594469526) (lf 118211594469526)) (node (lf 1040507) (lf 855785090578890808) (lf 1040507) (lf 1040507))) (node (node (lf 14698111115) (lf 1035941172919189582) (lf 14698111115) (lf 14698111115)) (node (lf 4228325409) (lf 9298167932724164952142) (lf 4228325409) (lf 4228325409)) (node (lf 140752589619408) (lf 1153002877996924942) (lf 140752589619408) (lf 140752589619408)) (lf 3326223)) (node (node (lf 3825541159) (lf 15301640236) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1044959917515800588) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 140747421237268) (lf 614443) (lf 614443)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 3020251171) (lf 113261777895476) (lf 3020251171) (lf 3020251171)) (node (lf 14698504387) (lf 1022407285298987028) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 891795195900248086) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 13825515598) (lf 11476885643) (lf 11476885643)) (node (lf 131953275027600) (lf 131956697071716) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595473) (lf 936839988602601510) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 1153029267752779812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 9371972909123995729972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033690) (lf 1044959922616074328) (lf 137453652033690) (lf 137453652033690)) (node (lf 14093884496544902398014) (lf 936852082894962748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 104463940632718) (lf 1135024762902249558) (lf 104463940632718) (lf 104463940632718)) (node (lf 55531042021443) (lf 1144052852273938516) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 1153024868229808142) (lf 128108474179749) (lf 128108474179749)) (lf 3277089))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1022424877619511318) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 6936768493214165762080) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892722831) (lf 15301927012) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 98961684070444) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 124806381682736) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 7231970450385677025328) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 918836587491065914) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 8265123241897275113548) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 6493992581253686394892) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249050849) (lf 1153035867104346182) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9298239996915272777818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 7674566191972782178324) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408175))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 91277957943849737030778894) (lf 123159127523406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644899552838074382) (lf 1044959918455324698) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 7674701306558673305632) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 102263507337260) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1144037459110920236) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1022424880169648188) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443449529) (lf 936845485825196080) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416393365) (lf 1026932874152804428) (lf 12416393365) (lf 12416393365)) (node (lf 12819325103) (lf 8265105228598277226574) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1153024868095590412) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 10847144904496058220550) (lf 1144046255204073479) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022405085738827788) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 7969822183543728963604) (lf 132506789388457) (lf 132506789388457)) (lf 3375425))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 125358687682646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 1022418281489170468) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 6789194542823244169252) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659219) (lf 138547525812268) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128038) (lf 8486529190285791756334) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287348761) (lf 124807723860036) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 7969876246530466807864) (lf 2089211) (lf 2089211))) (node (node (lf 981886983751221386) (lf 1144027563976278094) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094042145) (lf 9372081009808703979598) (lf 4094042145) (lf 4094042145)) (node (lf 1153045214162190496) (lf 7674566188674247294990) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3277077)) (node (node (lf 7046766629) (lf 17046683692) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 1022399588314824718) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 7674566193072293806102) (lf 2056429) (lf 2056429)) (lf 3457359))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 11677630510) (lf 11879653543) (lf 11879653543)) (node (lf 5302214723) (lf 1022413881966198798) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 6936768487716607623190) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 1089580) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 123159932829786) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192781) (lf 1022425978070679588) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464106941382832) (lf 8560081973902582349860) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12013723795) (lf 918829990421299246) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 7600977391653600460852) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1022435875957178438) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719037) (lf 140749837156408) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819112087) (lf 125351037140999) (lf 12819112087) (lf 12819112087)) (node (lf 1441185969377509408) (lf 1026940568519524436) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 126455917625396) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 1022425976996937748) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 140747555454998) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797105876965343236) (lf 688135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 140754334040102) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 1153018272770555942) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 963869285229969460) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 9298167921729048674362) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510305357) (lf 140753059471464) (lf 6510305357) (lf 6510305357)) (node (lf 1153061709118554302) (lf 1153049060572987452) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15100813465) (lf 1035947769988956250) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115943860034904068) (lf 8486511197877514797142) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 1153030365788028942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162407))) (node (node (node (lf 122887) (lf 3285391) (lf 122887) (lf 122887)) (node (lf 1433647) (lf 13690896460) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 137998776385558) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735119) (lf 792721501656055840) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 16107044871) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1008918473160097836) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 140754334122032) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 7674701315354766327856) (lf 2007221) (lf 2007221))) (node (node (lf 2214797333) (lf 1080966174076698682) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 8486511192379956658252) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701903) (lf 7231916387398939181068) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260675) (lf 140751447769168) (lf 3260675) (lf 3260675))) (node (node (lf 99517145063587) (lf 1144039658604183652) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486173379) (lf 9298194964217533874272) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960348811304) (lf 7231862348601457147924) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522869))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 139651802185806) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 1022420480244023328) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992432) (lf 1153029267484344352) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 8926167084) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1144046255204073516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1044959920737026108) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753864818904) (lf 140749300285488) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1269787) (lf 1144026464464650316) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 9371909873022863589454) (lf 17114325179) (lf 17114325179)) (node (lf 6510223393) (lf 1153029266142167052) (lf 6510223393) (lf 6510223393)) (lf 3293453)) (node (node (lf 127005338427555) (lf 12482723884) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1022420478901846028) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1153024868632461332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 125356003328046) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1022431474152505358) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 1153022669743390742) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 11677319175) (lf 9597722763) (lf 9597722763)) (node (lf 7583703085) (lf 138553095848026) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 1044959919126413348) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 7010609514903689986084) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 963865986829303854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 8265069185507607035956) (lf 1515689) (lf 1515689)) (node (lf 15101272217) (lf 140754334302278) (lf 15101272217) (lf 15101272217)) (node (lf 1153060609606975676) (lf 1153025970828460092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12819062927) (lf 981902375437156438) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 1080987063388209236) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 792711606051405838) (lf 57731139018789) (lf 57731139018789)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 837765199679471754) (lf 112162668904506) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436448781) (lf 1044959918052671508) (lf 5436448781) (lf 5436448781)) (node (lf 16980517101) (lf 7969840201240773361690) (lf 16980517101) (lf 16980517101))) (node (node (lf 112159649513604) (lf 14362001415) (lf 112159649513604) (lf 112159649513604)) (node (lf 12550840499) (lf 918829986595848236) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1022421580829409328) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 1153024869840420902) (lf 1859763) (lf 1859763))) (node (node (lf 1252047976952643590) (lf 1026919677798285319) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9224227823600260169882) (lf 8412643151291691417676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389353549) (lf 7674512144379207122956) (lf 8389353549) (lf 8389353549)) (node (lf 17249067261) (lf 891820484667686980) (lf 17249067261) (lf 17249067261))) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9371972927815693402198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 1044913185855619086) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 126457528238156) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 1022413882771505178) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114734831) (lf 828750298675085344) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 138546787287084) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 936849884207251512) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1153025970023153712) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 5972959257) (lf 5972959257)) (node (lf 16912982202) (lf 9371981929517390020684) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418639) (lf 1153018271025725452) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 1135033558861054054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 9372081019704308629600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 7305703368091958116372) (lf 128108608659625) (lf 128108608659625)) (lf 3277113))) (node (node (node (lf 1187973) (lf 3473789) (lf 1187973) (lf 1187973)) (node (lf 96218744414351) (lf 15301640276) (lf 96218744414351) (lf 96218744414351)) (node (lf 936862535504150670) (lf 1022435873407041568) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 8560226086891635212320) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027071633) (lf 125353251864620) (lf 14027071633) (lf 14027071633)) (node (lf 12819308711) (lf 8265060175009817395246) (lf 12819308711) (lf 12819308711)) (node (lf 118761685926038) (lf 1022424880303865918) (lf 118761685926038) (lf 118761685926038)) (node (lf 140753059381432) (lf 846777891324133432) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 12550627475) (lf 981897977390645326) (lf 12550627475) (lf 12550627475)) (node (lf 4228358193) (lf 9371927887421373104206) (lf 4228358193) (lf 4228358193)) (node (lf 123709622460577) (lf 140746884366348) (lf 123709622460577) (lf 123709622460577)) (lf 3244303)) (node (node (lf 1384489) (lf 14362001452) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1022431474018287628) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 936830092662407188) (lf 909387) (lf 909387)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 139649654702126) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 140752723230734) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1153024868766679062) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 12483354682) (lf 10403045515) (lf 10403045515)) (node (lf 97318457376912) (lf 131956428636256) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085573321) (lf 1022418281623388198) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 1153025969217847332) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 1080959575597105159) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 8855446060660679245876) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 140752723771472) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826975096895) (lf 891816086621175868) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 104464343318678) (lf 1035945570965700694) (lf 104464343318678) (lf 104464343318678)) (node (lf 14161633475) (lf 1144040757645852756) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132933) (lf 1153022669206519822) (lf 130307766132933) (lf 130307766132933)) (lf 3178785))) (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 119859250413626) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1022405086409916438) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1153049058291286042) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961593089371192508422) (lf 15033171975) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466531) (lf 1144009971319816236) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1022431476434206768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 8560118009296671146032) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237139) (lf 1135006071204577332) (lf 1237139) (lf 1237139)) (node (lf 8389107771) (lf 1080976068271833164) (lf 8389107771) (lf 8389107771)) (node (lf 8389304397) (lf 7231844329804901122060) (lf 8389304397) (lf 8389304397)) (node (lf 17249067233) (lf 1153035866970128452) (lf 17249067233) (lf 17249067233))) (node (node (lf 12013854883) (lf 1080987064931844192) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 9371954915616207143002) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999238) (lf 6789077440436839301140) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3457325))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (node (lf 91277957943850287122169894) (lf 13825114190) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104501263) (lf 1022431474957811738) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 7969840204539308245024) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 17046757502) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 1144034160575987756) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721031) (lf 1044959920468590648) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248985273) (lf 1153029268558086192) (lf 17248985273) (lf 17248985273))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 1135020364117213262) (lf 8523341883) (lf 8523341883)) (node (lf 6510338137) (lf 1153022669072302092) (lf 6510338137) (lf 6510338137)) (lf 3227913)) (node (node (lf 1368103) (lf 1144040758250029158) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022398488668962828) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 7010591491709087449108) (lf 15638257833) (lf 15638257833)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 131404458745999) (lf 17046683732) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 140754333990944) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419314385) (lf 1044923081460269088) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1543675923) (lf 131950321729580) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 8855419035764380090414) (lf 12819259543) (lf 12819259543)) (node (lf 1777753) (lf 1022425980218163268) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 8560145035292481929272) (lf 1007707) (lf 1007707))) (node (node (lf 14698373275) (lf 1080977169192976462) (lf 14698373275) (lf 14698373275)) (node (lf 4228259873) (lf 9371954909019137376334) (lf 4228259873) (lf 4228259873)) (node (lf 123709555343520) (lf 675618015739559950) (lf 123709555343520) (lf 123709555343520)) (lf 3178773)) (node (node (lf 7046766631) (lf 15435874348) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 140752723214348) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 1153049057888632852) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3195229) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 12080283700) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1022413882368851988) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 936831192174034966) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 13825064967) (lf 13624369291) (lf 13624369291)) (node (lf 1080961229026295952) (lf 138553766936676) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 1022431475763118118) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 140748494979108) (lf 2056437) (lf 2056437))) (node (node (lf 83572884127876) (lf 918833288956182580) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559987) (lf 9372080995515052818484) (lf 105016045559987) (lf 105016045559987)) (node (lf 137453651968154) (lf 140752723837016) (lf 137453651968154) (lf 137453651968154)) (node (lf 14093884496544365527102) (lf 1153035866433257532) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 1144031962022789206) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 8265123247394833252438) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 7305793436785970806798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326241))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 131953878499386) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 1022425977131155478) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 7231916398394055458848) (lf 7584211023) (lf 7584211023))) (node (node (lf 113811198713999) (lf 15436128358) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 1135006070465789996) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1044959919931719728) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 7674692308155511570480) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 102263507550266) (lf 1677910037) (lf 1677910037)) (node (lf 4094074925) (lf 8412697194487219961932) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034767) (lf 7674584201973245181964) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304224686305) (lf 140750776680518) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 55528894308389) (lf 1035953267681312868) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 720657310548230164) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 97318524510375) (lf 125358150811726) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 1022407286104293408) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 855771896439357472) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956877) (lf 102263641554988) (lf 9731956877) (lf 9731956877)) (node (lf 103915996881045) (lf 1135032458745249836) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1022425979681292348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248887001) (lf 1153035865627951152) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877013) (lf 1026932871938015239) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 8412679181188222074958) (lf 1564859) (lf 1564859)) (node (lf 53332690018337) (lf 7231979437793722482700) (lf 53332690018337) (lf 53332690018337)) (lf 3178765)) (node (node (lf 11342766243) (lf 1144052852743716988) (lf 11342766243) (lf 11342766243)) (node (lf 7047028807) (lf 1022407284762116108) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 7010609506107596963860) (lf 15638241481) (lf 15638241481)) (lf 3408193))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 126458199326806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 1022420480512458788) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464107210014928) (lf 6936768495413189017636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 139646903238700) (lf 10403094675) (lf 10403094675)) (node (lf 104465954128022) (lf 9372026949020989390894) (lf 104465954128022) (lf 104465954128022)) (node (lf 103971162662587912732344344) (lf 1044959921273897028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 891813887597920312) (lf 2056411) (lf 2056411))) (node (node (lf 10805797015) (lf 1144027564110495822) (lf 10805797015) (lf 10805797015)) (node (lf 3825606689) (lf 981902372551442516) (lf 3825606689) (lf 3825606689)) (node (lf 1153045214162190496) (lf 1153009475066789902) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293461)) (node (node (lf 3825606697) (lf 98967723868206) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1022401787338113038) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 720658410059857942) (lf 1941707) (lf 1941707)) (lf 3178833))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 117659421818926) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1022424877082640398) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 792716004097916950) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 1105964) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 125358956118106) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 936838889090973732) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818463007429755056) (lf 1153018272636338212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14161207443) (lf 927837189676056622) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 8265060178308352278580) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 124807858077766) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653501) (lf 7674701321951836094524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819112079) (lf 131950321729620) (lf 12819112079) (lf 12819112079)) (node (lf 1441184869865881632) (lf 1080983764853276756) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3342687) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 131953475846196) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 936830092997951508) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 7674638252865355120666) (lf 8389500973) (lf 8389500973))) (node (node (lf 79174300680324) (lf 1106004) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353737) (lf 1022418282294476848) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 8560118003799113007142) (lf 2056403) (lf 2056403))) (node (node (lf 1252013892092182534) (lf 981883683739484212) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9224227824150620029098) (lf 9298185936127558189114) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402715) (lf 140754334580840) (lf 8389402715) (lf 8389402715)) (node (lf 140754603163838) (lf 936853182406590526) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 15100813457) (lf 1080983766262743130) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 9298167937122211463254) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 936826794127523854) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (node (lf 26941189349415) (lf 117661435084876) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062962225558880396) (lf 1044959918186889238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 8560081971703559094304) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 16107233392) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1144026463994478636) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 1022420481854636088) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549861) (lf 7969849220534656024624) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 1080966172666970119) (lf 3825410069) (lf 3825410069)) (node (lf 12685099188) (lf 8855446073854818779212) (lf 12685099188) (lf 12685099188)) (node (lf 52232909938767) (lf 7674638245168773726220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326211) (lf 140751984640088) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436579) (lf 1144039658738401380) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 9371981940512506298464) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960214593576) (lf 7969732111551181389844) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178809))) (node (node (node (lf 1253511) (lf 3391869) (lf 1253511) (lf 1253511)) (node (lf 131403519221927) (lf 14362001492) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 1022424878290599968) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 891800693458386976) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 117656670355500) (lf 11879456909) (lf 11879456909)) (node (lf 12819308723) (lf 1144052852273938476) (lf 12819308723) (lf 12819308723)) (node (lf 119311441649815) (lf 1130531062436134972) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753864818872) (lf 1153049059767681072) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1270064574753816586) (lf 113258623828046) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1564847) (lf 8265123242996786741326) (lf 1564847) (lf 1564847)) (node (lf 53332287299617) (lf 7674737324360576057356) (lf 53332287299617) (lf 53332287299617)) (lf 3326221)) (node (node (lf 15503515811) (lf 13690830892) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 1022421578413490188) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 7674728321559367811092) (lf 909421) (lf 909421)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 126455514972206) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1022435872199081998) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 7305757412386998288406) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 11678048302) (lf 10403029131) (lf 10403029131)) (node (lf 91882494582086001678942224) (lf 139652607492186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085573325) (lf 140752723410980) (lf 123709085573325) (lf 123709085573325)) (node (lf 958515) (lf 7969840206738331500580) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1008901982968873006) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 8855364995867386429492) (lf 1515673) (lf 1515673)) (node (lf 1008925627905540248) (lf 1022435876628267088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609606910140) (lf 7969876248729490063420) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12819030159) (lf 981902375571374166) (lf 12819030159) (lf 12819030159)) (node (lf 14161584323) (lf 1135030259721961556) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1153018271159943182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 113262180548666) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167947789) (lf 140752723279892) (lf 5167947789) (lf 5167947789)) (node (lf 16175177933) (lf 1153024869035114522) (lf 16175177933) (lf 16175177933))) (node (node (lf 112159850864772) (lf 14362402902) (lf 112159850864772) (lf 112159850864772)) (node (lf 12148170915) (lf 95663149137964) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 1022424879364341808) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 1153035864956862502) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 1035926879268028468) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 963882476215369804) (lf 1548349) (lf 1548349)) (node (lf 6510256205) (lf 675616916227932172) (lf 6510256205) (lf 6510256205)) (node (lf 141304359002353) (lf 8560181070686570725444) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11476967587) (lf 1144034161180262490) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 9372081014206750490710) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563297027211302) (lf 140747018584078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 34637904994319) (lf 131955086458956) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 1022418280818081818) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 8560118000500578123808) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957263) (lf 17046683653) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 139646433132588) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 1022431476971077688) (lf 5704818709) (lf 5704818709)) (node (lf 8523800663) (lf 7305793455477668479024) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 927853682350473292) (lf 5973155865) (lf 5973155865)) (node (lf 16912982196) (lf 9298239989218691383372) (lf 16912982196) (lf 16912982196)) (node (lf 12913153249393756520526) (lf 7231952416195958210572) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3383707)) (node (node (lf 8412526037914533249156) (lf 1135033558995271782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 9371981942711529554020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 7674638249566820237332) (lf 16175145191) (lf 16175145191)) (lf 3309881))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 15435874388) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 124805307940896) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 1153035864554209312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027202705) (lf 125351036813319) (lf 14027202705) (lf 14027202705)) (node (lf 12819308695) (lf 8855355985369596788782) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 936853182742134846) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056315) (lf 1153024871048380472) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1008919575154917454) (lf 14698111123) (lf 14698111123)) (node (lf 4228358177) (lf 8412724217184495861838) (lf 4228358177) (lf 4228358177)) (node (lf 141302345441441) (lf 1153049057351761932) (lf 141302345441441) (lf 141302345441441)) (lf 3260687)) (node (node (lf 2751782949) (lf 14630469676) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 1153035863748902932) (lf 909355) (lf 909355)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 140754333843470) (lf 14698537163) (lf 14698537163)) (node (lf 7584194661) (lf 855766398881218582) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 13690830855) (lf 11476787339) (lf 11476787339)) (node (lf 131953275027624) (lf 138553498501216) (lf 131953275027624) (lf 131953275027624)) (node (lf 132506252353743) (lf 1130506871703568422) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 7674728330355460833316) (lf 811059) (lf 811059))) (node (node (lf 83418980840614172431630340) (lf 1135002772535476270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 9371954894725486215220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 140754334384208) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529118) (lf 1153030368875036732) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 104464343318670) (lf 1080981565829988359) (lf 104464343318670) (lf 104464343318670)) (node (lf 8338874188302428700867) (lf 1135039055815114836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 7010609502809062080526) (lf 130307766132901) (lf 130307766132901)) (lf 3211553))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 123157785346106) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1022413882503069718) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366860) (lf 6493992592248802672672) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9961593105863934074886) (lf 15033491552) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466515) (lf 837768490630152236) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 936845487771353136) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 1153022671488221232) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 1144013270325116980) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 1135019264605585484) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567305452923551820) (lf 7674566187574735667212) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 141304358904033) (lf 1153049061109858372) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12013887651) (lf 1135030260460388448) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 9371972930014716657754) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071984270166999206) (lf 6493974571253223391252) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3522861))) (node (node (node (lf 204807) (lf 3424627) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 117661569302606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1022435873004388378) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 846764697184600096) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 95666437472300) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 1080987063388209196) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 140752723574840) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443580633) (lf 891809489551409200) (lf 16443580633) (lf 16443580633))) (node (node (lf 14563877015) (lf 981896877879017548) (lf 14563877015) (lf 14563877015)) (node (lf 8523341871) (lf 1144027563506171982) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 7010609501709550452748) (lf 6510338129) (lf 6510338129)) (lf 3260681)) (node (node (lf 10846892702916925472774) (lf 1135039056419192944) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528773) (lf 1022399588180606988) (lf 4899528773) (lf 4899528773)) (node (lf 16175145189) (lf 7231952420594004721684) (lf 16175145189) (lf 16175145189)) (lf 3522875))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 119861129461846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 140748226543648) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812111379) (lf 131948911886343) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 8855446057362144362542) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348821) (lf 1022431477776384068) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 1153025970560024632) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 1080977167783411719) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094107697) (lf 8486529207877977800782) (lf 4094107697) (lf 4094107697)) (node (lf 140752589619360) (lf 1153003977508569102) (lf 140752589619360) (lf 140752589619360)) (lf 3195157)) (node (node (lf 3288670245) (lf 16107044908) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 140754333827084) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 6493974572352735019030) (lf 1958125) (lf 1958125)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (node (lf 3020251147) (lf 117659824472116) (lf 3020251147) (lf 3020251147)) (node (lf 8043708269824413548682) (lf 1022418280415428628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 1153035863883120662) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 13825531982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953274978448) (lf 139653278580836) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579145) (lf 1022435873809694758) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 6789194543922755797030) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 927840488210939956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559979) (lf 8043699252721969889338) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126020317460381850) (lf 140754334449752) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457101795695841518534718) (lf 972880879913992252) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830169) (lf 1144031962157006934) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 7674728318260832927758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 138550948364346) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697860) (lf 1022431474689376278) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584210991) (lf 7305703374689027883040) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 15435874311) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286629) (lf 1144013269854748716) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1130531061630828592) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 7969840213335401267248) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797335) (lf 963872583764852794) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 9298140910026889052236) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701915) (lf 7969732107153134878732) (lf 69825498701915) (lf 69825498701915)) (node (lf 17248952545) (lf 972891875030270032) (lf 17248952545) (lf 17248952545))) (node (node (lf 55528894341157) (lf 1080989263820882020) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 9372081016405773746266) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 8560009907512451268628) (lf 62129454243941) (lf 62129454243941)) (lf 3309873))) (node (node (node (lf 598041) (lf 3449251) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 126457662455886) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912858300559) (lf 1022408385615937568) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1153025968949411872) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 112159112134700) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1144039658134208556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 1130512370738184252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248886969) (lf 972874282844225584) (lf 17248886969) (lf 17248886969))) (node (node (lf 12416458905) (lf 1080976069681348684) (lf 12416458905) (lf 12416458905)) (node (lf 17114325179) (lf 8486466157483194499150) (lf 17114325179) (lf 17114325179)) (node (lf 53332689952801) (lf 7674701295563557027852) (lf 53332689952801) (lf 53332689952801)) (lf 3195149)) (node (node (lf 11745435815) (lf 1144052852877934716) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 1022408384273760268) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 7231970434992514236436) (lf 15638241449) (lf 15638241449)) (lf 3473729))) (node (node (node (lf 1646761) (lf 95666437472263) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 131955757547606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 1130506871569350692) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014896) (lf 7231916400593078714404) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013707411) (lf 139646432804871) (lf 12013707411) (lf 12013707411)) (node (lf 101167016493206) (lf 9372080992216517935150) (lf 101167016493206) (lf 101167016493206)) (node (lf 12691760790363645214744) (lf 140752723673156) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056379) (lf 936849883871707192) (lf 2056379) (lf 2056379))) (node (node (lf 10805797007) (lf 117656670355540) (lf 10805797007) (lf 10805797007)) (node (lf 1441185969646010416) (lf 1135024762163740756) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 1153011674090078222) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 7046832169) (lf 102266258800686) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1022405085873045518) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8560009908611962896406) (lf 1941675) (lf 1941675)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p29928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c944db835501020a4c57c8ad90d9a190427a8fc70e3e075443b885f05fe20240928c97205e2e9a66fc8fb0dc619e42f190790d52250c66f4d2782ae0bf2673d07911f619e42f18cdf9602345c2b28c74992f14242878c9182720bfa580c16115bb03ac0404943809e014417f48fb91ba41e435286030d3a19fc33e86e720ea0844077894315ba02047cf80530b6e23ec4e7494392862b7601f80411a4e32442c68d0093ab0cec19c88d8928703bc34e86e704220a0c83a80811f3e180c35285b700a61ad430f869d0dce0c1437d86ef0dfe23ec4a189d5066a0d541bf882b0e0523ee6938ca50b52343246ed0790d4a180c34e906116022b742eb867f0cfa1674373821101de01040408f9f11f61bfc6758341066a237247dc6030d4a16dc02986ff139e252c64b833311f5325e6738c970b52337a83cc6030d3a178433e907787f21b92593c0ed01012b7683086ff15ba33ac560c341066a2b0256ed0610dfe2c9c56e8b19866633aa580d0610dfe1a7483a8ceb16021ba466c816106f231d2580c5d706262c04593833116312c0618985d7067e0cd458050758d3a1b940b186e6a0e7159468b50718ebe218c3c1506f8eaa2174400506d809a0a023d0c85d0f4141ae4e289c7010141a60718080a0cf075417f4f579eae0dfa832c1630101418e2a58b62a0c31bfc1a6505f843a0cec18d505d8ca209f282dc141029e137a82cc4bd07260f2a82bc6fd0a3a181439543638df6196c1b1505590be2022829c0ef010141463f187d6a09f213c41c504d850a095a825c3c90b69412643887d10e331bcc38c8695062d411e7c58864a08b19941418278a08717ec2fb836b0e55410607784b5207f01fc14f4fdb8c3a3f6a7e4c5811f9140f636686410e2d40ee30486ab0a3d40e61da85aaa06f21cc3ed5035892211ba819c341050a0e0a7fcc40d087d3d4e37f8f5106563d4c15c82bb1ff140c63ca878d90c21e323abc75700c13d4637f8611045208ac7a847cb86121e6442e87ca8f9f20943e7502f8976137a816c13101011d3e3a787ae908718ec38b45f5908617d27fbc64d0e45148637f86af05720aec7fb8520a057130c01748678dfe146c357832c8e931d24433502988f6199a813c2b31fa940963a788650e05408e1128612a043030c2385009a012202240ac87310291c76379871ca03f0f247a7501d8c8a1c7280dc3831057219c43487dc8e971d2c4154f6b8dfe3daa80cc22b02e2405e1ae8feca02b13dc26f43298dfe0acc1ae8328a027181c808429b8272065214bc29b00ee0a5a808c6ff06be1caa807c6ff02ea3d82806c1390605402e09c84f0a013217c43b50078832105401750059fa6400e37986cd0c821c622d7c5810b5d40062c28655079216ea397c72f0e490d8e1b187249fff0da43924ffd8b0a16240f5483f8e9e20fc2fa4ffb8bea2194439883e90331d2c40c481790d2205a7fcc41d1fef106c0174fc58dfe0acc7e24ff58826103c01744b18962205a1cac09d072a042c0174ff3851a19927f8cfcf10ed3fbe2c38589005d3fb637f82b306593fae367854d0e2d3fa631a870e9fcf11dc2384fe590ce21a44244fe39eaa211a7f0c61d1f9619943dc8873108d3f7e31d8fdd8de61c627edc28d0ccd3f662c186c70c62167a7ebc0c3044a0d8413e4fd582720bf27e9cfbf10e13f4635784f29f8f1bcc7e34fcf90be20da7e6c22104a93f2e10c828704a9210642085f49f930ed42d74fc784320d5c142871f1f7a09527e2c35d064d137625c84dc9f8712f409c84f28e2f1bcc38b4fc184420a2412a4fbf90e621923dec84f0f79096e379822106b2096c38f8fbd8f7a213c43c4757908a1d5a7ddc38b07993ee601f8203035a073a7dbc0eb03513ed63bb8fb390c61e5a0b5c4bd0a3505a60b5800902d103fe08080ff0d613ec615683269f5f0aac17e4e4f807a1b140914e399c9e38e41008e469c9f07f40ff8e4e9f5b00f40ad80809f5716142d986129f5306b40e64fa78d8a0b827d2c053072210341e54e6d9f4a398c1ef8e6c9f4b0f9c1f18e609f470fac1f6843e9f4310343094e3783fe07ec71b4f9f80a2081c040411b81fa046a7cec0fd02b6046a73cc05307e202023f7ce790cc239ba053c03b014d1e7e431879e80030034001800100c20edc3a888610fdd3e6e24e80808153039c0544f998df218c4363870a9f2f0fec0404f9581f604827bbc6fd1eed3e4e03a850e9f2312e427b84dc9f1f197423a4f8d82de05cc0174f8b90e61f42258c74910e912ae255807909613e2609c819a9ed315fc35e86231ed13e1e09c84ec9f0b0ab41724f83832a09a40c94f818b0616727bfc6fd0822147a3f0c87d07061d363a687e09efb0fd43724f7b85661ac27bcc6fd097a3dde20b85189ec71bf47b14f758d72189c1a187029edf1bfc15983268fa71bcc7b7874f10ca3d9c3e9874910ea1c6c38e86890bce1c0a7b3c3190d1e3d9a7b9c8751ee321a43e94f6f8de61f4443883190d2a1c6a7b6c2a3062d3dae1598225064d3da60df85929ecf0c6c2f487029ecb1da443087fc9ec7105c7b0c4bd0a413d7e379864704321c647aec5f510ea210643488409eb70e2c1f586c307593d66142864706ae0dfc38c8f578fb63d5643988709ea7147c357832a9ea3147c26184c5005d3d3e2c2865703d216ea7a6c39107a53d2e03a807b053d) (ReplayFast.packedGroup 6 0x23b2131c6510b9e16dc1318ca49a2f3a4c6f282c31ddd2e8e4a68225057a02a45d14d0d8076010425084489a030cbc1a08d0111b133661da8d06929b253466c4d01807a00fc3628f8499b32d4444847b9a06e1ee263fc64f092e11ca63ac2211ed92f362e788dc929b253446486b900821e740368071052a32945e6891111da26ec19f83570c4e2eba5e6c61f19b206fc1a182bd007e0d3c749494d81523fdc020879d138a02a47fb88c9067e02a463a861f0d721bc448c894d04420a8c1a98bcc98eb01b401f807118ea246414a8c7e99e7189c5d789ba99cf06fc7494cdf8c9e125c3414cd98d72235c478833f06ae2eba652c5cf192f192c33f4c7f91fa0a140df8e8698eb0d7c3924c498e063efc82447fb909e1fea618c35706aa240a5fbc5490e2d2f3618b90250fa12f164378bb38e9a0dfa5d7c6f1200a1c0a5b2c4cd16c92e9e27186b0971f06fc5c7483390fa400a3e1c2c91066213c3e14ba385660d6c5d0c34f064d2e3e35e857f0c460a1410c833d0b2208ec3d9c83110be1eca5c1c93316a31b145a84837850a20da5b6c7bd0fa92d4601e803f05562d425b5c8730f712d4618582e295ff2d44030498984c209a419648fb844a0d6c14047258c9a1c9246ec64b0b6d20de10c8254901f1414372479d8b061e723fcc83710be1fe23cec6c30bae16723aac06d00e20a52377c30b069d183601d8041088d02a6054803b0082183422386fd0eaa1bbc4d4852913111bbe37e85350ddd1da642788328eab258c4ab852b0ddf254429689808d5319042d5469d90ba1d54030460f900a068c3ec879c8937122c8378060815302a434e907911f6178c301860f0d06237424d8aff1692173c2de86ef0d52197c63a880f0dc61da4040815d16da2dac66c4b6d8d6a187c2bf82e305c206ec19785910e0620c442f886a96d71bfc1a4837919d51da666c814b1a2e036407380e117ee305c0428045016a1da4430879520e6068a407cd170d3a2d2463a80d90dd2347c1f2814d0ace122c40087fd10ba218440787690a0614042698b6b079e00ac1c58d01099a30c40ad811c96d7343402584d91892055404080e701c22fdc60b8085016902a634e907911f6178c301860f0d062bfc5a485cf0cbe112c68b8c7501b22e0c3748d1f029a159c05483d116da03845b540a99a2e347c1f2844b0d4e134c280880f10ba200424680a916da13bc0708b8982aa0202054c421079a3eec0138d01085602a45fb4b839a2e2e0c284808101c2305c2288d229707345c22583d11a1a11346914b7b84c607aa5b9c4e703312d265808add0dd1202e405878190c21e02599c50d01012b760af8adc95ff180c306804d00a611bc57f86e316662db45a4485590d2215434d4b6d9a2e34342278c1696931a9c027805309de25ac68f84d91a192cce0278c488c1f23ec83c8b330d3a2d2437486790bc6183c5b5c30f01012d9e0d18abd957a1e12307cd1f198a1a9c3078603009e013402880531892305c652827b1a1a13bc12684d912192d965ad811516c720343bbc8630eed2cce83c88dd11f62d2407480ed095212945994b5b87c2140a599c58b1a3e31d45998bf696a326dc3a94b3387623404264842f0ac62cca5a4c6790dc62d440768cd91692331259bc527166d2d4637186790bc633646628aff010205845a4c37d18e92cfe5c1853516752cde296852b16652bfe028804f0d520bfa574c0f502512b6656c853b0a7a14fc5b24ad995b22dd42a38ba895b315242a58b5a93bf2d9c2a68b9c926b2e8c2a08b6c9013150c2a28b58893723ec2e785e320f21aa430188090d0624d44a1849b1a45266e574883990722d242948b8e9073148c2928b3689371a7437489cf13be020424d899b1071277e28489de90731aa43538839027213cc17f8ad90799266e1b3899a95d32ecc59f852f1711277e0b089df0ab231d24efc6fd0df62f345d98549174d1d7e7d9875e939f14344d5c4a90101266e34e86e919e61aa41a8899b1356349c04049ab86a2183c30189aa926b180c404868311f6178c83c860f126a0d444cd830f010226ae071827d0df61bfc4d58b2906ae2ba24d5c35506a62bfa4cdc3510d52252e0278051060524d647d85cf0bc6237483c894b061e24d24a5c60310121a0c24d88fb0dc633cc1778d230d4e13b441c49358dc615fc37e86fb0dde1a9c37f80811cf2013c4d589df1296273c27786410d9a266c2a484bb06161c7c49a887705461af442bc85f10ae1a6a58cc795160721843b44ac38346203c55ec85d0f3120e637e86fb10722efc5bd8547175d20e641c9063174120e62a4854d16d5202647d88dd1012178c34e86e90616162c37f834903a620e45618b03037e0cf463f48398dfe0d2458c8abd066233aa404c80910721bec37e8b25977e2e6c57cc52317992b6601681ea907341e447d85e30df620244ef86790a1a02045cd80e70df61bf45df860d088a14a45a8480991f619e42f190790dfa183430188090a1a141441c8d228fff1ffc4dbc8630ebd20e641c85490a96266c5b1808101c211c241cc9ab174202042a680e108e22daa404c6fd10122ecc4d58ce6901323ec37186790b9e178c2de88dd0afe41e437786a90c1a180c37f8cdf164a2f1432086cd101214240ab8ba70a920d5438f8879109e20e483385ac901326dc04080e11012152c2388b729013)) (q (ReplayFast.packedGroup 6 0x42d618586e8a1670aac18582de961f0e7c2c94b09961211e458750b186461ac2857c6cb1f0142b6046802ea15716f42db47598eb22192854c69d0ed9405625c9014a14f039422150a58b7a167a851c3c5005d428603a84b4a13f1ddc3a8509d8c660eb284dc333043a0c6a84cc65d0c25425e15686b0a12b057c040509388221462848c38f0751423e3298722a11b189c1a087029fa73f4c381508b8cae16d2844c1b10395421e1c583caa10b0e843f68060a10718c436387088bbb17742ce4fe18c623f82840c6c118ea0ff4374507f893215ea83ec2150bc941ee3a987ad03ad41e60fa869ca0eb056c08f505f85460c6281cc0ff023d163e310858e9fc31b1c7c04fcb8bfa1c227e3c65b0e453d9e31a87089eb3082c0e94c758d821b9a5bdc2130bc92ba606f808095bb12f428c458f873e163a4e7c6590e4511b6302846c93130e2c1e7413380ce04ca439c4a7139d21a61438fe090c71bc47b348618de63d622cec5830b39217e368903890bb191c7e3425b8c8e096a42dc6ff1311216637b8c7490a7011c57446a98b021aa2427c05116f521361088adc908b1bdc82f483d8c7e3f2a397c6fb0e5d20be073829e86371bdc18d458f8afe163a089c035022516ae2c085aa838700dc0e141c1806e07021d1c03907450e8601c83a0814700cc05140a580660292094c047025104b6023812c8257011c0954127808e049a08bc035022d02ce02280b2816b011405a40b7808a02da0ecc04903b1076e02481da83af01240eb4119806a04621d2c0390749045601a81148773012c1dc43bb80960eea1dbc04b076d1c6e379871a8b5b16042d647b190d21ec2401c869105d1d6643987588e8b21143a247e9908a1fa23d5c8450f551d8e42287628edf21143b747f3908a200a3f3c8450fe51f8e42e87e68f5321743d4478590ba1e123bcc85d0ef11f163f187c48f6f1f8c3db45f5909e17d2418c84f10991f0642f87c0900f217c403482790be20c23ecc7d9104d207e3ec881e8fdb1f643f6483b8fb220f2409c7d9102520163ec88048fef1f643fb4825904a20ea3dfc8250f7d1eb641287ac8f4720943d1481d90c620723f2c8630fc91e3e431878e8e8721843a147a590c21e9234dc85b0d351d6e42c869a8eb3214c34d40618eb601823a9c75900c11d463a980608e8f1d4403040138e8e004a3a2c74500254076379901c862f1bdc18b43198dee0c6238fc6f30e3d145637a85148b2315fc2c845938afe164a812c05320491176029845c8e4b1bec39248dd8b0a2372691c4911a4520ce31788329a1b18bc68640a98df202a282cc05320b13fde37d8ff6a0e7039c0534fbb80a63eea7ebc65d1fad3fa637c8fe89fd719147f54f618dfa3d820b5c6fd02d53ec637f8fb09f53080c7d44f9d807a3e7208dc03d023541be04780a683d701440f543cf80a60f3a1e9c05307a50f3602983cc8797014c1e543d180a60f427a6c0531e991c9e37d87268e531bec39447238df61c8a395c6fb0e55073601f81cc8a3b1bf428e451b8dfa146a196c6ff0659146637e85188a3f1bf428f470d8df21c32056c03b015906e62c481b8872f161c1cb4121807a048208ec03d0239031602680c48b7716142dd4f95807a3e52055c03b015502be01d80ae823f00f408f4123807a048a2cfc5830b3d168e2c185a28b7316142dc45b78b0a16da2dac5850b69072e01f81ca83a700fc0e941cf807e073a0e8c03f03a10eae02083aa875301041d443af80820eba1d6c04107590ec602083b0864f1bfc193432b8dfe0caa7bac6f11ee916862c185a08b4b160c2d247118df21c42387c6f90e1d1c2e37c870a8e131be43844b238de22c8a3cec62b0f3940ee37e903a9ffb01447fe4f5b80823d6a3a1c7430025419e1e7858707261ac2825c6b1021a412a831c60b045608a43589061897e1304017504b8c16412a5b2c14900722d92825c609013e3fba824ce59206f3bbc1be8ec288bb1174812c3910799097e34f86e484bb097c12e82fa979b16140f48bcc96471bd437b8b22a00b188c0df823a9fff0acc1ae900c9f7f193c2c285cf20953db67b68fb380a613c27becf0506fa39da68fc30f1a3d16763618f7d0b3904ce09985091f653db62788f6d09d93ece27884ed07da3db61c983cc9d272ccc2be4d2782c206a2599c50b166533ce6798a509a47193c20684709a3f0c340404d018bc60c343734cf394e614a454648338c9e12443414131861e04c417e47d78fae1f8c4194ce7844231261ac864717471bc462447d1927614d449e474f8e9e1f425d0c6a109ca1ba24a6c6b50c3e1c0e378870290e316145e64263974601043ce826316a224aa131c8c9174233cc378861f0d6a1c0c432887316a221c44648ce7129a2e846798ba312360d241aa82631e19339e4a68ba301522d446734cf386820cd446d4ce78ca23ffc49b4ba196a22324054894d17460d8c67382251a021bc4020879d12561ad430f870310ca21cc438826305662e82131c351200624bc2c2826299cf2d4449b4ba3857a232419f8ce717460d246744ce791920af44a680a917460d2419f865100821e747ff8cf319ce27144a083551e19339e19f803f19ce3a4c78681bf06aa236a3dac84f0f6933ce19f86b900821e741a8826319e60cfc35c803f0c3e339c5d78e93037e23c2673c03f19ce23f2679c9c519e6) (ReplayFast.packedGroup 6 0x12f45038feb238e21d28e2d1b71416471450191ed23e640f48f78a0ea3e728148db8a0b0f8a284c30c91c51f7e222c44788750e921c0c295832f14123d4c0bb81791fde3dea8cfd19f140947c62008456a3df16147bd51ed8f8a284c2a6854b140e282425e909323d3280429a8a04a38b281435091b7233e282a807d00f02ea1844196519f8f8a284c29a91c5233e28028f1c5051f0d46de8db86cd0d9e283c50391d723d2478c50451b78c76469c38b8879106246dc50084850c36199c14689e0a36f18ec8d3871710f21ed4418918f14261b048db91eb8c6a1c428dbc32f068a27844fe828d0c3a3fcc33385bd08ee12042428a03140218d420691b70486028422251a78a86469c50351e9897a16148f3c6c11ef54796240840708ad478e3e291e19416477e2918a04a34f14fc2a28a09234e280a8eec4bd23b728248ecd1c51409475e8c78a129ec310447b051d583d60bea8e9ca0923a314ac50251cf882e11aa8e6c64d06d61cba8e5c5bf239318e47f951c78e923efc84689e0a38b14ac2918a0b23871f1450951c186aa27fc8dfc17506511f1636087c4a37b03bc14a51bb9fba17bc18b51b9851a08ea7f9c61d1fe546de0dd81bf0b3e283283fc62d0e113a662e4864b0cf920d60d3907e8f8b1cec7b387090e1a1854318862d065e278450887c5052e0a345028a01141a0e7c39d830b21020ec476a47c5940a2804506839f142227847df89fd037e164c41a87c51d32142c1d88297051a3b528dac20f03a53a663728e9923430fdc1d84e998dca1ba418282150596074c2658e989f7f3efc8d051ab8e7a3d9a7dfd1ab142618c43598fbf0e1146ce31d835522293efe7df873b141546b61da8feb0a9a21e43fd84569f7f46b47df8a1523631cb48aa51a586d61caa7dfcfbf2343283435d8a049f7f3efc8d289fc9f7f46ac50986311f7e46844f051a98c76186c24286629f7f46ac50986890d6646a4385834513fe0d5438d8fdd2006150c2a2863b141e281c5018fbf1421468643a8f7110f220c48d58a13234218a48d8873914220a3431d84850ccd46c634786b30e160cbc1a289ff06aa46be10e8316a34346848d6ca1323571adc50251a1a34221d434491a914021acc7b351a98e72284431d87171fba150c2a2853f06aa281c5018a0913fe469e0ba8f62a34b1afc50251a1940a3dc450086b70d7e284c4fe86350d661c448d0834513fe468e10e89e0a3431a3c3598711065e0d144ff8355062d467e8498a089ff3123c7fc519d82ca14728cdc41102ea14728ccc2ad1f0a0b7c0ad811c9007200c42451979eaa3f727d7c30b1f5d465635c83390e05464e7f18716a3230574287518f8a6228128c6cfe30cc5462e2f182630101462636b86b0825f00a4011812f21dd461e16181c0a30b1fdc3b951838cae09e28c0d17b0e8d11262fb86050885110622485fd0881183e06c860f0911457e1eb8389022a457c1d0517f82b204720ecc5a903b145f63cc81a29f430eb41d486331f4145ee3c08126a2f317fc30884448cdb0fec25a866f0cda184a8bbc0f7022945d636585a4a2e71fdc3c54473899a0e241d0446d88da11ca8b8c04b008e386a3dfc6530e550a3e3a987bf051d45be07784b4a2db03a4259516b80fe01ec28750cf80f6433a8b4c127001e075a8b3c15f035145961f883d0a2c701e40d451618bee1814222515f8fda1dfa7a4c6611e91457603f80770965456e2df83a2a2b303ec08e515781d60a7403d81a8a2ab0dac393515381ca349a8a8d0e1023a1b1407f514f87ba1a728a6c0ef096601fc14e514b8c321ae419f8702a2930aac17d4fd182723f4480651478cae07a42db514590621f7a8a1c4330876184a8a0c9670a96260289fc6e3060144f6084808f064605ea3add04f0eb544ee08486b0a27303d408a513785561ac289ac1b1039d44ce0898009014544c6361859ea25f03f408e42eb85d61ac2868d0d1022944b63b78822a257023c05547a3822a1dd43c088528efb1e8c3be5129871626242e583aca24f021405a80a5224b26dc3b551238226435c0945071a0e20292890c2b7005d43ee87d876ca23f03e40b381290f0a1e422ccc5990759447604380a32237059c3c6875c8e333d547c58718a2331f743ed8f711eaa1c6288bc6ad05fd445637b91130bea1f5443c8718a2271a4434b91119fba443e7b98316a21b082c0e7510b841a0732884c08d014d441e78f8f190abe3952882c695062d440e17688dca20303e409350ff819a032c72050fd811602d26bcc0d9019e35e287dc785024d43e61f28d12a1ef06ac0ed4c9f9a0a327c2d48d1aa1eb132c08a45c78ea620942e350f38c4e1adc38147b98f720dfa878c7d90f1543be83084eca1db1b348018ff10d5143ae35784eca1d3088412b498987d62622873c1ab03814396198833d13c92ade1a08335067e2ada871c0410076110a7bdc6ff1ef543860ae8122a1bf0acc86650dd86ee3942574cae904f9436e07280aea1b3079c2dd50d78eee1e0a86ac0dd015d434e15982fc961f188458750d18ec61dea18cc2a306620c62867c075053943361ad82250659432e36086e4a193418c19350c783d20c0a85ec30b2179218e19a8862a16b1b1485a50c58caa0f242da50c3837e1af42c850c18672216285fc6470e3942f61558fa6a1771b2438550b98d821ba285bc2b503d5))) (q (q (ReplayFast.packedGroup 6 0x3b4256411f823e393c07f52c180960e2484252bf8caa16da8bbc14522ed024604880930c254af622880b4a577080c75052b9889e02d295bc24d016549fe01a927e87730e242d483b8a56b0374053446580760394040445f88be119430952b387f215ac25a52b18f261d8c05252af86620d4c42c4b3f86aa087438c4b31871e0eba4cdd2af13362cfc298853316614abe59b899a99e733cc95792b10a6a2922958ca69255f14ac2968a4484d7119c234861284c309841358612a2bf03dc267915e848703dc1618112847308e42f48242a55b0fc42d89024a55701241ee85a90ea64aa63d681daa54f04fc07c8b67024d4a9607b814909962d8e08a8b6309f94a8e01380c4a543057408e4f9380f23e4a94fc1ef0356070a94ec13d01ea1e8a86bd0d702294a6e25984ad0c5e111a94cc1a31f6a04527cbc0ef1f2d4a5e04580b285b70b6c90e4c4789b2311a94ac37506de32aa949c30b243949d63ba878d02cd497e04a8feea413482454850ed95322a44549920921d936ae92f8daa998f49d463d8cc7058a307a948c0cb18194a3e3308c6aa51b0c2c0e7528b82a230d2944cc19029231b2943c13d250b03d409352838d5a061c0c18302a4d349a467e83df1a254a060a68145185149fe3ab877b022949f6068927b810e028a93cd279198e0dec653527986f20df4655510d8b0616248865277823a0b828b1c07d22c5456617082fd02a305448ac5275a4ea308415f8c1aa4eb0b041618c7ca4e71d5c3e68308a4e3056407281a8a4df318c632837718c149b609a8fee99c333842b38ce2a4d700e401b8c82a4d30f9c1f18cf6a4cf056c89752658b06161c1d7526381a203645f651338eee44ca930c0230239497e00e806501550b5e16b81cea4bb01240228c02a4b70234062525986ce0a0292bc7570f36068a92ac7870251494e33c907ca4a303dc5b24b53889a13545a94b598c02182423b846b0d5614646218c3d089a13545ac85131865493e0ac8122a49b050c26b924b8252202c27e52498ebe068a923c3f32461073e2c18589039d49162c68c66a4870df465d5241827e04a291fc04b008e30f291ec37d183948ee2678c28a4731aac2765227a46e489c63652378aca158c687523599fe133468e523398ce133463652318b06161c1d6522f8b06161483e8b7b23fd48b69168c5e904b20943a9522d8b5231a2449c89111260202915cd1d1a2a159c63952298b7e34924a1c6ad1285489e2b08c6a9b6300f46d85225835201ec0a992238d5a16142c482fd05fe0d9c0f55221991a30b41618cd4a43f01b403781a8a43b056c09147ed8b06161490e8a70874b01843f683a4a43b29bc2df8a6ca43728ec2df8a38a433480450e521787e603a421c84b4a42b160c2c28b93173216fc5ca521383060bf2908ccd506fa32f2907c5830b0e48361fa83aca41731ec2c68cc8a4132a4c2df8a94a40f03a425650778d3e0fec83b520582e605bc7f741cf841a073a901c123185d277e3898ad913bd48066318c5d058630628ffcc7319ae0df466151fd9a0e346426c8c42a37b1a7c3844db181fa36ae0478fee9b47160c2c2807d00f617926cac0770351361607784b29aff1b1c3884d778cb21caa17bc04705ee35da6b9c5f70bfe09f2496c7e710210bde17b86c5009236141788d9505ee012c6d28f951ae635fc6d58f5b0d861b5c6d18fb9125a36c26bfcf951ae601246c282f11b2a0bdc6bf84cd237a368a6bfc0491b0a248c1618d7f0d863ee28dec2f700963d6c6d24c1787160eb23f4c7e9102124b66bf82c30b1a24b217bc0491b0a012c6d28c17237a139c1f7804f05ee0bc437385b120cd46f602491bd1b0913a627486b0a3a7363c1be8d94a37b0bc437451a78b621b92750c1ad03950c9e1298ea085730ae41148326a31f16941078f8095d712142408aeaa14f039c07784429d3b1b543584a1381da429a501c0e5088916760ba852123f9074e2ce81d293c3104428e459d8f8a284c445888f05660d748fe91d283a746f450a8e9d14062844445888f1416469c8c7835d056604c48fe8a090a4e284c31686c10e160d144f08c750dca074c2ce850ea3fb05d47a8832c8a431abc29051fb81d6349a8eec4bb0a2946f65018a11233f19348084e9da3ba3a748cf8a0a9d3b475c5018a11141b18b439c91f493c327f44f085d7236a28340df8e9c83a727f44f08a0d037e3a7410681d2994b21c465291f9040a46f28fcc64b0b9e19f28fbc76f0f2542ee1a290baa3eb1b0438451f38c5a1c3a8f0cfd30e2d463e5018a11231e1ce45094687a3c22822342c6870bee1a1242fc58110bd47062978a049407280c50a835f2382476450486af14062854395860702ea0cb28efc6592021476e3a4914aa38b42347f28ff2a383470450491c50f8a282c8e091df14114746360872d1ecd396e7208e5b06e2392a8e0d1c10c0a476a8e0ca03202228528dbc7350e4d148628f841d0a41280e31d91b714161f14509861914064744504841723e6470435791daa3e71b343678a0f140e0f248f7c50523db12f427551c1882e1f145098fbf23820cbc38188651eaa3f741a891db1116223c115c4c3098a05d41968229045600ba8e0c7c514263efc8e08fdd1fa60d044f051db82ea147a8e8d1b71416471e3e291c5a3a2284a5fbc6cf17ed280e8db8a0b140647148ed87c51426) (ReplayFast.packedGroup 6 0x2784849817302de40aa9eec6530b6d376e1fa83a89baf376c6eb53c9881a4f229edc65b06d21caa9ecc47107fe17d29eac4250ccd45d68ba93d50b3d4f5e19989f8a7ab0fdc1d453d3881a11129e8c63f1fe54f3e03d807505294f3607380aaa79718a42fa53bf84220a5277dc735277d376e26584cf1df5375e6eb84c91bb540a631e9028a793123c238501386be404c19653c79062199a9e2c09101554f0e4018664a783103481053bf8e762aaa9dec0e7015d4eee2fb8605087d371e6e3832aa77318fc332539f8b9616da7b5c1c7005d3b1e1ad8f6a9b970d849cf4afd8b3e168c1f5838b0c660ea2572cdcb09963b1a55acafd156a2b921e3c053078e00ba98fc33d263d4ede074906ea76b054417153b38c2e16fc8e5880321854ec623b8440a30707a48c14afd851a0a1457e503f80f240fa9d7c04f009a06629d6c0ef053d219e0ba88670c22147255ac28915694eae8c7807f07ee072c2cf53a98c3a08fa9d3c28101c20a7a8c7c5a5231e072a810c65d2041348e206862f1a464ad422253a5811e02b29d1cff3107e211a93bc33313d54666156919901fa3e1488582e0a3330ab48cc81cd00f6083493b53a18b7a19929cfc2251f614e7605d846ca737088c0f181b8a67718fc99d53998a3614742629397883a00ba7cdc4c308361462251c4a31f354e563278470a71f0cc430b938f0e9e46ba9c9c33d050a08648025391867a27aa9c7c1bf043a46e2822c657228e07a42de9044a6ef21942f79376a71b14149c5c4bd1f0d4e267a79147270f0fc41e5538585660caa3f0c64705121f8438e5383868608641438f75200a1ede3db886e9fa73f4c7ee49ab894e26aa8d7c2a3066e46ba8c5c5e12315432637f90c89ebb1bcc7ae47e987c21fa294cc145253113fe0a484fea5830f5c96052ab83ea4aaa831c6ff20c5419e0299066a6a703249a9533d8c324cf299dc61926752cfe1998b3ea5af03e496b455181161542977c0f925dd4be606792f8a56f022c95b51ad827e068a097c06f025d444e32291ac8bd717ac88948698c7e21a2593c04f164d090e0a38242a5f7033c97d52b9819e4ae295ec0cf25790ee61f183b89b5700ec6d551278192449a239c3db08e507660fa81d8a30f07e48c3512987ee44a29c0c0e726e14d9e1f893669c9f15b472750e783de439a8a4c30b2291217e321885e9d3318ac74c459987ee16629bfc20b039943fe06790fe9af3036c6bc4853827a214a354c6cd0d51213e102884e8e5f193439749ff842220ba0e9c1d313fd4df639d9338a56b023495a537b82b244ba17bc04505ed305e1f58c16a4b7037492d537986d635da843c3eb210d11761f6845c815317ec0544fbb87d63eea7d4c03f1f514d1e32e80c305013d762c08f5d20050ac6158934696c705245b153779f160c5a9bac5e70bd244429b9c41115b941961089064a6e3082c14f536f8416072a16dc15b05b54c161d49305075924b607480ae85b70b6c16c44fd89aa156c9b7892d09f94dbe26a844d076d4db603f807905394dae02381430d3942be0e590af03994da603f8079052a194414f53678b620f329b2c64f0d024d8e2fe8470a6c31414278535f8cba11ba87ac0f7029243d29aec14f0d394d6e073906e9ecb3d9424453598c0e184423a535781da06a29aac9b7260d4d4e2179126a6a300841d6438d871a0ea29a7c1b704594c6e98d8a8514d214c4546534d81da349a9a5c43925b93e5e1098f96813b027404d8612a69303b425a52f181d24bc29a3c2af005d4d1698d8a84a687038c2564b2782a62c9a3f4c7e907414d063998ff6a12f1bfc84b533f855e0ac4803533d851a42347f2cfe50ccd4cee1448664a6731b047b353378d421ba299ac5870b0a1aac275933387da0f3213fcb030f0202d4004812684ef09fc3038276a66318fc12b532f8b96451a6bfc6311afd371e2ff87109b8b371c2648dc4a65b4274222532b82b2047489781010a3d4ca635182fca64f0394837531ba636148c2938a7284571abc115532594d64c8e29a8a4aa643029c220531f837e39f286bc0f521ad4c760c0851ca6372a5c98cc52b14d54b361ef8389089a4b3289cc13d22714c5e3ab88110a014c56236898925ba3e9432a8470a6270ea496e838d08d54c46315859ea61f144c53b530d87964afc1e7530b885a4c1e0429306a61315c40d44d9580f63652983c0c901494c16319859ea607155c289854ea60300e41ef8756a5ff008c05352fd87de020297dc08b25714bbe01980d9027e4bba97cc42d224d4bde36d80fea493492405252f587da118c1e547a389961e8a979c421091113fe27f8114a5e310e405552ef808e4602976d14f0eda43f28bdd17b022544ee085913aa5d7134c09452e9a2e60eea973c3bb0fee1e2c09452e582c2119227fc77f102613fa3f4c7e909f94b8e1fb83aca5c30fc41e7517ba2f61dd296fc0e501554b761c583eb075144b61fa850e8aa3033c22885570a2602d48968550a5b7035421580a4a5b3021c05252d7827e2d9c0945285842a020286bc13d21ae4a1296ac0c90856114489352d3810a4b4606480b48e4b1ccc39252cf87de0f2a966c4db076d4b2e17386b0a54303f4950514f8096453a964c017003e0202963c015003a020216cc0ff02390b3e16c82cf0d614b161ec844d091144ce4db9132a58710bc0524e4f87f2)) (q (ReplayFast.packedGroup 6 0x533e7708dd3099a3b5277bc3751ded045e0a480f7022d4266112909895ff2bfc93e54cd90621f52a65c33313f552ee31794baa99303d493f50238dfe408aa25c3650b391b2637c86c887470f8c1d153ef8c664fba9ebc33527ad4fb637e93eca72b125c9ca52b7819a4ada097c067025d1c7e367871ea537343494d4b0f8d762c3a2d7c6cd0b5d4f86317944aa187182c9f0458f8d76163a311c6232185531e2b791faa30301248c047c38c46430c0df87c2a98b051493f54c38c0a1c8aa60c5f70e4552fe1f683caa97b0fe425651a38442468aa5dc4a10d0552e623b8444a96f286429a8a28a96b2a0429a8a46a96718c48ba54b180ea12b2a57c0c31f1d52b631e84810cc552ae31c8662a953022c88f512381ea448aa53c221062d40a630d9028a94b0cc451454a387160eaaa50c4810ccd527e242861b0ccd527631d8662a3e311e48f8524b8286492aa4dc605088d2cb62408485165952662978a4e960b1214582509f8cba52622f6c5ed0a29045e84f8116a933030c13d5497879213ca7e5c51b0a3a1a847e5471f8c8a153438f54958bfa181433f54938cae16daa48c4a10d09402629a8a4e9feb1abc0dc43a78c663fd401783a7087d3dae804871a8d9718ac3658f6aa91f4dd47e9548d84320a1c11e529b8c5e010401d944b25350e5e1e1839696e318ec3228b708323013c0268190a17710448f586a10a313ec61a28fb10bfe42ea9e5c4012795522e0b2816a896312c45fb54898c762fda04ec09d02f5521e7d482fe8f671ecc80252df811e4b7a888c3590c8e08848885485897a3deaa41d0210c2209f2a40cf8b105951fe3248401107d505e2039416a8fb030c0cc53979f364e5c28c53f18b024fc22d7c6410b5d312619d821d0c4e312215ccec7057207aa0e4c6cb03920b8aa3dc2a72555465619d90f28eb30a8c3ac9194a8f3185c2fa53aba75645d40404b0d961a2c1a890c2b5224151dea3a8a368fa70d543e95475866a2a5a58ac4bd0dfa1c14858816a961b2c5423d8b0ca8e702b49d280930a3d51c60ba816aa8df43c42a7546da64a2a5aa35cb3f0f5d415e525839f1521411e1b59056908b411c42254638c52518a7b5d1751ed551a616886b0a8cf3dc434b8840a8cb00fc01e82e4a8c7191420091148d931b2489b54618cb61caaa2fc35710ad5156a2a89f0a8bb1b2438641c98392071c0f54f8986ce3e22a2dc0c304ed51665598ad7050a2bdaa2bc0e522cd51561a08a96a37705d486645eb8de617aa42ac6f71ee2215242bc6471fb91a6e31d86191fa517c619e88608bd717ac34d885720a221dc8dd45eb8be217aaa29c199032a025406250238ca2408aa28cf11099a3792a27c62706823f4aa26c3f109e13d9e35084f282f3081414a417782f205dc7f74d238d923d9a248c4911a45215634b8854a53701cc020803b00da4a6c871544b8922103422153c787e60ec2559c28d05122aca414c829090218f49e3517b81ea04f48bd42db85be0b6c17253e3813a4f8aa24c52f1491511e19989f0a88b194c2da53b985124ee2a21c3f507615106144863f0ccd45d6020803f0b493dae7b59174a87f0daca1bc13903312c2e39f8b0aa85b104422254298a6a294aa0cc5c9228d4f86159835d202e05c44a5816d1fdd2c2e5858735155146767c58696a2b318243584efb869e0ca2585cefb0e6a1adc30c9419066a1c0c43588651f1650b4a1b85f322b250a49c68b0b06a64f82585c31b062e059415189e116154566a0c919d06a23bec38086c5062a45628cecefb0d6e1864a0c83350e0621947c594370be60ffca16919d063550dea168efb0d6e1864a0c83350e0621947c5886b10da1cd4378943f286e50a49c693e19f3628ac50a8a5315060a8c9e093e127122a92822c367208950de77d873528321adc30c83350e0621947c586f110da50fc18a8701142a0d9ca1b543f86a6088431f86970be950f632a85b485630ac435853e18d6e1bc49f0543b8706052c92453e189724f8234bc5f10d2e0c5aa1cc5bd28651d96184876501491d0e3a1875ca86f1b148acc2ab06160d348ac5435824a075418154338d8a0c2c37543a38b1a0e8aa18c3e724ad463e361918e8fff02941f387fea85f0f9c34e542d9df61cd4a15c52b151d50a629a8efaa84f0d9c14b5425844a508e0ba9016a8430f9c24447658f9e1d929e0c48f2781507e56f85bf15c50966024804504b1507635186eaa8333bec39a85350a565062a0dc477267950665478a412336294aa0bc6490be950562de91468633059418c541380a2014c2dd47ab83ae1eac3c35411837606e257ac07f03d52b4e569828515e9503e2958a8a8fff1ffc244540d931211aaa05c17520252c6658c81a2a493021c06892489f6b3ed40d154098c661682809c2b32025501e1b587bea80b0f9c30753e18b024f829cdc2b52735500e20b851ca803105c81053c38d76186c9e1858ea7ff078c8a450b38d8a42ca9fec367218d4fee05c80f0a7f304e40c9502d832e065405c902ca7ef160432185f4a7eb1cd455553f3897a1ac29f8c643107d4fbe01683a7231d4fb632e84170c254fae047817aa7d30eb422053e786ce0c029f2c65d08d54f8e89d817a9007200c33150ab86a63ae241ec63f0f7a20c441e90ab1fe54f863688856a7bf1ef441882550cca42ae0ea90aaa127075418282faa057) (ReplayFast.packedGroup 6 0x319c5f48c5101a2051457f4bb78206497a574c6010c162ba47fe4b258b06161434f82090dd20ff42f24af996164852572c3f909652b5e28290ca95ab17fc303867e906b03ac9df47b987f241a22d7d03d1fe216ba15cc523153108a61ae8fff204e081c09c8faf164a0ae4159894b20fe430c3608f7b097e418c80b8171098200bc0f186ff0262047c41a8229065e2b540ea83150f722be215cc7390c5a0ae23dcc1d3060a0a5c57291f50c6a1ee45db949915ad2b9618286e103a60d5c3dc8ae5051227da5dbc35705123b32592c22906ba04e47d7834e845341fc159835d1296409c09c83291f8a432411486a10db613ba57ccad520fe430c1ae82b31ffe409c18281d512960c5436090631ef6405c25f84c102e200bc0f181d30f7227aa41ac73b10690ae615c8af91d8d0ae665282b915f347d41a74ad5a6ce41fc861835d204e04e47d782b31296403c7ff8af90d824aec8318f7b202e12fc2608171005e079c592873b0dbe1ce47ec8b9915aa28ac5de8bb695ab2be4592873b26ce2b5456d4bbd977a2a925dbcbb70a462f0a5ded3b3177a148c5e54b9996262e545678b9927662e4a592d36714ea3ffc1ae9027040e41fc1598131106a4d9c54c835d26ce0acc8078523151d2be69ce936720fe0d7481382b302623ffc103900f15f220d45924af9a73a4d9c5cd82b306ba403c5df8b0b15f10f1e21f8cf2845305b40b8907f1ffe0d748138207064a08a41e382b8a73b1c0483f90c306ba409c09c82b302623ffc103894b201e526c28386e30db6347c8318f7b202e12fc271817120c2078c0d69305273a543c0cc925b01c64eaaa87c46501da4eaa9cec0bb273a03b40cc549b8e0241fc1ae81391f5e0acc4a584ed0d420d3c86453638bee4d8a9b3c35d204e0acc098813923be4f6c3df87270e6a1b84a878f6c906b04e49b085051f0e1a8425f86e51cf220d49b354538bee526a83fc60d20fe3b1c5a8834ea7571104679507f82720d74159860d218e3b1c7ff9027040e252c1a286c1275601bc360806d00e6221445e889311724ecc461873920fd4eae037806d003218c49d551a78686224a805c9ad0a5627723dcc64706ae0a143dc88368c1b0d74813806d02723ebc00c8fff040e07ac159900f0c1a402c36091670a0a4d8439d91a68c1b0d3c679860d1f89402e00c8fff06ba409c10381eb00da04e480585b128a5402e7ff835d204e081c09c806d003207aca2986e320153d062b285631e81514e8629452aa930a141468912aa8f148c4f54ad586ba0acc8078ad50a462b3aaa2d1210d61550e2f085e301013cee6d484551e7555067a28f3d089e36baa9fc06b00ce143a81ac64f00a601342069034aa7b1004889553b87de0fe423554afa042547ca5753999f363e349cc514585124514a204d5f8b9e16d26a0cd411abe0bb46a8504d84324132a9cc1751f9554de027805309e550460ea9410aa6b123c2205533856a1ac2a98c42d08a2449aa97c143223d54b61bd83751e194bf602992fc8c1b18442ff860caa57437c112865703d2431c0c48280aa530d548d7474fa55e1d3c9c946938d261452a93c33b043a0d64a92c64717453d76320821d0c523d72a91c2fb03160bfaa90c1d5209e3f229cad39510f1547e1f683ceaa3b1a3c3814fc98da23f22158c6c50dfa182420e82b0a2b31bf48ac851e8bd712e436785ea9ee746bc7b9871eaa3710640608474a8f315fca3c54f781c20a72a75c61d2745467637b870310da21948ce94f69ff715fc30f8ffb12994ee695794cd2771443e10e833b06aa2e8e5d194eb0d1e443aa75cfdd0d122e8a40dd4af29d64d1a40cc6190e0517be40c887b103641442f75519841e07328cbc09120e540ce323903310561f6c3449196902b07a49a345ed9eaa205425d85490bda2fda7e4c6431f91429638390a50cc9545e047802ea7e71bf49f9548f8b5e1fe422d537786aa4dd69ba948f26ee1c0aa8ac195012a0662a89c6c5007e00f4171493595b224d216dc6c505b554462ac8382aa1f01e40d49452a28b45141c1431b82ca0c6a787cde1099e3c3aa86c523177520ae846882b2065542e1f883ccaa1318bc2508411087d541e76a858d1d0d54162a08a64aa0703841328178aa030cbc7e954ff866a0d547e954fd8a5629daa7dc0db01aa08faa7cc52f14a14e563b4858ea20b105c9ca50bf86ae42fa2f7c3550e3a1c6c2f79104a86b1844233828089c350d427054f78442505a39bc7371fed1d96068819f0ec940762a5901ca9eb125ca0054f38c761c72a78c5bf10bd53be07784aea95716fca55549789025102851c65503ce11c423580c12145465609c9496908b21148ca54ed809601242d750238c5e408aa75c3b303aa16baa74c6450a961c5aa73c3650e4d4cee43688312675209641285c4a9cb196423554e387de0f3a814c2892051463631d918d10855386075829ea50b0fec94254df882e52baa6ec54329b71b3c42147e186ae1f82a6cc7390e114fb611193eca01b06cc17f409b8272197406183671f120664a41900d03c6077ca6c90ef201613b404d83bd0d5e09f442682fca9b3058404083ef07f211b2806c3671fa240349a383c3044e4482a41c0c30cba03b40759482a9af0a2410c93a8a2d30094014817a8f531e143d49168a9ab021405954d387ea010402680e120c9534636d84e50d61)))) (q (q (q (ReplayFast.packedGroup 6 0x16240e68fa903da0bfc252882513a617145e3883b0342067c0304825904a0df465885a91925209664a85a919950b760ce82dd2429203640685bd054a1a7c37580bd0dce0b2c39f934c901b02f434f85bd054a1b9c165867b05921bac907920b08e60df463c858d195d127e21c83aa85970b2405e869f0b7a0a94373873f0dd618042fc8681090e055c16584a5202e483c24f46398aca340a24fc6010bf216f405e86811286197c30486ad0b0a162424f820503d60a4c92f808126be544c49b90e3137223f44bd81bf12ca11e4644449fa41616f493484870d5a0bec0c2849e894b16142c384e7079d0b2e2de82a50d3e1bac30085f9017a1a04243815705921b9c39f865f0b0a162403f83d507ea0fbc165884f030a405c905849f840249ac239814b093e01242528c89190a03642d48824894b16340d58cf719ea0364955449f98ee163464c42cb8c0217e42de80bd0d02160c2c481cd2416127c2c682cb19d9127e64082cb9f6e0dcc23942c9817a1a7c2de82a50c721b9a152c5bd0bf202f430082a50cfe1b84185928d1556203435a861f060a0b24436886b0ed21f0424f8937067e23f44c581bf1916164c26682ca85931ad4164449f893e16f42fc80bd0c020a943408aab11aa347c2528938893f16f42fc80bd0c020a943408aab093e24e6a148a74901b16f42fc80bd0c020a9433f86399556160c39f8bc30a622e4a152c283060a2aac05e85f9061618e415282630e7e26e4298898a8c731ab42c18939138e252c19f8351078f2f144a642a586164a3405e85bd155618e439f86e10cf60a0c18283c70d6a0a94164d08d129a0cfc55f42a590de1d341528b17157e0d041648386854b21bc3a686b50c3e0cfc1c382a515b60b261a78ce0854b21ac3e0886d0ed206fc6458c890b260b241658567054a2d921e3c58317862c6c56f833f0d724234437874d070e0f1c67047b7a11a1edc9c946398c0217e433e907701de347a243c6ad0b0a162417e884f222d11ce9228c5c878f430c1a541df97a206fc57341bd978e149c5dc40bd9552160c2c281df078e154c05e8da320fa1b8c36f830b251a0f541fd83f107ee49ac31c8c8f1a3a34546858cff0096048c6178149099a2d6c589880d102206f43f28757090e11ca31cc0bd03be160c2c2907d07ee0c2c36f86e31b46160c5c98d1d19fe133490140bd83be0c2c1e3869f017a18e43728b0b0b0616145cc46398dc218e469240bd861a180430486ad0d4a160c2c2869f138a271c5e78b931616349412f850b0a0a2ccc8338bad1a1616a41da8ca316f23ff424c80bd08dd2b1e1ad8346956b0a8c19c82c8878f077c1858aa90b0616145678ab5078e1d042fc869f03be0c2c03690c3068e1c4255ac1df078e1b7c370830f061a2aa414f8ac703522ad45928b8a969b30742668cae956b32f46388ab506ea0d9c6784b25851a158c6304ac79a3632e41468b8a878f077c2c18585158e41f43718b4d07f60f1c0ef85850b060c2c5548acf97862f1c58b93b315b52b1e55485830b0a2b1c5e19229178d2b1e0ef8aa91a4a0c345c5828d198627fc14f80e117ea03bc60a8d15090a12048934639a51a323c2c6920f19fd0f1e8b3922a83bf1ab434f81df164a077c1e38acf0b0a160c39d863910963f3c36e85bd128618043568587172a1794038820905f60bfc1b3813502722ad47f792e1158e546c5ba4b9592861ab42c2858900e601fc91181351fde2e540c780bf23a92e5603f92230272077c1f883fb0b0a2b3c39d8b950c72212c7e786dd0b7a1804304846f244e2dd65d48bc710be2dd25cacb4d1b4606a25a6c5830b0a2b8e03c80770bc92b1e65c8555197518e62c185bd1552161c56392e30c712b1e2c1858515be47245e746398c1217e42c28617169a2b1c21f84770cc619ac31c828d15c52d3630b8b4d178e2b8c242828d0cd52d3630b86392396198c2428ada958f2d348e58ac6959f077c3a08c8d0b0a160c2de8aa916162b3c5c98b950d6a18e48e24ca18b06161c9714c8d96162e6a57cc5850b0e542a1e3c5850b06077c1098b7b00f20a7a0efc69f0dce2aa41e38af90b061a7c375873b03be483c5c5828d191a31e4657858d153d323614b86ad06ce3f5417d8f93040a0a7a5c5c5830b0a507a3e3c18505f5077e5c587c718e2077c65e8ab50c02182c1b3827c83bf1ab414b80eb053e0d9c0ef82fa8f8f33541e38c8d03f21ab42c28589029648441b9829719e2091442782ff194206ac0eb87a50f8e0c2415e8f9524412e2e5c592790d5a484e0c39212a4f348446384b8ba4be0a5a5abc66119852be630086090d561ab435285850d3e1b9c37592790e82142c2b590670a3211ac5ab8af91a412d5e5858b56970316fc9e14b5797022d5c2a38b8aa4f31a7c937c6e70dd614143a0525f8d5a09a413282faa42b49e493750cb8d5615bc27543c7878e405e2c1858926fd0f1e1e3901723fe418c864cffd20d3180430583672446060c13e50638d5a403a80bc2030d5a0bfc17d818523fd0f1e35685830b121a7c37583c70e7607347d4901705fd409e638928f18c1405e03d807f0272143a1e3c69f0dd6182435585f90e8215ac285851924620f1a66bcce919ae0de46394b25964a1ba417d82ff07fa0614917500f85f63ffe0c282fe979715bc6934bbf8c12160c2fc858707e62ef622283ae95ff) (ReplayFast.packedGroup 6 0x7ec93d81bf13a6197c2e34677851e1f1463380ed18a20b745f481d7136e017493d8bc7195e084433b47c598a20b745f4828f03ae26dc93e8bc7195e1e9e10880ef0cef0a7c33d8cfe85bb314407b8b99051e075c3bb867718ce051408982bd039e320c3d382dd03ee07ec657882519f91e9e14785850b0e0f5402e87a70dc633f45ca83dd178a33d43c383cd0ede112c23190fd180d1e9e074803b19f22ba45ba83db19fa055467a82151cf119de14780e903ae1ddc8b3856d21ea33e216ec28f01d2314407b81d70eee319c0a28113057a073c64182c519b60b746578211052a437c1a342dd806a319c0a280d70d3a1e6467d81a30aba33fc3708cf8851f043c01a86ab0d5a16242c38af9193201245d68677195e07c43e28c67028a0dd4676828f049a301c02682dd0f4e00ec0468b1d005d1e9e16e87c515f2326433b8caf03e201243d3803517d22f1c57f42dd8cee32bc57c8c99006a01245d681f10f8a319c0a2837519da0a3c126818d180d0a3e67b82dd0f4e1a743b686090bf20a3c5e38be9256a301c94b8c51087e4e9216ec2dd19fd1f1660d8677195e2be464c8bcf19da092c300860b04f2057c30486ab0bf206a421f85190f8a33ca60dc677195e075c5d689b701ca037c5e8cbe9180e2f1c04280a2979f2be464c8677195e07c45d680490f4e00d40c08c51030a061c61d8c07027a42a495b4bc78b061624118910b190519de0eb89b70cee301c5e38be9054a4c1a5e3c677180e084457c8c99175a01243d380350c02182c2c185890d3e4dfc0738c8303de2f1c4ff935b052a3144122828101162f3c63381450d3a1db40594bcf82be06a486d836123560d325e3c5890b064dfc641867715f2075c3bb86010c16336c1629073011e314407b8113028a04f46338c3b106a0bbc140467795f232645d68bcf0f4e2f1c6338145190607bc0708211052a091433b4bcf8422160c2c481cc978f2be49414bad99ee036c06780d5195e301c5c58be895f31e9c67b82071ffa2be406d80cf195e09946034af995f20bc461d813d173200d43ab8787250d2be61038ffd048a160c2c48bad0f0e1dbc5e38caf04ca301c05b844b089e4dfc67a8c8315f207ec67e4bc785da33b42c181f719063ee4169836d19b5075e3c18bad03ad2f1661d85850b0e0f545ba86e319fa0f7467a83cf1753134c4294b7587aa1ab435285850d3e33e41ed923916e91e9e67b83e524d21b8c67c42dd8cc21b7c67e41d799321e9c5d482ef05ba33f40fa8bc503ae06ac9468c82978b33b4300872b06ae02f25e1c0d903452ea63c18ba89773134c2c2858709ae136c67c94e319e92eb61788ba9a50e30ea5ccc049008e32641788c3a85bb1b7c67f414f99fe0b740a5814f18ce531c67c42dd860a075416e91168cef01245cc42dd8cee07cc02482dd202e2e66641926b035641ea16ec1d505b919de0f985830b0a0f5467f8677173230ec02f805d07aa33f49348ae907ba03bc33d856b19ea12cc2258463180e02dc3d4876c9733160c2c283d5172a19dc67e4b9587aa2ba41ee8b93894a33d216ec2dd18ce0dcc0658ced031e301a16ec30505b92e2e04690728cef084c33b85e496f302142c28587257a4b4467b844b08aa4ccc67a4b75a0ce33d25b2c0cb01ae3012570c63b0c822b825adc04d00a20a025a6c69f0dce1ba40ae9542965348f460f4acf959e0144300860b06c241b4567c6ad159d2c9601e85890b0e025407e802e963b063c0864b17962e340a589cb1318d12c6e58d83e907ce343a58dd0f91a352c5e68985a919392c4e62f85a918e12ba61f183e919f12b9e53a8aab0a622a6256fd03b133513362c68c8b099a306a56dcbe917de13345ea4acf9272433255fcc5b24a230b24e9c2112759271e9198c18938b0b5490e494b9a4a33fc2c68c8e928711cc638493982da05c47f74937969a32e241dd251189920962c1858507f6494a406c623290246ba0ded2c7014d02f605e81bd0e721f1e2fc91bc8b8b459c91242a597d210b467b41dfa46a30ba0dec5c5054a0c2c94681bd03be0d245738ab70f8d077e1a481df06821f1e67286df19d1171646890c285972f6c630823118b90a9635682cb054a48541a7834d2a26430a170cc4d189e0df462542a5854a121c170869f0d5a0b7c7ca8cc714550b8624382a50d5a1a7c9da834e859716142c482cb090e0b8410281eb0b8a0d340be90de8b8b02f416582e1090e0be415281bd0c161ab434f82df1ede077c55b8ce50cee33a20efc58315ce2c74594833303be31f2170c2cb090e0b7635687c6859702f42c2858920c60b2c170820905b90b2e35685c505fa054c90f81a900f201dc16545c585f23654911459383f207f463c42e18c0217e433f85710d010b7683481ea8597250c83182f915d10a9615280bd0c0217e416590170d010b2e2c185892a310a9605e82c905c20a92164c69f0dd619d437442a5817a06f4164869f054a1b9c33d9210859331c4152c6790cea47fa0dec0bd0c121aac2c2869f0b7a2aac15286e70e7e0b24165880d05ba14640de42e1807e0fe44a186ad01da05840408203201d0b7634f85bd0dd60b741fc86ad0b063ea417d82ff094a061491642dd8b0616240e881bb0b7a1a7c37583f9017a1b9c33d86b50c3e1cfc35682dd05c20cbc4a6886d0ed2164c01c83e3017a197c35685830b0a)) (q (ReplayFast.packedGroup 6 0xc02086010c12160c2fc85850d3e0ecc2458b2b1942491c2378d13241e297c52e889f0b7e298433e86eb0e7e1a048b1884c975b04f4a6447718f5a1dc25ccc51309b6447a402c5830b0a20125bac3db26b92cae9238c6a900b19e45bd477381d61d9e39f81a889170ecc1ec800309161d9c30483b30c0202c423b846f0006160c2fc85850b0e297452f8773088a0eac52183f707ea10b45f98bef0b7e15845308a5b0e7e19f23b9c003166e18241d98601016211dc23787731656201452d4b2b81ca2dd2402c6ab0c12147c52c85830b0e0ebc52a852b26fa298a3b9c60907661804058846f0d56040c3b984ef039e295a3b9d20f00051d9e3048601016211dc2378c4b0ece227c6d8920f183231b42658a548ecf033c23b86090b0617e42c3844517b60eac042842d014a0fd43b38c6d100a1584244448b8d5618240b2851f07661804058847708de296424585230c120ecc30080b108ee11bc52a448b8c12022c1d98601016211dc23783d9019e160c2c285871656108421683ab00f20fdc95c8773100a122c52e8a5f0b7e02bc5f94b2b87b2033c5954b958c3e1ad45d74b579a4a2d5c68a4b9380ce06a25bcc583182d2dd62a981a8966f01f49184b2b9eca4bea24fc5830b0e0fcc24f4b2586b202f2404c56d2699075e40489de81fb03f4688844f1a0d073e8fe814f829e135426b8c3c829f341426d8c408207013c08181c081fb114422a8d0281474494051400381fa053c62880032542308a0a7c0fd039e053c0eb8c0719f6144c355860902ca147c3008cf708e2114452c42a5a3ee059a0ebccfb009a000c6118b2518a2144c2fc860903ae10fc355851f21aa0a945244aff87de12920ebc0fd039e053e2b58cfe81fb33e40018c2302a230ec07e814f03ae03cc5ba8afe829f134c26c814e95ff050c0e78553115304a43c588130a01075e35580031846054407e8c3b19f2182491c800519ea13640eb8c510a3e29dc2898cfa83af33e40018c2302a230ec07e811d2472001467a84d902b633240eb917f18ce2dd40a18047039e154c1478c071152032c98b40fd99f2000c61181511876050c0e785530c1217e467b843f15fe319c06c8b2b01fa0a3c6d58c0703462fa415293550f2d2cae3558aff039e15f42fc8609087e147c58ec73b19e52bfe2fc8609087e000c611932b26f645fc6288023015a0a9467d85131491263e355804f00a613ba427c04d215920e60f98308906b03ec7f74825966e20e23e2c2bd1f291e9e50981a88ec7498405341cf8c121aac2fc8cfb0a32073c62885130ec6111c5428a490aaa15641528cf9269a319a3b1d2b50006308c0a881cf0006308c9388192839f1824355851919f6000c611860101fa0a3c0e78be91b62023c02780532a6e05ec61d847520222ee456c898e839f000c611828f0142073c30485f9088e301c67d860119ee11c4152855708a22caa0e7c00318460a3c60380c919f6073c07680ef18ce32bc2ac8b790ed62c0c4db87950f4e068c0a58cc8839f000c61181cf02ba0fe430485f90142111c1478c070192021467d8601095a112c23a84a5187602d458187950cee06a463346778ab246b20e7ccfb0006308c3558cf9039e15540a884ed14f10b760ac9356851f013459241cf89a613540a7ccf5000b16142c3951e8007000c0e78cc903fa07e465790171905000e0a78cf7039e33240a38003187603d41478113000a036c2438cae851f073c66485830b120af4147400581ea011c67b81cf1992051c01a85850b0e1dd43bd87810eae0f541ec8cf525d60f3a001c1cf1992051c00187cd000a320c1618308838316242c3803b2a2d00160a78cf7000a301c300860b0b0617e42c49017195e54647d48cfd0d02326413d8661049a2842002c0030ef6013c0e78cc9028e160c2c48005190600fc5db8c5101ee044c15e81d0800b000c3bd8763195e053c67b867705ba013c0e78cc9028e00d4161824302263144002800f176e1d4401d879f17d208c40e04763839e332480b8c83048606246284677819e0364603818318cd000e0a78bad0005171e10282651ff9000e0a78cf705ba073c6648147006a1a7c3ab804b19ea000c1f783f10dd5000e01a814f19ee0b740e78cc9028e1d5c0228c07009633d400187630fe616142c383cd094a112c67c8cfb0ab6122c24484210b8e028c86a8be88b8f0114603804919320a34a818cae85bb0f541f283d9172633e2147c2c303a2320a0a7c14f18ce03b42e385c4829f073c66485850b120dcc1be8cff19da32bc33d884f1932053c122829683af160c2c281ed040207f467e8caf0cf20fec2f241cf83ae26dc14782dd195e19dc63380d70f4e073c83781cf05ba32bc33b8c6706f6336c1ba8ced0642035c0a281d717d22f1c89982bd068d1e9e07480e317a119de14780ed02be06a42e3c57119fd0b763d3828e839f0a3c0eb89b718a20b745f485c7195e19dc41281cf19f919de3e28c6703ae26dc62882dd17d2171c65780f7051e1ddc3008609022601640a4813d25b233e461d842107f2393c2528475018620d20e7c1d7136e314416e8be90b8e32bc3e28c67051e182c0e78059029204f496c8cf91876108472782f105de4d1c41a45c781a62f1c93d41cf8f8a319c15e81cf190619dc1478c5105ba2fa45cc81d7136e00d42e380c9180e2be6a8192828b8f) (ReplayFast.packedGroup 6 0x49b2009c26901a20b540658bd30b8e2f7c5ee81ab0006498c4028bf317aa03dc58d8beb0b520e2402a805d0072020c00987450fee1e4c1dc83bb02ce151c5f8426985aa0e8c5c5826887470e8c16a88050d3e123437284a58cf6274a1d1c0cb10221294604800305aa201460985890b064dfc600858d0076031c2c283f907462cdc60185a9137a2caa1d1c3f916a6000c0658811094a30241c482d5100a304c2c4858326fe30042c6803b00ba031c2c2804f02ae02041028c030b522ddc5ac87eb0746108490384af0e6e1fd460880bd0a9a0eea5acc1ab00b64aa25a9c811094a18043048474966f014459547ad80b201743d644a580060b5440280cb1022304c2c4858326fe30042c680c7000a0fb45018c1100a6000c2c18f79166e040c2528bfd181e144c2648b84966f00ec35584ed165741942434b1b88c6280e2c28587266520161fd88048f5b1eb4094485b87120eda408cb8b05a91eae3d581268f5b1e1c3f383b685ab035c5b282d501b232d43d6804d007602347f780f300b2000c40884cf183a36c4626885b0896118c65d8cb10ab2144c26d946f0251216e06b80d9196a000c40884c919720fe42678c1d05aa2d940268db10f5a16142c383cd197632c435586090a3e313409285590a26136c2798b9d0ad6330a408c0d716ca0b543d686090d562044656818d189a147c65d851314d120461b99295194e435c4e28c1c8f5b013401d808d1fde04d461b449f83da07fc0fd849e81fb03dc94c40038006483c07e449f8b0616240e68c788917346c0fd8c8a87ef1d444db92d881fb000c92380fc83b3160c2c282c90bc907065ee82d717c503f600185830b0e17e407e8609177903f607e8003093e070495a8268838303f4001849f246e160c2c2848b16360fdc93284212462305c03587ad1a36344c6848c2d099629bc0e081d9076a040c2448c5b10021de48bb41c189962d8c95280f30382316a3d6c0030d5648c407e849f246e067430487ad0a3e15d44084835954629bc2958a889023160c2fc85850d3e4c6ca6c92088f8b299c53783b514a91eb603c906e87ef0fdc091848b286513f60278834891b1a7c37543f7966e000a16ac0d701a22f82134c0d92521076668d8c471a1103f600183f703b2122c07e80df0d5a09a42b79167242509a616a80df0c121aac2c28519030e060c0bf84ed131212348b385530ae22c6c2fc869f0e2213f40e786ab09da1704134930f1a3109a61348b59187d13f60e786ab09da315c6298c3318b231542e081432496004427e448d8d5a0bf216ac60b0d5a037c59b818702fe0cb40d4856f009a010434f86eb0e760d2c18882d501022cac5df40fd800603f41fb81d90f5a123459b81a924ca2fe430085830ae215bc6068c0f18224f242658c171812432c5a947ad891a056430485830bf2161c91883af023a0fcc01180a708891706a7e8a80891b160c2c380791771122e650800284d303e492541d987ee03f400185830b0e2ffc971924718e2122c62e81fb006e01340208c6b07ce07649078c6d04d231848138a0301b612343d0936b186a03ec7f7808d05960bc462f87c521cd123606d8801241e31b42b0848d084210b486a8bda84d30764635804d008216242c3826901aa2f6c046802f01f6121c0ec804d0b0e16240208c6b04d203545ed808d005e03ec61a920f18da15842e380e10d5616141088fad07d631a458984ef09b215d45d2450386aa28ea134c48b0b8e076462f804918e231ac1f38c5d03f600dc13487530f5a317c63881fb0b06305c58990f684d3483c6368143251507666388c6b07ce30640ec8bdb01aa140c13481470292318ca698c6c84d3122c62e85c718be012463881fb006e01042c185870ea226dc2e08c4b04d24b622e0c5c718be01342c48587012a2edc0178c3501e64602281c1d9091618042fc90270d020b2c4fb426988420eba0eccc1903b205245e241d9809a161c2c48041011a00bc0798c1918d631c42458c5d0d5a160c28180db18c2171c62f81ab102209141348bc7176e216c5e781130eea1e940ec85c0979f306462e82bd058a480463289ff0e720d225e3c5c70d5a0c0a408c5c7009a161c2c48041011a00bc35586ad24b62044086818d0605204630086090b0a04dca06450398e2122c62e81fb006e31ac1f38bc70eae20449078c1907ce31b42b084cb0a052f1e2c1804b0b812f169078c6c94071a7c27a86ea89174a3434f920f0dd50fde63980030916483c2b98b370b06161c12f83f70756280c0d44bb98756280e30485f901da280a595c5890b0e01340468b2a96f3118c7dd4b2b805e277e35586ad030605fc086448ba48e000a07ec0030b0a122c2258fbb24620fcc07e4773827a448a3b3c44b0a8a277a24dcbeb08aa2fc2245c0030916126c2c185c1982e31a224dc003248e160c2c3800325c602c430086090b0617e42c2849b02b22de42378d0914be29742df8a610cfa1dcc340449b816218043048b7908de342424d80e50c02160c2fc8585166e297c52e85bf14c21d9c33e449b81622de461280351a121824300846f1656033c02285830b0e2ee41d583f51a0a05241f385830b0a297c52e85bf0b82458c2a9849a97732fac01a8b2b07ce182430080b108de033c02285830b0a1084983920f14be29743b08d050b82052434e4b2b8b06305c681448b8162))) (q (q (ReplayFast.packedGroup 6 0x38742158e188133012470180451aea09c470b82651c0e0db470940978092380c0f493db009623fc2d788f280af3864021c3eb2945001e0228d75000e037c6fe80e11c0e0124701804305da0df47054043808a35d400380df1bfa038470383751c2d001e0228d750092380c8b88043188a310c003805708c6119c1358e1d0366025c04c85b10792388c136827307220efc48a8881132e428c04086cf04b6251c1ae90d302da057c0ca43bf8092380c8b88c45008a35d40038057013216c423484632a061a021c8d171008a35d462280491c06001c02b84631c3a02642d88e2304e611a49bc89db0d0201146ba80492a06380a139c5c50cc2381a136c0491c06078404cd1710092380c0038c45008a35d402b8c4304d606cc23484631c3a012c0f5820504124de470386811c4619844e585af13b5025e03f83bf03d5015e0628027004a025c04c8fab15ea0f32003c0451aea01247019171188a310c136826504e609ac7038613255a388c00380570d02451c22e4057a2e20e441ff897700ae12949c48f4c857705b415d90cc894b0114024804b07824f6c4e589db0c86523a02bd2ad228e4092003c0451aea01247019171000e015c6228c430cbe198470e8e2507da118c25784b30842154c2b58e21094a09b413986131f4a10c42698e1909921fa2252c463094a03142d98413012e184a2e2c65f0092380c0228d7504ca16a610294f689d70fb423184ae894b038c1f6846325460f3224ed1870efa090a24dc07b00ee4c2216aca3105aa28dc360832d8a6228fa16ac6c5142e1b04361834b147e28c451c833f065a28f48a5886d209e126c5208b0b139e423c16a8a2f147653c4519449b865a28f43628a170d8228fc8a588651eaa28c43508473146614ac7f58a351eee28ba239c6a123c50cb61968a2f092e1b0c51c86c5142e1b0451f833f0e6e29044a688651eaa1cfc5188f2305aa28cc2a486cf146a517ca0081d285ab1b1435082d4865b1b0c51c86c5142e1b0451f833f0e6e29044a688651eaa1cfc51886a11fd628cc16ac50509d613b47908f5b1f2a5142134c2691e62113c796426988aa114479541c18a3233ca02ac1c104d2015416a85710ada1a7c37442d5818e17140e0428f8c121aac28c931a80ab0704063916700aa09a449680c7014e007495a81c1007615c424e884d182a033466142698382015400183990c1217e421f90da83830154063906f00aa070402e81928383015406392fe80bb00ec2c48587109d015602a80d305aa0cb40e09239000a01746588c3701a632e426c800307120324602801318c2180435586ad0d3e11cc1478c4d01f2061c3d68269197511ce0698003073224dc533405d890e0b5402a80c90026031c02e85c722ce2ffa02ec487038220141969239000a0154064801300b2017402d800308e6126c6368c5f162631a41c484d907764b9c3fa800f2551126e2529283182911ce02a80c900261ab461a8bfb030e0c0a196c05501aa0cb468a80d5002631ac06994c719690cb616a80c71a4e015406980c900262ffc6308b1b002620142e38b1318e231a461a800307321aac2c1858518de13cc26d8bab202e11ca16ac05501a6032406a801300060e6430485f90b0a0b5424d832d0ada001461a8bff18c231a463788050b8e136c2178b13088e2ce2196c0d500260cb224dc32d0d5615b45ff8b1b09e50cb6635856f1a290b5635584ed00aa034c064800305aa07041dc832d000616146078cb9100a171c0e78c9f085e2ce21dcc00307320e8e30485f9088d0cb60e7832c8383015406980c901aa004c0e0432d885e132459742d580aa034c06480d5002600140e0cc6b181a2be465a405580262f6c02a8beb03820b545f680cf01b62f4c57c8be085ab15b491c8004838301545f5801317b61aac2c28587065a13b40e083ef079a0b545e980cd17c2531c5fa42d580a6004c5ed85890b0e277c06080c3005e01c416a432d8c02182435686a50b0a161c34f800507a6419c238902100fe0b567fe92828383004c5ed8159018e06a202acbd70d560ecc02a8bd501ea2fc427981c109b6000c1c483b300262f6c30086ab0d5a1a7c3d6849b17a6061c0bf82698e5645643b380bc8383136c5ea80f500060e240098bdb07321eb42268bed0ada2b6c94e405597ae0cb4001838917ae01545f680cf17a60a3c5ec80f917e211343d64055818e01545e980cd17c22fc44028bf317a600f41d980030c02182435585830b0a1154279847516ba25ac5af858d0b7e07045b083050cf62d3202ac01317b6000c1c483b317ae1aac356869f051e2f6407c87ad08962fc4279915900060e6430485f9088e393c2898bef09922df2009c05d0006034406582d504d2498c5e988050b8e2fcc5ef8b1b17d60e242d4801317ae01545ec80f907460eec8b9924087472c6c5f5832d89b62fc202ac00316362fac1c4828f17aa2fc426d92e910a5004e068826905aa498c4028bf301962f4c2e38bdf16362fac2d48055009a2edc00940558006160c2c2803f137616345ee4013802600f427e826901a20b540658bd30b8e2f7c931880517e62c6c5f585a90006405c5ee858d031e180430586ad0b0616145f3832d147602fc3958b2515f5004e068826917b20b540658bd30b8e2f7c931880517e62c6c5f585a9009a000c2c18585202e2f742c680131376) (ReplayFast.packedGroup 6 0x460a310c59500de01b4038807310da21943b48f550c4616f43104615914601b401e803f008201c432f828d053e39fc2678dc08b6316a4451806d00e216c44998615053e24c41468767123a171c9be89270a4624a23b3c931114601b4020807308420e7c76a873b125212d42428ed08c2b16c450689328b6316a445186bb211a21947aa85b112621654037806d00e201cc02b8bcd207a24ba2d8c8a30d76423443688310b2a18ec8e591c5282a24ba2d4c8a30b2a00fc02085a91256096c3ce86c30b4624cc49885bd11b21adc31d91c48b5316a447688a30d7e1654037806d007e0104038807304b61e7436185a30b4a172c30a88f111f22b84366833f0ecd16a62ca803f008216a42d888471eaa22e412d86c30b46172c4e686cd0cf116c62d485b111711e4e76a842b1a9916c62ca803f0082096c36185a30ce616f43be45a9807e01047ba886d106216c42d486c30b4a18cc3c945a98b623dd44328f5510da20c42ca806f00da01c403989bf0efa16f42d447938e02228c2ca803f008218dc36185a30a6a16f43be895e8b633dd44328f550b2a01bc036804100e201cc3ce8057179a16c23bec63b1fe51d9e02b91e08cf301c4037806d00e6015c2ca903d0e2e273431d8bcd13ad19ce02089c30f3a275a338c047175919be8a388f08c43015c8a3903d1391171e31a803b0082104422345c59eea1c0c19d891a8b67089440a45a980ae16a22d8d03d137516a681e9147137515fe2bf84468b2f0cd4a524595a7b623422bfc40d096513ae0619359268d11761da84dc877f0d340d9427d9282096c4a442738c3e189c47640a3810a032405194d480af4f6c02b808104fa262c1df827d00ae020422e8273130215244bf44a58afe20fc3d7900484e7030c1b3801b2802537c1e7914703d209ca22ec3bf0186015c04092c725923e247bc84ea877f09f402b8081077e450402b808100360d9c252813907223f0c22e83cc894b0efc13e80570102259c2a6897e877f09f402b808127b6262a13ec36700ae020400d93db04fa04e425283910b2a11741e68fc3077e25ec4dc853d13590efe1df89a10a8a25b22cac505072113ae83f817a894b015c040827d20fe4b1c96480c31f123de40bd445da28e07a489f43bf8a7e152c4b74391827213b47b686af27f909f602b8081007601049ed827d11560e4422e93e1077e12944bd89ad0a8254244dc44a5807601049f085430a9a25b4a84896e88bb25942a185490a9a25644ab94f5129d0e4602b808104fa0e44455836700364f6c22e896512b615242a68957129e537c06183cf228e07a42de934704ee2d4410b82250506247446f84671275117602b8081072222ac00d93db08ba4e241e585e5094a13ac2ca854d12e616fc4ba459593b216fc4e844eb807a0104275897b13a20ed46f584cf1e5d13ae2a6889a894b41ac2a6897088bb0d9c02b80810036030c20694af03d21172234c8fd0a8623aa233c623066e1eca21bc99d007601049f083bf12d226342a2950913210e4613e805701020e441b689548723015c040827d06ce006c1c8854d086e451c0f493890b92030c22e4437803600fc02086c30b4a17f431994af129d0e469ed896506db18cc1b6427d86ce015c040801b04fa0e4421b80c3082e52bc8a381e90b92117614f8276886f096c21b8535133110de9ed88d104b6153429a8978877f0efc2a4854712f50efe21b899c8723117412d93db2016096c2a4853513510db6361917484fb0d9c02b808100364f6c1b683cf11a20efc1c8865d01864d6413e828308ba150c2a489a11346269463f86411702269a22ec52913190e461df93db00ae02044688391131a10de2a58968877f4f6c02b808106da2344379801b079e537c1c8896913262654200839f0c42239c1df93f1105a3da45a88924877f085c10e9423127d0e469ed805701020db44688421007601042a6897312e20e7c1c88975095e17942df8f33085a358a1c8c54d12e20e7c2a1896f11c600fc0208b510e7e247c0df8e9a86db0d9c00d91470cae3d3c0f49389286a030c810827384ee19e414f42718e7647d2136c6c505564fca132c03b008254d212dc6c7296506ce36282ab28c9025e39d8ad680af4f6c026805300ae06cc4be8f8f06ce025a0d9c05327b6015c02883671fa2267c2a389af012e146404cc051009e1abc181409780a2013430886050501015e02b8097113e1534457409780a6014402784f30d5e0d9c181405780a60144026865d26b24962003c049008a45c47018d75000e025c04c8d2f00ae18bc3198fa904b6380471185a91c0e08c447b88ef04e6163470e84371c31015e0039171036618ac02b82651c3a01247018007036618ac7d48e01013234bc21588e112ba08c42c68e070ce2388a132c0491c06001c0d9862b1f52380404c8d2f22e20fb4339866f2946381c7118e190462163447741b3808a35d48b881b31c3a038c27541b38366388c13988c4836706cc04c8d2f012e001c0228d750092380c10485950b2e3864700842b11c208c4a7b8e068367026469780491c0645c47d4825b1c02388c13989c112c216340d994a31c31096e10483f10b62179204cc045256a35d204bc0451aea025c69780dd04b5025e04b8099008a35d40248e0304e2385c1328e070462380495d82d306e2382a12dc045221235d20d9c3ed07d6)) (q (ReplayFast.packedGroup 6 0x9048f982558e5a06ca120c1b30e5a090436282550bee1c2212ac723036509061a381b30e5a539a0d9c01711a104461348d9f1b4211346ce40318c9e125c8e7401784820994110825505120d5c2ca806d00e200c414e81b30c8e005c01f804116a204442d888d90c2e4ee495783312a0e1f54828911907061cec418887d11d651042af94f2822309041328221062a095414481b304b6191c30e8333167e46cc3d7884707fe4ea4a20842508ee09f4088895a84fb00ec0208635088509965a8888500da01c4037807304ca0cf4449426584aa1874120821905121654036807100620a740d986470de600ec01f804104ca39f46a18ebb195209f40df858d27460ffc213891d0c6a111a13ec59500da01c4018829d04820954144826506ae3ae400b835d04f909960d9825b112222e412a861d0482086414483570b2a01b40388031053a06cc32386f3007600fc0208b8f272606fc25295070f5e1ed469d8e7f07fe1c1c39d8f550fbe109c22389592a2253ca12ac031118508de2168ed08367005c464411184820864323891d127640141ac87190f5d00c600b824103660d5c08882190c8e0a14132945f10f21ef412a8b8304b241342ca8755007a00ec018803f0082018c39c832f1d0e374c76a8d4d198221840fc8237019202140a38f5f084e02943b087790f421a7408c839d253d09960d9801717061b340d985950c5a1ce46528b51125d06ce0888241050a0d5c323801703661b34132862d04b616543aa803f0e72329474381bf1375099632f89cd0ce621c49c981d50f5e2dac41b41b38482044432f801728be21e43da93930ce6096c45c40638c5a1b040314111802e171a031c7390e15005e2ca80170c760f1c21b806312122d44480859511ae3dd443688310f6a1da41a1887f00da197c03882990c3200f401d8031007e0a348e2933d0b4a16f410f821b0b4224440df8f691a7637041cd92db02221d0a031c0630566005c1e3843704ca06cca89832f060a2064437835705122eca132c3c7086e005c31d846904c9168601f8041281111a601d804128361102132c01711b209948ed887484cb005c1e387130b42239ca6d8feb08d2099447145a1a0fe018e1e38437002e18642d085c516a2018c46d460d80de01b40388073112517162ca88d70b43005c30c863b0b2a1684481833b043a30c45d145a58b2a00fc0208665200a16f4a0489108b430f1c21b80170c3218ec01f804118920a1c5a8891b0b8a4e0c4368941106218cc9d085a0886f1acc35b86b50b4a260a1e3c43706ae0f1c00b859516a21aec48e86cb10ea3f7c367860d12a91b2e8ed80168d7714d445144378b2a10da1e3c595078e10de482853512110f1e00b86190fa20efe19a826386b21eca00bc43700821e7400b82418b2a222a00bc26311ca005c131898300de01b40388073234e086432386bb0de601bc036807100e625347fd886d0ed209042138f69112509064a6886d0f6a1aec10c862504c609040df892080c7275467340178d76108400b83c70e020efa00bc063002e005400d86ca878f098c2ca890911720d5c1569513060a1b1401e803f1f0a0cbc13183c7050a23923fac64b1abd1aee35d826311c91ece11095248d77098c3d986ba8fd70cec5d147b38d8a25442d289830d6a16544848341050a0d5c62483c7127a0c1415695128d77189c13185951212248432382190d720d0c1ab8ba31fa624f4367907f12fd10de4c38263918610dc5a8826310da21943da8f8b0b2a30c435d8903120246bc46b46bb8b2a30c432386bb04420cd438c46bb80821e744a0891b2726236a21bc595007601045a8826310ca3d5421b86bb120e4f8429a89048d7716547f5860d1215098e29a80410f3a1adc380908d0d76098c39f87b3067e253429889b08f6714c449444378c8e1c4c83f835728be1c7436784370a6a255235dc62f11bd19e622a91268ceb26fc1b6895e8cdf04e4180461589ce143a2d8c8f904b623b22cacb510b29169601f80410c6616922d4cf570e3916562d888a30c2a165429a86788b2b16a42d886150b2a19d447a85bf0cdd165630f88a30d76165429a88d9067e1c0c43688310cf200ec02088df11ea110423b949c8cf3228c46f8d0d253623ac208852311d119d630f870111461aec2ca806f00da018c01d80410b7a14d446c833f0e0621b441888df088211dca4e88f50cea18bc8c546218c76199230ac5b111b218542d885c70b52228c2ca806f00da01c4039862113ae18ec02b91470b7a1ecc43c86790e3a1b3c1aa8999045225223d9c617007601043b488310b1e198c9d889628c4318842de86150b62171c45185a90d761654037806d00e201cc14f88f50c2e015c3b387b311b623ac1aa937d29e64e5446f47b391461654037806d00e201cc02b876711b60d5419882a329e617ac43c88e71062407ca5688e28c43451c30ac5b111e216c42e385950c8216c42d488a300de01b401d804100e201cc02b903d10f21da441888f50c2e16fc2c7866308ee110446f45c7941a23e22d8c5b10b8e28344648bcd00e201bc036807300ae16547ba88651eaa40f445e45c78b6216a40df861500de01b40388073053e015c451833d0c4243cc4eb81bf0b2a1ecc4e4903d10f21da4587895f0b8e4df44d3852313651ece2ca91470b7a188c4168f8b2a5225143b3c22506b6) (q (ReplayFast.packedGroup 6 0x40041e4813903ce546c42d84f289fb187427e48ed806600dc146823891d706940d3808091d3217c7f88fea91cf1cd48aa48e5860a1bb227ec033006e523200ac01509f91ee600a87b891c700545db48e1802a2b3a46fc0151271236e00a95428563005415848d9802a4bf246bc0152a89234600a9398874f00541d348c9802a4482462c0151f19230e00a9396917b0054a2548b9802a430a455c0152055167600a859c9147005481644a3802a128a44dc0151355224600a8b269117005499f4885802a4192115c0150455220600a8f9690ff00549024521802a1482439c01521dd216e00a9060909f00548254395802a0e52426c0151d25210600a8d1e907f0054599482d802a2d2240ac0151601204600a884c901b0054439480b802a3d423fcc0151ea51f4600a90068f8700547f747b7802a3e7a3d9c0151cf100be00a802e8103005404042378f6610bc11b47b39a8e10a46a247a186420d2a04dc01501351e4e26184bd07a5194e32d865303d51de600a83f920a51d560a08126893b0f9424e467781a219da3a9c04b16e9133626680028deb154c49a46cba8562aaa353c6a704a91af637f909883b30fec0ec46bb8d722ad2359c5892a6519d629894f88ce71974a1a45a1827a1682324c3d710b516ce1ad85b28c67032c94b4397897e0e5a315c0c929a918a6362909685bf1b1416f42e58d8a0b92003c047000d183636291988ba348c47d045c78dea505a2e2c61d237116c601c92c08b5700541fe82131601169695e855f1631168607a81128b2b0e3c97144a5827a03d426d82fd24a912762ad801a88d339641b98eee88cf1b3c9bb4437868a3b1a0bbc01502ee40ea213c6c10e211096029804f097a13ca1fbc5611cd50f1e76b8e6706fa3bf21cec1ab09390b8e36282e287372b0c280436d8ba2325a1afc01525090d6626d92d6868700cc1fb40fd819603f219bc33f0682278a17ec76f0fce02d400683b685db00cc06a8752858f00cc064874685330c3417d427d8b561fe422b4273802a1b9499b8215212909a618090b705f90996061865d11f5096e06892d884ab05748a842478c3a0864143823a84831af419b821d08ce1f0c1b8880c836700542828ad7013604e4a2683908223009c015817a80e701c472f83711ca101c61be8ef680df050c094406d8e7e5242020c0150102419410986e6807f00540778f9720ca1b9a01ec2292846131a01dc62b0bae44c200dc14909ae14044058852803300540278b88802f1cd4a73401596a209042ca801b00e601bc306825b0366005400b85bd0032245c4eb89630b42270c47c85bf0e9e27344a4944526ce0f2a00cc0170b7a005401f8041003200ec12a895a8077005400c825b129e01bc4af8595120a1864306914b10da20c4a20848112b20a2400b806d00e20a740d9803f00821cd4a834019802e16f42ca806d00e201bc14e81b304b6183401f80410b4209cc00c88f511ae23b447182892296541c43687351062525c4754019802e16f42d0860d0d721654036807100de0a740d9825b007e010400c8913120e244431e9549267a541c2408735121d006600b85bd0b42183400c863f0d7206cc01d804122964cf4432938308ee3e2c22492af2022250200cc0170b7a16842ca806d00e201bc14e860d048200fc4df9549069e4c7a00bc06f002a183400b801911ea2e3c33a4019802e005430682410032258c47c8b8f06da270a00cd33b2295005e2ca806f04b6183412089171226241c35c863d238a235a00ac01904b6165400a890700de25d431f824112f21894306801722960a2443688310cce12144b78b0b12cd0066037859500da00ec0208071003200f414e8792807b096c00a806f12ea165414489068033096c00a806f12ea1654483828900da01bc2ca8071053a096c037806d00e610842578edc802b06cca03859500de0064489847b00da01cc12d8421095e0054062803b003601041e68111007a091c22a842f1ad1091e2ca806f0032244c23d806d048d00f601d842f1acd006600c8629043210040d9860d00de090401e847b08f2275c4d986f11eea21b49fb89c90e6a423a01ec06d00de1654038829900e6096c21084af002a0314306803b007a099411882691a5100f6314821900da01bc2ca807105321924200807304b61084257860d048200f401f8cb71b9e3a0465982c7058a21049e5884910da199c38189d6803301bc12088f5003223e2134c03d007600fc6968d3d1a8e0b0c127824d1a81091e039825b084212bc00a80c5048d0996037806d00e6096c21084af007600fc0208e97085e34f200cc47b0c3601b4039806f04b61084257860d007a00fc02086f10d7200643818265085e3a5c1628de684cb00f401d803f1a5a0b1469e4247807601046cf842f1a51006623d861b0c921004036807300de096c21084af036600542ca80c50c1a0064038886d10ca1fec41886670cc616f4132845918160ecca3f9445048e07ac6c1426588f6186c01e803f049e0924126947f193633bc6138c8705da0b0c666425ba6f206ca12ac6c30b4501be3068241002e1654020879d00de277448b89c30e4a23e43a7835f129101be020879d002e1654037806d00e201cc9a0891920d623f435c87b68483165403680710482096c14e42418b2a221412d954904aa090401d803f1d86353411a8e8684b7) (ReplayFast.packedGroup 6 0xfd448749d79f26197c8b5829f15ca1b843968449161e060457d89d6961f1cb436986e10dba1cac2fb826902ae143c1fa8f81122e2c3a134c72b0dc2196c8b587bf04d125b6144828d06fa25b2224c36b08912c069078b0495df26741f149999332064a4eec441004e104c996444992de2bbc32f8f9315ca2c04395896f13ba1122580cf930cbe45ac14f872d0dc22b946938b0113ad2c3e7c9865f22d60a7c5728d27069e275a575c5652861275e49489d69367396c57589b2960b17e4304843e9603404c1a64afb86420d32086c6ad0d56043257cc72123492bde28d8cf295eb3e6c9674adf82ba44bc56f4991a07633ca1f1c99107c6133c7318e3d0cc23982578c3f507190e3e1fa838f2609194e0d6865293bb0fd428781570329273e4ee8440936326c44e78e7b03f63ad2577c671032d24ee109893a93af0e944eb4aed841644d47dc82fa813b44ec190809c93872cb45b78b2d08f62d0a055d321015525764ae89d6935726ac4e149298cbe24a4495848114852ad61f783d0935b2ad44d64aeb86fa0dd47784ae193061dd23e8c7d106e20df472e47d19d920dcc722446f8fa211ba567cacf1de20dbc7754adb828a052c6ec4ad992ee45f256bd10d041642243584aaf84164e9c14b49cd839644d44e649b993722aba567c37306f23c1a4e1c9c31b6605046dc4ac38cbe2c342408b04956b0dd41be8ef4956345749d649b1939e26c24dcc0d713712abe4dc80db01a634da556c5591b4d277e2b285591e8527761fc857e8597250c16589f293b7000c5f08cab197a249c63c410d821a1f0a4ecc36b033119c606e808d13310f8e1f18990874b0e94775837b1d610f8e7368e3907c619c24ebce411c960ddc72949d588da10541e7466b81ae19aa4c8c9911b7527461308296933b267433549ab828a26aa4cec0db1339273e0ff81f703fa07c4745469d80721a743b0842f2586003484249b183e226c24e6c5890d6107c60f68ea103e126c60fc82011d0926466db86611b7d0f8e23b89910cc226c21d2c37906fa3af201bc0370b1a0f8c1d249cb87ba1d1a338ce6d0ce237ea49bc9371685272602882050101270e0a38145027a37e24e0ccc519861ac249dc04d127526fe0288080937b032406a8d8a9377363c8938d4c937326e406880d91a8d26e669980d51c8126ce75883731d8914de2898536936339047238df707ce19c24d7c5591c0d26b675a83731d9526ae0a5813f1b6926a62b285591db519e602680dd010119ae87f8d791b1519a66e88d2b1ae219e46e641c985fe3ea42e581c88bcf19ac2f38668934f159476e49a5851a0a24558457f8afe12d23d5c7ab05122ab24d0c283134241224d1c657282526861bd90dc933f3c041be8e6e925f197c575892f15d926760668d7a87d7014c1f58080924b03e492642318462249208cc1451f6a04624ccd3db0189265e2c485f90d5a42bc17149958116059a4c9c0e9096926466df86711bfd26362a1853b151d262e4bb87608e8f011c01a8747130f1e045d4850e93071e0494346038df6180c2fd86f90e821b74340433990a61e0c3b9878f067205a24c0c5f90c12110a4bfc44f25f64614324497d81aa1d1c34e8b030ec24b4c23c80a483e325f44bf81ff03e23a9a4bfc97d1d3e07d475a497d83e608040fe8ea292f73aa40f88eb692f30b041628e8892ef0804a17497581a2012c1a149739d663bfc3308f0292e3439450b833313c50026126800892df3e4c69344a587b21134252496d9aa2028c6c8496b899e10bc522496792ce10b42148d6492d3530438449679e6a10bc6b549659b1e113c76c4963aa8211442268da492c306e442d495f80ee09a24aec37b06fa3baa4adc53f14ed0cee19d821d0c4e547418b48e1851a2aba35ec8e10d7925663628585226d255e2bb857306bf057c076835e8fd708743f549558d8a51a24a8c6272a4d1ee602687b8836f06dc358494f835e072a454c0f907ca22a24a4c201006a051c8a7494781ea490227fc4d901ea13fa4a2c1610a1d1d66378875888cf0a8c19886b908cd232620d841d1191250632b939e8703416c1c0813f029a137a49fce61085e34da49eca790a922a1249dc0e10101166e2cd91b4927316f48d449378b7e2d1249ac05104120202499c4e505fd1266360870c892b126424a8080926315242a58a56925f2bdc23d8af09257121423c8a6092532a54525847b14b5249e11a89258b1a27ca490ce2b1c66198471a491f8462356248ece651a724b546be491ba89a1b92472c5ff0bee2d6a37ac5bd11c9075e56c81d70dea2ed248cc6c5055a0d146e342c39d1a3ba41618ddc922f45247d48910922b1b1418586e69227106c15845a9850616a2488c2ab06160b8a120c2a30481243e83784429217378c1618e90921318ec10e828d06aa0ccc59f88f5222a211c9ea49078d7e0a8c2f5490580fa4282481c20f042a0b8a308d4af06ce18443e881e3268d089e0f4822692030b4c0e548a9828622a247fc4bd232923f639689ce91f703e40b347ab851a0a1457747a98b061b0c35840b38d9e29f2005c6cf0d9a08a453e400983e21ea43b680b30012002c3d548f982ba44b2113c6550b760f1406183670502089c11188c9005e04d49fe48f787da118c9a148f5843a18ec146946b275123c61a988f091e71a3c40c48f1866a4672477c6552826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240b9d31b0df231d484191f5267217dc2fc85fd0bfe11c423a866d07922b8a004c07502e600240be8ba109ce072489e838f263507261a48803123a259c0e4434992c62d640e48421133507264b18bab069100260b9850700ea00240c09153263647d45a281b59ae6042e3d589291db9002603a81990642002489e808f069a05ec085838e801305cc07885090a0e4a8403a84d3036a31d48fa8b45126a17dc2ff800904f624bc0e441b5933606641908441078e06d437343c78d423d6c279438f8df231d48fa85f923110d2676e8965137507267728e091a9a374c7248947157a19da039c0730cd63b320dac349033206be1b382ab039224420b9c07502df197c25580c5a6724c6a04ec0e315c901d603a80950312063404e8d7727b61efc4af80c4813b01d40c4804d0cbe1b4c3a085070dba1be4383816f0a0e06240c6817f0cbe06bc95a809d089611ac0bf92a1137206244d5818d009a06d41e3909102e60f8a0dacfaf068d06be37c8095009a038c57284b5276e118c4e784f324620e3c42d81af08bd05ce4d98b83133105be0b784bd1ef22b747cd887f11861ac427983cd0c0a06d42db407580ea05cc19182ab068d0f0e2368493174d05ce0c08fd480eb4a8403a8add0c123e6c25e81730dfa1b4c0f5c42511ad01d6a1b86d300ea180c0f5846d09c6124c358913d08da0f241e184488927182430084708893197c23686dd0766112c0c5835108d6376c57784490e5a3f8487689df13521984556837d1701112623680530cbe22f43a041eb83d601d4a1b892906ce0dac2f786871db507c60f889b083d701d4a1b860306422c0489d93eb00ea50dc30183210891077637f90b080eb50dc0c5807507f2197c36986dd03d601dc0ee846109261cb457d449386421d0437c8707276e15fc91893e283bb0fe403b84b5081a07742fb847483d701d436e86d3286e062c32f849303d6118496e89d906421d0437c870727c6265c1a341eb80ea50dc0c586dd218a13cc35784c103160c841b382ff03d600940bd44938a120fe424988d9010213cc02889ac878f1bfc1e341dd87f201dc03484f30d5e0bfc10181dd071e216c047857e878f0c8c46f86b0814726ac71c8e471bee36dc4e58e3e80eb028c36e86d326361cb403a809d8bde1f4203ac65f15ca031c03a83f9031602744d58e390bde0f1c73a8dbd139637f204ec3210222197c255931b0c6a1be41e68a03013a195c3438e450bdf17bc3348a650a7e2962334c53d0a8a2a3a051c6dd0da64c6c39680a30fa215642f7ca9914b6152c54240a38cbe12ac2108ae5018e0fe48b6816509a60cbc190818b169213cc25b84c102f6020c334837d051a0a242f78559014519a633485ef135e156442990711a9517be54c8a3714b62a142a584070bde14525a4c3210222197c255931b0c6a1be41fc916d22ba138c501913b013a05eca298025260a1b240e5468785121a1a497c289125d23ee79b8b491da917ee04588fa88d74f4c8b085fb08d52d665ac8ba893173b6c771898b17112eae8e9837d224e35525d4cd7d224e34e2597c56517852cb698d908323ea18d4a2180af12ce2914525852314912b660a589a91db63b8c45a8ad8937b18a41a649319e8a3d247724803a1060fd45a29442828f24c44018df31ada3c147128ee51e8a0fbc23f8147137a07f43a3496b965a25ac597493192c6200e6b68daf25f23d122c8c8030b21028e6c980a31aa50dde72683771cad1f463e88eb31de60dd472645478a8e24c452c854d14ed151e5418a8f0a8e29925d2cfdf1fc618825adcb5b1ac210a46b44b5b885a10bc798498d9cea39143308e6a927f2d6c49f42f5832e0bd40c9495b862a0a2486681d2927b24f454c898d150524f649e898d12b52e8e6d38d8d0cc236b25cece071c3a19847114b8b9ba237c43308dec97133b6c6c6930b1a952e1694b862b1a612e0e214842d1a6a353c1b98d5c845b40341164b819df24d4c6a84b7da326199a2e8c5d113e52d961fc8b6492c7258c79d954096ef1a8c17f4b7594aa298c2958a5896df033c06d8d8e96db0fe4a7740d381a6035476e49bd81a626f245eccf3117a0d325b2c0e3095d2d8e30c8fe510312d7e7c98ae4923b39bc48e8e7696bb2db48744023804645525adc42d085234d25accd39085a39ba5a6c01f0dc61b6c5a64b5382c6143a5a8c967148a19d45254b4da2762cdc5ab4b498cc23cd25a2c4410c6a420c222840f07592ce62e08a66933b4f5c4f28341147d051e09e81471c1919ae72483731d6d0336335899c80133b747578f011c3e36a40668008934326848248e4906f23ada59bc0e700812cce1069088965f35346b786611ad52cb66e98df50cc237ba07ecd8b1b9e389c76884cf01f92cae6e984cf1da92c9e1fc84b4964b40c40b34b1b85124cc2559cdbb1a6e25ac73047ab8cbe2acc4d285250f5503860708040962708dc5254b0f8baa02023f7c7ef1c91275e1689088935b1abc17f4999935a1594a024023a6f2008a2e8c5bf13e911ae2209179081a0fd42e8838b08d5243e2068635088909a60c9804d01820434358934f0c25008e39a826902a209a40ae912f1f2609a40ae81a9023a008c4cc400982820022134c36b04d11126220920f07ea44ec4ee817b285a3e6c84e426993ae112432f8f9315ca45aca9f872b0bee181413481570102) (ReplayFast.packedGroup 6 0xa5c37086dd0e0e1b042838361286e540c13080bf2926107c81284bf03ba24a42f78ab316b63ce47188f311bda2b6c8af427d900609f2163c26926721b7431a85070df20104003865f058e3f64105938126e2275c4ee8065059a071c42d87a8859b010432f800704d24ce436e86f90a0e18d41638fd92702458414b8347044a4aec1ad8aae858f09ac8399197004e48349dd426b84d61112158d307224a18aa070c04d01c109f64b380a3149509a602080070cbe09f49de82b127b61d0413442b184fa197c1588741058e013445e42c7800e197c158874122ae50fa158c00704fa4ef4020826884fb4dcc98d427984da0d2a135c40f27d109a65a8931b15e22b72051c0a31cde15647a240a38aae159473b4041800e197c1fc916f1b0a103402086f90c6a274432f800707f236148b7840d0272010431a8f4b0df203bc13588810ef2082c7ec80a3088e465c230826884d701a40298f8f0539066627986af2a46064a020c65f000e0fe46c2826b1aee1d0409c81990186433c020419990120662135c65f000e0fe46c28afb1ec64c6a020c0ef07f201340204269852e27447c7404188c63d9c020422d81160712038c0711d6e0dcc766406180961d4403087e50fee0e248ad83ba840703e492041c98196068a0e2c0d90b4906de06892d6836b186c484419b808a0b1a0c3c357206505ce106890082e3080c329416f809a238a0a3c415072d045e31f93de82171b1c852403f87f200fa07ec035022d03161b388a28173190c13e408f81a20d0a03ac4ab22da02e202eca31065a28da004cf7d1dc9001e00389c5000e002402e80df22cd017600386e300ba002403a87ef0db624c42ac8a6b011e12f498d8a85267214a4525408f8fde24c42ac8b57011e0d1c16686b127e61be498d408f96ae51c40ee8a850a26248203ac65f01c6042c062405d8dc2001a004c0070012515c40486e10dc62d5c36d916700ca01d498d86fd097a54cc468400981fa017400386e30dc21fbc004808f16e61c9c236814715ba4dcc49885fd0ab247d4a3641478dc61b842f78930811f023c37186e116ae1b6c283816306420b9c9f9931b02f61be45a64009800e1b8c3708b5702d6065c98d86f9001103f602e80070dc2072437086e3263601d6401933902e5017632f800700ea017409c80fc82173de49b984aa81fb2bec0cc40cd95ba4c6a03ac6db0dc21be43e38709267217dc2fe84ab08ea138c9658b7280bb05ac98d81970dc21be43e3800985ce53440c94007801205ac98d805d0df21f1c12a800722a6002402e865f000e141c99c899321aa01d484194431252267c73789a701f90176004816b2636001c8a9800900ba02ec0a880dd0325017602e87050e0e1be40039153001203349ed810b21aa19c420694e523be196427384e304d1042e066800722a650fa066c007256a01740039153001205ac03a80cd02e103c6904877c80bb001c8a9865f000e485c1fc8993086645b41cb87050e0e1be400480f1009e139427381370216065c046805d005e06dc22f410b831e0bd423a86010d6103c60038009256a064a05dc15d0ec5001e05d800902d6266c0b7810b038a001c36e80bb01e200240b5865f028e409c2c1858524221fb490485232891042e085816f8f8e001c0a3c6f904a9042e37c80070216349c0a8807724460952085c00901e201d400386dd0df202ec12a9027125225b465a40f1800e002432f83f901764d2459380e302a2064a05dc007017602e40ae90e1023a04044de40bb8df2095405cd20f074501d623684e70325001e05c80f1017601d4003800902d62cb2078c0b9000e00240b740b98012051c03a800701e20024401844102d62cb405c810a81e303c4004814782d64c6a078c00902d6001c03a80f123ea46c44018441036a05840c285ef028d03c60788b2c82e725ac47d40758012001c03a816b0cbe05bc05d80c5818a2c9a0b7c16b0cbe05ca03ac16b02dd001e0048075000e08b40c381c508da139c0cd418780ea08b430180070cbe1b4c0048187030a11b402984e3109e0c7413587410e4211c4445834a84d7061c23680530c061b4c0c2884f063a124c3648346845b202403a400780ea001c0e2c0df1a4d02de09e8746800f04e400380090335001e004816b000e4c6a051d20d182e12fc2794007a362002403a818502d6134c003409da1224b7427940078dba197c04e8d27018e17bc0038b9d17462e2c4b9813d006a214c3b9898b0f0e0c1c144876f0eae2e1423f80b6813b0fe407684b280eb002414d865f00ea0dac3a0407580ea063c004809d0186030405d80a2821b0fd498940a3809a043438386f90da6141c36e8509010208b423581c5063e09ac18e89b904f2256c05141c5809a0d1c3648911038a216a13cc31d0d62256c84889a9162508b6231845f09e60c7c357822c813b05ac32f809d13721cb40b8c5ef0dba2e2c4b9898d006a0df456c4075a7f2002600492b5001201d432f81711ef202749b98add0bfa2bc48fa8b5082e3002403a8095009a09e405d931b0df2141c28491f50d8231d404089350bf244ec107817102f509e6004817f00ea063432f809d2636200c22085070a1247d463a85f70bfe042c9fd893504f10026004807503932b742fe8f9b28e212f421291f505620d2a0b8c6ff02e20c9419188df12c24622004c65f00ea)) (q (ReplayFast.packedGroup 6 0x2d7c22f80c3042e282c144825686f326344b9847906fa4924714436386f20d8a261c3212a7e167436085b113c23e4c5938a4b0a36130c6ed94030a3a10942718b5a8b631aac2d8459d864254fc54c8a7914d62a5454b863b0d9e186435b94ff146e16743fc83512a010c8619085db141a4c6a2edc32102ca05d454c8a6b072f28dc1cb8a0d152d0e5e1aa8396864305944b785db153229e45358a950d9e17ec51b8175127a2a142948a4b0c6a4ce421386e106421f422fdc3551fbe21d47b8909b13e1176e54c8a7914d62a5c54a863b0d9e14ac30c86b7150a53fc0ba8a368bb31fd41da8a92837b039c0de45b18d5a21fc8ac45a59a0202022b0c1e1257d14562fe86050cf9142628f88c922b113ce35086e689c71bf42fe860508224f121bcc3791dda0df476044799a960df46a9441b8aaa106a0f9c1f303fa3a92231c08b019e118c2fd84792561130600183991301084e9d689d304261baa25fc5db0bb2020223fc3f321210e361f9838c888311fc2209364896317f4302868088ff193c23893650b9e275211ad2bb046911d65bb86e886f30dec1bc8eb288d717fc303868086df54b4761836f1d99118e06484618bf647dc87e4425884a2a62224d319150911061f8846c884b29e42a68a5a85830b0415f8dc4883f3c3c26484cb1bbd08be1178e8f123e3afa20ec67b1b09106e76f85631c89106695d894f268d0c06074912a84f707a41804235929e09ea119c6c5226d08be1178d49046a3a0a117c233045e34fa207c6b70d6a1ae458843c793061e52030c62700c109f60f2827a805300a434f85f90e2209f218fc87f20750bd668e856318e500a613e831f05ea109c31a8419078e018c21386350bfe35fc207841b123218340168029098e18a220dc41d0c760a349c28165083510765d88b470a522e3220dca8514f2152425d85ed17ee1ebc43a88170a2a17cc2018b43160e0cf48024419976a2e442948b4a881f2b44565852915890f8e31d84b10a290bd617a83e2846f0a3411b40f181e22a521fbc15105990f8e13e831f078f018c2138635146e2a6454a8a4b036a27c218fc27d063e0f1c21343c9a72228721e3c5ff1f890c7e18f827c87870a8c1988854877750e43be431f863e290418f94cb05a10c7e1d8831f146214bc516431f863e0ec631a8426863f35fc168833313da0ccc19883550d9e150c38d887720aa0ec493b831f20290ec655d852f15710c7e09282cd85560c2ca4390b284fb4c6c17a82cd063e1d0498d8a9728ee2b9c7908a3706aa0ec443a8a791e1a1b3c13e8b711fb90ec63a48a9514d61adc40c427da8063c8c0c5827c871f186431d910e859b0c7c3a082cc863f4c6c17a831e86ef189c887431f863e28dc18f8a9715ce0d541bb838e872f21144f8438f93e2189c3f5864514b50dde248932486773dc43a4833a828f0c4c0a3431fa6360bd418f436386ee391218fc99d05a10c1e18f8306869301f4a5842f582ea1fe2168c2f505a10d0e0ff8756865b0bac375431d9e8239cc2b08e6e860f0c741fb8e70859b0b34183431f8aaa15642ab8e68863b158c2b28f3e862306ec01d43079cee158c7a342f58aaa156472a40418bc20102168ce570ac63c7a166c5550ab239ca163c0cb163243f213ec4d71c2909e62f68864815b02b42988533166902b65a7852f172d00de00180370b623212049d2b5015a24b4049847084d3000c217842917d9033679483711e0901d61fe83f90d09009601286ab2a6e03345068007152a03340128a0d0a0e48c430485f90a12001c53880750f4e526203ac075019a28340038137a93229c203ac0cd141a00942839231160a0e8c03a93b7256a04dc0c941eb97820e7c5a340cd804a182406641dd8dc647fa09bc60115fe04dca8d87c2805f079c01741af8e5a0d8a05dc29105260202012c22901764d0405d91b1004a001c4da8b8d179214ac5d884bd0696244c56e4025845202ec8d880bb000e4d040d78b9704f24d0401241af84f202ec00393410a62543205dc2290176283413c931a82f70d4ca53414786220202086c36702723eba05dc0bb0e821be4369810d097a2b7420e841b03d504360038a95000e29c42918a8a8177043411486f904aa0d1c09c80ba821b4c6c0b5817504f102ee1858915035e3eba030c61f13e501062eb935111b500962938b86800f001c01280410a0e04349de865f052e160c2c28b7b23f6405c26980bb0dc2018492f849280c316142c383cd1252000c1cc92690072344c6678bed18d6340c100814b085e004c030410d80060e6458240bb9a2a000c1cc85830b0a1a7c32f85070a1203845bd84931296270a020c65f000e0fe401280ef00060e6480b86010c161ab42fc8f4b13a60a5c4e4857f01764ad41718ac70501009616382690d82009437c804102f619740868147018619741e1846d08e21abc029841911ad05ee003865f052d02fe1ab83531481009613480070cbe00943968fc7052d00960208269000e47ec37c82c7277a09f436e87070d82141c32f8297017e0d140ee820b05a225549f984e509824244857802502f63e0a0eec269017e1be412a8910817f0104134800723f61be416393bd04fa1b743608507017e3d6456b90911fc102fe1348041000e47ec16393bd04fa1b742838fd9076209a4020800723f61be412a82c7277a09f41a38b150cbe) (ReplayFast.packedGroup 6 0x4e0ad82f50dbe0f243ad80030732160c2c487050e7205cc4e9801318da3064625875918e231844a183e101ee38dc4c289f3051649fa009c0030732160c0098563091630a462b8d1b1916133c07b8ae90b1a1c7a382c0190e091c7e4c294c482b740ec00c931b0f8e1ce436f815a8deb1c7c00143c9a44e0f2228fc4c924750f260018399160a0064180c0030b06415c53541df80060e642fc8589041a42ba0adc0190006160c2c292090ef1053e0098c6b01b6318205cc0030732077c5354019803215d434f86e90e76147c30486ab0a32000c1cc85f90171006600c815b225e147a00cc6ab00060e6428f85750c1217e400c873b0a3202e605c86090d5614640819239000a053a00cc57500060e6428f86090b0617e42c2869f0dca41dc00c830123ea201483e81550626111c1a78cdf14060f2437a8cdd19c6308461c841f09fd053e0e78b388173111c679401988ee160c2fc85850d3e1b9483b85bd100a085483e8cdf0952128444d8a03003223044c788af113e2264368814f076a100405c451f8d3e1e9c28f86e88f5722ec453839f11311e9e2ba85830bf2161434f851f0dca41dc83e84a123ea264228fc5750d56182428f87350e76000c1cc85f90b0a164c41a8ff9266a280c5ba854719b22ce237ac6f500050f260018583066e0f2454e839f14a11de655f8d1a8e3f32e441d8c1c8b271cec4c841f78e3e164c0fb8c7a8eb74a04944475980060e644e3475191720d1a3a3c0250a1d1c9e4e286e6839b240c0e682e28e4315c437289570dd11c7e2c98ca68e1f48bc5ab43018c02160c2c2869f0dca15f437483fb100a0c04a5d907c823b01ac03284b4803f007c033811c8e0b40ec98d41f383e625ea37ac3d707c234120e5cfd91fc2072c01683a8879b3e8c1e6432782fa13b2097c12f064d1b2609c8229271645a435e46c78a0a42e235fc6c10e1e0094374466d892e15ca125cedd1db2363c76a897f1c5504be125812e849b3aac75c824d1b2d190e883866d0c851af6278805310e51a1e35084ec83c3014c1e081e111d519c628285748ba7174c58742bf827243ac7ea424f92f2370c15f8dd4825f093c6c041238ace22a2090c12302424384097466d8aba156c72946698cd22c32259c3ed096519ae78f84d91c250c9e1938d868cd3154c5618b088b4b0d7409885a48cb301945c94653868e018a25bc6350b391176368845c81fb248c07e40f18d5e12dc1da86d120aa3f3c07846439e36159c72b462b89aa136c70846298dd2420428745918c2e16421f1c4bb07c50f4e1c983d28c3f187c2a5854916c1187e5b4854d173d104e843843f08263e9403c80a6819b0334772461186ae215c7de88368c1b142c44245dd8bba42443d4460582ea500a1e2d5030d0900bea1e92bf078a00ba222c4a10c5e1112301c647050a20dca08823a8bf74a8471545db922a0d1a2eac36727fd0ee636783550e3e0ee443a45b18e7611e22b0d1b30cce02841ff94b889d75334a20427d844609f2271d119070513862ea8560898f08841a98b1a822f195408b444983aa0ecc27542279346089a1b2c5bd12290c6e3ea817a86230c6c4f042799e2a3c4c26b8e0e801300249bc800906220d9413c940b26890c46004934100120dac18882798e5a09e2188ca95062228dca3a8a970c3229e454986d10b02296c53586b7097220643ac886d144654848a4431180120dac3df800884f31ca42fb91f481e313847e440098012283413c4009862209e454c8a790d9e002454a863b01e20d146e58a0b089224f438b887913e220c4a1c93d088930c4407885b104f103c613c8a95153218ec1888a790d9e0024511822b127a2a1438b8879106227c419e8ff3117216f453586c123ce1bac29483051496218450582bb228e131c9f780f0862309e45068a37153229e4a2386cf152a0d547ef887d0e9a21d47b889f1051a23d40da909b28760dfa13cd345089209e42ed82ad152e2a6453c86cf2376515450589f10c8e517c1ab82850432189c43c8fd30f6a1ad411d83111521112654b8449152e2a5430c8a990012176c13c82ad14f21b3c8dd94550e82282ca2c84e313e1176e54b89f10c4e28dc45b8a9906aa1fac4a886410c8a282c549822714b509e613c8efb0bb509e654b8a23153229e40b285db02ea2a144f882791ee9176e54b8a23153229e42338a368bb30d748a445b1868a46fa2cec40d0d7908ae1ae88b923ce026604c822a89c70d5c43086f5174913761ae886689870a8c35f83550bd50ee625c83b88963089c3084479868e126222fc94d0e06189c4f9442589721d6a1e1c8b923cd0ee635f83c280130024011934115290e5e7c9916b06c7283414f400986c62834004437992163bb21b1d31b06c629ac00484f5280629e454c86cf084a296c7f5887720aa13741d985d886c729ac54c800902ca05d41cb400980120c867c98075a2d60a7a004c96f06c60c841bc80750a1e058c49e800886f31ce498d432186c60c844b7837900ea143c0b18009280610921bcc36306423e4c36e94030a3a1044a5e84b086c70c848b5896f09ea130c54c8a7914d62a5449e8a850c761b3c29585290e2e2a5c43c887710fa1ef482a874d205e04940ca819306a20d8c00481630dc61ee449843638162292c31a86f914d629e425c8a9512de1b8436e8363065e0e0495a83b906f2))) (q (q (ReplayFast.packedGroup 6 0x1a8413940558e7606ca01bc28312b9006631387ea802b0d4c7e040138d0e246a002c0ef07f22212001c019000a000c2b680148007000c1cc8b050026019400e80ab04d2226200cc013131e014c02781cf115d005600986590009004e0028019002a004c2fc8427051d005600a80050d3e1c8200cc809002b000c1cc8b05002617e421380548027001400a8809002500560098019002a001434f86e70ade454c26085850b0e0094a7186010bf22f2c8fd8d9501be1a04864849304d229345278929162d005600986e10029006600986dd002b17e48fa8003073200da009c0050d3e004c07680150dd6097c0af9308802b0014009869f06be1ba424d81d880271a7c00986eb138a004c34f86eb04be00540018399160a006200ac0030732001458280e528ae44ac2c94013800a000c1cc86090b06161434f80130dd22c1400a932b163a458c6ca85e50e7233ca00ac01500261ab42c1858903990056002924f00060e645828015003309a4522851f0005005686d800480271b7c85a8750800b006400986ad002a001480b82de800b00147ca80190026121a002c0050026006400a86ad0bf2405c1718cc7084e28a400fca1d0a62288a002c005003e000c1cc856b0e7600de5828054803f004c00a8cd68027182c00a86ad000a007c950832b05ae17e434f86e10e161b8c00183990b0633a44a58012803f0c2c00a85f9000a1b8400c821102c6000c1cc8609221a00dc8538b0507f2007c44940378032443400a80050dc21b8c9de80030b0633a46928bf5124e323a00fcce9185e0b146474019802a485400286e1002a31cc34f86ab0d5a33a41bd89c0802b001400183990c1217e400c803702ba00541d190a70ec5005601b800500320054012839715bd005605680150bf247d401b8adf0009005601b869f0e4e001401b815d0d3e006428580e1003e4a843058609013e00543718486806f0064002802500060e6430485f90d3e00dc58083a3214e201405c86e70cf615ac03a40b987f22d4c25089fe806f00140128019006e1b8405c8f9322d654fc1b190170d5a0b8c1a58177263502e601b80ad8e76015630486ab038100de00c8005004a17e434f91f5006e54fc05686e702c600fc02a40ad806e17e48fa8019100a015618093bd0cea09a45224037800a0064285850d0bf247d480b86010d5a1a7c02a803f006e0d3c33e86e305c5015600185830f5500de00185830b0a2dec6928103185d007e285850d0d3e2cdc00e93cc8033001401280fd00320fe48c8801f000a03f4012953f006e1ce418f931a806f001401280fd00320fe42878157027645ac7c9801f0dba1b842c2858729c64acc210923f00aa000c1cc85830b1249e44cb81d103e200dc2678b291831007e002801907f203f4012869f003e2d4c373401f83ba001200cc11d01fa001401280ad0dc200640ae92790bf218043408003073249a458285850b0e538c2c185891f2645ac95082e1215e07dc3b182690596007c2b28639033e25d45f6401f8b06161449b8b468033047400280ad0dc249e42fc814f00060e6458280fd0b0a161c01294e30b0616248b5801f04d2127c85782cb00322ca42678953006d007e002802501fa45ac7c9811d015a1b8493c85f90c021a040018399160a1624895903b13361cb486a90af017a124c0eb801f248605ba056c5f90c020474340800307322c1407e91f516ae02b405c8b8c823b03f400280250c0217e41fe86dd0d06368c28740fd800a03f42b586010e4617e48fa811d254240ec2c28587004a538c0ad40fd80060e645828005023a4a8481d8b1d01f905be6678ca719a6198430f411d800a000c1cc86090d5604742b5873b160a070208ec005004a18042fc91f501fa1c8c0ee811c82b7161467988351672123c2a38cd916e9047630486ab0a32000c30085f90cfe33cc24785471a4230ac081c4cf0fd903f62fc80050a16000c1cc86010d062c1438780030b0629c454d839f149d009628280248173000c2c181ea803f1ab4171811c803305140a58c1e800b040c07e8005091a006400183990c1217e4897801f00f636c40ec84430171040e0ad8005091a489c0ec820f02de040a0adc0fd000a00642468003073217e40ad81d905920fec03b93b70afd056e0018399160a0c0207ec019000a12341e481d90592000c1cc85f900ee0fec2bf807b02b61d8c002848d07920764107820903da201400186ad05c605bc6368c191896318c9008c5d18c2317c1f0839d051603f20b7c48d100a158c668837d1971056e00183990bf20f2400c8005059212340ec807707f615fc03d87630032001424683c903b20b248ae8209100a182c37a909f28b103f66368c1918961d6407e411d98d6480433441038d5a0b8c3ac92188173489c180401395822a72002d29300061d6c1e4801301721b7c08e8c6d18321d6463883e1000a040c178816f17b6317c5ff925d03ea032434e4005800631b41f09239186a001427f8c68823b02e436f80130792006408e817303be1b7c2c1869f02b6276c33d821282b71b7c1bd815a82e70f249db8012823b1b7c00183990c1217e411893b7088e1bbc506811d0b060c040b987ed099a21fc2918a8684631aac35285830d3e083416989cc82e7158c68d40b980320bd405c415b8006160c5f28c7d04623392009c0190bf240ec00984272635) (ReplayFast.packedGroup 6 0x6e210842b041100462a9856d1dca3b840a184d700363b5426483e1124a38ac92580110fd210842178209a5be353200dcee50ada3b8426b801b0602374a00dc01b071615b47708ee501da154c0ac83eb04ea4dec5bc92f51c56082449283e9182e173477342759dca15b477084d70286363c9bd8e2b0a2652a205cc43925bd006e772856d1dc2154c76c83db0036374c9bd8ee50ada3b8409284f109ae38ac28980b90a3a29da137ce490af201c471580f91c923b94289826f1a9a19dc0438b2484df0494662836f091e07de0ca819324b609bc13a81f686df154c7248e2b254e392406590d51b1d0b660698087052b10b488d80a48413134c77084c91daa05447048ee50aee15cc278937b269638ac6a68513010e54ba0dec0711c55051e4c3879480e301c404ac5591dc901c60388209033a01c414a81bd06de15e47728147012a0b647044147828a06f41fc8071052a0b6470487730b42136c3bb8ed90f2e014c0d180c7028d0dbe6628a2300121b1426992671ba61dcc70484e5055607aa0dec0711dc206f47048ee509ae0c04104d2671ba506f67708563052a067466281bd09a60dbc36282ab04123b641ed8ee10ac606246c780cb013d0dbe2bb8a22866f03640658edd0f72363a16cc2ef05e2062416c8ecc852b0af403882951d9a025470482f103120b667528d8f04ee094c09341bd8aee002204ac0711f3a374c9438dd3028a1e0c3c087770f2a44e45978b2b1dba3b940de86771b1e353404a92f0853300941b74295857a3b940388f9d00e20bbc7048dd3028a4a1c3c08795037a06346c7407180e23adc0a5818d0316363c7048ee5019606f43ca91550f023b9413f812b0896115426984d70a8e3b6457a8ee084d74a846e941dd82a23822074c0e9087202ba0e9cee50aaa29aa0dec559039104ce367885d212617c2036c06d0e7e11cc4074091867a0cdc514406d80da17842f185cf0a0a1cfc47582d90af604cc44d406d8a0a0e5a020c62f0c9e20cc0489072804f010401385e10bae1284317826a8083010439f84a10afa01b481a80510042013c01385d70b7a1cfc25081dd26fa1414371920d05fe542415082b31646233445788c11176229c44f86b503a501b6013873f094201042f1884d0afa1b5c07394bb0bae02a437193bb0b2a08cc0cf83471341010601385e10bc623ac39f802700ce01b4a5d80e5094201049dd406d804e17842f185d70e7e4df4036882d00424b8ca8488cd02f322cc29588a680db009c2f085e30e7e1b5c36c88eb009e014423a402789421cfc0368515088a06f439f84a10a2a1114036802701ce18bc33e8651075a1a8c14a93bf02f23ffc14c43ad8dca183437341bd80ce01a403581bc804f01b439f84a10a2a11142be850d0a16009c03481bc804f01b4250873f0afa142c28a84450c5e10fc073883f041644c41d6802720e50f2632d87288747416428d4045810a01140688033015a495a1cec233055624ca1cdc50500450e5e0278fb2813b4b7404e850709e108c63d486c30b4650741188b32871b0d4c5ae817a86f709547d341f9836a07e21b1c02521690c6e19a822111e21a2c34785c70635042e30e828d0f6a20c408542158b92237495d931082bf195c0f485b70b7609ec10a83f11022057c3d980df04ed0cb614689e6805f50f4029802e83f318ec30e8333043a03f4146909b0b8a0dfc333838303f20f9c0a5808e8623106495d820b28b50ade7b8874911e605ea0e9c5810da2109442f41278622282c8eb91d91412074c1b18a1506aa0c445058fbf111a222415b82bd0d8a09b450386cf0a861c6c43b887510fa201c82a8f710e9a0cb450084110c6a47ac19791a3062e1a6415382a90702281480a8f9109ee45ec09384d10f0e0e641c4843f088e1d140748083014d0cb6188832c856f27f48ec8a090dfa0d8c50a81d3140a1b047df835506620a8c2f58a07097a07ac15b86b3111e230a1b1c311141646c48eb432da382282a188c311065a281a188c8e7142a471c504831106c6283a188d1c303a60d5419a8fbf175e400c2f4862510ea28047b8831086c7239c50a86cf03a60d547df91c3066a471c504869b1422134c447864b23d222ac20884a1088a18bc86c849108250cb650291d91412470c9b9853514010cae1aa8b40821717140dd810a863f0d04846828d20350bf6067844f05f90c060a180f50f450bd61fe85152a750bae2ee918e85c3051492b42db934a2b4a16cc4970af50b5e14488e084f309e4315866a85a708a4517400380062e9a167c00320710b2e00193ec8467000c11942c980063a72162c00320450a3e00182ea8517000c353426d800609b212ac00304a909f600193f284e7000c16d409180060242130c00304c1047e001811e84d3000c89d425f80060b62118c003059d084600192f68413000c27441f78006450a07fc00301fd07c6001861283d7000c35841df8c3252720eec62f23f102ce38b903d016507661ab835503a507462ff86070cf9073e20a84b0839b19cc81041c180060cb20d9c0032909067e0018f7a82ef18ec3228a6082e71a8c374416f961629d20adc54907c5053e3238610827713d420d40ef81de1afa08ec3350fa5040e0a08838802b18fc00a40138a0e004a07ec33311e903be39d86c6817b195c13e40b988620e32056c04512f9027e0a6839a80eb)) (q (ReplayFast.packedGroup 6 0x12c0388e091c5603e4007805300ca3b6422a806f0f0e02dc8b38eb680df1dbc3f392d325f619246a68edd01d23b52025c14302fe363c0258edd08a22dbc0228ee100e2382401c813d01ea129476c805307de4b946a690fb25a5012e0c08ecd02fe363c0228ee102c201c4704803901da0fe446c89bf01023b64752827709b6094c7e8890c808b01c4704800f09ae012c715817f1b1e01140ac8dd310a612743c187871dba26dc3b7806f1a9a074c05c8b2a80df003c04280c925a6112c1a48421014901160258e2b26f60112025c0711c12135c0258edd00e2382407c806f0f061ddc00782dd21ea374a025c4d70ab622a2022c1811d9a05fc6c780711c12135c27a80391ba603d424e8edd01da023404089bf072e3a9413b8253121900e6007807700f606a411680391c560604008403981c6025403f8045015e10e476a8039011e363c06582f7032e052c02581ed001e002492b84d307c24b5c77084e71c1102be0478d8f032e052c76e808b038a3b92047d2b500ff01142108197060a3534043807f01f639240a5825b24921d843ae87850f1a01cc0c78e091dca03e4920853b02cd01fe0718d8f05ee3534022842102ca012c0cb81ed00ee01fc007814b224e4924047844b08fa3b74259862f06da0f447b08ff70bde3b92022c04b032e01dc03f800f01a6363c07d8e4902960114256844b1dca156416340459c92052c0f680771dba066c0578e49008a35320cdc3df0411034e03d8077001e034c0d48e4881a7012c00788f71dba065c0f6807b00ee01a4069855f1dc9034e86a814b001e23dc6a680d300663b7492481a3116a10ac3cc925712ee3b542418ee7008612fc54a4153a8060e8a025c04b01c703ec72440b780e21d54704404b833638ac0e48ed9032e0c140f6807b00ee01a403f819d03ee35341358d8f00963b741ec92ef03e63822025c07f00d201dc03d81ed032e3b640e4819b1c5607dc6a6826b1b1e0344019804b001e12d477280b71dce083c25f8e8701c60f6c1eb8ee128863b52071c0d10066052c66292570eae15743bd8ee10486038a05bc197033a012c18281ed00f601fc0078cc507ba054c770807304aa063c05b426b81a200cc0a5800f04de3b74256826b08964bb4773426f87b20112135c00f11b612d20fbc1c900ee02ba0cdc1f703923b6403b912b1a9a09ac724819b07b60f5c1ee8ee11daa3b9c2ef944284d7353477280d1006638240cb81ed09b609bc0c68d8f08aa4b4c3b687850ea6251c1358ee084df0674116c197060a01ca0fbc197060a01c411641c99db2065c18281c900e207dc715822d831601ca0fbc0711c92065c0a58421060a07b40fb809500e2392492481a31a9a1e6c3f9822d1daa03a476e92c51dc908b6025803907ae495a0fbc0711c92032c6c781f3831e01ca0e4c4211db2065c6628e09028203ec72480111c5603e4772855909b62e649248359001a353406c87ad1dba112c0fb419b832e01c4704814103da05fc6c78ee50192066c22a827e832f3adc03b806900fe210205bce09016e374a0a9c14d07d2157492b414989ae3b9207dc00f1b29038e12a8dd2811b374c1ea83f907e60fb47708ed5299e3b640a4838908aa13541db87f10eee0452038c00f0306363c0a981a91dca03940768d4d2a623b7202cc0fb22fd003e00780711dc2052402c8dd280e3003c1168e49028a374c6628254802301c4724400f84de39240de855304de392400782c70022363a007c00f00230044704808d1dc209d4071818f07f2013c420826f00e5003e225808d1dc23b94289816504de39240088e090aa6363c0cb808b039211543ca8ed90f1a1e942738ab502ce169c17c82ef001e3a940f981da84eb15e4137c08d1dc208b6772856d1dba0044704817d1c56144c02c8dd301ee060c6c78b6f011611440eec2a5016902360088e09011a02ae0a88dd2811b13d42bb8ee5002238240be8e2b21ea03dc28987750f1a060c4ca8d8e80bf0514116405983ba0046008826e80370f1c0d14011802215cc13a8dd302b2006c71580f900223b742a98ee50a260b646a680e505fa3b6402f805909a6023471585131b1e2dbc230408d91b202341b780aa80bf3b7422892b51b1d016607c93031042208c3c287f30ede04a402f805921fa12246c7842121a90bf607c83d9089a136c981882110461e143f982fd0252363c02c92f321a909d600d8e2b00223b7477282751db2113426d930321e2214a13ac01b1c5603e40088edd04ea132c7708ee50a260b646a680e502c2043c595855311b24b7460b842121060dbc26988530ee61e0c15e878f103a05a429c831506720d2c761436f87160fd41e784e1210d09d609e801b1c5603e408a877f103e004476e85531dca4a7429b84db084210a476c8209a5ba3b5200dc01b02874dec6e9401b80223b740bf8d8f003604f407a8143264e353200dc17f26f6374c772801b1daa004476e8d8f16de129476c92dd0842006c76a937b1ba6132c77083f500220e2c10484d3262a4b3a104c01b1daa305c841838b26f6374c7728d8f00223b742288b6f0aa6331442987830f0e1e2c4db87f30fb24c2ca10854f1a9a3b9c28885990b8208a413493ea80370e649bd8b2b02fe004476e820900360f7c2a98d8f16de122440087fd0fc62c0c1d0800d016908260bf8d8f08a23b920a1d0d12615) (ReplayFast.packedGroup 6 0x49a07fc0ff20e9007600e815e82bb00740e74155803a1422002c01d0009052600e835e828f00742374143803a16920a0c01d0ba500a600e80288177007405d413b803a2cda096c01d092904ae00e84b080eb007403a4055803a0152091c01d0b5500fe00e803e823b007446d410f803a234204dc01d013503ee00e83a681f3007446240e9803a230a062c01d0189038e00e84a281bb007423240d3803a220205cc01d0a4102de00e8394814f00744264081803a2102035c01d107d01a600e881480cf00744084065803a203202bc01d1015014e00e808080a313cc28c404f8c762df2026c635002500e6366937480432cfc423877c803b019c0328053009a013c02b88cd007200840ce81a9003a0cbc02885710ade1cf4398846d09e2231c46a889f115e15341b387e1024d0146453806700ca00840d48057119a00e40c08fcb116614a49be88988043014400ec057119a018c46386c100ca0074010806900d6109c6bf870d0c6a1cec44380a7053e22641d584b5046d014602880b7118d014605c889500720d9c093822106d62354323832f06a2014c028804d009e0a2488c837f060a0bfc15091110d9e066445740b986ba00e602b88cd00ce01949d781a9016e231c39d91f50072239444740b780ae2834466405781a6059402b889502ea05e202bc0b9118e186405b88d500ce0194034806b077e047402b888e81a702dc46a80b9118e18ec30c806700ca0144026804f00d201ac0698895066a0d541df888f06ce4f9c02b8277060a16a2069c0b711aa0d7486f8191024e067406e40b981a6196405b88d5116e013402780b903264ebc460816506a21b3432085271fba22cc43a81751ee21d24431889481bb061c44340d380a6013463f889f01a622541ae886702f1034e05b88d5015e221a05cc05300a2192c2dd40b7816e4d0446340b7816e22dc29888a6816f1cd401c93db111d00e632f806500d209141448038815f19141bb40ab8c4e098c093409f8c7a528204ac28513ed023e1448126811b04ec76f85591c8501fe14483350c321bdc31f822106a601fc381868b0d1e0e340bd80b10faa20c42fa944107fe3f9a03fc2210c7e1bdc43688650f7a20c47c5933128821a5c058847727b101ee7608ebf0aba38ea03bc61b090a13ac9574073a986147202fc597156e28fa009c63b0c3a0a3410e8b3f066603f44238560800f002402f8a0d152a126400380731416017c09c88b70026026c1c8407380e6283454a4073848a017c32f8071851201be14b800e80bf017c39c8a9480bf00243968a9913e2017c52581b500dd017e02f83b080df08a451b405f801208a451b89f1068e1ce410e8009065e2a5400391b115320d5431d8719108e0eea025c1d5029d011631d835503f23fca01cc29d001d00460249078801f011472481bd0096363c0378edd008a39240088d4d00e226dc01c8ee100be3824007825b084223dc76c84d9036e1574772406f80723b841f280451c92159c0088d4d01a2017c7048ee509ae027a008c01100723b8402f81491c110046037878b102600e477080451c92017c704813f002238ac0918edd01d23b541f085630a0101c63c1806f80723b840228e4900be382409f8149025500e601c8045012a392201cc05f1c12012c6c7803900de3b743dc815d02c6374c9438dd3008a39243c187810eee1e5403880d11a9a03a40398e2b165645da039c04b1b1e01140c6807280e3017c7048045235a3922037c0451c92017c704813f01b201bc6e9807116ce214a038c05f1c1201bc6e980451c9203640258d8f00e2063476683731d6e058c772813f001e136c76c81a307de051a038c05f1c12011472480d9254e38aa037cee50bf605740228e4900be382409f800f00de35340db924909a610ac47c8ed480df017c704804b1b1e0114724803901ba19e446c83f51db23b5426d92cd22e6080a02fc0ab1dca0114724800f021e017c06c80d11dba3534074806f1dc2533c2ae8a6a80df0114724803902ae0cda02fc05f0096363c0228e49028a3b940c78039034601cc2ae855f02aa3b843dc8edc80bf012c6c781891c561e5c3bb80770096363c0228e491dca063c01c800f02ae1ee476e855f05320022008c0450021012e0228e49037a011402581650162064a025c151009638246e980f7008a39240a2806f0196003c03890fd00f62c0c17787951dca26840d1805f0aba3b74770808d02ae1d1a038c0451c92374c0a2804b1c12032c007807103463b9402f84550aba3b7476c8ee107da055c30a407b808a3b34039825305e23a9203bd0f51dc101c60458dd301ee1e543c681670a263b92025c0451c9201c43ca8781009501c66e980f7008a39240a2808b0196068c038879102ce01dc3c187770a4645da03bc04500963922038c0451c921e14025406f808a3924319876d0f0a01bc0258e0880df01bc022807105e201ca038c2f900df02c4093836704ed012e09f9100808b3b940388e09007201147708161009638ac07c806f1b1e013406f87b911b2020476e8ed907ea136c76a92cd0fee1e2c096406f808a3b840388e09001e01bc26984db1db20fbc4a2406f8162012c0228ee100de0fe41fa83ef049501be0388e09009638ac07c80451dc2058401c8cc500de020440480c71dba114487e876d0f0a04a442981411ba63adc108917e80df)))) (q (q (q (ReplayFast.packedGroup 6 0x197c389824506ae517c85f806f20061a240ce874103ee090c125855f1fb6211c59f822c849705e42de87130cbe0914037874103ee0d5c30e85572289090e0bc85bd01220d5c199822d84864314169419d851a025c04f882b06822d8c090c19d08ee19c204fca63218a2a8a048c091024e027c037865f052e05e42de828d0e2607dc3a08505286614142698229027226741a68e051d7e04841808dc8813f18741468545013e3f8c85f409182f216f430e828d0c76451c114809103ee1514240809f009e211c3668b3f14750246114836702723ebc4b881790b7a1874146865f0e260244937830504d60dfc125822d0a8a1204366804e84d718ec3ee87db0e922cfc51f8f75142d092e09c822906fe0e1c1aa819d146e0a6c282938d22d2545435e40919f5e25c4146863b05aa4ca41aa821d22320c14185809106fd07de04b800682f3187414686211092205c4238f5502f2092c13187491096209c010822902720d9c7d78a172296188c51f8a3900aa4cbc00381f71475098e7f5844b0c761c4c026822521be508c0b2854714ee1c5c2038692849705e430e828d0c42211c7aa884b1f9e008412581db04c628bc52b82252846522452c426386a218ec11380b30e2a094c51d86a9089216b2129c63b0cbe09947eb8205275a05b2125c1790c3a0a3431088471eaa00845d290030d9e076c123c04d14ae16cc53e41ef83b2076e04d82d28357001c54b41798c3a0a3431088471eaa2dac42487b10c761bcc093835728be086485f886904ae400c34894eb08a605e412394d7035607bc969877103b505e630e828d0c4208244238f55024e0d5ca2f886903aa2dac31d821904ae42fc379869129d6114c32f829700420cbc19e824302f240042e58a1b197e50cc185839c8487400c120c229147508264238f55024e517c36788310412076453c4179a00205e450d422da28e140a0dbc959228e3d3c0db822707264e1a101c0d915d5035628980f7010e035414a41c983922a3a0cdc2031506066c9a08a7e833708b41018a330482049c5418a810336239c53c4241a7b62a0a11bc52714ed08b61018a830e5a08b47e380718cbe01c4093422d84062a0c8e68a7e8407013453f8a0d040508861108a7684072a040268a7f045a009c1018a78845b2a045238237024e08b453d86b50c4a013453f8a3306aa0cd45d78bcd14f908de31283bf146508b63128a33045a0efc093422d946608b41bb89ec845b013453f8641283229f2111c355043a0ccca3142218a56299a108c73b00de27b20b6c7130e2e517c09390df284a05b42a3820f8cba030c0ae8470841321e443689ed024e01bca2f8689211a1cec540404d809a2a04519838f13d9013651989ed036a013452341e983b221e40f481270412080c54041e983b221e441887bd0f6a18ec0f48a3306ba27b430e8287293e027c1ab904d106e449c0ea94d722920cf450f41e983b221f43a688751ee221e441887b5115a01144f641d983d2049c0ec94f32006151453e8a570caa0844540820f107a27b2108c1d929e61c4c2a9893d09ba28cc0f4819b024d07660ec81e98c760d9c10882210166210c113914703d21a2452b85bd0b9645242408a7b143e16440df89ec84431c4c2a98220842353cc801854514fa089c52b420f8c761c4c2a988790422049c1078a7d0166400c110c93d09ba0d54519421190f21f54389855328be42fc34a893d09ba28cc0bd833313d9083e37c8227228e3d3c4f693890b7a0e4c4ac83c3265e287c519824114f508261078a7d106218ec11185bd0b7e29ec7f089890412291c4f6821104423f6a111c831209e18ec8d486a9148e0ecc4f6861d0422198c110ca5708ee10349f2420f9062083c8a38939148d084631d84811fb5083e31a86f90cae083c20881f10446043a107c7fb0c761c4c2a98a77127a089c7a78a5707664792104c8310c7612147ed89ec840714c453341c9839207ce15c8a748393061c9be8a750a562aaa0dec3710475061e53a852914a5045ea7688be807b0a144fd402d805a2834538402d805a06bc3968208805b045c5368a6914ea061c016803d14d614fc4f58a1d0566437c1ae822923b204cc533403d8e76197c86f81c8805b18c40c386f9037a29ac39d937d1f320c94191816d07860bac016803c837b18c4360818714d21be40de8a4527de109c19283c304d200f20dec55303e5061e5348203068a109c31a81f31489045e32f81170e5a06bc0e44179859a054485e411794ea29a40de820f0b7e05e443c87b50b7a185c08b834513d628745379393030d045e763811706ae281208bc83105ae027c09389eb14de295410c811682f314fc0bc420f8a7e185c10788471eaa05e6a7994dd02f1083e31d91a90cca52b4522863505ae0a342ce8ac8837b29ac534873b26fa080c0de8a45080608242c5800f1eb227ac50e835b21be06fc0b28e9502b605e60bc8a668413197c0e442038e760d14a2e41f9935a13b20fbc4810d9a15148c641f38a4a14a453540ef8e7218b418580ee80df197c146806e83a70dd400741cf91de2a220e4c2d700dd06f614689ea804318ec01041b782724ff20cdc619066a0d4c14481990fba21241c185652881066619a82b6832f0b6c037419386ce0aac09c90c68323026c093418d8b7a061e8a3812682f30d541148a3082c706ec2e2415fa8c2) (ReplayFast.packedGroup 6 0x3ee02289e4814b18ec38e901d0a8a28d49c68a368123015c04880a191de400c04fc04513e9016e04890031ef2073a02bc0450c76066c367806f1fb901363dd863b08ee013402b819b0d9e52247f58fdd28be0d5404f812680af015c04888ef00b502461ab819080b7016c02b84770c76400c51d8f791512026c09c853f024e2a4c1448fcd0a0a19c49b081d5034e0ef404081f880af015c02d80912006297c80e8481013b2a249c68a9281230d5438a8a2f29d211ec51a93731459016ea79903d0a05015e23b804500ae016ca79806f86aa279202dc5110e2617bc09c85050ce24d847c381a703c20f0435780811921015e23b863b00ae28d452c835509021c745428451027219c428284c709e206940d381e1024e0504a494057808a013c240938d13e1013e02289e8809b11dc022863b09ba01345fb822913d9013631d822914ee1b3c0b640458c76011442488751fb611dc02b4045808a013436783410c760ddc048874921e6013ca448feb1fba517c1a881271462219c1298a5880af18ec0228377009a3fac367809128be049ca448120809f01143a4908d0d1a0d043d888ed129a452c7b88179009a1b3c04885bd0c3a0a3431d887910ee21f4827883120aa1d347ed8477009e0d441ab812700ae016c037838720b615342a4814f0576219c1078a5880df0a3430e8179008a0d0402686cf0f621d248a5894d11da21f43a6863b10f220c47ed85bd209e013c1ab812700ae016c1a8847710ee4154846868d21e63dc40a6813f09be15342a4814f10ce29a202dc06f00b607ec100823b04720e1c10f842d014a1d7c597406f87ce080c1c383090f921f343e7879f0eae0bb4a7d82390436070a02bd4ed228e22fa027c37f070608040a587cb165d0136048804d008a0d744338220808b0244022804d009e212c424884704123f3c40b8f5506c20aec1128263048e295c0ae881a809f02440228a81009a18ec7ed8477009e00249be8211148e0aec23d820f14ad013e04881e9008b027404880570012537443c88750f6a20c47b8806f009e232c0228a3e809f0244004861d051a1b3c2a1804f090a537443c87b5106221d47b880fb0902045c23b810b0c6a1be4206861d065e243c050823f29ae085c093865d03e1042e04880090c3a0a343678543009e1214a6e88790f6a20c443a8f71076203ee5168897008901be04880570012537443c87bd0f6a187414686cf0a86013c24284810c76197c38986ff01f6049c0378357043241343a091270d8208fc11e832f067a06ec1d88a1905560b7c172831304bd03ee04880570012187414686cf0a86013c242848108ee05e42de865f0e2603ec06182651fae08147a5882f1f6e042c3a085651751042e36084370cbe3f5c1328205053e01e432e80c305760d8437f831127360acc8a39067028d03ee07d809100ae0024a6e861d051a1b3c2a1804f090221e40bc85bd0c7624a453186c10c6a1c24213832f228e437c52f81650b7e056c52e85f3021503ee04880570012537443a8f7110f220c43de87b50c3a0a343678543009e12142408477013a03ec093814f06c20674a00817501323dfc494419d951a292425b8a58829f045ca008a351162011208bc89d008a28ba07dc09100121214240861d051a18ec32f8713048a0d5c10c904d04b201bc89380450e8208fc11e86c1065e0cf40dd80fb23d646fc51640fb8df22884155827280af1b3c04e809102f2187431d8553022e03ec093806f04120d5c10c945f1fb621e43da87bd029e06740ba80b900ae46fc087832f0c05067639d8a8c829f18ec1ab86cf28be21e43de904d019e1ed427e887720aa0f9c0a781f500920a342a484bb033a0cf40e5838520b649ca0e5d257029a04fc817419d89761524367945f10ee41541ab87e10702495a07dc1170aa61b3c0bc85bd0c3a0a3415d94252032451c76390df065e059407d8437039615242f6804f0f5e06720e5c5bd15124df439d86c10b7e1b9463a8a870a160c340e5419d8c3a056c2f984230816101c9d494fb0ffd03ee2de91470d9e2a34551834f0a92056c2df9433122a17540278423153a15ac07d8a50822f067443c88750f6a1ef482788311ee2045c04e828d0c76049c037835704b2011439d8a3e822f02740bc85bd228e076408b804483b316f451f921b0e76176c7cc419d8d9e05e42de863b1fba517c1aa8127147e451c39d908324350276048863b0fbe1f6c4188f55167e3f6c23b809d0d9e52247f5945f024e04860b6809f945e500451a409d8c761f7c4188fdb08ee1f6c7aa80910c3a013454081d9000e05b4108800b044a411204bc2111501024604881790b7a025c43c887510fa1ed44188f710e9a0274862889d008a0b4a04ec09d012e21f43a688751ee221e441887b5117e0114120409d812e21f43a68879106221d47b887b5209e53b402281790b7e027c31d8fdb08ee1ef404885bd0c3a0a34169809b024e086412b80b126c608a409c82d514723e04898809d03761084893823c813f02441ab835503b6049a04bc091033a049c04b835503b5025e04881790b7a0a3431d90031fba1a240f78097013e0d045b18121063d07be31d871d033a049c04884d3051a07dc11681ef0abe0874199863b09c508b604d8a5a83ef18ec7ee86890122134c7ed933d108e06ac59f81ee833b02440bc85bd0c76)) (q (ReplayFast.packedGroup 6 0xe2c041c4cf1e2100be09c8087259e538c0178083018202d46cd402b80b239646f28145122a0fbc09c8ceb005603cc0828107261a044c3d480dd1f72345a008c0cb1e423c5c0678f1d1e2e0f6402c8e590142055c28580110dc61b5c777814b06fa068c7618795127604ec58180a51ab5004602c8e59122a3e546f28145034600443cc40cf80b2396405080cb1e42022c79283dd019e05146f289151f29022e0ab805901163962067c0cb1e42016472c81a30f32055c02c8e590022022e37180d3206d004679289151f2a379401a89490022022a050c0d901423c72065c05909ea15dc064c1390011029604380a48143034406580a11ab6366c24790d4810f04e42258f23010e06246cd845108aa3c7478b83ed07a20f2c8478f9b0a8d021e064855300b239640a88de5028a112c71780f7019e02840d192990f2a1e346f28e2f01ee3c8c26785131e22059c041808725e2356a067c0590192112c7918ceb1e3a15ec22684511e2e366c967818f07263c3406e8468819304e400481391e4615042a291551505028667580d701a2032c7618d5b1b36435492d843308760982045c0a11ddd01660be8e2f01923c8479181831b36022c02c8e2f1bca03dc87a851324e9032679180c90ada3c740be8e2f0a26060c0c28d9b1e1a022c06784510aa202d43b5878f06aa05a206ec6db051d032609c813502fa060c064917f1bc903268a98e2f01ee366c04583291e46356c06480070336150429d81dc817b0fbc37182f1051e0e4c98640b999d60952059c3ef128a139c70a84d302c23c8c67580dd11b2356c07680df1e3a366c22892d30eda1e1442982551bc902969698d9a81430bc4756409d841601a2039c3f90ada251202bc20500d1001e02b80072635015e004937314d64c8c0d5404d8a5627aa00bc01700e6007404e8037084214d4679804d0cea4e340d5404d90f220c43fd809d006e0134200863d00ae186c33185350b7a2a042a6953d08ae2a8c1d985b903ce043a04ec037009a015c539801d10f220c40508a670a9a027481481268143186c31e88791062199c14181df0b7a1fec2968a690dfa1bcc2008421097a02842a28a6b0a0a47bc1d992dd08b208c40588a6d28f252ac1248a6f021e02f409340a1880218f443c87fb0a66115c53583b323dd01ce01b8072813b0134200863d00ae21e43fd883108ae077c29a83b30b7a0282039caab0a6a29d200bc0370842005c53980730cea06aa039c037002e108404e839b00e633ca00bc535014a0e6c39a801714d201ce8db8073030215da00bc0a5009a186c39a80171f8e28c418d8126814b14d42998a6a813b1c4c9fa4097808a27aa021c52f13d500de02686c1006e1c4413887090e5a108432f84ab0e0206ac021863d012e007443c87fb106247c481491a90766049c2de809d0a5e028684587c4813b1c040d5802523da14942978a68812f00dc13886c10e121cb438081ab00ab14bc53a40438a8215142f78a8302d6009425e8327060d00de36084210cbe00dc39d804300aa393c07684af07f61b9202ac0370086197c21080970d821cec38686310bee013420080570c360274012850b16ca2db49e380a113f601542a689ec81430134022828d153e29d41cf85291da6362404884551f360f2c767409d806e1cec2bb40558c7a27ec00e88790ff620c422b949d0766015204bc73b298101562de85b50ba1010e31880370e7615e421090db0ae61cec210944312cd00de380804d00ae108432f84ab035646c402a8707013a025c38391b10bfa197c01b8add00521b845679427074900de3838701035646c431886c10df214bc01b854514e900de30d8421006e00a425e9473127e010c27791a1038100de27a86e10ad200dc414409d8842197c25585fd009a458c86d809715ba14648df9091033615045ad40978a4a02464f78045151d015638081ab0842197c25586310bfa149402a8d9521b653844b3800f16620a3428c89ee80ab1c040d584210cbe12ac051404d809a015202dc1750171002e005914a80af11ec026847b00ab298c8d8804f14c9013629a8a54801721943a48f5500150076022800b102e0134093801d00aa0d544f2800b102e0134093801d00aa18ec02b822701661c541294057809a049c00e800b102e0154131835506a21c4c51781170215015631d90031fba1b3c1318246803b0134093800b0e9218ec00e914b00aa400c7ee868910320cbc19a8ec7142e064c51d401d803a01561aa822901f50076026812700aa112c09c809d06ce00748a3827b032a545437186c880ab400c026812700aa298c80f8aa280ab013431d871d024e002c7b886c1021a015428884bd0366016c0aa8a2f0632286a02ac71300aa026c2f7404d808a015c02689e906ae015c005809103323dc495790bf008a40742a281ab012e4e34510409784da27ba048c09100ae01341ab80a5145d02461148057a8be1b3c02289ec809b0d5c050400b80ae0244114804d044e002c129404d80ae042c389822909ba24f40268849024e517ca2086cf0c32025a048c0570122042a08bc22910ce151a085c2b30c7642fca798717024e0d44a95800a812301144f4854b09ba27ba02bc63b00ae024407d83550e3a01344248045013a042c30c89e90a8a06ac9c6901d13dd042e331944103190276801863b0e3a297c80e85450139) (ReplayFast.packedGroup 6 0x15e2a1950480a3150429d8a58806b15c407682dd22ce3e9a018c34d0001009e5c78a9e8023004439f8027148a00c443887f50b9e4b74032852d14d2015c376850d0a1601444e484a90069015e0188011004e2914032852d14d21fd4438873f0152016402b9503220a019c03c80eb20b215f436d82e903d5019e5e693be80b300c439f85cf0fea1a1402c808e80cb00c42e7873f00d6019402b868480cb00c4438806b040e1cfc03280570afa03ac0334065806221c403582070e7e142c03280690af101ae5068011006201ac534806d16fe1cdc5cd86cf10e207542e7873f09e61bb47bb850d0a1601445aa80bb0a9a2b3442e8af280d72834013851119e500c65068011006229ca033c73f00d615ca02bc4a9094e020201ac0e712cd00c60088027148a14b453480310e6e01b45378a7514ce1f1452a8035080216f402b84772225015e0138011148a10042968a690e6e29d40368a670a9a190436885810c4a1bc439f85150d0a07442d7871703aa21e43fd85f508b602c412881270ca20a441498281263a029a018c73f00da125c327803101363e6c17a83ce806b00440368a670e6e29d453788e914a9004639f8075002200d42f180650af100d603a850b0a1a283439f8027006a1a14a4a8ad5095201946798051021e14643db820d1fe900d639f80750a161434506802700ae12a400289c9006a13cca918af680af01d439f85790023142c2868a0d0e7e009c2b681a7023a33cc34281d1021e027402b8067002206e2028c73f292a0142047c4a9010101d639f90b501162834013806d0ae615dc04d84a9094e4f1c04080750dda05cc37485cf0bc6459408e889102b233cca5a94b726520bfc6eb851b0f423ee416082788117009c3ce8a0d0e7e022c7cd8cf28117376c1d483f30ae5020e545804513dd01ce04a8073011e2882039c093145601cc0418a2880e7024c515801f0e02022c0398a1c81371cfc336401f803e025651480931456020e5068a27008a278a00fc01f012a28743808082812b024c5158a271436005c50c9373143e153436786190c8a287435b91e123362ada049ca1d22aa1c4c58580070e5a14c4514408f8a562872045c35110ce022a039c08f143e1b3c51486b700e6289c295869b14420cbc8df805e80e7023c50f8a2900e6024c51240738b9e21c43fa83b300e6150c2a480071442125c39f83c52209024e36786b70c82513c4f1408f9452023c2828531000d023e514938b0a562882045c355142d01ce03980070107009ca5b40738d9e3dac7c8405987da1784342403f94a2005c55340378d8a1c243168d2300a6020c01b89e7008a3f1c529403780b2020c36280370e1218b42fb8d232106022c03989fb151e0a347cd800f075e024c7a58967007e084a045c01d008a21e44f989eb0ed20d942c740879f8e014a041c6c50e1218b4029945d068a348c37c8a4f13ee020c7e38a8b080628f455483551eba00cc5504083a8ba0d1436287090c5a28f44fb8d23149e014c7cd94c11552088c5308f77098a006a039cd23030e0166362896880a70a5c0078049824e023c04a40479776503c5344041a16a095448b40358d461b9a019c2ab036d00be01980ac80570acc0a1401b813604aa008c1730d46048c373400d849e0b0a000c0111c2a00ac6f290d700023c8401584cb1bc9000601780011cb202842a980111c2a00ac6f2813d0035000600080111c2a00ac5708de48003004470a802b1bca03d409e8115005e00ac6f28f230ada3c740088e150b4200040bf8d9b2a624c9c6ad400182c200bc0d3802b1bca133c78883f500a607b4791856d1e3a004470a80f5027a33ac717851301aa356c0008f1702a64b7460b838b1fd210f421a8a8d001a0f348478e990d96002c545400d951a0104545937900161b2a000c3d91732113426d800d0f5a0002017c02b1bca004470a90d70056379401783f5010500be0178f1d002238540158de501ea04f401a80470092251426981290f121e1c3e780731dde01640818ead00ae003c06d81fd0eae0f6478b8d95016501ce0088e150056379409e8035008e019c371800f1e4a036c1f3834280b30af40088e150056379409e8035008e3bbc68b809d001e036c0fe875726020f9c788859b1e4901260178f1d1cb21594003402fa69a00bc269802b1bca004470a8e59253a012402c8d5b0872020a02cc0111c2a00ac6f280f5027a04a43c0879500b1012601784d3002238540158de501ea04f409487810f2a396424c83f90092356c02cc6771e4501269038f79133500be79180731cb21564004402b805633ac8bf81010466493a015ce5919d63c8c015855d04aa3c82015c0b90aee001a008c01100b215dc01580c8802300ac008802f0a1629aa017c02b0272016472c8ceb005e0bc437180810db60c2c7568f25018e02f47ca804903ea3c5c6f283dd006a0b82017c02b0022016472c8eef02960df4761802f0d8a1b0c7ca8a6b1bca028408c92991a2e03dc576818b1c5d00be0ab80591cb23c8c01f80e102763c746cd8d5b010a0712015c0591cb21564791401180b239647918559027200240658f2102ae04e404380591cb200441f7802b0dc644a436b808b1dde3c4478e814b06fa0f7c3078ec3085604ec6ad402b81963c8402c8e590142004448a8f951bca05140d187950f2e2c0c3bb802b005e))) (q (q (ReplayFast.packedGroup 6 0xa200dc0010dc21ccc39f80170dbe11aca11805f271600a40cd800702fe0604220905d00ae049c05f8f08802f1b849c58017010203b439f87330dc200a200bc73f0e661b841f691ed0dc201e403e81a900510056000899c802700041a7400f9486005c530400580620006000801313de01b4003954700030014009802d1462000453a806d000e02c445288a126f24f6c52a801b024d0006002800114ce029c0778005002600b432980a6800b003c39c872d0009003e00a86350d821c2c000800f068e0d8c0cd401b86a6010a00aca0d002a004c5458015001e006c00f852f00262c7c47e821d06662d04195863b00422cfc04485bd0f5e2cf40b18fd8803f005400980588037004c0368b3b16422ec40da91b11769003e00a8a0d001e06bc009872d032d003e5068005802a004c0504001800a012c1a880010036003c01b806d00a6091400380cd28ae459c6b680ed2906037c7a28daf12560ac2007c62d003e006c000800500960d440078027024e1944341867f006e0d440a480cc804f0d5c01e401f80b6006e396804b0e72006c013802b008a007a015caa906aa28f2013c06f13f5006e396806d0036012c0938357000e004c0568a8e803700043b3872d09a601b400980011fae10dc39c800500960d4415983c321be04c41e9811b0036023401383b5011e026c4f54027813e2a8200dc01300da3b5c6f4808f06ea435c733817d1c350016036800709a6004c49e937900a10006000873909a60014000804b00da3d2c7db903f052e0d4437c801b055608cc8a4830b04ba081406280270e0e02ca00dc06d000e0d447a58fb7005640fc14b8013127a1be4039811f068e25c400d804f0c860314370820b06f1013e360806b0425006e0368f4b1f6e00ac4b883470df2047c3608013022245a4134936f00da0a5c00d837915621b84321402b852e1be41598ec70786089486f8707004e0bec37089d3060d009e13381e3016e07c2002c72d0003012c1a88001000a1ca400084d30096004c036893d004e01b47a58fb7052e0d4473b837328fa030c78289d305e20734236402780da3d2c7db8007156201ac18e400580da3d2c7db8297000e197455880a28003012c269801300da0004328864b0c9e19349b4812703ae0f441ab808d1e79000631680010cfa1b04372800518e900062de804b06a21c942f085d700023ec40398027024e0a4c015402786ae009c4fd400186a20154000402b8d8200aa025c013009e012c052404f8e5a012c0098063009e0f240cb4063809e1cba025c0630e5a012c5068015014d01ae036832080c7013c03680070a763ca202dca0d010d015639c86f9122a175c020404f80aa01b40038523009e2834053405589a6013c36783670026020c031832f0e721b0403689ef024e0a14430800f060a4f3c314404f8026013c1b58a8e809f0dac025c06d03e500de79481d31ced007e00981c8802b01b429180068027005400980b500aa07a402a8015006e4dcc00b801d10ea3dc4360827d00b628b41aa826d003e0cc4a45905e802b004c50680b514fe4dcc09b4013941a02d402a86f90a861b3c0098015045627dc51e83551fd63dcc43b8a2706160aac82a8a7109ee117480a8aa1024a00cc17f804b024d0056506803714c2004e0098055006e013a009c015233602d424080550a861b3c4218879106201ac4f28013002b015438980370151004e0098015006e27a200ac015002627aa00ac05500260d5405a84810d8247ac19785430d9e210c43e874d10f61d2c43b905510f220c43de8a0d097213dc22e8f9107720e042b480730342220c4fa80b9024e0124888801528f6179a05cc6f90065004e31a801300a902d6036800680ab01b400391b1016a015452940b5a33646c401b8a65141a2aa42408635084e4dcc541805711a6233c37c8a4113f60d1c021806b06a20d4c4258233024e03c40198aa4811b299455283b51505010e10e83330dee18f4240828d1fb6187442488511ee21ec4a33874d21360c5c9d48401080a10241c182a9054e1d0c12d4037941a010c0399403082e00dc0be931d1f5d00de9bc804300e600dc0368f770d5e3de4004810f280602cc38382cb052e012404686e105160b8c0e38fa92a4502ce01b806d0df201940144043808602cc0938a0d14e202d43028357147a0cc41519111120e1b3453f88ff154102d69bc8aa881670af4a1290e526f2010c0008f7903361ce403bcaa9147a130c5384043857a01b432f800700ee50948728347016642ec1468043065902cea0094df07da01b4003834721763de49a489052082143c03d407780da4de415e8007024e18140598a4100ee1b04529834723d502ce022801d10ea3dc495789e481130a3430e863b043a03f401081b5223246cc9c780890b860dfc3b283828163473453840ad8a4600b204eca71002e2912036c73b22aa01b2000c34712e2000204dc04514c101b6036937d01362834527406d80da14a404e406d813a144439d802d00d902a600b809a814f025c538409d8e760274a9c80a5941a02860488a8a813b1cec01b85b08137294c02289e6812b05ac03a827c81270d543eb9528811f283400385230a5e2a2c52491d1012101d635782b5021203a2018c99d006101b601b847880d718f47ed4069825e0932033c651041a08d2032c6e106f5016652480171515) (ReplayFast.packedGroup 5 0x12c37d800d06d20cd40938049052e3b0400790c102f601cc150806500f63afc01a855b1d79003e7c587db2a21003602580050e7e1ccc003801500620034093805106a60af442c905110de014c00d802d0e9e024c00780270d860852006c0050062005439f873300962f3402c800d00e60a8c35c8047007606ec02789fb13ea01bc01c404f9eea21b443588650f6a1f047c5804f235d011e35c801508be21b443588650f6a1f047c580150096011c4fd89f313ea01bc5ca4047aa52011c54f4059979a006c016802701260146039800da17a0fdc85e830b0f3a014402c88f88007002437e938b1f861b4c12a800305e6003202cc26d007d012e0258007000a1cd4520873f01f628f2025c5530095015e114802a80ab007c5548951147901364f7804d0059014e7ba853113d5014636185d70dd5013e10e8627067e06f435d4047837e0cfc10e91af0d760dc4802400986160024023835d0131011e00486d5033d000600080468097000402e40438002209201fc001263500f60008cf2806f00043a0403180020d32017c001151900b600089f8805700045404029800229ca013c001154500860008a62803f0004553401b80022aaa00bc0010c6d003e0008a9c801300041a5800100121bf436a86e10dbe46fc02f8017001e03fc00f8f9b0e6a4de48b19305083e006c04e401f8002003c39a91bf00be1b8416880068037104439a91672086284a007c00100121d0400b91bf00be1bf436a86e10dbe03fc007801b00e605bc04a819b02fa09e457e8c17083e28c42338a728037000437e86d5001e00243a091bf01fe017c3708575003600043a086e1061e0c34010401b8dfa01d4164400f801246fc36a80170dbe00043a0940302d6017c0cd816f0a3a278436781770bfa003c01f859f0a9a018420791e0802f0004004801b0e821bf436a8017237e1b8400f82c904fa145c106830f004e0bbc0008f9b00be4c740cd857504f204b4a5f402780023e6c7ce820d00be03e40d6830302fa15d4010c12d01c611fc20f809c803f3e6c0d880f88037000439a8017041a46fc02f86fd0daa1b8436f908925760b2413e93dd26f2001c0cd879305a205f413c4017800246fc02f800902d6500c4f0904700e6066c054807680131b849c58009061e1cfc3998fb700510026000801b0dc21b54399873f002e1b7c235942300be0c3c37e85112716007c00482cf0336459c8b180c701ca037c01084f909f6009c17782e72206419c13c402788d6417409380bf1d723c1c7858d571b2e07fc042802e8043378478c8d591c5a366407b8463223a384411782ef05e2019c0348126803f1cfc370938b0e66)) (q (ReplayFast.packedGroup 4 0xc0048017003900d60018009003100c626e800280533b1c0934025812e29d2000c08b0001004600880008047467c0004021858a000200fcbcd0001007632f8036802b1cfc000400d8dfe0d7404c82328013539c39a940b007d00162a18132800329c400f852b000240248cd8003803a001400a836b009600240068003005e0014399801f003a001c6bb80210a7a12049ed81271e4e0a248a68ec88007012c001800986a20d4c0af40038046066c002802904da01cc3958009057e19bc0128171000500a657c800480470034002801d0e664de400f8007004212042a084d300464f6c0938029051213dc76f8f3f26da107200ec01d0009006600c801a803b003439a801b0e7e007c00cc0450059005e39a816e801f50ac53a400d801a4d040258335006200340028735000e003c9ed812700920a5c855400d809600140068037002e0d540b740178096007419d8875000a003401b801702de01148018aa0802f00140068037003a012c19a8035021e05bc00c80ab02ee4f040f282cb1282005a01ac037009600f401a803914c202bc5544039871e072201ac04b0caa4f04093807f00a900760028031009600344fd833513ee0074005804d10ea01cc08780090e920abc16f894d038e27ca007c553000a003c00ac00d006d003e00283510062) (q (ReplayFast.packedGroup 3 0x26000800b004a006c003853f000a0ab437f8009219a059411480330056009c81e88750086205c01083ff23b9000637f800506ba002400a8000800b0024008800b00ae001c00980730052002c012801b005a0acc1ae80048017003c001800b09ba001c00b82368017003c01f800f000e002c2a180030012181400688651eaa40f47f590bf14be007c093400d8006003c0038053001a01ca007c0090021002e0018009004600c4007400180020102004c00306ba000c00480190006002400582251fda05d400e400b80e2002c012c0090005002e0058003006a003400ec0250a56024200bc2290005002e01a80730016) (ReplayFast.packedGroup 1 0xc005800109ba00ba000c00b004a006c004812706ae191c0168001000e14fc85f88790f7a20dc0ea85d90009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29928 : (runProg 6 (evenMask 217) (s29928,get4 s29928 0) p29928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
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
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h79 h86 h91 h96 h106 h111 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29928 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R Z4772 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z6046,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z7212 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3959,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,(R (R Z4874 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2038,Z6366,Z2038,Z2038⟩,⟨Z2908,Z7506,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),Z4190,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5334,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2267 u60 60),(R Z6628 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3158,(R Z7722 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z734 79),(R Z4558 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5760 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6961,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R (R Z4791 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z7284 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,(R (R (R Z4009 u14 14) u78 78) u106 106),Z228,Z228⟩,⟨Z1235,(R (R Z4894 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2070,Z6442,Z2070,Z2070⟩,⟨(R u121 Z2933 121),Z7568,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4274 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1476,Z5559,Z1476,Z1476⟩,⟨(R Z2347 u111 111),(R Z6702 u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3246,(R Z7762 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u32 Z778 32),Z4622,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1734,Z5794,Z1734,Z1734⟩,⟨Z2609,(R Z7013 u111 111),Z2609,Z2609⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R (R Z4825 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1972 u110 110),Z6214,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2817 53),Z7428,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4032 u14 14) u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1300,(R Z5109 u86 86),Z1300,Z1300⟩,⟨(R u121 Z2125 121),(R Z6489 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7649 u111 111),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4398,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1515 32),Z5686,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2406,Z6812,Z2406,Z2406⟩,⟨(R Z3314 u96 96),(R Z7836 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z885,Z4679,Z885,Z885⟩,⟨Z1799,Z5839,Z1799,Z1799⟩,⟨Z2670,Z7083,Z2670,Z2670⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R (R Z4855 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2009,Z6302,Z2009,Z2009⟩,⟨Z2878,Z7462,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R Z4143 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z5183 u86 86),Z1337,Z1337⟩,⟨Z2215,Z6546,Z2215,Z2215⟩,⟨(R u124 Z3097 124),(R Z7681 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4499,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1593 79),Z5721,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u46 Z2465 46),(R Z6860 u111 111),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3375⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),Z7132,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z4776 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1887 53),Z6074,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),(R Z7237 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3981 u14 14) u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1191 32),(R (R Z4878 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2052,Z6378,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z7513,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1418 u27 27) u60 60),Z5359,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u124 Z2278 124),Z6646,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3205 u110 110),(R Z7738 u111 111),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4582 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),(R Z5766 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z4797 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1935 46),Z6150,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2763 53),(R Z7340 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4013 u14 14) u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z4900 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2076,Z6453,Z2076,Z2076⟩,⟨(R u121 Z2941 121),(R Z7587 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4286,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1496,Z5586,Z1496,Z1496⟩,⟨(R u46 Z2353 46),Z6725,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3261 u111 111),(R (R Z7795 u64 64) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4642,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1760 u106 106),Z5801,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R Z7026 u64 64),Z2623,Z2623⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R (R Z4841 u14 14) u78 78),Z1132,Z1132⟩,⟨(R Z1976 u110 110),(R Z6232 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),(R Z7433 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4042 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1310,(R (R Z5138 u86 86) u106 106),Z1310,Z1310⟩,⟨(R u46 Z2147 46),Z6502,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2979 121),(R Z7657 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4414,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5691,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2413,Z6824,Z2413,Z2413⟩,⟨Z3331,(R (R Z7852 u64 64) u111 111),Z3331,Z3331⟩⟩,⟨⟨Z905,Z4694,Z905,Z905⟩,⟨Z1808,Z5848,Z1808,Z1808⟩,⟨Z2693,Z7108,Z2693,Z2693⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1163,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1163,Z1163⟩,⟨Z2022,Z6322,Z2022,Z2022⟩,⟨(R Z2884 u64 64),Z7474,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4158 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1369 91),Z5233,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2230,(R Z6566 u64 64),Z2230,Z2230⟩,⟨(R u124 (R Z3101 u123 123) 124),Z7688,(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4518,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u91 Z1597 91),Z5728,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2479 u64 64),(R Z6871 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3382⟩,⟨⟨(R u91 Z961 91),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1838 4),Z5998,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z7155 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z4780 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),(R Z6090 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z7252,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3986 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1215,(R (R Z4883 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2059,(R Z6400 u64 64),Z2059,Z2059⟩,⟨(R u57 Z2920 57),(R Z7528 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z450,Z4230,Z450,Z450⟩,⟨(R u124 Z1435 124),(R Z5376 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2295,(R Z6662 u111 111),Z2295,Z2295⟩,⟨(R Z3209 u110 110),(R Z7747 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z752 79),Z4594,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1698 65),(R Z5773 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6986,Z2582,Z2582⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z1088,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1088,Z1088⟩,⟨Z1951,(R Z6168 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z7385 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R (R Z4019 u14 14) u78 78),Z281,Z281⟩,⟨(R u121 Z1271 121),(R Z5065 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z6466,Z2080,Z2080⟩,⟨(R (R u121 Z2945 121) u123 123),Z7637,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4298,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1501 32),(R Z5664 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2360 46),Z6773,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3293,(R Z7805 u111 111),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u106 106),Z5819,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2649,(R Z7036 u64 64),Z2649,Z2649⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1141,(R (R Z4847 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1986,Z6262,Z1986,Z1986⟩,⟨(R u117 Z2836 117),(R Z7443 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4046 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,(R Z5165 u86 86),Z1319,Z1319⟩,⟨Z2160,Z6514,Z2160,Z2160⟩,⟨(R u57 Z3013 57),Z7661,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4474 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R Z2425 u15 15),Z6833,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3351⟩,⟨⟨(R Z915 u86 86),Z4706,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1816,Z5862,Z1816,Z1816⟩,⟨Z2699,(R Z7115 u111 111),Z2699,Z2699⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1172,Z1172⟩,⟨(R Z2027 u111 111),Z6342,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2898,(R Z7480 u111 111),Z2898,Z2898⟩⟩,⟨⟨Z384,(R Z4170 u86 86),Z384,Z384⟩,⟨(R u91 Z1375 91),Z5261,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6594,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7699,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4530,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1611 32),Z5734,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2500,Z6889,Z2500,Z2500⟩,Z3388⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z6018 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R Z7170 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R (R Z4787 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z6110,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R Z7269 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4004 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u86 86),(R (R Z4888 u14 14) u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2065,Z6418,Z2065,Z2065⟩,⟨(R u57 Z2928 57),Z7541,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4250,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1470,Z5406,Z1470,Z1470⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6678 u111 111),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3233 u64 64),Z7754,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4614,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1712,(R Z5785 u106 106),Z1712,Z1712⟩,⟨Z2600,Z6996,Z2600,Z2600⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1097,(R (R Z4820 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1963,Z6194,Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z7423,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4026 u14 14) u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1279 121),(R Z5076 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2953 57),Z7643,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4312,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1507,Z5675,Z1507,Z1507⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z6792 u64 64),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u124 Z3301 124),(R Z7820 u111 111),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z859,Z4670,Z859,Z859⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R Z2663 u123 123),Z7071,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3536⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1154,(R (R Z4851 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2000,(R Z6282 u111 111),Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R Z7452 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4126 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1329,(R Z5176 u86 86),Z1329,Z1329⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3093 124),(R Z7672 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4486,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,Z5717,Z1568,Z1568⟩,⟨(R u46 Z2458 46),Z6843,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3357⟩,⟨⟨Z940,Z4718,Z940,Z940⟩,⟨(R u4 Z1825 4),Z5966,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z7122,Z2704,Z2704⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,(R (R Z4869 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2032,Z6354,Z2032,Z2032⟩,⟨Z2904,(R Z7488 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z398 1),(R Z4182 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),Z5296,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z6610,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7706,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z645,Z4546,Z645,Z645⟩,⟨(R u32 Z1618 32),Z5742,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6934,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3415⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4766 u14 14) u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z6030,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z7191,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z4773 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z6050,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R Z7224 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z175,(R (R (R Z3977 u14 14) u78 78) u86 86),Z175,Z175⟩,⟨Z1182,(R (R Z4875 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2042,Z6370,Z2042,Z2042⟩,⟨Z2909,Z7507,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z424 65),Z4198,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5338,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2268 u60 60),Z6630,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3180 u64 64),(R Z7730 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4566 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5761 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z4792 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1926 46),Z6138,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2760 53),(R Z7290 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4010 u14 14) u78 78) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z4896 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,(R Z6446 u64 64),Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z7576,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4275 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1479,Z5564,Z1479,Z1479⟩,⟨(R u46 Z2349 46),(R (R Z6708 u64 64) u111 111),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7767 u64 64) u111 111),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4626,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1735,Z5795,Z1735,Z1735⟩,⟨Z2610,(R Z7015 u64 64),Z2610,Z2610⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3806,Z88,Z88⟩,⟨Z1102,(R (R Z4838 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1973,(R Z6222 u111 111),Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z7429,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4034 u14 14) u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1302,(R Z5113 u86 86),Z1302,Z1302⟩,⟨(R u121 Z2126 121),(R Z6490 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7651 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4404,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1518,Z5687,Z1518,Z1518⟩,⟨Z2407,Z6819,Z2407,Z2407⟩,⟨Z3317,(R Z7840 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z888,Z4686,Z888,Z888⟩,⟨Z1802,Z5842,Z1802,Z1802⟩,⟨Z2679,Z7086,Z2679,Z2679⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3868,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1160,(R (R Z4857 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2010,Z6306,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z7466,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4146 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,(R Z5186 u86 86),Z1338,Z1338⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R Z7685 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4506,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1594,Z5723,Z1594,Z1594⟩,⟨(R u46 Z2467 46),Z6861,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3376⟩,⟨⟨(R u91 Z954 91),(R (R (R Z4752 u14 14) u78 78) u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),(R Z7134 u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R Z4777 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z6077,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),(R Z7245 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3982 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1196 32),(R (R Z4879 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2055,Z6382,Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z7520,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4218,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5362,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u124 Z2285 124),(R Z6650 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3206,Z7739,Z3206,Z3206⟩⟩,⟨⟨(R u79 Z743 79),(R Z4586 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1689 65),(R Z5767 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6976,Z2560,Z2560⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z4798 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,(R Z6158 u111 111),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z7342 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4014 u14 14) u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4903 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,Z6454,Z2077,Z2077⟩,⟨(R u121 Z2942 121),Z7588,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4290,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1498,Z5656,Z1498,Z1498⟩,⟨(R u46 Z2354 46),Z6736,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7797,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5802,Z1761,Z1761⟩,⟨Z2634,(R Z7030 u64 64),Z2634,Z2634⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1134,(R (R Z4842 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u117 Z2833 117),Z7438,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4043 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1314,(R (R Z5150 u86 86) u106 106),Z1314,Z1314⟩,⟨(R u46 Z2149 46),Z6506,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2981 121),Z7658,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5692,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,(R Z6826 u111 111),Z2415,Z2415⟩,Z3337⟩,⟨⟨(R Z911 u86 86),Z4695,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1813,Z5849,Z1813,Z1813⟩,⟨(R u124 Z2694 124),Z7109,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1165,Z1165⟩,⟨(R Z2024 u111 111),Z6326,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2885 u64 64),(R Z7476 u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4162 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1370 91),Z5247,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6568 u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7691,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4520,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5730,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2497,(R Z6873 u64 64),Z2497,Z2497⟩,Z3384⟩,⟨⟨Z966,(R (R (R (R Z4758 u14 14) u78 78) u86 86) u106 106),Z966,Z966⟩,⟨(R u68 Z1848 68),Z6002,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z7156,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R (R Z4782 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7254 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3988 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1218,(R (R Z4884 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2060,Z6402,Z2060,Z2060⟩,⟨(R u57 Z2921 57),(R Z7530 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4238,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1436 124),(R Z5381 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2299 46),Z6666,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3211,Z7749,Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4598,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u65 Z1700 65),(R Z5778 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z6989 u111 111),Z2585,Z2585⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3780,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R Z4817 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1954,Z6170,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z7387 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4020 u14 14) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5066 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,Z6469,Z2081,Z2081⟩,⟨Z2946,(R Z7640 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z526 79),Z4306,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1502 32),(R Z5665 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2362 46),Z6781,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3295 124),Z7806,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u65 Z849 65),Z4658,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5821,Z1765,Z1765⟩,⟨Z2658,Z7038,Z2658,Z2658⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1146,(R (R Z4848 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1992,Z6266,Z1992,Z1992⟩,⟨(R u117 Z2843 117),Z7447,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4047 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,(R Z5168 u86 86),Z1325,Z1325⟩,⟨Z2189,(R Z6522 u111 111),Z2189,Z2189⟩,⟨(R u124 Z3090 124),(R Z7664 u111 111),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4475 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1555 32),(R Z5708 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2454,(R Z6836 u111 111),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R Z916 u86 86),Z4707,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1817,Z5954,Z1817,Z1817⟩,⟨(R u124 Z2700 124),(R Z7117 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1174,Z1174⟩,⟨(R Z2028 u111 111),(R Z6346 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2901,(R Z7482 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z387,(R Z4171 u86 86),Z387,Z387⟩,⟨(R u91 Z1378 91),(R Z5275 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6600 u64 64),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7702 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4534,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1612 32),Z5736,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6900 u64 64),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3390⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z6022,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1030 53),(R (R Z4788 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1914 117),Z6114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z7275 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4006 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4890 u14 14) u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2066,Z6425,Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R Z7545 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4258,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨(R (R Z2344 u110 110) u111 111),Z6682,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3234 u64 64),(R Z7756 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4616,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1720,(R Z5788 u106 106),Z1720,Z1720⟩,⟨Z2602,(R Z7000 u64 64),Z2602,Z2602⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R (R Z4821 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1966,Z6202,Z1966,Z1966⟩,⟨(R u53 Z2808 53),Z7424,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4028 u14 14) u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1280 121),(R (R Z5078 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6482 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z7644,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z546,Z4374,Z546,Z546⟩,⟨Z1509,Z5680,Z1509,Z1509⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,⟨(R u124 Z3302 124),(R Z7822 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨Z1789,Z5833,Z1789,Z1789⟩,⟨(R Z2665 u123 123),Z7076,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1155,(R (R Z4852 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2003,Z6286,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z7455,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4134 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,(R Z5177 u86 86),Z1330,Z1330⟩,⟨Z2207,Z6538,Z2207,Z2207⟩,⟨(R u124 Z3094 124),(R Z7675 u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4490,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1590 91),Z5718,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2459,(R Z6847 u64 64),Z2459,Z2459⟩,Z3359⟩,⟨⟨(R Z941 u27 27),Z4719,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1827 4),Z5970,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,Z7123,Z2705,Z2705⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R (R Z4870 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2033,Z6358,Z2033,Z2033⟩,⟨Z2905,Z7501,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5298,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2249,(R Z6618 u111 111),Z2249,Z2249⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7707,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4550,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1620 32),Z5752,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2505 u111 111),Z6940,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3417⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4767 u14 14) u78 78) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z6034,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z7196,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1883 53),Z6054,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),Z7228,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z3978 u14 14) u78 78) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1184 32),(R (R Z4876 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2044,Z6374,Z2044,Z2044⟩,⟨Z2910,Z7510,Z2910,Z2910⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z6634,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3197,(R (R Z7731 u64 64) u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z737 79),(R Z4567 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5762 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z4794 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z6142,Z1928,Z1928⟩,⟨(R u53 Z2761 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4011 u14 14) u78 78) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1245 57),(R (R Z4897 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,(R Z6448 u64 64),Z2072,Z2072⟩,⟨(R u121 Z2939 121),(R Z7577 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z493,Z4278,Z493,Z493⟩,⟨Z1481,Z5570,Z1481,Z1481⟩,⟨(R u46 Z2350 46),(R Z6710 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3259 u123 123),(R Z7768 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u79 Z791 79),Z4630,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1738,Z5797,Z1738,Z1738⟩,⟨Z2611,(R Z7021 u64 64),Z2611,Z2611⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R Z4839 u14 14) u78 78) u106 106),Z1129,Z1129⟩,⟨(R Z1974 u110 110),(R Z6224 u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7431 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R (R Z4035 u14 14) u78 78),Z330,Z330⟩,⟨Z1305,(R Z5131 u86 86),Z1305,Z1305⟩,⟨(R u121 Z2128 121),(R Z6492 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7654,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4406,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,Z5688,Z1533,Z1533⟩,⟨Z2409,Z6821,Z2409,Z2409⟩,⟨Z3323,(R (R Z7841 u64 64) u111 111),Z3323,Z3323⟩⟩,⟨⟨Z892,Z4690,Z892,Z892⟩,⟨Z1803,Z5845,Z1803,Z1803⟩,⟨(R Z2691 u60 60),Z7087,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R (R Z4858 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2013,Z6310,Z2013,Z2013⟩,⟨(R Z2881 u64 64),(R Z7467 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4150 u86 86) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,(R Z5189 u86 86),Z1339,Z1339⟩,⟨Z2219,Z6562,Z2219,Z2219⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7686 u64 64) u111 111),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R u79 Z1595 79),Z5724,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u46 Z2469 46),(R Z6862 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3378⟩,⟨⟨Z956,(R (R (R Z4754 u14 14) u78 78) u86 86),Z956,Z956⟩,⟨(R u4 Z1836 4),Z5990,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,(R Z7136 u64 64),Z2715,Z2715⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z4778 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),Z6078,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),(R Z7247 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3983 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1197 32),(R (R Z4881 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,Z6394,Z2056,Z2056⟩,⟨(R u57 Z2917 57),Z7522,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,Z4220,Z436,Z436⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5366,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u124 Z2287 124),(R Z6652 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3207 u110 110),(R Z7740 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z745 79),Z4590,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),(R Z5770 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6979 u111 111),Z2576,Z2576⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R (R Z4814 u14 14) u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u46 Z1939 46),Z6162,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2781 117),Z7357,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4015 u14 14) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R Z5061 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z6458,Z2078,Z2078⟩,⟨(R u121 Z2943 121),(R Z7596 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4291,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1499,Z5657,Z1499,Z1499⟩,⟨(R u46 Z2356 46),Z6742,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3291 124),(R Z7800 u111 111),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5806,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,(R Z7034 u111 111),Z2635,Z2635⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R (R Z4844 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1982,Z6246,Z1982,Z1982⟩,⟨(R u117 Z2834 117),(R Z7441 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4044 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R (R Z5155 u86 86) u106 106),Z1315,Z1315⟩,⟨Z2151,Z6509,Z2151,Z2151⟩,⟨(R u57 Z3010 57),(R Z7659 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5701,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2418,(R Z6828 u64 64),Z2418,Z2418⟩,Z3339⟩,⟨⟨(R Z913 u86 86),Z4702,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1814,Z5852,Z1814,Z1814⟩,⟨Z2696,Z7111,Z2696,Z2696⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1167,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1167,Z1167⟩,⟨(R Z2025 u111 111),Z6330,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,Z7477,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z378 68),(R Z4166 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1372 91),Z5251,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6570,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7694 u111 111),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4522,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1608 32),Z5731,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2498,(R (R Z6882 u64 64) u111 111),Z2498,Z2498⟩,Z3385⟩,⟨⟨Z970,(R (R (R Z4759 u14 14) u78 78) u86 86),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z7160 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z4783 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z6098 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z7256 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3996 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4885 u14 14) u78 78),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2061,Z6406,Z2061,Z2061⟩,⟨(R u57 Z2922 57),(R Z7538 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4239,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨Z2321,(R Z6670 u64 64),Z2321,Z2321⟩,⟨Z3230,(R Z7751 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4602,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u65 Z1703 65),(R Z5782 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2598,(R Z6991 u64 64),Z2598,Z2598⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R Z4818 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z7397 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4023 u14 14) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5072 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,Z6470,Z2082,Z2082⟩,⟨(R u57 Z2951 57),Z7641,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4308,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 Z1504 32),(R Z5668 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2365 46),Z6785,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3296 124),(R Z7807 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5822,Z1782,Z1782⟩,⟨(R Z2660 u123 123),Z7042,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1151,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1151,Z1151⟩,⟨Z1995,Z6270,Z1995,Z1995⟩,⟨(R u117 Z2844 117),Z7448,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4048 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,(R Z5171 u86 86),Z1326,Z1326⟩,⟨Z2194,Z6526,Z2194,Z2194⟩,⟨(R u124 Z3091 124),(R Z7666 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),(R Z5715 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2455 46),(R Z6838 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3353⟩,⟨⟨Z917,Z4708,Z917,Z917⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u124 Z2701 124),Z7119,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1175,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1175,Z1175⟩,⟨(R Z2029 u111 111),(R Z6348 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2902,(R Z7486 u111 111),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z389 1),(R Z4174 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),Z5288,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7703,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4538,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1614 32),Z5737,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6914 u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3412⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R Z6026 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R Z7172 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3743,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6122,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z7280 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4007 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1233 u96 96),(R (R Z4892 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,Z6426,Z2067,Z2067⟩,⟨(R u121 Z2931 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4266,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1474,Z5417,Z1474,Z1474⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6686 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3235 u64 64),(R Z7758 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,Z4618,Z758,Z758⟩,⟨Z1726,Z5789,Z1726,Z1726⟩,⟨Z2607,Z7009,Z2607,Z2607⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,(R (R Z4822 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z7426,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z317,(R (R Z4030 u14 14) u78 78),Z317,Z317⟩,⟨Z1288,(R Z5086 u86 86),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6486,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),Z7646,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4382 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1511 32),Z5681,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2403,Z6800,Z2403,Z2403⟩,⟨Z3304,(R (R Z7831 u64 64) u111 111),Z3304,Z3304⟩⟩,⟨⟨Z879,Z4676,Z879,Z879⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨Z2666,(R Z7079 u111 111),Z2666,Z2666⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1156,(R (R Z4853 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2004,Z6294,Z2004,Z2004⟩,⟨(R u117 Z2848 117),(R Z7458 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4136 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1331,(R Z5181 u86 86),Z1331,Z1331⟩,⟨Z2210,Z6542,Z2210,Z2210⟩,⟨(R u124 Z3095 124),(R Z7677 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4491,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5719,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2461,Z6848,Z2461,Z2461⟩,Z3372⟩,⟨⟨(R u91 Z945 91),Z4730,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1828 4),Z5974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z7128,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,(R (R Z4871 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2035,Z6362,Z2035,Z2035⟩,⟨Z2906,Z7502,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z418 65),(R Z4186 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5309,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2264,Z6622,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7715 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4552,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1623 32),(R Z5753 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2506 u110 110),(R Z6945 u64 64),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3418⟩,⟨⟨(R u4 Z987 4),(R (R Z4768 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z6038,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z7199 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z4775 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),Z6070,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z7235 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z3980 u14 14) u78 78) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R (R Z4877 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2046,Z6377,Z2046,Z2046⟩,⟨Z2911,(R Z7511 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),Z4210,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1405 32),Z5356,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2276 124),(R Z6642 u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3199,Z7735,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z739 79),(R Z4574 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5764 u106 106),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z4795 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z6145,Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z7337,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R (R Z4012 u14 14) u78 78) u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),(R (R Z4899 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2073,Z6450,Z2073,Z2073⟩,⟨(R u121 Z2940 121),Z7586,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4282,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1495,Z5575,Z1495,Z1495⟩,⟨(R u46 Z2351 46),(R Z6712 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7784 u111 111),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R u79 Z793 79),Z4634,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1744,Z5800,Z1744,Z1744⟩,⟨Z2613,(R Z7024 u111 111),Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R (R Z4840 u14 14) u78 78),Z1130,Z1130⟩,⟨(R Z1975 u110 110),Z6226,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),Z7432,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z334,(R (R Z4036 u14 14) u78 78),Z334,Z334⟩,⟨Z1308,(R Z5137 u86 86),Z1308,Z1308⟩,⟨(R Z2131 u106 106),Z6494,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2977 121),Z7655,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4407,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5689,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,⟨Z3327,(R (R Z7847 u64 64) u111 111),Z3327,Z3327⟩⟩,⟨⟨Z899,Z4692,Z899,Z899⟩,⟨Z1805,Z5846,Z1805,Z1805⟩,⟨(R Z2692 u60 60),Z7090,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1162,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1162,Z1162⟩,⟨Z2016,Z6318,Z2016,Z2016⟩,⟨(R Z2883 u64 64),(R Z7471 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4154 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1368 91),(R Z5192 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2224,Z6564,Z2224,Z2224⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7687 u64 64),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4514 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5725,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2472,Z6863,Z2472,Z2472⟩,Z3380⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1837 4),Z5994,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7146,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R Z4779 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z7250,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3984 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1205,(R (R Z4882 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2058,(R Z6398 u64 64),Z2058,Z2058⟩,⟨(R u57 Z2918 57),Z7526,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4226,Z440,Z440⟩,⟨(R u124 (R u91 Z1430 91) 124),Z5369,(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R Z2290 u106 106),Z6654,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3208 u110 110),Z7743,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4592,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1694 65),(R Z5772 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6981 u64 64),Z2581,Z2581⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z4815 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u46 Z1942 46),(R Z6166 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2782 117),(R Z7361 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4016 u14 14) u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 Z1270 121),(R (R Z5063 u86 86) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z6462,Z2079,Z2079⟩,⟨(R u121 Z2944 121),(R Z7622 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,Z4294,Z523,Z523⟩,⟨Z1500,(R Z5663 u106 106),Z1500,Z1500⟩,⟨(R u46 Z2359 46),(R Z6761 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3292,Z7801,Z3292,Z3292⟩⟩,⟨⟨(R u65 Z843 65),Z4648,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z5816,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2639,(R (R Z7035 u64 64) u111 111),Z2639,Z2639⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1137,(R (R Z4845 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1984,Z6250,Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z7442,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4045 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R (R Z5156 u86 86) u106 106),Z1316,Z1316⟩,⟨(R u46 Z2154 46),Z6510,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3011 57),Z7660,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4470,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5703,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2423 u15 15),Z6831,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3341⟩,⟨⟨Z914,Z4704,Z914,Z914⟩,⟨Z1815,Z5856,Z1815,Z1815⟩,⟨(R u124 Z2697 124),Z7112,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1169,Z1169⟩,⟨Z2026,(R Z6338 u111 111),Z2026,Z2026⟩,⟨Z2897,(R Z7478 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z379 68),(R Z4167 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1373 91),Z5254,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2239 u123 123),Z6577,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3105,(R Z7696 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z638 79),Z4526,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1609 32),Z5732,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2499,(R Z6883 u64 64),Z2499,Z2499⟩,Z3386⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4760 u14 14) u78 78) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z7162 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z4785 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6100 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2754 53),(R Z7262 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4003 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z4887 u14 14) u78 78),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2064,Z6412,Z2064,Z2064⟩,⟨(R u57 Z2927 57),Z7540,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z464,Z4246,Z464,Z464⟩,⟨Z1469,Z5402,Z1469,Z1469⟩,⟨Z2339,(R Z6672 u64 64),Z2339,Z2339⟩,⟨(R Z3232 u64 64),(R Z7753 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4607,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1706,(R Z5784 u106 106),Z1706,Z1706⟩,⟨Z2599,Z6992,Z2599,Z2599⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1095,(R (R Z4819 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1962,Z6186,Z1962,Z1962⟩,⟨(R Z2805 u86 86),Z7399,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4024 u14 14) u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5074 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z6471,Z2083,Z2083⟩,⟨(R u57 Z2952 57),(R Z7642 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4310,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1505,(R Z5670 u106 106),Z1505,Z1505⟩,⟨(R u46 (R Z2370 u14 14) 46),Z6787,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3298,(R Z7817 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u65 Z854 65),Z4668,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5827,Z1787,Z1787⟩,⟨(R Z2661 u123 123),Z7070,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,(R (R Z4850 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1998,Z6274,Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R Z7450 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4122 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1328,(R Z5174 u86 86),Z1328,Z1328⟩,⟨Z2196,(R Z6530 u64 64),Z2196,Z2196⟩,⟨(R u124 Z3092 124),(R Z7670 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4482,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R Z5716 u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2456 46),Z6839,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3355⟩,⟨⟨(R Z938 u27 27),Z4714,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1822 4),Z5962,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2703 124),Z7120,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,(R (R Z4868 u14 14) u78 78),Z1176,Z1176⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨Z2903,(R (R Z7487 u64 64) u111 111),Z2903,Z2903⟩⟩,⟨⟨(R u1 Z392 1),(R Z4175 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),Z5294,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,Z6606,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7704 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z644,Z4539,Z644,Z644⟩,⟨(R u32 Z1617 32),Z5738,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6916 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3413⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4764 u14 14) u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R Z6028 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z7190,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1033 53),(R (R Z4790 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R u53 Z2758 53),(R Z7282 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R (R Z4008 u14 14) u78 78),Z225,Z225⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z4893 u14 14) u78 78),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2068,Z6430,Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z7567,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4270,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1475,Z5524,Z1475,Z1475⟩,⟨(R Z2346 u110 110),(R Z6688 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3237,(R Z7760 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u32 Z777 32),Z4620,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,Z5792,Z1729,Z1729⟩,⟨Z2608,Z7010,Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R Z4824 u14 14) u78 78),Z1100,Z1100⟩,⟨(R Z1971 u110 110),Z6210,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2810 53),Z7427,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4031 u14 14) u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1299,(R Z5087 u86 86),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6488,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),Z7647,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4386,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1513 32),Z5685,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2404,Z6801,Z2404,Z2404⟩,⟨(R u124 Z3307 124),(R Z7834 u111 111),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z882,Z4678,Z882,Z882⟩,⟨Z1797,Z5837,Z1797,Z1797⟩,⟨Z2667,Z7080,Z2667,Z2667⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3861,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,(R (R Z4854 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2007,Z6298,Z2007,Z2007⟩,⟨Z2859,(R Z7460 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4142 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z5182 u86 86),Z1336,Z1336⟩,⟨Z2212,Z6544,Z2212,Z2212⟩,⟨(R u124 Z3096 124),(R Z7679 u111 111),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4498,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1592 91),Z5720,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2463,Z6850,Z2463,Z2463⟩,Z3373⟩,⟨⟨(R u91 Z948 91),Z4732,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1831 4),Z5978,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),Z7129,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3907,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,(R (R Z4872 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2036,Z6364,Z2036,Z2036⟩,⟨Z2907,Z7504,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z421 65),(R Z4187 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5312,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2266 u60 60),(R Z6626 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7720 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4554 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5759 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R u4 Z989 4),(R (R Z4770 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z7200,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29928 ok29928)
