import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s35558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457325) (lf 108863999754296) (lf 90117)) (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 9371954898024021098554) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 1022435875957178438) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646737) (lf 3342685) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 8264952087519248678956) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 8855473103149164445786) (lf 14698602707) (lf 14698602707)) (node (lf 1941733) (lf 82472901722126) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 9298276000423524368428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272217) (lf 124804099702798) (lf 15101272217) (lf 15101272217)) (node (lf 8389566565) (lf 5903651740395191353366) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983751221386) (lf 123154362794038) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523341879) (lf 1008908577555300406) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130525562998865952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 114852565098911132447113276) (lf 96767761055776) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3178809) (lf 14898937916) (lf 1335431)) (node (lf 15503515811) (lf 1080987064931844192) (lf 15503515811) (lf 15503515811)) (node (lf 14027415693) (lf 981902372551442510) (lf 14027415693) (lf 14027415693)) (node (lf 136904835899593) (lf 16846094424) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 1144008871808253996) (lf 16040468623) (lf 16040468623)) (node (lf 134154513055892) (lf 9298240000213807661152) (lf 134154513055892) (lf 134154513055892)) (node (lf 1958119) (lf 101164599672846) (lf 1958119) (lf 1958119))) (node (node (lf 12147925139) (lf 1035922481221517356) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 8264979113515059462196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 1022418280415428628) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121147479) (lf 91269531746326) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128791) (lf 963872580610506757) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 1026940568519524406) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 16845668388) (lf 811043) (lf 811043)) (node (lf 9408965512754617893054) (lf 127554087092256) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1351813) (lf 3195205) (lf 118760544075846) (lf 1351813)) (node (lf 15637749927) (lf 1144039658604183652) (lf 15637749927) (lf 15637749927)) (node (lf 43435743043599) (lf 1135030259721961550) (lf 43435743043599) (lf 43435743043599)) (node (lf 909355) (lf 81373255860236) (lf 909355) (lf 909355))) (node (node (lf 1417357) (lf 3506547) (lf 1417357) (lf 1417357)) (node (lf 11879686313) (lf 1080958476085739564) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 9372063008604333998182) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919390896) (lf 8559964871516177481748) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117657878806662) (lf 837768490630152199) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622745) (lf 9150548929844295155764) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 124804636573718) (lf 8523620447) (lf 8523620447)) (node (lf 66528305946681) (lf 8560226081394077073430) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10551960982613844475918) (lf 1144016568860000314) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1876165) (lf 1144040757645852726) (lf 1876165) (lf 1876165)) (node (lf 9003056068993060733092) (lf 1022435874480783408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598033) (lf 3473751) (lf 127557845188696) (lf 598033)) (node (lf 1532075) (lf 1144046255673950320) (lf 1532075) (lf 1532075)) (node (lf 16175079633) (lf 9150593984532266614870) (lf 16175079633) (lf 16175079633)) (node (lf 2056395) (lf 104463000387596) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 8486511174787770613804) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1022421578413490188) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 7010591491709087449108) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 1135006071070359604) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 9150611980239078457396) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373654) (lf 1022425977399590938) (lf 123160269373654) (lf 123160269373654)) (node (lf 1121531562716496056) (lf 101165404979226) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476967587) (lf 136347495546887) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575462789254) (lf 8043744288718243676218) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9076843046387410583718) (lf 15235219512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473695) (lf 101166881374256) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 1044936275599786040) (lf 155659)) (node (lf 6641602578041397330052) (lf 1008926172358901850) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 9298185936127558189114) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 15235334214) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7379454317793767374980) (lf 3440993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 9297969755648862617644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 9372026973210245202010) (lf 14698569875) (lf 14698569875)) (node (lf 1941677) (lf 7010483402019495477262) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 963864884028997637) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 98961281433652) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136904298930329) (lf 124804099964942) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712114405) (lf 6789122477532624715798) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805747853) (lf 131948911968261) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 1116994970222805046) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 1022408385884373028) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000128748) (lf 999887084515196960) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597579) (lf 3309881) (lf 108864402407486) (lf 1597579)) (node (lf 3288670247) (lf 1135030260460388448) (lf 3288670247) (lf 3288670247)) (node (lf 15906513037) (lf 1080981565829988430) (lf 15906513037) (lf 15906513037)) (node (lf 9150666052579048063176) (lf 2056284) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731369638) (lf 8264979109117012951084) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48934106587159) (lf 9372081019704308629600) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992464) (lf 104463134605326) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253525) (lf 1080958477629521964) (lf 1253525) (lf 1253525)) (node (lf 31339772813353) (lf 9150422829054728552500) (lf 31339772813353) (lf 31339772813353)) (node (lf 191321466445914) (lf 124804502618132) (lf 191321466445914) (lf 191321466445914)) (node (lf 8523800631) (lf 101165136543766) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375858209) (lf 1008908577555300359) (lf 6375858209) (lf 6375858209)) (node (lf 14161600707) (lf 1026943867054456886) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (node (lf 3326211) (lf 7010591500505180471332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 188423) (lf 3162439) (lf 127556637229126) (lf 188423)) (node (lf 12416589993) (lf 1135033558861054054) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929432590) (lf 1117019159478976590) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133264657432618) (lf 6051252709085342334988) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 79174434898054) (lf 3408249) (lf 79174434898054) (lf 79174434898054)) (node (lf 1450129) (lf 8043744281021662281772) (lf 1450129) (lf 1450129)) (node (lf 122609976631447) (lf 9372081028500401651824) (lf 122609976631447) (lf 122609976631447)) (node (lf 958547) (lf 7969714097152671875092) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 981883683739484212) (lf 3825410071) (lf 3825410071)) (node (lf 16711622825) (lf 8855419039062914973748) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451407) (lf 1022435872735952918) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 10067083286) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509830161) (lf 117656804573262) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990211) (lf 1135043453861691446) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029808136231) (lf 1044959919931719728) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162383) (lf 101166210285606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 1144050653720461432) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8855473100950141190230) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941613) (lf 9395994636) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9371954890327439704108) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987383320) (lf 124803965747212) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023603) (lf 999880487445430292) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 1144013269854748679) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 9150620987438333214772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139652943790294) (lf 1044959918455324698) (lf 139652943790294) (lf 139652943790294)) (node (lf 1007707) (lf 104463939911706) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 139647037456462) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 9298122885732774887482) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 15234465852) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244321) (lf 104465416306736) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 12751192124) (lf 548899)) (node (lf 8412526040113757855876) (lf 1135026961791287386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1022439175163199568) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3391845) (lf 2885787659) (lf 2885787659)) (node (lf 11879669927) (lf 963864884029079596) (lf 11879669927) (lf 11879669927)) (node (lf 16443449541) (lf 8855464099248444571744) (lf 16443449541) (lf 16443449541)) (node (lf 7584211023) (lf 87970459942926) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 1008900880973791237) (lf 14161240211) (lf 14161240211)) (node (lf 1098977826827436180) (lf 1035926877187260468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398278171) (lf 15234875406) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072821) (lf 7969714098252183502870) (lf 2072821) (lf 2072821))) (node (node (lf 10738679948) (lf 136348502523958) (lf 10738679948) (lf 10738679948)) (node (lf 12416589985) (lf 123151745400886) (lf 12416589985) (lf 12416589985)) (node (lf 123709958062288) (lf 137999715631140) (lf 123709958062288) (lf 123709958062288)) (node (lf 14093884496544902398014) (lf 104464342564896) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 122058542137406) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 129756332376204) (lf 1008926169741606990) (lf 129756332376204) (lf 129756332376204)) (node (lf 9150666052579047833768) (lf 16846143582) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1206988890263601156) (lf 3408241) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176328683662) (lf 9150422824656682041388) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 52232641372183) (lf 9150666049822886068324) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074417) (lf 118756785979406) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691192343) (lf 1135001672419213319) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 1008905279020580916) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034767) (lf 16845537300) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114800375) (lf 8191210135125922136086) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228079631) (lf 1035930177802911802) (lf 4228079631) (lf 4228079631)) (node (lf 11953940559313576148996) (lf 1144037459110920246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 1130525563401519142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 11006345252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1237127) (lf 3457359) (lf 1044949469739319376) (lf 1237127)) (node (lf 3959791659) (lf 1117024657037197317) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 1144046255204073550) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941707) (lf 7969732107153134878732) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 16174686381) (lf 9298122878036193493036) (lf 16174686381) (lf 16174686381)) (node (lf 135804116066455) (lf 1022399588180606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 90169885884436) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 1026919677798285319) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 8412724202890844700724) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376054863) (lf 1044959918186889238) (lf 6376054863) (lf 6376054863)) (node (lf 136905775325369) (lf 8191075029336124031002) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1319057) (lf 123154362794062) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 981886979388588090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 16845766704) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227925) (lf 108862791794726) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3342681) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 9372081014206750490710) (lf 5839151171) (lf 5839151171)) (node (lf 8389501029) (lf 7674512145478718750734) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 9298185928430976794668) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564384921) (lf 1022398488803180558) (lf 14564384921) (lf 14564384921)) (node (lf 1859795) (lf 108861583835156) (lf 1859795) (lf 1859795))) (node (node (lf 6107127819) (lf 8926117942) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860077) (lf 9298239976024551850036) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 1022413883174158368) (lf 53332690051105) (lf 53332690051105)) (node (lf 2056411) (lf 999883785980575770) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 1008923973335646294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 9150566947541339553850) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243913) (lf 1859644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195173) (lf 118759067680816) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 13959299132) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1026943869269082208) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663115) (lf 9372026955618059157562) (lf 1663115) (lf 1663115)) (node (lf 136904835915945) (lf 124809066020952) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 11879637135) (lf 1035922479140749356) (lf 11879637135) (lf 11879637135)) (node (lf 134154915823812) (lf 8855473106447699329120) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175194343) (lf 747675609643401230) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243006692703223812) (lf 1026915279751708677) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930775) (lf 1144013269854765108) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584825607806998102042) (lf 1022405086275698708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007221) (lf 8191093041535610290198) (lf 2007221) (lf 2007221))) (node (node (lf 2214813711) (lf 139646903238710) (lf 2214813711) (lf 2214813711)) (node (lf 12752126112) (lf 1008923970718318646) (lf 12752126112) (lf 12752126112)) (node (lf 1013431976446263456) (lf 124805576359972) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 114359947362336) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 303109) (lf 3309885) (lf 13154091076) (lf 303109)) (node (lf 7046897705) (lf 1117018059967332359) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 1135026961187029070) (lf 52232238784583) (lf 52232238784583)) (node (lf 893003) (lf 78074720927756) (lf 893003) (lf 893003))) (node (node (lf 11610988683) (lf 3359091) (lf 11610988683) (lf 11610988683)) (node (lf 1369121227708629008) (lf 981879282807193644) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038389123694614) (lf 9372081021903331885156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132506789224625) (lf 127552879132686) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 98964972421172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94300641405253634983526424) (lf 1144013269854961716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701911) (lf 1022407285433204758) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783959) (lf 891795195766030358) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375530511) (lf 1116994971229945914) (lf 6375530511) (lf 6375530511)) (node (lf 15369543875) (lf 1135032458745249846) (lf 15369543875) (lf 15369543875)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 118758262374436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3260753) (lf 999917870841036888) (lf 204807)) (node (lf 11611234467) (lf 1135039055815114757) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540187664) (lf 8855419057754612645974) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1958091) (lf 96766418878476) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 8855419034664868462636) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1022408384273760268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 10268893333) (lf 1080962875541815348) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 9298167918430513791028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202833862875) (lf 1022405086678351898) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933528) (lf 91269800181786) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 126452897726542) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1080966172667134010) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 124806918537272) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162391) (lf 11140825126) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3490139) (lf 1384581) (lf 1384581)) (node (lf 59927477723173) (lf 6862999537914772619308) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761491) (lf 9371954915616207143002) (lf 1761491) (lf 1761491)) (node (lf 16980517101) (lf 5903633721598635327502) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812111379) (lf 810742499852582956) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 9371981911925203976236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762043081) (lf 1022407284896333838) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 1044916484390486036) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 119855693643830) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9372080995515052818484) (lf 1564735) (lf 1564735)) (node (lf 53332555800657) (lf 1022431475360464928) (lf 53332555800657) (lf 53332555800657)) (node (lf 14020088513050675347548) (lf 8191093047033168429088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517145063587) (lf 1080981567239487574) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159881) (lf 8486511182484352008250) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 16845881406) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 855785088431390776) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 8560226100085774745656) (lf 90119)) (node (lf 125905692598437) (lf 1144031962022789206) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 8486529196882861523002) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 124807858061382) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 8412526040109193527340) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 9298194960918998990938) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 5903651735997144842254) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 837764097751072812) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 9372062976718496792620) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711885001) (lf 1022425976594284558) (lf 16711885001) (lf 16711885001)) (node (lf 8389566517) (lf 7010456384819777716246) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797013) (lf 125353251864630) (lf 10805797013) (lf 10805797013)) (node (lf 1564859) (lf 1026922976333217846) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 1044959918857977888) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105000128748) (lf 7969822190140798730272) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1597575) (lf 3211577) (lf 15570108476) (lf 1597575)) (node (lf 1035920284480454790) (lf 1117015861816655968) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624713357) (lf 1008923970718318670) (lf 13624713357) (lf 13624713357)) (node (lf 136904835899561) (lf 124809468690524) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3260777) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 837764093925867564) (lf 12819193999) (lf 12819193999)) (node (lf 134154915709076) (lf 9372026976508780085344) (lf 134154915709076) (lf 134154915709076)) (node (lf 2089199) (lf 999877188910546958) (lf 2089199) (lf 2089199))) (node (node (lf 1220755) (lf 1035922481355735084) (lf 1220755) (lf 1220755)) (node (lf 93696104703966975552176150) (lf 8412553066105004310580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126020317460381850) (lf 124804502355988) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121147447) (lf 96767089967126) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612439) (lf 963872583899070522) (lf 6375612439) (lf 6375612439)) (node (lf 5570601027) (lf 1080983764853276726) (lf 5570601027) (lf 5570601027)) (node (lf 1876195) (lf 1022413883576811558) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3227973) (lf 999907975236386886) (lf 1613957)) (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 1144037459110920270) (lf 52232104501263) (lf 52232104501263)) (node (lf 811083) (lf 6051207673089068548108) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3539315) (lf 1171471) (lf 1171471)) (node (lf 1450157) (lf 1116987273641574444) (lf 1450157) (lf 1450157)) (node (lf 122610110881943) (lf 9372081023002843512934) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367650955440) (lf 82473304375316) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 837768495797583924) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9298122882434240004148) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 1022421579084578838) (lf 52232909938767) (lf 52232909938767)) (node (lf 66527500640313) (lf 114359276273686) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10551960982613441822734) (lf 1144016568389681159) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1630279) (lf 1117024657037197366) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 124806381666352) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260685) (lf 8560081975002093977638) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335897) (lf 3490135) (lf 14898937948) (lf 335897)) (node (lf 1400971) (lf 1144046255808168048) (lf 1400971) (lf 1400971)) (node (lf 15101206673) (lf 9298167937122211463254) (lf 15101206673) (lf 15101206673)) (node (lf 2056363) (lf 108861046964236) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 8855446056262632734764) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1022425976460066828) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 1135006071204577332) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078634) (lf 9298185932829023305780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144037465621479638) (lf 1022431474957811738) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121530463204868280) (lf 999883785980313626) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013838499) (lf 136348502523982) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 8265105217603160948794) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 16845832248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490079) (lf 972874282441343024) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 12348784696) (lf 286731)) (node (lf 8412490009117514285188) (lf 1035947770123173978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 9371972912422530613306) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 16845946950) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 9371756731943835041836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564352197) (lf 9298276025712291807322) (lf 14564352197) (lf 14564352197)) (node (lf 1957999) (lf 7969714093854136991758) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 981883680853508148) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9150593986187843141784) (lf 1022439170734014478) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2040053) (lf 7010483406417541988374) (lf 2040053) (lf 2040053))) (node (node (lf 87971266199692) (lf 131950321729590) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308721) (lf 1135009369000722486) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179297) (lf 1022413883442593828) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089087) (lf 10737909792) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3359035) (lf 114361960628286) (lf 1335443)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 129756332376260) (lf 1117010363385823310) (lf 129756332376260) (lf 129756332376260)) (node (lf 9150666052579048063144) (lf 1044959923018727518) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 1071953479747289230) (lf 8412553061706957799468) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 52232775721031) (lf 8855473108646722584676) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510992432) (lf 107761669537806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147957909) (lf 1116987274648551468) (lf 12147957909) (lf 12147957909)) (node (lf 31339772813337) (lf 9297996781644673400884) (lf 31339772813337) (lf 31339772813337)) (node (lf 1567320846489067610) (lf 1022439171136667668) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 7986798679) (lf 999881586957058070) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 1008908580172857402) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 1080987063388209206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 101166076067876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3211591) (lf 8560262142076933308496) (lf 319495)) (node (lf 15637815465) (lf 1135033558995271782) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644899552838074382) (lf 1135033558256894030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 87970325725196) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 1974449) (lf 8265105209906579554348) (lf 1974449) (lf 1974449)) (node (lf 118211661586583) (lf 9372081032898448162936) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 8560009907512451268628) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1008905281503756340) (lf 5972893719) (lf 5972893719)) (node (lf 16711622809) (lf 9150566944242804670516) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 124804636835862) (lf 6376087631) (lf 6376087631)) (node (lf 113643491687329514818043960) (lf 122055857782806) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1297089471455625232) (lf 119855693643854) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151012419) (lf 1144050653250650166) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427854647335) (lf 11811971120) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244303) (lf 11140562982) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 1144050653250650119) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898621072) (lf 9150666042126304673878) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584194661) (lf 122055186694156) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 837768498751226002) (lf 8486529189186280128556) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272279) (lf 1022439170599796748) (lf 15101272279) (lf 15101272279)) (node (lf 2056419) (lf 9932603412) (lf 2056419) (lf 2056419))) (node (node (lf 14564139161) (lf 1144013270459334708) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9298194940028278063156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 15234973722) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 108861986488346) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 981902375437156438) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 8265123232001670463546) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 122052435230780) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277089) (lf 107763951239216) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 13153894460) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135026961925505114) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 9371981919621785370682) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 1044959922079203408) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033271307) (lf 3424613) (lf 5033271307) (lf 5033271307)) (node (lf 12819243179) (lf 981879282806997036) (lf 12819243179) (lf 12819243179)) (node (lf 14564237461) (lf 9150612004428334268512) (lf 14564237461) (lf 14564237461)) (node (lf 8523735143) (lf 738668410388643854) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 1008900883457245228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296204436) (lf 1080962874132054068) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 104576584825608357357961290) (lf 16845488142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549813) (lf 8191075027137100775446) (lf 16980549813) (lf 16980549813))) (node (node (lf 10335977612) (lf 138547391594550) (lf 10335977612) (lf 10335977612)) (node (lf 104465954111648) (lf 125351037091894) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976446263456) (lf 1022425978070679588) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 14093884496544365527102) (lf 107762877497376) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3506491) (lf 127556100358206) (lf 1089541)) (node (lf 7046766629) (lf 1080989263820882020) (lf 7046766629) (lf 7046766629)) (node (lf 129755929673868) (lf 1026940568519524430) (lf 129755929673868) (lf 129755929673868)) (node (lf 9150666052578913616040) (lf 15571116136) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1206988890464952324) (lf 3441009) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1450033) (lf 9297996777246626889772) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 9298240002412830916708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 999877188910809102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5838675991) (lf 1135001673158066220) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 1080962874132250676) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701915) (lf 1022401787874983958) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130791) (lf 104463671476246) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375563279) (lf 1035930177937129530) (lf 6375563279) (lf 6375563279)) (node (lf 1459221259681832964) (lf 1035953265466703926) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 107598678076771388835266596) (lf 1044959919260631078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 8191210142822503530532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3490127) (lf 13959397456) (lf 1368199)) (node (lf 3959775267) (lf 1117024657909678192) (lf 3959775267) (lf 3959775267)) (node (lf 53331750412305) (lf 1135043453861691470) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941675) (lf 90169349013516) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 16174686377) (lf 9371909854331165917228) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 1022401787203895308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 8560036929110215540756) (lf 811059) (lf 811059))) (node (node (lf 3825475609) (lf 1026919680147488820) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487963) (lf 8486511179185817124916) (lf 33539064487963) (lf 33539064487963)) (node (lf 8523604055) (lf 10067140630) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 87971265249306) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15100813457) (lf 125353251864654) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 1008908577555464250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 124806918275128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646727) (lf 3359067) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1144052852273938439) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 8855446081551400173658) (lf 5839151123) (lf 5839151123)) (node (lf 7315693613) (lf 666610816350584846) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 9060139013) (lf 14027202705) (lf 14027202705)) (node (lf 64325524332597) (lf 9371972904725949218860) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709622509769) (lf 1022399588314824718) (lf 123709622509769) (lf 123709622509769)) (node (lf 1859763) (lf 8560226080294565445652) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 9060335670) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810925) (lf 9372026952319524274228) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 124805307662368) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056379) (lf 10335518746) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1026938371710943318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 9298140900131284402234) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 2056252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 11811913776) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 999917870841004092) (lf 1597573)) (node (lf 10847144912192706764806) (lf 1026943869403299936) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698504387) (lf 9298276008120105762874) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803301) (lf 1022439175700070488) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 16040468647) (lf 1080958476085542956) (lf 16040468647) (lf 16040468647)) (node (lf 118761350267028) (lf 9150621011627589025888) (lf 118761350267028) (lf 118761350267028)) (node (lf 17114734831) (lf 91268994875406) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 1026915281966759980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 837768491972378676) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 1022407285298987028) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 4228128795) (lf 139647037456438) (lf 4228128795) (lf 4228128795)) (node (lf 104465954111648) (lf 1026938369496236086) (lf 104465954111648) (lf 104465954111648)) (node (lf 123709555343520) (lf 1022439172210409508) (lf 123709555343520) (lf 123709555343520)) (node (lf 1148555360443678910) (lf 118757993938976) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 565253) (lf 3350935) (lf 122058944790596) (lf 565253)) (node (lf 11342766245) (lf 1117018060974129252) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 1144034160575987790) (lf 44535523106831) (lf 44535523106831)) (node (lf 892971) (lf 6051198665889813790732) (lf 892971) (lf 892971))) (node (node (lf 11611021453) (lf 3391859) (lf 11611021453) (lf 11611021453)) (node (lf 1369155862660481064) (lf 1008900880974069804) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 122610110882003) (lf 9150666050922397696102) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587536) (lf 6493929535256949604372) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83573018345606) (lf 98965106638900) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511308765289750265880) (lf 8043744285419708792884) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338135) (lf 1022408384944848918) (lf 6510338135) (lf 6510338135)) (node (lf 16577781975) (lf 8191246163922941165590) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858199) (lf 1135009369605242938) (lf 6375858199) (lf 6375858199)) (node (lf 1646789) (lf 1144039658134208566) (lf 1646789) (lf 1646789)) (node (lf 128108474179749) (lf 124806381404208) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 11006607396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3342673) (lf 1044953867785830488) (lf 335879)) (node (lf 12550774955) (lf 1135039056419192944) (lf 12550774955) (lf 12550774955)) (node (lf 12396716473473078722576) (lf 9298140915524447191126) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958059) (lf 101164465455116) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 9298140892434703007788) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061472918) (lf 1022413881831981068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 7969786154746709934100) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 1116991672560844852) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 9371954894725486215220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 1022407285701640218) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933496) (lf 96767358402586) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2885984291) (lf 131950321729614) (lf 2885984291) (lf 2885984291)) (node (lf 963880284776317062) (lf 1116994970222968890) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266394310) (lf 1022439173552586808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211543) (lf 122056931524646) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646725) (lf 3539291) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 810742496161595436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1794259) (lf 8486529214475047567450) (lf 1794259) (lf 1794259)) (node (lf 1974509) (lf 7010438366023221690382) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 810742494416699399) (lf 5570207763) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 9150666019036560490540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043033) (lf 1022408384407977998) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389599349) (lf 9932865556) (lf 8389599349) (lf 8389599349))) (node (node (lf 14698111115) (lf 119855827861558) (lf 14698111115) (lf 14698111115)) (node (lf 4228341815) (lf 102259816349750) (lf 4228341815) (lf 4228341815)) (node (lf 53332555800609) (lf 1022435873407041568) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347516) (lf 90170691190816) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499043) (lf 1080981567373705302) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8855446063959214129210) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 15235317828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 12348522552) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 114361557975096) (lf 155655)) (node (lf 125906229469349) (lf 1144031962157006934) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 8855464078357723643962) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 1022439174492110918) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 792728653582860428) (lf 8855247897879028072492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 9150666044325327929434) (lf 14430134419) (lf 14430134419)) (node (lf 2072813) (lf 7010456380421731205134) (lf 2072813) (lf 2072813))) (node (node (lf 12013707411) (lf 94566926106668) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 9372080991117006307372) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 1022431474152505358) (lf 16711884953) (lf 16711884953)) (node (lf 7852564533) (lf 8191048005539336503318) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 126452763508790) (lf 10805797005) (lf 10805797005)) (node (lf 17114325179) (lf 1035930175722176566) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600452128) (lf 15235022880) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16980590836) (lf 8560118000500578123808) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 1204363) (lf 3227961) (lf 107764890763326) (lf 1204363)) (node (lf 1384489) (lf 1117015861950873696) (lf 1384489) (lf 1384489)) (node (lf 15906513093) (lf 1026938369496236110) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803273) (lf 127558583386204) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 7896044227642150830124) (lf 12819161231) (lf 12819161231)) (node (lf 1761367) (lf 9298276029010826690656) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 9529950222) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 1080958476085460997) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 8486340042399976734772) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 1022425976996937748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800679) (lf 7969822184643240591382) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228128783) (lf 981886982408585274) (lf 4228128783) (lf 4228128783)) (node (lf 13356277955) (lf 1135026961187029046) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 124805710315558) (lf 1892579) (lf 1892579)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3260741) (lf 13288308806) (lf 1105927)) (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 1135032458745249870) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 6124994649384040972300) (lf 811051) (lf 811051))) (node (node (lf 5301739535) (lf 3252619) (lf 5301739535) (lf 5301739535)) (node (lf 16174686381) (lf 1135001672419491884) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 9298276037806919712880) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085497268139327664) (lf 84672327663636) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 98965106835508) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280873) (lf 9371909858729212428340) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164312) (lf 118757322850326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1318945) (lf 1144016568994218042) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 1135039055815114806) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 1022439173015715888) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 96768163708966) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598041) (lf 3539287) (lf 15570108508) (lf 598041)) (node (lf 12550758563) (lf 1135043454465704056) (lf 12550758563) (lf 12550758563)) (node (lf 16174948497) (lf 9371954913417183887446) (lf 16174948497) (lf 16174948497)) (node (lf 1663147) (lf 114358605185036) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 9150593961442522431532) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 1022431474018287628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023651) (lf 101165002326036) (lf 2023651) (lf 2023651))) (node (node (lf 14563877013) (lf 1144013269854748677) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 9371972909123995729972) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139653010940122) (lf 124804905271322) (lf 139653010940122) (lf 139653010940122)) (node (lf 1024123) (lf 10335256602) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 138547391594574) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8486466146488078221370) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 124807320944700) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 999895880608219184) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 122058139484216) (lf 548875)) (node (lf 8412526037914533249156) (lf 1117012563281772634) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 8855473085556978401338) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 1022435876628267088) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 837764092583657516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352149) (lf 9372081016405773746266) (lf 14564352149) (lf 14564352149)) (node (lf 7584211047) (lf 720654011879129102) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 981879285692973100) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1008905279020384308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 1130525561790906382) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 7305631311597431685142) (lf 16712114357) (lf 16712114357))) (node (node (lf 87971266199692) (lf 131948911968263) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308705) (lf 1144016568389681206) (lf 12819308705) (lf 12819308705)) (node (lf 123710025113761) (lf 1022418281489170468) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902529118) (lf 7969849211738563002400) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3391803) (lf 118760007204926) (lf 1597587)) (node (lf 7046766631) (lf 1144037459715145824) (lf 7046766631) (lf 7046766631)) (node (lf 114362766885004) (lf 1135024762163740750) (lf 114362766885004) (lf 114362766885004)) (node (lf 8855486620552901755048) (lf 14898978910) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731369614) (lf 8486340038001930223660) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 52232775720983) (lf 9298194966416557129828) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510795824) (lf 108861181181966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1482901) (lf 1135001672419213317) (lf 1482901) (lf 1482901)) (node (lf 66524279136309) (lf 9371783757939645825076) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1044959918052671508) (lf 1826911) (lf 1826911)) (node (lf 7986798647) (lf 10066821142) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 1026922978548154426) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 1117015860944044086) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 124805710577702) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 855774093315112996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3342663) (lf 118761215164496) (lf 581639)) (node (lf 15637881001) (lf 1144040758115811430) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 1117024657037197390) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 7231862344203410636812) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 11879686313) (lf 8412679162496524402732) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 1022395190134030348) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 87970862596116) (lf 974931) (lf 974931))) (node (node (lf 2214797333) (lf 1008905281637974068) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 9298140896832749518900) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604059) (lf 1022439171270885398) (lf 8523604059) (lf 8523604059)) (node (lf 136905775456473) (lf 127553416003606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319065) (lf 119855827861582) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 1144052852273938486) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 15235153968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178773) (lf 104464745218086) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 33538124898341) (lf 1144050653854679160) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 8389533805) (lf 127552744914956) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8855464070661142249516) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1044959917515800588) (lf 14564384969) (lf 14564384969)) (node (lf 2056403) (lf 104463537258516) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 102263507337270) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9371981916323250487348) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051161) (lf 1022407286104293408) (lf 53332690051161) (lf 53332690051161)) (node (lf 2072827) (lf 114359544709146) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 981902375571374166) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 8486484160886587736122) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 138003608223804) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457315) (lf 108863462883376) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 999907975236206652) (lf 1138821)) (node (lf 56628540137507) (lf 1144034161046044762) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 15235416144) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812062219) (lf 3457381) (lf 1812062219) (lf 1812062219)) (node (lf 11879669903) (lf 1008900880973873196) (lf 11879669903) (lf 11879669903)) (node (lf 16443449493) (lf 9298185957018279116896) (lf 16443449493) (lf 16443449493)) (node (lf 7449927759) (lf 8191093037137563779086) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 1008900880973791239) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1116991671687888948) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1022399588717477908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007269) (lf 8560009908611962896406) (lf 2007269) (lf 2007269))) (node (node (lf 10738630796) (lf 138546787041287) (lf 10738630796) (lf 10738630796)) (node (lf 12752191664) (lf 131948912164918) (lf 12752191664) (lf 12752191664)) (node (lf 123709958062240) (lf 1022431475628900388) (lf 123709958062240) (lf 123709958062240)) (node (lf 115457101795695841518534718) (lf 7674737335355692335136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3522875) (lf 108864805060676) (lf 106501)) (node (lf 3825606697) (lf 1080989263955099748) (lf 3825606697) (lf 3825606697)) (node (lf 129756332327052) (lf 1080983764853276750) (lf 129756332327052) (lf 129756332327052)) (node (lf 909421) (lf 16846225512) (lf 909421) (lf 909421))) (node (node (lf 11610988683) (lf 3457393) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672361) (lf 9371783753541599313964) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 9372026978707803340900) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 9530212366) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691175955) (lf 1144008872278605868) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119897) (lf 1116991671688085556) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510338139) (lf 720658410395402262) (lf 6510338139) (lf 6510338139)) (node (lf 16712130775) (lf 107762206408726) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858203) (lf 1080966174076698682) (lf 6375858203) (lf 6375858203)) (node (lf 1614019) (lf 1080989262411497526) (lf 1614019) (lf 1614019)) (node (lf 130307766132933) (lf 15235072038) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227913) (lf 104464611000356) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1630343) (lf 3211601) (lf 122059750096976) (lf 1630343)) (node (lf 3959775243) (lf 1117024657037197319) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192777) (lf 1144052852273938510) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958115) (lf 91268860657676) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 16174686353) (lf 8265123224305089069100) (lf 16174686353) (lf 16174686353)) (node (lf 8191327264458147414166) (lf 1022405085738827788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 91269397528596) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 1035926879268028468) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 8855446060660679245876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604047) (lf 15234940950) (lf 8523604047) (lf 8523604047)) (node (lf 136905641107641) (lf 90170288537626) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843361) (lf 125353386082382) (lf 1843361) (lf 1843361)) (node (lf 118210990497987) (lf 1026922976333381690) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608413863) (lf 1022425979412856888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 114360350015526) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1187973) (lf 1187973)) (node (lf 59927477755949) (lf 1144052852877934716) (lf 59927477755949) (lf 59927477755949)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 8389500973) (lf 81373390077966) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 139647037456389) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 8855473077860397006892) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 1022401787338113038) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 114359142055956) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 117656670355510) (lf 12550627475) (lf 12550627475)) (node (lf 1423171021246464044) (lf 9298276004821570879540) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690018337) (lf 1022424878290599968) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072701) (lf 122056126218266) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 1026938371845161046) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5973352521) (lf 9371927876426256826426) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755017) (lf 1022431477373730878) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260709) (lf 122057602613296) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 14496235580) (lf 1138823)) (node (lf 11342766243) (lf 1035951068658057312) (lf 11342766243) (lf 11342766243)) (node (lf 14698504331) (lf 9372062984415078187066) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388489) (lf 1044959922616074328) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 12819243151) (lf 1116987273641377836) (lf 12819243151) (lf 12819243151)) (node (lf 134154915823764) (lf 9371981940512506298464) (lf 134154915823764) (lf 134154915823764)) (node (lf 1974511) (lf 96766553096206) (lf 1974511) (lf 1974511))) (node (node (lf 1243022085866012676) (lf 1026915279751708679) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638307581975) (lf 7896044232040197341236) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1022408384810631188) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523817079) (lf 747680005542428694) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612443) (lf 102263507501114) (lf 6375612443) (lf 6375612443)) (node (lf 12349472928) (lf 1080981565829988406) (lf 12349472928) (lf 12349472928)) (node (lf 827491) (lf 1044959919126413348) (lf 827491) (lf 827491)) (node (lf 1148555360443547838) (lf 10738171936) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1155205) (lf 3547567) (lf 127556503011396) (lf 1155205)) (node (lf 11879653543) (lf 1135032459349426276) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 1080987063388209230) (lf 52232238784527) (lf 52232238784527)) (node (lf 909411) (lf 6493920523659648335884) (lf 909411) (lf 909411))) (node (node (lf 1187981) (lf 3424627) (lf 1187981) (lf 1187981)) (node (lf 1369155862660448272) (lf 1026915279751987244) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 9298240003512342544486) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 7674521155976508391444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 837768490630152197) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 8265105214304626065460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701903) (lf 1022413882503069718) (lf 69825498701903) (lf 69825498701903)) (node (lf 2039929) (lf 8560181045397803286550) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844508694) (lf 1135009369739460666) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15369576645) (lf 1080990361923141686) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229124) (lf 1022425978875985968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 122056797306916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598023) (lf 3408215) (lf 14496268376) (lf 598023)) (node (lf 11611234443) (lf 1135039055815114759) (lf 11611234443) (lf 11611234443)) (node (lf 15101206729) (lf 9371927891819419615318) (lf 15101206729) (lf 15101206729)) (node (lf 1859787) (lf 972854491232043020) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 9371927868729675431980) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1022418279878557708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 792714904452071444) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 1116991671687872519) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 8486529193584326639668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612375) (lf 1022413882771505178) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531563521802424) (lf 8191183115727181119514) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87650737709102135901454371) (lf 131950455947342) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1035937878814244998) (lf 1135009369000886330) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394278) (lf 1130525564609478712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408159) (lf 127554489745446) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253521) (lf 3195229) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 7896017206044386557996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728707) (lf 8855464095949909688410) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 675618015605342222) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 810742499986800684) (lf 1812127763) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 9298239971626505338924) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101272265) (lf 1022413881966198798) (lf 15101272265) (lf 15101272265)) (node (lf 8121131109) (lf 122055723565076) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698373275) (lf 123154228576310) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 963872580610506806) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555735073) (lf 124805307924512) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675216444) (lf 8560036935707285307424) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692565667) (lf 1117010364392734806) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 9150593969139103825978) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 16845930564) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309863) (lf 104465953177656) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3260721) (lf 118759604551736) (lf 548871)) (node (lf 125906229502117) (lf 1008926172224684122) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 9150611983537613340730) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 1044959921408114758) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1646761) (lf 3408225) (lf 1646761) (lf 1646761)) (node (lf 1062946280693907620) (lf 9150395803058917769260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 9298239996915272777818) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 84671925010446) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 94567060324396) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 837768490630168628) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930377) (lf 1022435872199081998) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980582645) (lf 84672461881366) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094669) (lf 126452897726518) (lf 10403094669) (lf 10403094669)) (node (lf 2089151) (lf 1080966172666970166) (lf 2089151) (lf 2089151)) (node (lf 12986944728738332016672) (lf 16845635616) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980590828) (lf 101165807632416) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 1335435) (lf 3277113) (lf 8560181067388035842110) (lf 1335435)) (node (lf 2751782949) (lf 1135030260326170720) (lf 2751782949) (lf 2751782949)) (node (lf 14027366541) (lf 1035945568885194830) (lf 14027366541) (lf 14027366541)) (node (lf 136905372803241) (lf 1859676) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624369291) (lf 3359083) (lf 13624369291) (lf 13624369291)) (node (lf 855780697633505422) (lf 8043618180232095678508) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48934106587207) (lf 9372063005305799114848) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129454063665) (lf 8191210130727875624974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12147957909) (lf 1080958476085460999) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 8855274923874838855732) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1022431474555158548) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523800663) (lf 8560117995003019984918) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375612431) (lf 1008908577555300357) (lf 6375612431) (lf 6375612431)) (node (lf 13624729795) (lf 1144034160575987766) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1022425978204897318) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 96768029491236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3342661) (lf 122059079008326) (lf 122887)) (node (lf 15637749925) (lf 1080990363466727526) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 1080990361923141710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 82472767504396) (lf 614443) (lf 614443))) (node (node (lf 9961593089371192508422) (lf 3375481) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450153) (lf 1144008871808450604) (lf 1450153) (lf 1450153)) (node (lf 135804250415255) (lf 9372063014101892137072) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 7674566191972782178324) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 963869285364187188) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280857) (lf 8265123228703135580212) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376087639) (lf 1022431474689376278) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466164280) (lf 999881586957320214) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830169) (lf 117656670355534) (lf 6509830169) (lf 6509830169)) (node (lf 56630687899719) (lf 1144046255204073526) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1130525564072607792) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 8560118003799113007142) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598057) (lf 3178841) (lf 127558247841886) (lf 598057)) (node (lf 12550758539) (lf 1135043454599921784) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353737) (lf 9298185951520720978006) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224444023323630321834) (lf 118756651761676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 9298167914032467279916) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1022435872064864268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023635) (lf 855765297222090772) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 1144013270325116980) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998013082) (lf 8855473082258443518004) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139653010940118) (lf 1130525562596212762) (lf 139653010940118) (lf 139653010940118)) (node (lf 1040507) (lf 8191210137324945391642) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 138547525812302) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8855401027962940342330) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 124807857881148) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211553) (lf 11811651632) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 127555697705016) (lf 286739)) (node (lf 8412526040113556504708) (lf 1117012563415990362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 9150620990736868098106) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659625) (lf 124808529150032) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812045835) (lf 3375461) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693858444) (lf 94563234922540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14161584277) (lf 8486529217773582450784) (lf 14161584277) (lf 14161584277)) (node (lf 8523751535) (lf 8191075022739054264334) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 981879285827190828) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1026919677798301748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52233044189211) (lf 1044959917650018318) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549861) (lf 7674566193072293806102) (lf 16980549861) (lf 16980549861))) (node (node (lf 10738679956) (lf 131950455947318) (lf 10738679956) (lf 10738679956)) (node (lf 12819243169) (lf 117653516173366) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 124805576097828) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902529086) (lf 8191210140623480274976) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3440955) (lf 12751437886) (lf 1597603)) (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 1062963874826322060) (lf 1144031961552699470) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9150634525732254580904) (lf 15235530846) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1206973497100812292) (lf 3375473) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176731336846) (lf 8855274919476792344620) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 48934106488855) (lf 9371981942711529554020) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 114358739402766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 1135001673023848492) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 981883680853704756) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690034775) (lf 15234924564) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986667575) (lf 7969849206241004863510) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375563287) (lf 1026922978682372154) (lf 6375563287) (lf 6375563287)) (node (lf 1459205866317692932) (lf 1135030259721961526) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 107598678076773038304280644) (lf 1022439172344627238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 972867685371576356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171591) (lf 3440975) (lf 999913472794525776) (lf 1171591)) (node (lf 1400875) (lf 1144040758250029158) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1135039055815114830) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056429) (lf 7305649320498383061004) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 11879686289) (lf 8855401020266358947884) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 1022398488668962828) (lf 135804653068439) (lf 135804653068439)) (node (lf 974899) (lf 7010501419716539875348) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 9371927873127721943092) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1130525562327777302) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775456441) (lf 7010483408616565243930) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15100813465) (lf 123154228576334) (lf 15100813465) (lf 15100813465)) (node (lf 98530627489893313900199942) (lf 963872580610670650) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 11812167728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195157) (lf 8560181054193896308774) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3293529) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 1144052852273938437) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 9372026971011221946454) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 6493920524759159963662) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 9150611975841031946284) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 15234859020) (lf 16711885015) (lf 16711885015)) (node (lf 2056371) (lf 107762072190996) (lf 2056371) (lf 2056371))) (node (node (lf 6107127827) (lf 102263641554998) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 9150666023434607001652) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 1022408385615937568) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089211) (lf 118757591285786) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1008923973201428566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 8855419042361449857082) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 127558583386172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 114361021104176) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 13288128572) (lf 1204357)) (node (lf 10846928731713944436742) (lf 1144034161180262490) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1794251) (lf 9298239979323086733370) (lf 1794251) (lf 1794251)) (node (lf 136904835915977) (lf 16846028880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 12819243175) (lf 1026915279751790636) (lf 12819243175) (lf 12819243175)) (node (lf 16443285653) (lf 9371972933313251541088) (lf 16443285653) (lf 16443285653)) (node (lf 8523735119) (lf 90169483231246) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 1008900883591462956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 1135006070465806388) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357895706) (lf 1022401787740766228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 87970996813846) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813719) (lf 138547525812278) (lf 2214813719) (lf 2214813719)) (node (lf 12752191648) (lf 138546787237942) (lf 12752191648) (lf 12752191648)) (node (lf 123709957996704) (lf 1022435873675477028) (lf 123709957996704) (lf 123709957996704)) (node (lf 140204310257855) (lf 108862389141536) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 172037) (lf 3244349) (lf 999906875724759108) (lf 172037)) (node (lf 7046832169) (lf 1117018060839911524) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 1117012562409111630) (lf 44535523139599) (lf 44535523139599)) (node (lf 893027) (lf 5460875833932270125068) (lf 893027) (lf 893027))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 963864884029276204) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215052822) (lf 9372063007504822370404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 122055320911886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 1144008872412823596) (lf 5838921751) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 1135006070466002996) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690001999) (lf 1022405086409916438) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783975) (lf 7969885235038023893014) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228046863) (lf 1080966174210916410) (lf 4228046863) (lf 4228046863)) (node (lf 15369543875) (lf 1117018059967332406) (lf 15369543875) (lf 15369543875)) (node (lf 130307766132901) (lf 16845684774) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260681) (lf 114360215797796) (lf 3260681) (lf 3260681)))) (node (node (node (lf 139271) (lf 3244369) (lf 127557308317776) (lf 139271)) (node (lf 1417387) (lf 1117024658043895920) (lf 1417387) (lf 1417387)) (node (lf 12396644407632502259728) (lf 8265123247394833252438) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056431) (lf 7969786150348663422988) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8412697176895033917484) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1022407284762116108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395718072385586) (lf 7305703368091958116372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5973155865) (lf 1035926879402246196) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 9150593965840568942644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195735) (lf 16845553686) (lf 123710025195735) (lf 123710025195735)) (node (lf 136904835801273) (lf 8191102050933888303130) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 126452763508814) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1035930175722340410) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 1022431476971077688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 118758396592166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253509) (lf 3440987) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 810742494550982700) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 9298167939321234718810) (lf 6107586579) (lf 6107586579)) (node (lf 16175177957) (lf 5682272792713718054926) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 810742494416699397) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 9298194935630231552044) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509721) (lf 1022405085873045518) (lf 123709622509721) (lf 123709622509721)) (node (lf 9224480056518695862450) (lf 118757188632596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 117656804573238) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656064065580) (lf 9372062981116543303732) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 53332689952801) (lf 1022425977802244128) (lf 53332689952801) (lf 53332689952801)) (node (lf 68726792364093) (lf 127553684439066) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 95119098552483) (lf 1035945571099918422) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047094345) (lf 8412724206189379584058) (lf 7047094345) (lf 7047094345)) (node (lf 66527500754985) (lf 12751495230) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 127555160834096) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 753724) (lf 1204359)) (node (lf 15503532199) (lf 1080987064797626464) (lf 15503532199) (lf 15503532199)) (node (lf 14027415749) (lf 9372080998813587701818) (lf 14027415749) (lf 14027415749)) (node (lf 132506789388457) (lf 15235481688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 3506535) (lf 10403045515) (lf 10403045515)) (node (lf 16040583345) (lf 1135001672419295276) (lf 16040583345) (lf 16040583345)) (node (lf 1098997070428668052) (lf 9150666047623862812768) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114718439) (lf 8560117990604973473806) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243022086067363844) (lf 1026915282100977708) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93696104730989123407855654) (lf 8043618184630142189620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 1022413882368851988) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121147495) (lf 7674593214670058078230) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780943) (lf 102263641718842) (lf 2214780943) (lf 2214780943)) (node (lf 1597507) (lf 1008926169741606966) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 15235055652) (lf 843875) (lf 843875)) (node (lf 1148555359906676926) (lf 122056528871456) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1220741) (lf 3178821) (lf 114362497499206) (lf 1220741)) (node (lf 12416524455) (lf 1135032459483644004) (lf 12416524455) (lf 12416524455)) (node (lf 52232104534087) (lf 1117015860944044110) (lf 52232104534087) (lf 52232104534087)) (node (lf 909387) (lf 7674512144379207122956) (lf 909387) (lf 909387))) (node (node (lf 11611021453) (lf 3473779) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 1035922479140945964) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881991) (lf 9372026979807314968678) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 8191029990041315360788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657945956486) (lf 837768495663366196) (lf 117657945956486) (lf 117657945956486)) (node (lf 12416622761) (lf 8855401024664405458996) (lf 12416622761) (lf 12416622761)) (node (lf 6510338127) (lf 1022418280549646358) (lf 6510338127) (lf 6510338127)) (node (lf 66528440295481) (lf 108861718052886) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613844508686) (lf 1144016568389681157) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 15369576645) (lf 1135033558256894006) (lf 15369576645) (lf 15369576645)) (node (lf 9003074085041039229092) (lf 1022431476434206768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 127554355527716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335889) (lf 3424599) (lf 122060286967896) (lf 335889)) (node (lf 1400995) (lf 1135039056553410672) (lf 1400995) (lf 1400995)) (node (lf 16174948553) (lf 8855446079352376918102) (lf 16174948553) (lf 16174948553)) (node (lf 1859755) (lf 9395732492) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 8412724198492798189612) (lf 3959840803) (lf 3959840803)) (node (lf 1777753) (lf 124803965485068) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 1116991672695062580) (lf 14563877015) (lf 14563877015)) (node (lf 105015911276715) (lf 8855464075059188760628) (lf 105015911276715) (lf 105015911276715)) (node (lf 1144037465621479638) (lf 124804905009178) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9187586568371679461560) (lf 8560117997202043240474) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11208532131) (lf 136348368306254) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1144016568389845050) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 1044959920468590648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440927) (lf 8560118009296671146032) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1384593) (lf 3277149) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 8043591158634331406380) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 9298185953719744233562) (lf 1728659) (lf 1728659)) (node (lf 16980484325) (lf 8191029986742780477454) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570224147) (lf 94567060127788) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025196665124454420) (lf 9372026947921477763116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950553) (lf 1022418280012775438) (lf 16711950553) (lf 16711950553)) (node (lf 8121131061) (lf 127553281785876) (lf 8121131061) (lf 8121131061))) (node (node (lf 120409073868939) (lf 123151745204231) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341883) (lf 981886979388424246) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 1022439171941974048) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050138345532) (lf 91270202834976) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229436579) (lf 1135024762768031830) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 9298167921729048674362) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022431477910601798) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375405) (lf 107764488110136) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c6393854f0f19446e88d878ca25f1c043bd48b191b2236c458512da0fe22ba873c68921cd44ae34791298ece1e3a893c2610559449688688e4a247104c59a5121919a226a88fc65b0cae0d8a454c8a90c9144761e685d090c3227445b8860a2371ca458a511981820a3288bc2dd06a944560af813a8f1b1d9c3c651138cb6192c85151118aaa2cd2887c873221b239c46b510b8d42088a884c6a12199441e19d8069220b209c881c8ad0f6d44061d283dc8627010411d81df04190c2618486e1062543fe3e790fd91aa1f9a87dc4810a3d041e08381050ded43e61708362a1ef098c33344bb8976130437b50f5807e058c04450f383be082a878c719061943b602a90eca1df0dc485250ed874e0f6a875c62b07c243a61fd83fd0855439e3b9825b0ccd437602990dca1cb014c11f80888003002c000823103dd438e28d8666a1c3095c34490df882e199a86ec223005e0f7a86dc3fd08d5436602a84010111435e7d086a71f3143561c58f80a1a716943b787370ded43460c48310a19f0e341c88fe88fe323543f850cb80a6432a866c23b00a6077c11150cb84460064044484991a62122864c76f0e624312416c45d01111f761ae81c3105a236c3ee50c78eca20ac41987af0f5a235c43c85150a2e1b2431c8780a18b1a8c1c3879a8cff1db433f870f0f05430e1a4834b011143063b3872907021e5285fc40b011142f645e88cd105d42ee473882aa1731d9c16e872906ba42b43c750b78f5623a2834d0690a49421e2ce87050ce6421a85ac65306c542ce1708310a163168c2de50a988f6429e3b890a6a11f04b40c7507d8ece1a5c209878d0d9a144a83ac343061941ce2028758a0e305cc1ae435fa0fe22121a9c353197632fc1af8a45197932ae09b81bc948b1c1c84f435f8a821d9c1af8c0d06fe41c43d788d720e623a43d5882d148a1b2c37c87030e022d9c6559075214a0d540b68251025a064c0608af4a0eb04b41b88af5040e0d0c1894a45948e291483a877d0ef20dc41b786690ce22bd45b38cab01820d0c38685a3040e0a3418583130b86096412e8105076e00c283aca47148a149c640841721621c2c1b8836f15ea2d9c34480c1068604b4219819506260eec0e881cd04020222838c37f0ece41c21afc5410ece423c1af88d70f5e41c6472907086bf41d43b3835f20f9426e10385a30782170a83ec76720fa42a40b6909b0d8e1b243c888e902fa1eac64088750a2941f63b983690cca096c57a907d0a4e42cc640509b8ece05b485487790c6a18e43c988e902fa1eac64088750a2d0d7e170836106be2d9c381909315ea426c3bc866901820a2c1c78190a1371dcc2938c81082e41b2849c7030cea424a83ac26120e9424e1b9877aa0eb1dcc3b3836706c60b8483a8b6711d21c0c3d588752152424c84d8c80a153149c85450b388f6148a858c77b0cd219c433a8cab15ea03041e08417086542be3b390aea14b1d9c85287af11ae426441687ab11d242be3c887930d8e18d43bd509986ae1b2c84c50ad91d242ae46d882ca14b1d9c41588e506ae1b3c3c850738ece41c6838879286a741cc65e83530dfa32ac33f86f90f110d4e65f8353211f0e045de435386a630348398cbd0eda42945b382e10e2642ac329836306d2423c85450aba0e632f43c4c76d0f11429665f85410e3a1d9c3c888e50f5e231c8398cbd214a1d241968bbca15305f464050a591ca1ebc447876d09be1384634871108f21e2424c86690cfe1a1c1d68cab15ea422e2ce908783da16ca1a9ccbf0a821c743b3837f0f2223a43d5882d20e632f43b68353210e05b41ac835704a20b6c57a8b670d0e422a843ccbf0a821c743b3837f0f2223a43d5882d20e632f4843835705ba2ef2843c76d02e63204854908686a732fc2a0871d0ece0dfc3c888e90f5622ec8398cbd0eda42940b6835302e6320485487890ca219fc2918cab08da167436b50a98eda1b7c853c4170a45429665f85410e3a1d9c1bf879111d21eac4169073197a42845b382db06da0d7457a824f0d0e0b0c851c0c105154286389909f8eda421a839ccbf0e3a15043b386fb20e6149c6408771082e11ec291816d02fa30341bf879111ca23a43d787ab110a235c416909906e20dbc57a8b670d12030438c812d086212740ca844d09be07142c3509986b218ec3bd5073997e1c742a087672132235c3d788e520e542763b98362a1331bec65f873d0ece1de43be86690ce219d46558af50b464264606836f16ce030438b8207051e16fc2e182cd080e18c284cc7732132096c640841702fa41b284dc77302fa0d9a84bc767212d426637d8cbf0e3a15043b3908f0a4e424c84bc87310ea1ebc3d588d711d21de431a878ca1271dcc3b3909311ca1ebc46b87790c7219d428b8af502da096c1b350938ece41d2847d093211d42563b68786a127149c848ccbd211b1db4846508f997e150438e876706f21e4447487ab10ea20b41c18c0d02e6145c28a86470daa0d72846c68520ed422e3898788a1131dcc37090878d0a1e22842c64911d222a646d88a8a1070b741ad508185ce088a83fc8e711c941f633a87790df21c0c37d8b67197641ee1a19079825a0c3283bc7110f1141d65de872920e71e34838c697188d41be3d688eea0db148c37a8368a0d7148c834c487091200c2315c3a707c518a631480870c55) (ReplayFast.packedGroup 6 0x318a3dfd0fd0f7d343668684dd1c6934363b8876f0aca34346a781ab1acd47a628491e788d202228f2c04f23c7014c1554d918dc61b6c3ae8df906f236448f1808902d20e6a8f1c37901e20e6a6c8c76f0ee629d44de837d132d258e6d0865705961b0431389530b56475c33183430696258c6c890c3004208341434d918cae1b0433180ed0515258e2d5821123c61dcc4de893312c60db40f68d90a3bf0b6c16e8b169033233440c51db8e0a476646688bd917a1b5a406c8db10194756462886a8f93234c3e44e358ee21dbc71a8c8d18aa150c63848618e5612cc43085cca38723543df4e359c6a15148e14e3598b6153c61c4dfd82d203bc0444da192a6475c37586e30cae1b6c35e86bb0eb6476412480f31bfa368404490e500aa17748ed8a4a9bfb47546d0c041008638d46d085ad1bf947761b8836f11f1475607986db0dc61d6c12491d90ede1bac32b87730112439401080550bba0d0c168838b23aa476c4d98a4f12ae261c49181ed06de0df47d651db9c6a36dc2e38e0a92a7475c37586e30cae1b6c8ed89530c361af435d85bd0eb616fc12480f30086022401091d584920d0c168820892a7475c32b91d512a6092431386bca3af1b8c32b86db0c4a1aec204875892a747548ed91d723be1dcc6f982d512a5475e8ea91db0cc6195c3b986c123ca37cc4a980ed05160d0c8ee91d7164547761b791dc92a70d0c4a990c3135a0dbc4a74953935e0dbc4a951e5947a28fc8f1c465011147860788088a3ab476c37186db0eb6189c31291d4a3bf28f451f91c0a3ab378c6f991d523c20db41b782f115e2477c69851d58cae1dcc4d789ad23aa478c04451e18dde198c32b86db23ba0c3401f91e1147e02248e091e38d8203c41ce51e186e200fc8ef891f011247040e8839ca3bf198c168839d03120a2a8eec95316c6253c1b8808923822a0c05d828aa3b71bbc37187730db6476430d8df306961d746f1816902ca0c3469882f116c62c8c1ce837105a22a0a8ecc6e30db61d640b5875aa3af0dcc5554a199432286c04451d5935e26b48e051d3913a20423dbc7b7023222b43e951d189d2440e034910310d9472e8e587b4a39f0fd40aa857f09d2116c8e6c86b2397231442b47f3918a1fca8e4ca41148602228e3c0e7011147160b58088a387152461651c185aa0b4c04451bf84a20dc41ac51bd8d3a0ab28d9c14902ae12d2251c3592366146224dc49b0dbe128a8ddd1350a46199c244848704ba46e612c8030a36f0ea41d28498a36b0ba41739140a2a31dbc3519150a36720d441e887aa3631dbc39b869f0f35448e3b5837d22bd42d63979122a0ef1dc483b4787a16a2ca43c38b770ca6193c3258385230346043cd512f90ee12e442fc8cd10bd42d689790b4a35f11ec28e51ad911a214a8d5d03b0b5a3ef28d4c16b0492469e0798088a33b20f441a512fa25e46728d2c2c30551468e16182ac913b22dc44e512f8ed619a41b891a311ce235c89751a386e220ac8d151178ed60df488b51a384a22c548d0c76b05ba0dec1aa478f91ca20ac3b3878f0d9e0d528cfc37f06a946763448a86a33742ec46b519988de14bc28951978ed605cc29a8516a2770f34704511d91b6221a59ac17d06cd256e3b983890d46199c28d841d083644ec1b547ab8b3e44723c3cb350d2e256c43a87ab11d21e1a4adc95b06cd44fe39286930f1944ee173913aa26b19743788522a24704dc1925111879a1732844c88b2269256e0b6908916ea09843b391110ee6257c4ad817502fa05e45a591230a2e1464293846d08de2d5c5a084eb227e465637082e7093245161da8030a1131dcc1309089227d446e07280c88f0719e43c150b58d0a2dd2836c59b09d615a2835c40701111e1e888911a86d31dcc835836920da0b9c17491448f0b1dcc3c287870dc242d28c9d10300d141ae3b9866504ca099c83551918fd220964628824a31f091c318518d90de20a64418828a31711bc25a518983aa461e2758594a30b07542ca51838cf61aea8c0c6e906c545fe347878ca2fb1a7436048ab915619228bdc69b0f3145e609b8f4aa2ef1ce43cc5175879a411a8a1c7730dea0b9c17491430a4945ce3b9817d0a42147c33286f506d545c63d588d8a2df03040ea81908f5f1ebc46b877a86cf1dcc130838306cd45b61308666a2d70f042155169877612628abd15710bd459e37086f50939428e34490a2a2cb137c24e516384b6428a439c8e710e544d63b485170a2a18fc89a47938ece1e4a8b0c6970f25457e394879091171d9447288e90f5e1eac46b887522bd1eb63d6888aa20b01a4882833ca2bf145c28a86390d921de28aec1090281456e3b98366a2b311f423f8030a22344445a0855116694446296877322b22d2c24091110cb205f42925111a2222ddc39c852d09b71dcc26d51598a962cd226dc3850f41135626d86e709a9455e46688eaa2ab44948a9c7670e4a1a4c3c745d18b3e17428a8c3890f35453e3d788a70c9121e63d68878a29b1dcc1b451398ee644e28a5c5490ece45243bc88d70f5e21cc472907ca293152420986970ece1b1c364878d216e144a8a3c8db10e9451620e9143883600c28a0c419082a00c289fc38306c542de85b8874a27b1a2488c513b85d200c289cc17506d144de89088eaa26b1b343c651338b4e16a4018512f8d0a1a045ba912f16c1)) (q (ReplayFast.packedGroup 6 0x1dc428e45238ee2148a8d7c771235d0eae2d383aa8bc716942f1413d80a204f20a0c051028104fe028813e8193013c064413b80a204ea2dfc5a30b7d17062d185c08bc316942f045df8b4a177a2eec5a50bb9176e2d285da84130104104421180820842106c0410419083e020820e86cb1dcc1b250938eca424a2e1c5a30b8529260278a48927f1d9449f443f808210fa44dc677113544d633e91f4a23b1dc489a5083870a2e1a729c27304de394a839c3cd20911e8e3d180128147028c333411780d2045c3e787b29eb33d647bf81991d3541be7ee86a71fa93fde2708f449c2f3fdc7f887431fc1310632f826704ca1bdc241c483090a00c2616cf8b203215fc80e40a98cbe197405491328b9f1a4c2e748538ece1a5c223879520de214a524c0e7130927061d383dc933b1b743728758930b028c064496d8aaa154c61649558e12186c3ac49538ce607b413d493f8ed21d9c64648a7914e015426a49398e1614143ae4921924214f429c8c2c924331042a78c628b7b1c2483985bc8fff20ac3ff49018e6a1c2c277875c91cb13bc26a48a78e6a135426b83a907b9225623c849e905714f42998c388fff31042a48c768ec71c2c4a947618ec21b643b147af8b361dee2838e168caf1c2c23d86f6887f01c4010820c86c71c2c281875880d7195c03c804100d600fc5248d0d0c220d8c21f91ef23b910fe01f804123de10fa324c7650f5d10fe32b807900d63434308836321922924021889b0ef619d421f89ad129e260c5178a4104a21c0c1be911c887f01d403c80771a1a184403d90cb00d60b2c34e83630bca43244aa82a9049e199421f86490ffe24e41be89008fff1c042ce86750eca07b416d89210b621ffc1be889311ce2614466882b11721c9446e835b0dae1e040b6851108da148c4bc46498e02167433a87651332259c52682d90e5a07b42d887ff1126239c466882b1172237484186d70f0205b4288846d0a46285221fc7010b3a19d434e8765127e26c44e0896d03da1c9434982d90b621ffc4ce889511ce22dc44b88a711ca20443da85cf0c920be421f83170f29255638086751a1a18442f2869d21921d941bc89550e02167433a893f136227044b681ed0d2616c44ce888f0aaa239c47290c0a2ab41fc44749018cea1d94380890112ab0944490896712aa4476349878e924309440f682db23961ffa480c041223a24fa3bdc65700f201ac686861106c647d452480431136248448d867111f21c0c864893512021d943bd837f22a90d8e165869d04c20e0c154908106c544760f68fb491b3447446c52158cb210ca8eec03d008247cc8ee893f06e624023c7c7650f1d441e0a79106a40f00fc0219206a4271674447880b0b620be42f283270eb548463808671241f1d943bd51fd8b4a47f2906c73123ad1ffe2ce888f0ffe16c413d85e505661af2905c811100322dc40052099f623bac17a8ffaa40f13fc24d5205807a010c2308434a40700fc0208d231b1e0bd46e95201864e0c223bec7650ef947f6308873321f947c6308910d8d321af23c7c77b221a1e3a428c8b710a1467e2a2878c8f5f1ebc4154a499a1a184452485e50086226c51e803f00821a748fa892f05964324538920123e21a4c39287670ce6167438285b1111e239c415889723fa173c10982a9049e09844dd82db06da467a900c03f008207b48f851ff8cca10ca8fec383132626ec128836d222d47ee01f804123dd47e617c91f7912a22dc40851f5807a01048f9c2c504ae0a228f8c96123df0d0c18451ed8cb61b0245ec8cd08da22f285ed0bd0dad47ae0f68d8ea3d3089c6d94db19b6201a28f1c0691b6202ca8ebc69b0f35472e473882b06a943f634c85dc9c1728446d0c47b0941343634e82cb0d79226e2d18d0c909f226c466884e9a1b1c2430d85bc8caf195c01e80430cc319842194963916e22524a9c4ff093d1ed634985cc8dc723143da80688db7472c034466382ba022232bc9531b42258c3318e0b0cae1b048eb87710ede1b8c36d82d52382430c3ae84fb0a1234323ecc8d30fb1385e28480889c1719c430885e50b3a013c02a90fd0eae478c70591e89177236c45d86d69c17385c705843b1a2547a6376805100aa1b8c26c89c91c4212bc70551e380a2355a87ec0510ee21dbc37186db0eba43f46ab91e30636378a8f1c0531b6d43f626f899b12f6261c4b986930a9243f427a897708de0f3443050fd9336260471ac5272295198e6d091d708ca198a6c8c36f06e223f24abc9b306de255a331c6e30db6198c3ae86b91b22430a3dbc7b700d138c643487cf91aa1f3a6eec36f1551371e545836f156936c68e187b290d721ac4628d818fd2072a331c4650d72189c33186571b0247948f44d819b02364632b804f0cc6478a6c0c7710ede022427d8d0d8abe38c43b78d0d1a9f353c29785310a6630ba6a7cd4f1886150c6324d4f8a8a15246114d0d8ee21dbc6868c7918af30c42a78c569a1b1dc43b78c2118bb317429b8c3a984314e429e8c2092c73684308862723ae195c16586c112c61b8c36d875d0cae198c3b7877123ca47a46c886ed0ee6353c1558223005e009c01583dd0302159488a8d0c9a9f1b8c36d875d23d21dc43b786a50e7a039c1528089028613ec0b4815f0ac638d46ee8dc71a9e36046d8823501b60c6c15e833b104a20126b3cc770a8a) (q (ReplayFast.packedGroup 6 0x43242b345f5975648cc15d814301062ef44c4898d094a0e6c5e1863120ee40348339111047217d40b4816502be3e7c77e8f4b039203dc902c1390fb21ea283bcbbd0576020c1cd8bc30c6248dc5d59233178e44fc475889311da258c03e846b0aca12042789205178a1c4433f925920ed481638f86fb247a41943a2857920ad473e47491710df6149c3bc86690ce248121cdc735010613ec3b091cf0eb90aee15d839b178e48e45ce855322e948e691c82bb07362f1c480921724be48c2931c48124a549868468bc4a4bf0f0423c84eb0e2a12621cdd249173a43548ba42bba4722ef42cf852d0576155c2ac8b9d178e2e54349913f11da227446585e524ae48f45e142bb87360aec2b4519597862ef45da86290dfa17a48ca516b8d0245aa15dcbbd07362f1c91c890117862e54252852d227e23a48b888eb112623b444e87250ad6263c4c4898d1316492c8468bc50df613ac91e87b50b9e1d1c3a283c50456055c272886f10da20a43fe880923260cdc10b80cb2126076404482bb1f4e091c70b439ba4722ef44c7898b0ab62e541f0813f173a0f341cd8f3ea4bb027c88d439b870e492c814839b036e06b40eb8f6b9d5a3dac92dc09f0191496624c8669176a0eb437e85e90b5d495e27f8760a4970b241638088a4732eac9199239249648b491884790cfe2f1492892559746494e20b851ca49748e49258baaa4a348cc927c52720c549361e187b4a49748cc4809174a4931a8c8bb5175972a2ef45ce83e122e9491e1c3879f8d461e7a922cbc3177a2ed431485e920c146fe12b8261237e2a6a921c17d170d49061858b12a4732ef45ca869524722f1c2b28567120249045e2868520ed49065e18bab246644fc475889311da22744b184810e4a1bec91e923f0db2130424c83ad07822ed433885aea47f1204854923d0b9a1d141e184df2426136291ec5e50bd22ed48fac68123e948ee5228bc4a4732e545d58bbd246e2e741f083cd21922f0c28584e1208148de39c90c4a46b152c2a8855517462e745e391770cb24772919c53f172948c65e18bbd176a18a42f49066a45f443c3bc522d97562f0c5ce850b09c2417a915c1990b0948a625f850aa44f1eb42c052258cb22e542a591dd1745488e33f8bc4a4433a440d08e80a43f090c108521d849618b290dc4130a25486616782cd0111485e2aa8b94a427042409d50e7a1ce2a6a906c6290e1e1e22902cbb523eb1c548f9c3c121610afe3d98809057d47be1e087150b85121626a84d3090a04ea8f1c55723bb120428e51cf8e1218b28dfc371170d46ee2708744a333067c7cb51958e5617343a284af1e9946061258630a2bf217c2595111a01a1d0c82f50eb874a0f7a86ac551172942e64548898a13317a43a2507d8f461ea2838c705242541a6174919492b700d48f148e78ee246ea46dc26112b5128e3b584a28fbb1dac3ee48618b3e218246ac77120d1234e3b290988b7b168c2de48cd81ba473a465c72b222123163b791809187015487548c18a9241f245fc76b20e122e61be90b88b9f167c2e746578ee2195a3dac59f0f6922de33e91f2916b1dac8df48ad8ed24662451c76722bd225e1c690d48b5f16742d745cd8b3e17320f8c03903e107ce01c81f283df00e40f743af80760eba1d8c03b076102c601a80b0815b00d405640af806a02ba059c035016504e60248138823700dc08d40c7808e031a10cc04b0431085e0258216823f00dc08f43b380760eca0fac03903e9086e025821a823b00dc08e4119806e04621e8c04d07a10f4e02683d2879f01341e747918ece1e42448c8db11211ee647387b8911b239c44b481591ce2052422c8ad10891fee45687fa8feb22b43fa47c3915a1f0a42cc8ad1145201e4568806908722b442c483d918a210a3e8c8c50fa1207e41e881e902720f440947e5907a1f92431c88d10c51f8e44687e2915722dc45541dd916e0772452c8b71169224e46688ca901f23344074881919a224a41dc83b1101211e41d884690e320ec438485b9076216a426c83b1099220e44188a49073220c41c4809910620223fec8830ff91fde44187f68f4b23543d2487d91aa21f2420c8d510811e8e46987a28ff3234c3fc46d791861b5a3f6c8c10dad1eee45f86d68f7322e436b41dd8fda0772034c7bb00d11ece3dc80688f631ecc03447a98f6201a2009c7a900251e9e3d380128f4b1e940094835906a20f4478879486b315341bf817306ae1b543b383590c8e1b3c320879510eb23a446d88750a3145863b3916086ab1dac1aa435d8ed60d721abc76b06ad0d6e3b5835a8ef31d943bc47818eca1e023bfc7650efd1e563b387948a2f1da428b45198ed21462289c7690a2514563b485148b6316742d845b38b3a16ca4e0c055138126160278984a22b014488a51d78ede48328e5c76f23ad446e027911aa1fb169487e51638d12458a3c1c67b24091db63b68782a2f71dbc8bd51778ede45da885c0532215440602a9100a2bb01448ae51318d2e44c287dc77121f543e63b990f8a1e708ec87950c58ede4312111c05304450f7e02a83de87c701541f143dd80aa0f721edc05507b50f8602a83e08c570154315479d8ede1e723cdc76f0f351e7e3b7879e8f331dbc3cc47a18ede1e82105c0410415420602990808a431dc4290451f8ee2147a1b5c77306d514963b885248a3b) (ReplayFast.packedGroup 6 0x43242b4498da13e2f124c4c51902e6420a283c1d30b3513ce28386170eb10f5e1de8b95174614b4099855b0e762f1c34b898917861c743c688ed11d2497c5da86fd131a1b7c8468bc5177a02141eb84f30776136415f849a977b45c44c7898b0ce2483c38c8b1321260dbc54d8b8722c603040ea9219025206524c6d25f176a49842ce89630d2e104c3b486711156093c23c84eb093212741d6812d0b662c4c0f581ed227a2a6a4c4c3bd02661cec27a870b0eb2185c1de84f5172a04cc39d87590eba17943058989131e262c0ea90c305920e624c4cbb50ab62f1c296837922c2498447689630ce21c042d783ad0b3311e424c4591832e3cca207cf991f2e10ec74843bd8aca04cc1cfc3872361050e470877882671664099840f028602145ca83bd0aa215545ce8bc7090213cc8bb87390cb20e7a1decb950266103c0a18bbd0b222e741e6904707fe0ef22c8c5990266103c0a18085090213cc91d92310a3a1644328840307fa102c85886d9090916665ca8ba3177a152c2cc8bc3131248f45ce49899746152c20785992462497c09945999746152c099840f02862ef4283923b173a0f341de904687c7451c28943bd87fa07542cc4133975648cc207814302660f8c5d192310d020ef420b851d08561b7c205922c87c704cc5e18b95175648cc2078143177a48c434083e3227e2f1c9248b9d079a138482383ff20bd0f8e9199231178649448e7920d178904ce5ca8bab2466103c0a18bbd02662e8c20b8989173a0f3482383e3075214724c4c0850e6a13e4240839f89ae484c2924133977a2e5434a8bab2466103c0a183e5010a167c4c4898d24762e7409f872b079a3d2c41a90470266232c2e883fd07c60fec1169055073e40ec229923f875e211c03451958dfa16ba207d2610286021491f840f173a04fc9268b95178614b45de869509fa48f45d1855908f62f1c89f88ed11d6227444991950e2a0efc24c523d879a1a54395859f247a20d4465524da47e050c922c50722eb117491a440fa47e14b40a18bbd1316156c2798bc70e4a44fc476889d08ba497c5da917507762f0c31485e9249a103a91fd24517862eac91f8b9d09c21bec5de871f0b3e2e5434a923d24e3232c3a2926d911a231a91fc14309da49145e186fb177a1c7c2968085172a1a5491b8bc70aca44fc47688eb113a224c91f86d922d149ae2f28744a2d311ec8b452659f363e5c2578f16a48b48ec0a185670ac21cc4385850308f60d8c2038498a477050c4c590d48b7b18842de50d58e6a13e4043808501021c2c23c836321b2101c86a523583aa166a916c681077a42c2912c8bb11d145d639a8507010e0214040847906c6436420384d9057e1d8a86ac49f09b20afe080813a8287050c15f9217178d0afe0a182bf21a93dae8b888c8857f050c15f922522ed050e0a18f6b057e48c492f917482870afc916814322e948b60a190d5a1aa2e720a1cf6b057e050c27a88a6a44704248d6c15d0275229e39a88a702ba04ec242802d07b93dae15f8143175648cc7b58bc324462f1c9248b9d245a13840b5905e9ed72eac91982bf22ea2eac91982bf02862ef49248bc7227e48d44748ba322e249b215fc143248a0afc5de832717863dac5ce926b24c93dae38f852d0ab62f1c89f88eb112649cc92f8bb4857f49142968143177a167c7b58b9d0e5646b45e38693227e23b44748851113a45c45ca83e1079a232c2e8822d2476263c4c4898d13160d0c1a590c303ae2c4c09f80cb1f2e424c79f81471536067c90c84491fda0fdc15f41d783ae430a8d6c52d0ab22e8c8d68b949ed71cd427a925f1ed649a6126862ca48b14b40a19245178e49c4911cbbd227e23ac4498725064e2f0c9398bb524461bec93451cfa39e488a939c6fd0bd21d1a938c52d177a44fc4749171175648d49368ba2a4df096c8a6526da47647ce1a18b131316263c86190930e062a6c20b80bf0d1247cc219920f0782499e3388bb4a46b2ef489f923b11d245c42939234a48b050c92290c924ce49ae1268630a48b2eac0a19261172a15745d187390a5a0c9c5de8527248a2f0c37d841324d6465c28b8b8702da0e143cd865b22b549ae38f8877112649a691e8746a48b15745d18527172a104c296898f1316430c91a88d710e6145c0b681d1017a064291ac34316261c0c3be8779212619a454d91f3931e262c1a1834b21862c4c90c80bf06de0a2c12d8b86a35b1cc434a859f0e560f3441a88cb0bca444627f8f6b8e161d6241ac41308de226444f9147235a218c28c844b035612e22fac2ad055e097c111450990121eca27bc37f106a0d621e5c2db06ad0f1634091f285771ecc40482bc8287050c2fa82bb01060f148ba839b09ee2f0c318911120cd0f1691a8b94828717d415d807d01062ef45ca8509178618c40a18b9d07c20f3480090490e8641040b4815f1f2e3cfc0cf81971ed5050e5de8bc30e3e14b40a184f70ab62f1c89f88ed12c6227492f8bb5248a1bf42f487b507960f1493084a50ad619c427285af10d221041d74509977a17d415d850901061d8431687090eba1cc45e386930dd217941cd8b9d0e5614b42cf8b9511964484475879506f20dfc5c3923984c242722facbab246617d48ba85f50576020c91c863124cf2e745e18bbd24cb2e541f083cd247a412292cc47b0782126291cc5f520ef)))) (q (q (ReplayFast.packedGroup 6 0xa041055317808600f42175315a24a1dfa989c15b027d4c4608d87cf0fb53a260d58e88a61f08cc8c9530d870a4c2e1b2915b0dd2196c3cd53098f861f4a982d19326094c1e38e8790a51f0e24947530590da139a981c10902794c0616c8320a5ff04dc19052fd8e3a4b5a97dc7190ded4be6193830ca5ef07ac2d852f583da1c142d852f38702228a978c2d923b14bbe323835ca5db42ac45f52eb8a1a1592974c37f0f261e4432086cf06b94a461c2911f25221e221bbc37710721e9a973c71f23b14b9606a80b2a5c705cc1ad52e183da0be296fc6710cea2bb291dc7312475136e35184da98830b8462090f8a5bb04b487852db8b560ec296cc805104a0cf296bc779224a1e4283dc70b05c241ea96ac137027e3d2a969c5a50e761bda95dc7172161144e3218512a1ab1c0c33a92ba914f240427790d5114d4b4604b8030a59f19d43bc52cd8e5a1c8c65d470d8e661c32957c383255d4b2e1618398a5931cd438652c78d2e4302962c20706114a8616e92a0a5871cbc3918c6a8e1b1c341a1875ca5831c0c84bd09721114afe0ac813aa57b081c2df52bb86e61e0295cc2e106c94ade1bd8c18a56b222c3c850d580f64352959c719025a127a958c37b05ba05cc1ae8647232d426e38a909aa55f098487c52ad84a20dc48d052ab91261d22954c0c10d12095c161828aa54f05048ae810b06c94a9616e90b4a5471c0c5a452a185b22c9a94fc4df231704dc8c550758e1a41d294ec66505154a6e09b872f23154a6616e8356a52f431c1ab529582be04fa949c51708263132948c64b0ca6231288fc6d90dc2447c3cd528f8d460984462528d8e3204b424e528b88f21272944c3b509314a1e132909ca50b0304941c12d03294a06170830ca4ff056c09d527d8f9e1ec293cc41723e549560be90a6a4a3094416d835aa467224c417521789be48361938748978f12840b484050a152e76277856682ff11ec854817f20d12e5617086f688b31b6c22c498b91d245c43bc47ed8ce21c043bc44f384ca099c8ac43bd825a126a099c133077a490c5e3921709e61b7c1de925502660ef49218bc709e61c2c3f644f382660ef49218bc7242e13cc93e8ba289e704cc1de9243178e13cc3f6cbc30e3a2e543f68133077a490c5e386970f1a23b4475885110be07542098f9f0b2a165c26f84eb089a2e74223819f2315141e399850689e704cc3f683bd0e6613cc4c7898b09fe1d740eb85948fdb49841de813324862f1c5d59279241a2e8c91987ed17294836928920ca4f349e493ec3bd24f7105c8d75279877a2e8c5d5909f24a22f1293ac60b0789490e39b869f0f3149061c19238a3e71a240608430a37f425c28986390c7e1de4892878ca2af455c25a5145910e22148b8907f170f1de431a878c962717943ac498d8bca0f0c2ed45078c1648c21decb95077a45145e3850724c214b43f6c6f90d2e1c2c38a871917862ed4589871d0ce21e344749171241e0dbc92190a88a0f26348f98bc30df604cc1de8b95228a2f1c34b871d0a5a1e3447688eb112623a48b88b8724ce2ed433889630aae2e7423d920f24ea12641d685af0bca16cc24e87710b4a262c20b90a922ba1fb43749169076a0f6c920874924ee058c35091bf0bbe199c87284250a0d49de80084af1e5149060f5832705de490293ac98f1316137c2c584fd0a021d24193924b07391fb61de81330a5a45145e391f317861c745ca86970f1a23ac4498b870aae23b4933847b0df62ed433889630ee2169437b87ed24ea45a424c83ad076a16bc1ed85e5246149d626f858b0e920c9c1cb5267882e1a041e092590b1210aa5c3cb95228a2f1c29691f317860ef43b881330b4a159c240873b0dee263416b86970e3a1e3447490ab0ee2169420b90a902da05f45c3837f21de0d7454d824f0d121a84333524989be1d128f9c98d172a45145e383bd23e6155c5ce913111da258c09992490bca182c5da86710e0216bc1d684ff249b11ec24c5249a3e604cc399923b89fe1d628f9c133228a0ef42b3923b131a2ed409987330902262c27790d512021d642f291f2a47b449490751f38e0219c48f988df12c616bc1d68498a4771ccc3058759097e48c635085daa39f078c104436982fa0da28a2d145239e48363888bc4a39f0ef409991b1228a1be41bc87150e3242a45da8b1302da19c40be8b8707af0b6c1b783d6a28b0ef409990c9228a26328bac3a507b545162ae8559178646c437d847b21a61fb493390e788f649641e283c1081a142c0b284a0977b489c4704989832e12d23f6c2d708f60de44c7898b215205b41b0810f170e0f5c1b78b1302f6183e09682e3228a12821ebd20f23360d5a1dec133077a0f5c2b491750c1e04cc2968ba3172a104c1eb8b9d0ad21a7c3858bc3211a2f1423791b10e2a2ed42ce871916261c8437c87690b4a473c876898910ee21e48ec88e105b6424c8738b868c1f04cc1eb85690d3e1cdc3b78ba3173a11bc1de87690a5a2ef45e18721213e2f1437d860f176a16743f69175a41a45d287bc66508591fb68e783c307b60ea48db90d309be0b5c25988630fd9183e2d2898f13161a041e283c10c1a183c2e19231093211f423f83db0bc6077c018914121ed48c64c7898b0b12140421a80bd0111483634f873707fe10342ed51cf8d3e1cdc2f185db210709043194bbd87ae) (ReplayFast.packedGroup 6 0x4af2268c5450a662f8a265cbe10a722faa02cc04900b23a02189d10309c9017619d918d09cd01666898d11009a012c7568e9b099617542ec84d100b21d643ad84c50ea901666888d1300963a6c0268ead0996176426893a300b227847584059862616ac02c804b1d364e4c7508d111a26013475684cb0bb213449d185d51d72171402e805b0e86181442c886d2832175c09e431380b2012c74d93931d42013475684cb0baa3ae41898e9712a23ac43a1895d21bb0bbc7524a3983ce0baa4a8c04b1d363444689804d1d5a132c2ec84d127462782268c04d1d5a012c74d84cb0baa3ae42ec80591a263444370870b0e2a4e4c1898ea11d2e28e47589363092a3aac4a88e748997012c74d804d1d5a344c68884d1044600ac0f393510996437409e5351809a3ab40258e9b09a2088c01589e11d62433474b80590e161c549c98ea114723ae4200862e94731c543858a390e863aac4ae849705ea39d24f0c15f26a113460258e9b219a3a5c0268ead010e020c2688eb1098a0f7c359c02d027913460258e9b047e3a841208eb90106016426f87430ec2257417a82bf1ce901660268ead1a22344c02c871909a24e8c09d804b1d363444689804d1d5a1c6402c84cb03ce131404186b3044501660258e9b009a3ab402c89e102ba057c86e8ea11d6217543a18eb880b30bb4002805913c204ac2eb8e7510d21f3c08d49e1a82e1c640258e9b009a3ab46898d1113c1175e02c805d02b6057c7488eb10bae13a2a0cc04d1d5a016402e84a5098a139c7585417825a013475683ff07f6021438c849f08f2505623f813c94731d0c2d68a3894d72114436495185ea16b44a849e1827a00b49d185d907bd132e26584d10ded1ace0268ead099a3adc6888d1309a24e8c758804b1d36175435992431d7227843a191ad1d412786535855513c1504e9d18140a1bb021404190dca82308fc11146b38baa17643ac45d780963a6c0268ead1a2634442b5857f0aea3abc75b83fd2682133487683e1005a17542eb813d00fa436c33d86bd05221acaa07c1df0411503611e824b0bc14a1e1739286a817170c12390b0a8131a041db85c2a80f1a2414653c58dfa4f1235bc0eb01e610ba359c6b70d66199a441c8830fa9501620b8520a2871bd48a148d58cca099413388d4a5574aac4755403a18602243138760a8030b4435e53ff8e5244a29dbd3b7118d4ff62d2873b25f711e497d51bf8e4e11bc362510fa47a1e32465c46f221d1b1629391be8d871b1432586c28edb167c46547078e0e1db29fdc15b0279443e2938779221e486a9fcc7210a4e13843bc8f6b0e8948ae16c872f0f71111e22884130d2219b4293877911be235c470885110e61eb4223922b0a2d49c6348859f0bde49c29fbc15d027d223644688d6a287149420e9142a33f1c9c8cf53f5a2e2483a6c0c6e31b014fce2fc8744a7e30bbc2d853ef879a3cfa9f6c8eb11261d129f5d19d11e244a287dc55721f54fa62ab9252a7cf035c15c80ad2386200a936c74524da17329f2c7471167224c45953e38e76176a9f0c69b22ed4f7e45587ba8f3315643cc53dd848e08429edc3cd2262153c476885108894f6636586c70d921be440c885f064212d419384df0eb94f5e1e68860a7ab09441aa53d38bca0acc35553d18782226a9e7c5e523e94e9e347871d0bf24e9c894509b8d12426a9e6c3b5075532ae1c08caaa7734ee447653cb840e1a0c14353c9a65223aa1e2c3c1078a126c250840d278f11e428553c58bf216ba9e1c89111914bde4b192f6a78341fc89453bf85ca048418653bd8d0210ac21990b101da188c3108088a77711ec94653b9914a1aaa9dbd07f0f194ed6381836f241d4ece896878ca763171c83253af85ae05b41ae53ad878212829d5c17d2753120485352bd8d064af2620c77318814e9e89686a886a70d4c64c406b8c4e01ac04453a580ca019c19c939902351d560ae87550ea204f49d1c10d02161bda9d0c6a1055110d607b811a885b10d4328842ca73f0b9c132914ca73b046c9cdc337273320a43ea539787ce0e8408c9373075d4e562e38218a727057411f834ca723174c1ee538f81aa00d402480f70f6d4e36329866508614e2e0b380e320d5018e033806300be21ae43584e4a7130e841d747a18d3e1e829c3c3af270b211c3e353838c624e06041850aa6ff01f4285537d81da11aa007c00f042d4dee9b98118a6f310041f053778db21b9c24e53758c9619642185373908e1f5a9b8c1690a154dbe3539066a6db021c03f846aa6d71d5c318536987da1b8a9b3c4210852199a9b2c24d081a1d5c31953638916124437b536185c60d329afc26904114d7608786f6a6b703dc08c474d8e9a18cc317873b08c2142a9acc1e304194d5e2dd8632a6ab0194030806703de1fdc3ea87c526a7046c00480aca68f0194030800b001e4d1a9a8c4c502794d3e2629174a69b1fcc3e080b2a6971d5c1a653498fee1f129a3c0ad268b4c2408c534381f204629a0c4cd07b54cfe3e78118a67b1fdc3ea533b8e721e6a99cc09701c2032299bd129266b42b41aa533385160a34998c24304194cbe38c812d265b0c34188824504154cae2938533256941ae021906aa653224c3a353278e32456424f53258c6a44a2991c6cf06a94c861138458a63f120c26b50eb87f643aa98ec89311d54c6e0ec81eea633)) (q (ReplayFast.packedGroup 6 0x1c142fc94a0a7d312049f453338d124cca9f2d3e50d55538e98e85d8a47b48f489451e788ce479a9eac2db06da4f52a50c32d0e461d1aa2ac14d28a901760ab805c80d7189403553bd8e124ef2834c6f520d142163b39084931719b44c551b98cda46e299fc151267d51661f39458a693089c9a4539d829e4e72938c72b24e10f1638a83c48e9b10143a648358a9620d29f5c72927d529ae1f58a6aa0ef162c83b54998e3a5262268c5532941132e26884ca9957154c655538f828e4e3a9edc69727b54e0e2069382888f14fc22350e78e2a439a27bc54d09ed0e6e042839aa9bb0b74a6e53ff8d1e4ffa25ec15f097952ee1fc94baa973053ca5c51e180a24782a15c227285553860a68118a71709349c55395845a4e529b5c24d26d5537e2a092f2a4e71c7c93941dd8b420772a67c15f299d520e1239482a983091ca60546382d2518a993c125264d51960ac9464a6af091c9ab534b849a4d2aa40c24129014c6e113931aa78b19ac9e254318c9a50c29c8c40127211db634a876ca6830ff49a0531984864c6293ac70924e94b7e33692dea58f155496352598e2a49622e7c7250b9d1ed639287b480b3011c02c47a18e6e1e824e0c3fd138144061fd9100a1e7010487953eb86fa4fac88b54dd84a20df41aa50858b3e42148a9498b93164ffaa59c2e5296544e68a091b5227146e691e93fe91cf03042d1841711ce10cc333817702f60edc8dc517b8e6245eaa6dd0bb06a9502638b8207227a502412e825900620b940908310a9b3096c462c3851189535e1689162a66f18d431d9336a38b09248e254d58d42177aa69c2430411534620586b9049618ca535c14b074212bc1d88a6b09cd533e263813c897b12f409e54cd8e2a17021f0c3fd07c1520e20394828bc31cec2f054cb8092052c37152bb84124aec10554c98e1216faa63c06700be02cc9c283b0a98b003406354c381ce496aa60c5bb041952fe07c8151023152f60ab86e2a977055c3a184e8800f00ec41e86e3000e0ebaa5cc2f5023d52de8e19490a68f1efc0e5406580ca01849a354b5900e1faa85fc16901e241aa053c24b217d029605380a50ccd52ce1718030a9630f049ee54af8cf6199a8f0c15b23c152b639c91ca972b1dcc5ca54ab82f205d489944d38b4e169437886e509a64dfe1fe83dc8cf319e484a42af81024dfa153c2af0cb60a9a389d0f90e26194c3c454a991e21e4aa53c5210a4612042b354a199561f9447890c0a93f154ca5041bfa93e06fa1afd17f06be161aa52c0e324b5528e240855d0a3952869798cab293f1f8c477549d859646f2a4dc66d2769526637d910ea92f1a642ed5495879a17a4430535b828a4d6aa49c4cd02794d7606e8d80822304449ae5491811a52428f7c68123dd524606680aea91f00ec1f79192a91b0ffc044547b8f8202ba9c3d38728f5522e17a833ca913039c064428f90520cf2142c2850ca60a3a993c025003e005c0159326a90f05a4a2554858b76128299fc4e7267e21a2a41c5bb0c5d4d2e0b5934aa9031754111547f87fa0f6aa3ec40107b551ee06c80aea8f3023c0575477849a0222a3ac47b0a4551ce1c38566a0ef05a483b9462a8e3038c064546f8c3619dc35e546d87de5186a309466a8d705ac872546987fe0f6aa33c7e703955196080813ca8c3470c4209460a8c710242c7850aa8c30ebc00680aea8bf01349b4545d802e007c044545b83c60baa00ac015003a02229a9d1c326a54e669cc811ea8b301341d0923ea68f019c138934703e21fcc3fa87c10fa602b40048118813b05349a1409b8136027433354578986513aa2ac03703961f9c3f487cf000b1b8c0028118a81f08eca075453810604fa3dbc0370f6d514604680aca89f057c981544d88f21372a25c03d01d20222a24c3e707420f3c425c3af1082212a14ac2950542199aa23c0f9272d4d2605893492635511604180850baa18c29abc40726ad510e0af84c30279505602587b38f6620a419b4e3182a2046471884e489931324a0a5441821244520f9c22703b207caa1fc47909de1c2c24f543d88d650ee33d8432a2eb0fec8ba50bf81e642faa1cc03b07e2464aa1bc09f226550c632f9430a86b50a46c68dd305ee3482a19c0cf1a0950c61469331051550be36e8788a85b0364059542785e2053c08d4b618b4616945ae8b610bde2d7a8f4d42723d23672a15c2f7263550768c98743104e0cf2998c5a30b524cc25b4d41d16d150a6a148d2305de346aa14c2f105ea363aa13c233045a3622a11d4230f61339606a80dd19c9509637187b10f824d4e3e79352a8471f3c08f4be1860e2f826d9d4211b9208a46d95421846e08b46d1539387fe4e4aa0fc8ab10620d6a9d3c66b274d50762f38b6ea8372d7c2f48b6697c3168c2d48be0991f506c64785f91931506e2f485ef192135d62d68d74a83301340248d449c331b9437885a50b4e0f7426c4e0f9c1e15fc2be8e189c1f383c2bd8e0ca82f168c2d4824704194e4e2d285a7097e0f7a9a8ce1f1c2a15fc6c2486d807e21b295ec40926fe11aa8c6c069108e0eca881c5a30b4a01cc038862c90071e944014e1ba3ca44ca62bc6250d75308e2aa8c2297c3091410649e1829a08b49c7495d8f16353c62b49519c0a386c2578d4c90db040c04c913290b303cc235475582f605dc01845d98d1e1c7489445d78e2e) (q (ReplayFast.packedGroup 6 0x58b6449962cab770b74add54fd8dfa0df42ec88e9215623b4347866f29f958be37e82dd065a07b49ea836d2ba620bab16c59d0dfa22f4b12562b8dfe5282b14c37d0bb223b44b188eb0e460b743b5859d0dfa4ee4a7793a7278a476406f8331065e11541d1923eac4f48341ce54fda9fa5372b12d3c527e60eb426f8498a7e71bf49f9442388f62b9c12893d506ba2d640b68719025a148c0c984230941588e20284a0ac4309449ea835d16e2587e0b6908eaaeb57fc2a49574ac3b13f42cd561b95b64f545a65619826e2b42af3d5e70641585e1d684a0ac2b53a452482aaac27095c14347f783b21fdab08c5412245128e1ac90ad0945583e23c84eb251918fe8ce88f1106621e423785450f2a18fc28c560d88c257bab05c73b220156f68ce88f1105e11bc2a295bd23b1582634e82aaac0f1c8c37d94f8ac0b1764894869715811fde3fe87f7043249cc0f856038bb244a434b8c4eac032d3456d95a5190d57fe34b85490f29576e34b854f0f2953e616e837d266e483caed95dca1f7155c1be82dd0e4643ec2ca95e302da137c19387491192231c855907f29f157f6230859aabf7194432c86bcabf31cec35085dcabef01fc03e834cabeb07541cb428383aa0e6213fc27f0506199aa7cd4f906b957c612b952f0cfa1a748be8d0d050e4794af855f383aa0e72af8c24723cd57be33d917cabdb0e7414b8396abd7118436155e98d32177aaf3c327073957962308596abc70b2c1ce55e18bb223b4452868f29da1aac19382b30739164e3a286a909be164aaefc0b7083210c2980c32d2601577699b923cabb7235c32090bb222d576609b8f4495774b1c55d53e38d424f8aaebc6990e7618242ed55b385ba0d72ad1c17d2783105ca5351138d32568a31bd5b30c6e18f49e087788d0f1a1c84a48e7a226239aaeac555187946e634791b8aab705048ae955aa9fb17e4a7e55d3901e0be298bc67b262d5746554909316414dd63259374a3471a8c8d155cf8cda1de29bad37508665736201846aab97092487a55c986820cfc8e0808908ca1b02ae3c043007a10caad2d5a50bb156e61be82dd0a3a148c296816d2b721e42ae2c25127d5570e2a78bd28a27237446b91d910e6144aae0c381170156fe1b9923cab4719dcad1498b8d1e262aadec63d0f2956ee12888beab7342b41ae55b78c820d72321c6470c8642f445f55b5865a402aad9c7651176476447488dd264956c61bd82dd02e654caad7c71d22fd56b685b919eab5716943148e32ab530dfc9ea517d859645f24c4c5531311569e85d888eab4b23a485593d4ab47182435e55a18ac21e72acfc2cb054d457e8af88eaab3b196c145559b8cee42c2accc6970cea5262992d3250ef1565e5e995958d2e15543c655938cfa0a2aac8c16d214d453e2cf914eab1f17a497a45d18d261742ac6c1270611562e0c78195013206020c5d3390315562636e85a321e60c2aac3d3390555561699c828aab07407481187431ff556062ae93e0aaff0944a78557d8cca148aabdc041007e0c42842c693210912263b590ab0911308e2a98c22aaf31a3c336923ca7834f0446b55778ee21a748705575a16e486aab9c46521c930c6ab985550a9a30c2ab9cc790a96310aab8cea5034e3e2aab7cae90a9a2b52a74c69d29d155b60608190a2db1dbc351916caa77105ca51543d8e7215743ce51778aba45da369d0211d4a06e479644898da622ea243c417214e447424384892a76199a98bc07b008600f403a943d262d55ae1709562aad30b14ab3c257214555960e2818caac70e2491c55618d3e176aaafc8cf0e89557656585e115c1556e24490a6aab3118493c5557882e10c2973c59f25cd204e40988e2aaab52cc37b46d38c8a1b4c1aa4593889a164a217c681085d554e3849504a5ff1cbc97f555190521f12aa7caf30bce2be2aa6c7330bb5552e34094c8aa9306ac759554780a601542f15545a4b60ab2aa1c17d21f5550607c811aaa7f17bc38f8746aa7b1a4435555358b3e54d2a9dc26304be00c29c6c0c1271a428aa9cc4810ded453e34a914e805f00bc1db9504aa6f08fc15355358e564762a99c76b10ee21ec8ec919d0c8a0d7241ac3cd106a1db2a98d339032154be020803d050954b60c08103032954ae0168180aa5304440c05527817a10b286fc67b21bd4bc639192f0a1fb1cec87e428d83f60a32751c19f1d4554960608194a28709848ad48d591aa450c8a65523914a1ab2a90c1eb05f9547e0e28194aa3b192c32c842aaa37182ca8cc7330bb9545e2f281eb0b7d545602a83d90061544e2f38cc2aa23496c153550f8bde32baa86cc511912150c637511b8552446c158550b80520322a84d40b0c6242c2a83c42d0862010c8a055058b86502c10443e3a33e11bc2a283e311d1540e8a788aea5ef17e437e866b2772176415988ed25ee0a1aa80c2d10cfa1b02a7fcfb504ee3982a7ec963114a16c413786aaa9f74fdc09f8159061953e632091288a4353dc3aa851f0a42122420e8030a9ef121c20d851ca9eb105c0608689086549be170926e905b118c41654f3883610743aa80310242063aa78d20f23364682a77c5f929db4f242ec541f8ed6507a9dcc68f0cd617642fc93b8a9d71cc43cd54db91ae1904a6d54e984ae19f433344a38a9a05cc3c987910c8218fc36684a2a9cf483c89292f2a9cb) (ReplayFast.packedGroup 6 0x47d41e085e524921262211c2d101820f048ff90a2866344a40b695b6865f16cc3a481eb2401094e299852725ad0866060819283df17644758893274e15e49f940ffa11a0df40f785d911d623a4449917101fe086437f94e529421794a4d91f51929086607f837d03de176447490ab211a0b74954821904a6108c63b4253a11a03fc10c837d03de176447490ab255256ec5734219a55207bc07f837d0bb223ac47689630e460b743b586fb2c6219b45408719025a58b456f873d23ea0f142f281cd2bc103fe07f817325520b741be81ef0bb223a4855835d04a2191431d80ff22e223ac391876b04321bec9da91d908de094c47b960f1211094e3b582dd06fa176447586450e464764237847508ee094412982550c7620641bb89150f4a21a419785e523ea2a0cb078acc865f1764475889311da229434787230d521d14a7683f50662139210cc2dd06fa176447490ab06ba09443239147211a086436486ff0a322a242a2960f15a1086616e837d0bb223a4855835d04a24234496825304aa19141ab872311d620641bb88930ed6476423b8475065e1e9c19694a10ffa54fc18f860304310cbe496832e86ef012c0248324865f24c41bb40ff83de075407f92a90cda0df42ec88e922e24ed4b1886fb065e1c5443f816d031e04b4254487f8e2a0df42ec88e9215623ac39182dd0ed60d7432291d908da21fc09693ac90ff1c54254d0fb14fd0cbe336837d0bb223a48b893b52c621bec475881911da258c39182dd0ed612a438c960f025a58b4566818f1232247485a816d06fa176447490ab11d6224c39182dd0ed60d74322825504a64764236928d09be11cc23887490e8a1e9c19785ef0ffa0862254ca8311f621fa07fc1ef131603fc0b6916e81ff07bc4c5890d0d061c54846837d0bb223a485588eb1126206440788ed114a1a3c39182dd0ed60d74127863b0c8a244419686ff29424bc419087490bca180425480ff0b7e38c4a904911924e1c5487d8b4c921b262c0ea892513160df42ec88e92156423416e835d049e2aec488890c95770b741be85d911d242ac1ae864511d6224c40c87230ed60cb437f94e529424bc4a9f8321063e1d242f28cad0952084cafc8c66921b24345b1498b83aa1a94846837d13161c5455d816d031e04b487d960095771c541be85d911d242ac16e835d04a243ec56d498b86fa1764476896311d61a3c4c582512b4a53f445c961f16c5262e449872305ba1dac57894e52c5a1c6454449278bae4f4c9e5492582da55b243fc6fb13161764475889311da258c39193b929de4e9c9e293f301be0cc4197943910fe14a248ac37d0bb223ac44988ed12c61c8c16e876b0b3a1bf49dc94ef274e4f149f991d901be0cc419783f108de0c4a486c68925ed07be641963103de24349548ae2921b4aa4486491183aa4a12486cc8303de0754b03836f2c621bec1be872305ba1dac542960f025a2b3c0c7816d121a2aec56c490d83aa04b40c7816d2c1e2b3c49289270e464eec560960509be153c47588ef026e527c40c885f11261f8c19081c3096e1d14198832f019e1dde1f68d8083df55a4641890d2c1a0b74391837d0df61434b03836f2c621e2c3b58911122a2a0438c812d02e655bc89192b511da23ac474877712c6224c85588bf0c8a095412991d908da11dc23a849d09421e8c26f83ad07821fbc3a48adf065e07bc2d94abb88de1514ade9533156f4bbc28c490d99062434ab48c832c0e0dbcb1886fb0e461cf456a891712262a0423d8719025a4eec25084df080a2aec47688eb12c6224c3a287490bca0c9c184830d03d60b8c2908ab703a207349b88089094a12fc102823b2aba17a456f4ab788f61c6409684a1075a244c48b818f29e61d54adc83b90c7616cc56f490dac0e0dbcb1886fb03aa2434168867d073a1a7412b95f11a1a0a1c14581290a020d0499c849b0556243e0ef94c0921b07543c582cb073a0c9c55b8a7f121e2434b07833f068215a48f38596956f0df439182dd24ce2adc475881911260c843a484df277604dc53e4ab786fa44a489186970aa62ada641d08d06fa0b746418ca103aa561447490ab2c424aa457e558586fa580a641d2a9211a5614641837d05ba2b9c12896370a1a1ffc891558599065614af1c67708c245f2ac2c1d5211a0df439182dd2c721a7416596332bc623ac193881911260c7c19082132c3219f4ac256198e462bc4b0c86fd24e61d1c57b96158bca57e28a9d1650e91320e846963f19064aa45734c83a11a0df439182dd1906168c33b915311d620640ea961515b60b441ce8327063e084cb1d561583aa42341be872305ba1dc4af18327063e0c8410992672c320b4434e82572c2a45f2933c557230d43ee933927a990742341be872305ba1dac0ea963d11d6206444990fb18fe2b6c2ce86fd05a247641ce8327063e0c8493987490e8e084c64184a90bca43f462d50fb83aa0df439182dd2bc60c9c18f8321042643ec168867d2c7543ee0ea908d15e21bf409b90fb15a1454e89491530d2e0b2cb1a563f84a24234391963f18ee590623d84172b7158fe1288269211a0df416e81d52c7a23a4855835d02da063c09690a92c3558f60ea91230a5a461c4b6563b8d3a561612b9585055558e61be82dd04a258ccb1bd2ed11d1580e3919602ac6b444c62556338a9a448ab18c3712c0d))))) (q (q (q (ReplayFast.packedGroup 6 0x7de8468c1125962c94381892703ee2fb42ac8c130aae2f945eb913111d245c48468c1125962c948498aad03aa23b442886970a5a56142cd844d07c25494a328d531e7e3e5cac7c19f0891354e49381f717da155c5f2847b17ae15646098727226223ac449908d182207549658b2511d245c48498aad2b0a166c1f0958f095e129c3b295ab181e51946a992f1170956ae5f2870b093a2e14a32813705b2354c79f84a71175563e5f2958f181e1c2c24e8b8528ca5762ac7c749064e386aac2c92703ee2fb42ac8c130aae2f945eb913111d245c48468c1125962c948498aad0e4e07544758893136226cc26f84fd09fe140460792192c4d4b2e0fb8bed124e1564609855717ca1c9c5eb913103aa23ac42f852d277604b484784df0b120654a2b8b85267204dc25b8e81131310ec7a141f7a59614344938569124e07dc0b6898911ae4234608960f164a424c9e952cb924e07dc0b6898911ae4234608852d0ab62f945eb846f0826146443b885f03aa43141c386e70e362e14965918b155a137c849928d164907de0ea908f03ed4b56213849a83ef4b5446f89632b0a42346088b250e0607dc556837303223e2c0cc9317a6723a92160c3ad0782422c60141f7a11a304498b89b113661a24060818d0252048cac48c0303ee0eb424985b30b3607ac4168257058107de34489b1136610b4219882d0cca45040fb82c185820a22ac4c715078210b4a05882ca62f19b433a8671181a2ab4601846101824c5a96ad08d1822075496a558583aa249c4c488d7211a304496ad08f164a424cab68aac931314b4439907f13121464366846f17ca156c5eb9595182526262098bd6924f46244c48c13124e2e145f292d5026e14047a593130b294b565f292d5170951de2059476924f2f5c2a5855117da249c5f2498993122fb45eb8555280a11ec28e81d5230e165c2ca8f9f1492513cab7ceb7033e3d2a4c4c54d2ade303434781d5230e16547cf8be509be11bc393919f17ae23ac474841310be451c4c48518aadf0754af255618a725576393917eaa431144336858111b21de29e1c8df11ba258c44993c2a9fb13fc2cd54f38e3a1e32a50c5e50979505616890a30cb651ba2dfc7150b7d0bae29387ec83d307a417553e1881649a29e9d2a915594f2e26f8586a78758942548c02a71711e427784d6a6d71014021804f01ca47127d9c1ed1f654c96174836a822f054407c8116a62f0f0421652f9a4f6168c87384bb24b14bde344825b227a03041e081fd227210ca97ac71906214bbe86a837303da574c46e52d7825a4a0638c9280a58b0eb408a84a0a56b03dc3db527384ae0b149e544a386fe128a933c6732b1d49262d195aaa4771bccac450e18ee24382017c681005d437e3b890dea37f14cc8df50e7a1ce43ee38a90faa3ff1c9caed45d18e4a174225ec67325e9043608684bca3f3013c9c551e3881a4daa8b7c70b2475183e370860ea2cb00e4a0a4915867e245270dc2c30739320e161961298cf19cc97a81ed23f12aee33d86bc8c1318248fa4ab78ce617a497a93c324e5262e0a687b6926317a465a4927a2ee19648f149258e6e558248ac247061124461b68b04921b156492949098bde17a45af48fd88c248d247cd147115923de1bd835c91cf54bc3b888e691672294434487f8bf24fcc45988698d221144354482b8d1a1aa23fed2a915b10dde2ad93e08663084cafc432f825a4b120f7d0ab228e2ada07fd08d01fe07bc1bb833105ba0df447490ab0ffa09441bb92a903de03fc2b5908d0e4622fc47490ab0e7a1dacb0d882b0ce61bf4197482bac3618dc63f47fda55207bc846837715b623ac449837d0e460b743b587fd15e2167437e91d908da11bc568882b064e0cb4544812d0e320c2418690f305c6082c12395f915ee17a48b2874490571bf444988190e4649cc18f874715ee084cb0a47fda55207bc84680ff11d6224c2b5873d23ea18dc2f2962b15111e9e22886ac86ef03fcb08876b05ba23ac3d3859d0e461bf48ec846d06fa20641bb877101fe15ac3fe869d0596105c85395b9262e05ec0bb824f1c36437a3fec46d255207bc07f908d0e46105cadc8251125a58a457e47a78ee24aa40f7908d0e461cf420b9641049e094457885a30d0247bc92c91f50cce091c206869d0d4218c23d2c68f0d511c5e13993e68a4b1dc42d286a121c10cc6415912284a71dc49dd84bb0acd07be95480ff0ad61cf41a7825303de18dc2d18771215249ec38a91ef24b2439c0bb945b097507be37d963103de105c39182dd0ed611ec09693bb215249ec38c95b90942137c0bd81770a5a18ec021912311d60cbc449891f0e92183c97c41ef882e1dc4b03836f2c621bec1be872305ba23e447e8a830ce20cc40f78a8508f642a4adc817b02ee093c899869d21bd094e95480ff0ad61cf412985250c6f1c5c09683c1078a128424d816b0dea0c32292d60706de58c437d837d0e4629fc29985270d8a1e9423684a884a74aa4b1882530c7618d433888b902e62b5a129c72306fa03fc37d96312c0e0dbc954852505ba1dac1298ad7065e0df4894869715710cbe38c812d0b3a23b4475896311264764236928d0942137c1d6832e8a4b2a0c3d38a7e866318dc23692d70ef214b446b852520fe42ec19847a78ce2094a3d2c8c9118e45c483f93248c8b0f04a7a44a98e2a) (ReplayFast.packedGroup 6 0x4a645e14c9f94ae294c1b44799a81232c2315cc9f189a19642ac87992a76490c3738c6b197618ac28f8bc3079a45742a881371e75327e2ac851d0dce1a8c3cc477d8efe327c3be4ca586f64a9264fc70316de1c04658867521362bea63ac381178531868b08c4c97fb4234662463f8a8a11bc31f81ef06ba1e5647486410f292eb639385530f292b962f2876c8f571b2c90745138e56144a31bc7190ee2197420e955482ff05fc3d544238e4a1e520bfc423193e05fc5fe92a915ca0dc431b8c7502ee1a8c5d6917718c2050409b8f2c993f18dc63a84170c6e51d463a4bd78cea2f5a649d3d50d0b42b48ff46378c6e32943428637212a32925abc0b7086518de954817f17fa05cc0bf8bfd175a0b74572867506e209441ad919d11c605fc5fe93b524222d5c31b8c928c9319241ad4c9b825a4eec9b88194944b16942d1862e817702ec1424423944a19d45728671192619a49488423193d28969488c9f144a05fc5fe83712ad22b92512cca72b6e329c5129291193e329c0bf8bfd0f1e326c46b907f234a44a264dc17f17fa094457293b519351e3e3c795b90d964cd2adcd1290d8e1e3a948cca7175a05fc5fe868f0e520df489488e9215649cc9548ae4a4e70dc4a6e51b586fa4ffa8d2c72917593ece336920e99372d5c9399211192530fe365835a944b1a5c61f43a78bc617741d3947c9447095c8d2417f82fe0d9a46dc24d06991c4e123820a82ff05fc0be8c748e1f3cb40cf8ea482ff1c3c6539291194a0e145128a2302ea05e49438031250e4aa45128a2322b20ed40bf84a1025a1c4a0bfc7190e2a05fa387c54d07061c3a462c3b909411c3e954870f194a05e40ba8a2514464a1c01892390dc20b84389c02f02ff324c943817f25522b945ab820f06e607b47d6470f82ea05e41c1878b0a1a2894511928700621c4c5ab82ed250e4aa42b288c50e1e00ba462c2ed02fe4aa45728c93041e3eca3d5d08d1949144e34a87aa82ff05fc9578b5682ff56e40bf8c3e89b7144c86a417f84c2231413083790d4605fc158911b013e456a0bfd5bd194a327c5d68a251446084cae986e90dea0b9c17484db02fe0d9c0bc8031076a46d483484bf075505fe9548ae50dd2424c46e885f11be22744b184db0a5a1bcc3488a25144631842b0872f026e1eac46d8c9b02fe0f0c49285e5097a1a04649417f944a288c25b84df02fd574e1bc9238ab7b4a44adccca72b6f0e045d648c58d3623128d2c6a3234956ae04c8030aa731dc4a9c54db86fe15543ca5337a66e5774a6d920e98bb353c62e54958d2a5252ac9cea11e52067c7c351838d36460aac2c5e90ed914560b992e30daa1452a94c46f02e61462a8fc371116a53c68cd9210a4db1c841e6869524d9538e0be930ca8030b2caf951bb8e4246ea33ec67d28014fce20b85670a394f4e29f8c3aa7871c749e15311a62207da9e4cbf301fe2e929e1d4e327e549b62f4926ca64709f406b827aa63b41542c78f9ea62303fc5df4bc5978a03fc60b52eb89be11342cd519182a6072c8c88336a3970c9caf951258e3a56bc98e93f2a17b0dfc6094793a24a1e4a7b9c37129f1304e3c987910c824c8a608c3852395303e3948794981b03dc0a2931098071d9c16e90bd222d2fe61bf90ee97db452c6264be58d1e1e4a5ebc25106e253c241ac72b10692e169548b029057179c4154b258e5253e2556c69d21bd26ce1c391ca936315545c946b58d6a199a38dc71d279256ba2dec4ff0e161d7224bc7090d361cc42de441987fe0f7a160c7350ebd07de5eb82c10e16303c0fb8c130e3a10645f6927b0a5a1c446088715180619c438c8b250df21a5c887837327a507de20c8bed058249ec2968711182207dc5fc870b181e1c6459286f90aba2f9427087210e36232446891710f5a424c556927929ea030422684972a3e161a38dc749065a2e12160c41917da11ec4d889b305822ab438d82590cca148c3aa8955876a53d238dc2c1155a3dcc20c8bed03ee49e4a7a90a307760b3c23542c188322fb423d8771136226cc854817b02ee44cc7b98c0d0cde423460881f705821bdc38d927b12aa2c949dd812d0982128483a830d07760d04285495588322fb493d852d08f61c0c84988d7278641fc607917f12a90b0620c8bed215205ec0bb841708f626c44d982d70c1e2c94381909306e6237c46e8963101e0b042508115030e0bfc21981ed0d02300a129c60f04a546a616890a2a1130b44ac94f7388322fb44d889b30d3a11ec85484170cf605dc0bd913321be097c3aa83b50866061c2504955a192304a2dec6770c3651bc4aa85bd0d7646a43ad4939814a54a231ad30926b510660fb8bf90a6a4234608852720c610647ce8635246e2f948448f49127240bc0cd915d1ee524e65f281f717f21e5c9fb813f1272057c60792cb89c24172844c137170918d60fb8bf9211a3044293853525d6418a0a1c88b21124cac3c988790d8e18d40a1441983ee2fe429a908d1822149c831850d25963ad42b281d1039a07dc1c3902f036206dc7b98f49030a060ca2b810926064ddc0c094ad0f3610649ba52cb83a207dc5fc8535211a304429390630a1a561481792cb24b63dcaac2c38703ee1592965c1f717f214d48468c110a4e418c0e681ad1e924b2c0fb92eaa597431439c813e9aa7027c0c049278aaa45821f0c3bb0935)) (q (ReplayFast.packedGroup 6 0x17945b787451192231c468914720fe1eb452a89c50aba269420985270a2e3ad40cc858296df1c7438f88bf938a23540fb4891912222ce84689bc912326bc380852d00aa014c26f8891138a22cc45f89b90e3a295447588930e8a17942f485e103ed22ce2ef8566912326bc03685df00e62244235844d11662bee39889b2916723540fb87010bbe26ac296806f00e6137c4dc850b0e3e17a42ae8745134a23442939226912326bc2ef89ab0a5a01bc03984df211a26f438088911372142c45988dd11ae224c83f8a55138a23540fb8a578e3e426252ac69729e522ce4d78701004201c43f68527134a157493c89c51206082c38e9595212623ac4a18893025a48043a44891935e42344de88b300a647f40fb88bf0bbe26ac8c1867b0bca224444c876d09de268a448c6710e0222448b885af0fda0eb4293842b082e269245fc5df173922ce4d7908d137a177c4d5852d00aa014c4db88bf138a22cc0fb87330d42178a459c671227e179c45988ec917f177c4d589b708a226bc038807311aa07dc31685e720ad177e29684df133e177c4d285590aae27144d184ff137229544de867f0cf222fa52ac6970e4e015402986fb0f1a23ac44987450bca43ec4d7912524da26dcaf481f694a7466479f4a51879a07da2efc99f0a5a13ac27f89b900aa014c038807309be268c23788d3137a19fc33c9095135e18cc32594950bbe07da469c46f11a6271446a81f7079a1a54a4a8861279e26ba46ac69f0e6e551a469c6fb0e4211bc02a80530d2e467c475885f112612cc3a283cd0bca07dcaf491f5117f26dc89289ae8f3310ec73e462b8c225532129c7990c561f84aa1825290f7014402a84dc906727744ed803084a7094c2a095d48fc318ac3cc82530fbb154c2aa8c2884a714b45318a6104a51e663158c190efb15545ec462b8c562f642a8953b17cd18ae1c2862b0a5a45ca315c62b287a2f9a315c55117b113de25584af1e95112e08092be87930154a4641718cca194cae34013802630540b88c9f1909094e0be88d4802742340b88c8509ee12041e48cc7002615ac52b8a53198a15041bf8c6111d242ac8b8844b215205b40bd817711a644cc1b78b6f0e32094a27bcbfd02e2321423d80130ad613dc47491710c560dbc1b88b6f15f61c649dd812d094210140608c9a8c5705c4642921121ce32c227bc3c9198e31ac8988c4c889705c493d8c84879305c464286a322ee31ac5e182dd06f631341e48213216a206c44e85130c550f2662683c90186112c0b68171190a0e1c351879b05621b9cabe444b802605c464286a322ee31ac29d8bc3026e4b0c16e837b070e46c41588cbb049e194c1e6835d105e20cc42f87e3096e06f4461857b20890f26626801302e23214351917718d614ec5e1813706f613dc320864704a22bec1e481c30fc2214422583cd0a4a32ea1e4c16d079118ae1cf8cba89ef05c464286a322ee31ac5e1813705ba0dec009853b0fba05b40b88c85214e1b9c86243c982e242a4642417182e21c4484f8171802605c42988c4c82e322fc0b88b6f198a004c293867507921c0c009852721aa23743b490c50e721cdc5e18c6b19760b64237953482e3004c662856b14ae294c0b884f7182a18ac170838506ca05d40bc9287006243e432f86530e3204b496b932f09e642cc19f83b9172a434c95d92b30e724e0a315c0130a4e331c63a8c61111605b42d044f7998a05c457d84f706f62f0a27bc37104a2004c293877d11ae21cc85d83550daa486c626417182e205b4937817318290f265f68cc682e333143cc80130a4e295c529940919621c0494980130a4e48ba009c013178505be1b784a2802705fc3158c8510f615343b48a5514a20e043948c4d258e104c47588e91032217c8a384f7182a422c635846f026e462c28c84b902da05bc0b883c90b422dbc16c80130e062ff22d0d2d7025a4ae41c6818e802712e41f58321117646cc2d084e910e2004a845c87b189a4b1c476896302fe11e4275912f198a1c4424c8687075a2bec8ff8b6f212a19fc3348cb10e0a422a8ffd60f02fd44be0bf960f225d46960b68366a25f05fc2758b6f05b213dc60a887b189a4b1c474917111d6203c4768963225e46948498afaa34b1c0c52b8a5304b64bdc89e8cb103d619c42d982ff075a045424d512f96de0dcc45fd2a915f513de43d8c4d258e23a485586970e520e040bf862b190a05cc16e84f70c7e22fc635825115f6583c3438b6f06de331279dc1531b01329e8ea84e887a301a4371884d0f9653141e8487b989a331c43d923718d521ee0bf862b190a152c2098ca7182a331c5e182dd06f605cc237851910ee21ec40c919d194a22fc1098251070e288c57d4ca7998e05fc1c2924723622f0c296855b259a31ac09b83890c563214237930d236205b465d8c4d08260f3489785188f33295c52986710f31324e33a95be8c57329c662862b198e49ec626855718d6295c5298369182a0dfc34390a115f6324c5b74ca78c56331c93d855718d61c9c6268697193e3054a6d88e921560dfc0ea8ca715f622d4649816d211e2dba653c62b198e49ec2ab8c6b0e4e313434b8c9f182a536c0ea88eb10320dfc23d8a5714a6329c1b78b6f251a2f0c27e850105ba04dc90c95e6994f18ac663927b0aae31ac3938c4d0d2e327c60a94db11d242ac1bf847b2b22) (q (ReplayFast.packedGroup 6 0x20e2348dd3057e32bc6a08c6b1b7608d45bc85a316ca19c43808b2d01062014abf82b8810711a46e98c6b1b7608d42258d23029e25a44b285a3104a1f442f586e3067a37bc1f2873d144a046c0418cc181ea04ea635c5a316ca11a41c782cb18d649bc5b945eb92ca2d942f586e2995f0afc2348dd30de6168c2d285a90dba012418d81491b4a088c1528297219a08941208d011b760c2c6f780d112ca2d9484585eb05750afe2348dd3193e16942d48329195e369411182a5052e43340418d011b76363ca1a82bf1a8206ac6af886d19be09c404693e6995f11a46e982ed0b4616a418d8d41195e04ec0418159041a50a2657c2ed08d2374c2d185a50b52169c0809429282e08346f780870b8e0f746f34c9f80a2014c64f4a4d95f2195432f864d0b4a39f46579431058629341434caf8de64904488cdc7183e24445bc4af98dba11a43799078816b169473e8cc308d21bcc36e80b51ba632d457c830d24762db62258c9e95f3169457c85a3195e16a410791eb16d932d62d286550cbe19341618287051629368669586816b1694379924103ee293452784690cbe193436e837106de2be45b682c30169327e6a0831b1b4911a62348e33198211a43268c9f196a0d0c6868930996b1bcc32f838b213a0acc36e864d0f120c9c2d1933122764a4465a8c1916e60b0c1b78c9b15fd327e66086dd0c9a1e2423486550cbe168c2d486bd12624a641a48343252608345b98c19050e0dbc64f8d8e99831b7432687892366195432f85a30b5233041a48343041a422c949914b05520a1c1bc91651989452e36e864d0f12452c1618dc71be14a668a58cc8a5271bcc920529188d21934686526f8bce37ba6b7cd6f1aed24c666085a30b4a004c4988cbe9c3b0fb41f58e1c9adf35bc2e38d82a2f745ec71951b38b4a16a4a08517b9b6a171c704514b8b4616948bd4d9f9c6637ec2d68d9ea20735d46c14469a4de46cc1a194170b46169423492692206197c32686dd0f120a1c948914b1be1327e65a8c9f16e5452e2d1914aa52301ec8c5c65f0de6462a937c4692366168c2d29269081649bc3ab83910b3545ce5e68b1906de2e3289dc5a316f2307c161917288d346cc3ab864d0dba11a489d834b05aa4a4289dc6e50de216940288055149e13644f4913b140911a693786550c9a46cc36084690cbe1b748f2834b252149be94983790b4649bc64b91b30bca197c326834307160e0ca0b8b5b18020a1c9358ae8a527195432f85a50b52093411182a924de2ec42d18c972366179419386f30c9a1b741a182c316b61e2484e8ae905b21c146548dc718cd49be8d987570b4a16a412682230caa197c2d1864d0dba0d2c937838b071a4794155878926a2039c205806b24d149be2d285a9049a088c32a865f0b460aa493782cb27c14a463c4806aa4df46cc1a194170eae197c37985a30c9a1b749a883910f1242741438df12297452c6cf51b38b4a09342d1862f248610348d9526b897a569c9ea5249849a2f0a658c5a30b5232c28a5cdc722962de26e3cdc706e60dc459652438b46169412684070c5d48be89a89349a670a2c1054cf59a6633d40cf8d58a44f2374849520b846208d46c551658b46482c60f914b22c9482e2d1909306e6235c6c790bb03da4f5460552018d720e728ffce030afa37fa8e3c5a50b4e13141ef51b38de21b7424c519986e647aa8c5d4ab229935d66ba8d6ca30706240c180a8a2f7544c65c5173a2962c148b2c36d1b1d452e65c81ed1609422e2d185a5211544be06b9164a1ab0bd49ce5099807208c46c04b578cba19345ab4cc78b52169c663508b96ca179c5b6504f81b64642759c2db06de0be273ec64d285d37366cf8dcd04e233ba660c5a51981331e3aa911c998b168c2d2954e998333142fc85e7198133162d185a52a1e32da65dc6a71b9932c6121820a993f07b457f4c9b85b61c1412881ed12a6482c17c4c858012538205ac28b277e02d48994c758bd24922635c5a50b4618a437286dd073a31863ae840d243931360849436988317a47194c158dca168c2d286dd0c5209043ae840d0c592ff616c831e97db10242354bc3881628925cec6530cb61af25b7c7192af631023cec55b0f39239620491c691a74ca446e48d18cda452a2e8d13f226e174245fcf9d20a615dc83148b39f3a41742bf9052915b15f42bd904c90f713bc3ac46278c4a189c044455d8eda07da1f1d08d07c626ac275899f137a137c4d1855d134a150c43d88d3137122468278eb30876410a43dc3e309fe26aa2efd055208e10ec75b43e391660f8c4d2855d8a2e49ea1f1c3e30a62267a1f1c99f0a4e15ac28b805500a2137c209855d0b0211444db85df138a1a5c1f1914b2292268c33889af2bae07dc89f872511d6224c47291f524d626e22efc06f00e645ec285873908f221ea2aec41300aa01444438885228e41fc90d88ad118211b44d189c50e72137228bc99f1122177c4d5852d09be145c5ce89bd0aba1b2436384ef11a2268c5b785811112221442f907f096644c41e688be973b19fc448455d8a2e22442ef855d16df1a044d5806d00e6149c4d2841727a20f04235842a8abb14b426f85df1356145c448855d11c21eb42c088d188a24f444db455d8ef24b3c3368903282a26da28bc8910bbe26ac296806f009e01cc26f89b90a1619fc4de86fb23ea) (ReplayFast.packedGroup 6 0x1bc436e849d02c2010c32a864d0d7a1f14688485599e2333467f8cfd19f2053ca5c82f501ae4c2447d48098caa193435e816923820e3c45847c5809e47023dec64d0cba10c4295d3391a2111660ea8d1101c61b9492d90c5010644742b2887d1c5d0b560c48430822737ec22c852b1bf60b546be86f10dba044c24e443d84521c5a089c5a5220210f44a880430cba193421881850de21bcc2c5865d0a462154089864d0b52169caef80310aca0e1c45842d59bf61ef437886dd093a24c420180f10b1e11ac21382d51162195432f838f23c90b5635286f10dba12740b485a30086197c37985a9011208948e091a9265e083c4a3838d05aa50d43e28cd1199e337466c80f706364e723e2c0cd29221f043e287d1101227d415e8d1e93eb4d6c08f814f1a7d251e06186550cbe0ab2498c169084e484c0c9487d8a7a30c23decdfb084e030c0218bc11bf6124c2d291010de21b9426c8403084e030c3de84ab10fa30cc498805322f627da43ec4ab0cba1bc428e86e509b2030c2d185a9126204b403889f113da27d4a18820d128e14c448581ed1b351ef624985a522021bc437284d90cba16340c185230ac114ae2d291011aee10ec2218d791afe109c66a94910f821f4437886dd0a56346424e818d26b6515c69b452ba3aa109c66a80cd006a100c02185a30b52124c0968d7b07d614ac69b84af2996052c11284e7041a1cf46b68a250466360a295c1230252030c0289213015111666fd85a50a5611648808d7688b337ec22c84271b761ef467144599bf616948808dfb08b219742d1865f0de616a436e8d7d23e621f46928713030a39f46c990d11bce453459744599afa371c32e86f10cbe1bcc2d185a51b76381c692887d030a030473e85231ac2379c8a68bd508b2312c0fb8371157d2f566228abd06e22f5222cc03707ee034c02385e70bda11640a281511a8a38040d98e050b1621526e9c7c30159371e2d28d17a20237fa295cdfb0a56345a6bec18910f9345e70a87bd1a2d357e0ad92129ab7051495a4d17884e33ba619c6e50b46169436e84610b1e18a4934875c8d73168c2d286b88f930faca5e47bd811a033405787bd0f92031a35cc6b9243914ae2958d7d0a5630ca3c0c3710f0130ce226887d0cba197c37985a30b521b740c28e7d031245346f48d2923e64cb42d185a9041e2cbc6cc452b8cba11346fd865f0de6168c2d4852b1b0a21f40c28e7d031245346af8d1723e64cbc1078d5b165f0bdc55ccb1b166e0dc453d4931824624c243ec65d0c9a10c2295c65d089a1bc40b685230a5621f429391f31572168c619865f0de616a48a6932f17a22cbc107837123d521f6378865d02da148c32686dd10fa1e2461c487d82da05cc32f86f31cfa45345ee485589861582295c6f10cba05b4291844d07d2034c021865f0de619342d485a70dba115c42a887d1be245343c4852b1b8e267c5e995df03aa00c4091818e9b8f05cc1b891f3157114ae295817317b936ee2d291009b4b1a4c8874c2181061b9437885a5220213746a7895d984225724a8ce11087638122b9ce151c5e15cc70f44ab92a2369425584ad1a89369670084b11a9136760ad9302998b01440848cc4887b10f42218dfe9b1f1fec0bf4d23831210ca680c04f25a1323e0b28b658812142a3fdc5a30b4a323a19dc14906362d9419d87fb104d337e0809442900b013c4024cc58b52169c01e95aa995f023c06b80ac91f700dc13880ad26a623ec00593550f61327e3f387cf297131d611b945e80234e542e3801107a531ae37886dd09412f0e126875717853186025822d0f61305637986dd061a4cc25e0c18302022f025e5c65d0c9a10aa5e0c05101512db613b931a96cb08ac18d821695f31c143818af0949b033c06d8cfc926300fc8c142d585aa1934686917d08d309045e142d58dca1b748d9811b0eb50b4637286dd182a1d6a15fc5e90bce004a143c931032e0664679408381062be41bc865f0c9a0b5488c808306f22be4526828706f60b5459685a316ca11a455a81ed057e0b425b2c37b1815293604183790cbe1bcc84e48b18caa197c312c04f00a60ac216ac6550cbe1694866933105510b4e35588b11f650b466c68d9d062e046c6c4428785a211a404183790dca195432f864d0dba0aa408d875b0d7a2d92041c08305a60b5437286dd08d21d6c3ae840d1336168c5dd865f0de619342d28789073a2f340b48625050e18b2312c6550c9a1b04078806a85ab0b4c2d18083177611a432a865f0de6193436e8789179a2d9435e86c117860a1e123828706162a848cc8b1885a7020c168c999133611a437286f30b4616a436e82d30eb61d74526824b0c4a0b4416a808904160594185943516310b4e36e864d0f122f342d184690de616a46f88b6505a20b4c550820b06e60c2c58c4b658b4a2f042d18bbb18ea2f2a526c6e50b46169436e8c610eb525a62d285a9047a088a4b2c11f009a0fb493e49319a6e06ac67b4805807e16a42d3809f020600c22f5c1730a6a149c94b42bf88d21b9432686dd0bca34343ad8930823716942d480b58482088a041c0b5149a379473e84691ba6327c041811b2406462a08dc4690236374c64f89672315046e3798dd30b4a1b74185830d219a2db2041c4690de61b746578d410106112c1864083857e31ac6dd808301a2035c680933919bd)))) (q (q (ReplayFast.packedGroup 6 0x46cc6ec45779bf602a4202864d0cba017c21886b908d23894674848500d6010c0278299189a36b44f08d4a88d3193432e805f086215dca618dfb0152101432684930cba017c21886b90aee0a649b58c1523d2169488087bd090a01ac0a68dfb01521014326865d00be10c435c8e3319de35ac70480d508d115de40285771261267606a8969813a25469849478926337ec054849300be5594035480580d615c47174577890a37ec05484050c9a197402f84310d7203cc03580432726515c2bb8ccd1a1e340c67983ed271e08e41168cff28d633ea2bbc48500d6033c0a680371bf602a4202864d0cba017c21886b9033e069466882bf1aa2350ca4882972386318469d44859bf602a42498d2e88d30fb422c405f81d616a42d193191bf6109c0548405092601ac02186f30dba0c44402805f26d64714242805100aa11a42bb89311a8a33cc69c8d4108760bdc4a2493180d60534458c85526b515de2bb806a88d30154029804500a201ac24291ff08d215de682819f1a8d11a6035857d07d236646a58dad044e356a02fc06b100a05346fd80a9092616a42d1931908d250d408f87d30faa20a4458805f126215f42bb8d991bb2388c11893931c0601344a3c3e9232524c66fd84271c2923361f6919280bf37ec213805f00d522c66fd80a9100a01ac0a685a90b464c642499435023e1f5441484271162017e02f80dd090a375c14c83371b520c5c14e8df4916337ec054880500d605342d485a32632124ca1a887d823e21563e79466900b37ec05484930b52168c98c846901d6109c202806b008634a4693857d01ba2014028815f238e47140448d251a42089402683e91e7520160358dfb0152124c2138d2701ba34a42be85a90b464c6468d8d15100a50d469089690462347418d9190900b01ac6fd80a909264dac0cf8cf08ae7168c2d48db3263247a2269c65f0b4619342d48d331b1512ae8d987bc88b303e43db422f895e139208dc3f508ae473427240a980d637ec02186f10b46169436e80a9080e12749468129282e046c2138187017a134c22c8a250c5a4364028804f008a014c39e86a510fa12141178e0d1b2e38046838dab07d200e421d9320845f23346b181971a8d046e05486f11bf64a34a0b86dd093a048c094840700d61974326843109561ae447d822f1b82370c6c581550af6046c2b982271b4515ce20386b91b82169408d813b1b46386469e804b21d620146de422f8de21b7424e8123025204ec6fd80430152101c37886dd093a04a494694170c9a1974218822f0ae601ac35c88fb0956169470c887d21d6215470f422f8d72168c2d28225241608bc114862d1b1a55cc6c44855a83221541388d991a72364c2bd880490ab50644ad80b307d6470c70187e70af6072a2b9c06b0152193432e84310de24a346738ce90af615ca402c3eb0f8915ce6fd84070d72336ca0b8cd7045e12ac2b947fb839652d415c457380d605546fd84070d7223ec2d2910119c601341f58d8081531bc436e849d0252048c09d8dfb0ae61bc494685a3084e197c2d480a90ff64ccc10747fb80d6033c2d28dfb0806386487588b110fa506421384ab0ff633b46738ce919a2338c66b857b095e08cc18947fb9bf6109c255806b019e16942d494910f821b8c112822323d102a62d28dfb0ae6100c70c90eb0de21b7424e812302524a34213806b0b4616a405488050ff650c410740a980d637ec21384030de21b7424e85a51c3243ac45889310086168c42a87fb087e02a242ac06b01aa00d42d28dfb0806386487594190b4e109c02185a9009e039c01880890116089442a4931999a3344402880891f7036c06a8cda90ab21f442a48b19c3a38041fc8e0690fb05540a38d4890ab1ec48e180af19a220260cb8cd28ff712aca0c8d0f1a0e342467c8ccd19e6340c1fc81550af608cc06a87c5895e0c4a2b9c06b038a166c0358e0f0caa19342b947bd809a012c6d34573933a05fc35d87fb1c65134e0388458895700e401a8cd6890b0374a194469806e00e468d445980861bc432686dd093a577c091913285ab025c06442bf9aa20fb46a24097812e027c0c941138b4a2d8445882bf0bf22d9a035c11300d63612168c24d21e90a2665d8e3280d737ec16a82890b1e03c403584050086202423542898cba193421880e91a22025c064406b8f7a2f0c249840518661ae421380430dca1bc432f86f30b4619342d286dd00d6518c317948300e20894187828910aa440466382d10f8a1372168cc4d032501ae5e18493080a1ae421380f1211a05a422c85a30b4a1cf427790eb00d618b41688225048e41dc234944f032511a66aa8db51bc2197c32682890de61b7418784691c123734a1a84b114f911a618d81491a5633ac6e28d9b05ea03dc9d2912e80d719340358051009e014c6798cff19f60c6c4b942d59bf6116426982d508d247e468844698b46101c37886dd093a060c8548c330dca16943ae862908d2169488081610dca26cc2b2844b090a12ac6108d4d171e376c18d8dae89a7134c688857303aa21f2458c5a516d22d8216ac65d0de2193436e82d490fb038c92d86e5223a1f1686285648ae7075432686550d76267471985731b1d0b5616a849c89a726746fd84590de2168c2d286dd093a1f142c6910109a651942558c25184e310461547c59bf6100c078846b0806) (ReplayFast.packedGroup 6 0x1282526cf4f1d123c2a517d3d910ed27de235842c8fef089c3fb49f58ce219d448d49e18df64fe24e3c1d5032926764ce89c70a72273a4cec53d0a9e27ba4b4c969140e14f44e549698a6615244e74931a392153c4e948fb93d6153c4e54857858654ba404c03f008613ac24d48058a9a151c50147bd86fe0b6c1b795dc8eef014c02786650cb20ac235cc5530aaa272232fc54d0aaa2732295c6a707ee0aea242c48d092a1bda090c5f90d1e19c438e917f11da526438d896327e101763a1805c822700141d6865d0c9a10ac00484850aee062435c81870a5616a42d19319000a0eb40c480a922061bcc0c3865f229a35cc32686dd0f12169414c84d3022635bc09081f716ba0dbc65646b9890a15dc00481891ae2034467b812309a515de00283ad18d514ae1438d5889a700f42d485a71a01121600283ad079f197432684328013035406783cf19ca33340048cd129862022004c0d5079e002467280a919da033c666829919b2044c67185c709a6013c626848489a700142d185a5008228bc2d68cd6890b03541e78cd3079e035400480cf199a0a740cd8ce088d300141d68bca879f033c29542bf8e520b7431f41138b4a169c9bf40a988161ae2035c3a1079d002647d9339149900166fd806b0012001447d842702250016713806b015211a40028485001215c43bb82bf19de26742bb8225046e08cc269477788d21214054806b0eee2674675939319c51dde03584690c9a197421889f7033e37ec05484050eee38148e38d4c8eef4e4c6a294571ac10afe03580050ae202a423482bf090a053401b804d0f620fb4677899d0aef15dc3e087d126b638bc6aa94571ad515de03584850c9a19742188cef133a00242d185a929224b9413489e10e263732234ce271bf6109c002806b0afa385215fcdfb090a01ac3e7809d000a0a249ad82bf084e11a46628d470afa352a234c00500d6358c2be8d64857f0014054806b19d2334c668857128ae33aa002c06b090a053401b80091bf6001421388fb08d21ef415f87e70fd20a2466d8c7519c50afe0358dfb000a109c00488fb057d11a60358dfb000a109c00488fb090a05342bb846928ce01ac00488fb090a05343e78289023e337417682f5282e335a234c06b1bf60014213800911f612140a684688aef01ac6fd80a9000a109c00488fb090a05345e1846999da519c144d1c30f9e32140574005801219743268431022611a400285771c26372414482351bbd15de00280090eee15dc11c82371b711dde6fd85a507ee0fb468b457782261214a2a806a800b193423481130cba10c42bb8805000a0a263bb804d07d20a22402c0090b4a16a411282231b650a260358485029a11646ad8d69198a3542002c57705120fa402680a902d619340048469022637ec32e843100d612140a68405008602f4872857308b2356c0028d5d198a34f2144c577051202a40b586550c9a002423486bf022637ec32e843100d612140a68405008616943bb80bd21ca363ca10800509d643ac6de47779bf602a4202806b1c0e4e4c8e38968800b00dc1fb86a708b6215c3e880048aef0a24054816b0caa193400484690d7e37ec32e8431080a010c2d28dbf1c2608dc05e90e51b52012c2bb83ed1bfe43ac2758d8e8aef01ac089864d0cba10c4242814d08b2356c6b18cc51a8d0a2670a85a51bf602a427790eb0c9a13fc0b58655001211a435f865d086210140218289193202f4872917a88d302a46fd84690eae490a234c1131bf602a420285a30b4a1ddc314862d09de089412390eb08d201ac242814d039651543f383e90f9e15da234c4851bae365464f84688eef002432a864d0d8115de2428d9329723752234c11300d60afe242814d0395044e004806b01ba036c6df405f81b6072a004cdfb0152124c20280430cba193402f843101e61ae40048d2d0f7a34940898239045a3484a358d1c822701ac0048dfb0152124c0898d2102a6017c66780d5006a1014326865d08621ae46968469009a1dda089c06b00be37ec05484930012333c06a8035080a193432e84310d7234b4079804326d647146788051008a0154a488d151a4a1f040a39368801311a46fd80a9080a1934249865d00be10c435c806b0de6169436e800901aa033c6768ccd22020a649b58ce319b230541878cdd0b8e335c17a8b5308c213fc0894009801215dc03540099bf6017c2d289f5126200248808ce2801327d4498880500d605346fd80a9080a193432e805f08621ae4021899d292202bc045800300121edc4fb81a3057e01448e391330212358215fc5a522020afa4fbc0a91bf616944fb9101298635824fbcd032726342a4facdfb01521014326865d00be10c435c806b19da2674a4889e19ad2530c68749699c56068c6a84931809a01ac0a680370c9a37ec054865d00be10c4079840500860fb44028d5b0f621edc3e78009023e02bc1768cd12662014466b91c529723372402c64d1bf602a432e805f086203cc2028043047208cc116880519ba51ac66c48059bf602a4202864d0cba017c21886b900d652449728269196247a414c8cf88aef05349a3846980be01ac242846919d203543de8e030aee25a46b247bd9b7637ea2bbc06b1bf602a402f846919d20354202864d0cba10c435c8e25090a053401b83ed0aee3424a4887c12386517c63082391b5a)) (q (ReplayFast.packedGroup 6 0xbfc1ad83f3046a053c22c478385b20cb40b8430b8e320c2a3b1c3f1075d1aee01c930e86231c6417283108cd30a1414581e10419198e00b8089238a092c3ad463d802e0144331430d8e320e2c184830d0486078c105462b802e04b438c830d277e1bd430746138c261aea26dc03b07de48fa259d4f106a90f7e3259214856b4f540f690bb20e105c638292e081073e9c72c82771fcd01ee38e874880f31a64315407786e21e3a03ac7192165010e16c8c14808342ec83f8541217900fe2c4842c807b23b445287a480671ca47b9401b8d1e1aaa00cc3830731005e2598019211a005a00cc04123de260a00bc077002e010c019803f287e04f438584b3010601d400d804100f201ec00c89ff147a533444d85c30bca182c52d864b0ca619a434190cb07be1a3c497803d13760e0c15482b30d5622bc83f919f1782284201ec68f236a571447688a5007a1aaa00cc4b3003205c402091ee803300cc3858043007e50fc259808300320ad447484db2246481c4b344db8106136c34b863d0e52010c019803f287e1d9c020878321260b6438188dd23b211b43b1894f13a6182ca6644db81061ca40218033007e50fc3c5807700ea01e403d878d09b6020c394912906fa1e340218033007e50fc44d87e110091e0e019804311a6226c4da92af12b10ad60198083008642ac8b892732126258444d88d2803319d403b8017008600cc01f943f027a12cc041801b008201ec34780190f060dc446994cd0c1617941ef803d0d5622bc83f9207129d00f601f803d0082010c15a82b704de09cc7268e431c76393c1f389058092356a3c1c0830d1e0104ae291ef11a50066041868f0cea09a43948043006600fca1f878b00ee01d4020807900f60bb484983730e06237c88794f9237222941bc80190f06533426d478381061a3c2f286ab05661e0a00cc0330032010c32982612aa626b23c1c03301061e2c03b80750032010c03c807b0f06554c26d47838066020c3c5807700ea006403c807b0c960aa4111860b09b724c44f944b38f0624140198083007e010ca1f870b096625d44be87270a721284236847b12f242344c987010d8912ce0218033007e50fc26d89ef01061ca4385849b0942137c236847b1226246c42e88e90966253c3c683c30d4218ac3478a1e9237010c01f80330e16128437a846d01061ca42ce8767211a289c38088bb05b255ec4a544db81061ca40218033007e50fc3858767133a136c47588e910be246c52280330e1600fc0218e0b008600cc01f943f13fe020c394803f00864a7c24d491b8b3a00fc02187010fda149c250846d0dea11ec45d957b05b2252226dc083008600cc01f943f133a253c35080830e5200cc021803f287e006c03d91230f1a45fc34b84db126a246c4b0c9b514b64abc8498958926b291401949058066481c04189050e5200cc3858043007e50fc46b907f129e24d44b0868f0f1a259e6d0891292c3020c46b907f13f244c44ed494f8106267404187290f1a44fc34b89d69227244c4f7853313d524d6021807b003600cc01f943f0d3a246e1ed862a922714e42a28a06920b00cc021803f287e235c83f808312ea44c44b848fb882e50ea469c94f255e26b242bc68f0cda443a404c72918051e0e01f803d138d0ab6156910b054d05c642b891a806705c4041803f007a0104021807900f600cc8f788d3146d00ce0b8808311f61e2c03b8075007e00f4019801b0082010c03c807b23de126c2168783101211342c48633146627cc1ed89311cd64c748338efd2076411c0a680d50c06516247dc171010600fc01e8041008601e403d85ab11a7126c216878310121624319927b100a46ac83348058f16201447d42f9865a0b6417c48c78092481226dc9db226a24120b8c1710bca1c4426d48958a7a1a5c88747118cf634320b8c083211a01048f7807900f6136c34e913502e205fc51b8a6513be19c471a8a0d126a28947194171a11a01048f7871113ea22544e789130d2e30940b886dd0e32437c4a5896906e6526244ac04123de4234021871113ea1bec38e803f112a1d1426f849a912b1bec46488c722e241fc3bc8527184a05c436e90df12d229544e547118e3a00fc0218a27147a24bc4f286fd0a7a295447688eb12c6224c25e87452376258426f89ff0e32225226dc07b00ea00f402189f6810700fc020807900f62cbc26d8a690106298438891ef148218cc37e8999211a29c4501871912ce3bfc7df82f705ea234c9084a0394c229a402091ef00f201ec3198711007e00f40218a031012126c250842d08f6162450a880520cd280e03b803f008601ec6104999965e136c534872313311c4603b80750082010c03c807b0bca17e4a6691c881072cbc34e8c270e321c444b38a711406020c49a8783142a149c5154c2789b6309603b803f008601ec24d84a10f064f1a610c49b278e1282501cb2f09b629a45018a410dfa48bc4cc82d9065a4bba501c04100861c5433b85c2926b05c486f44db807e010c3858da1165e28544cc8b2f008247bc5208a4514e21c049038a2b0a4e010c01f943f14061cbc297846f0ed24aa48fd893512ce0b6426d4c158b3a476a5e1c4e10e421d225e0c03f008636825c7c66d0efd2cbe59790c48a2b465c323851496d306cc0d58f1296c33a3c0d78e7896a71bd42504b2f807e010c55fc6d90dce) (q (ReplayFast.packedGroup 6 0x335e50a924099ab451c9cf816d02fa2b5c2a6851908262af2669c6f709320eb400245558aaa2af2668c7212242224c97385cd094e1d122d8c6fd1102224c2d8874703d60c9c1854ccf865a1c8c3a44ccdaa4623b2663c94912013316123824d061d32ee37a9074996329fc1b88b1e982b0b6c60a4cafac46127264fc4ef09d605fa64dc0f921a9321607b942698eb00d406b919292cf0dbc4b34c6b8b461c2437b4c678d065322295c2370a55317651a95368c2f13fc92281d686c71ccc30b836288471a4c2114c4d9e7215ec79b4c4b83a207343134c418cda4c54ab04c3f817a0222619c1fd01721262615c70b09fe309e398875c984b391c73384af1cc530863b691372261300e2a9813722ae2e525e0c1d51c352e562a990c0921b11ec48641d786960d240eb882d0b352dbe06b82291b6232ba597d42b05ee1fd43e9843491cb08a418d82f12739005e00b88e494e3005c8c54627802e189a31bc0170c6d0f2600b83c894d3005cac44497802e125a532c01725ed298600b95c8890f005c2434a5b802e5452416c0171059148600b85209483005c8f34a3f802e478251ec017227128de00b94b2946b005c8e24369802e0da23aac0170ea9029e00b80a69467005ca0144f3802e13ca515c0172779289e00b931e8907005c241460f802e183a511c0172495075e00b81d69443005c90c47af802e1eba3bdc0170ef5287e00b8dfc9433005c8e04a15802e41a2508c0172281283600b9158940f005c8994a03802e43924ffc01721b100c600b80308113005c04447c582961f124fcce5f04e23ec24fbc6f12c2e00124fac59d0e0a0b6445d49f38de21b9c37686df282527be00b8409234d27ae91081b7034a3c5a08dc14b095e10ec08d48cb8a5e232a4a3c04d128d256633a89588513035414447c9809a1f2219dc22b067527961708b6e8c7f1c9c31f49df8ad631724edc6fd24d9275e38a92f893ab1c0c97746bb809a1aea4e9c36d19351e0633a8780874f19641d348358d2a20d24e7c547253525c637e8970886b051421a49cb81f2509a035c3e700d51e7639c879c938f0e1c51144db870e136a4dac719172926b638c93be92c311e44b048e78d02239a4cec65926e9266638c94fa93271c1463349838dfe4bc24bac71d29d925c638e94ee92d300eca2c46c58a661b1226dc2572345003600b840d049637f2003c0070f8202bc001800d09b5251e06e894692cf45c485582db276a18ec1aa49238e6a4bea05cc017078211fc8ac9141017210ca3ccd13f25e6261a2efc73b2a8d1246ad79155278910ae23c84ef10f506fe0df89990bbd06fe0df85df082e10ac8b58a42885710ac0df908d14ea177c029804f082e49e4a53893702da05f44e2951f06f2567a215c1bf145a27a42ef804f00a2298c2288eaf1e8603140d584171eda45ac4d68992837f12444b3853d12d2177c02a842b08a2105c84694a712ea1e644918579037e10ec7cb41bf82da013c745817d07c60dfc0df91609247013c49147998922259c21585df12d211448468417294e25d43cc844f08a614f42be81c7033e06848b088e922e225c433d955700a6013c74c8045004201c493c820b1d2600e411391930fa6061c9ad8e7292e3297c3f68a348f331e642be897092eb05b40c2927902fa555c33d8a5f146a26dc4ba892892e3015402780511cf210ec786479980aa013c02887991e71248e4b88e8c885725a44b38983133a177c20b94a702fa49e40b6908d018a124429e8051133226b433d9557085606141d689b5124628fc48f90ef135d248e49189bb937a299c07f8996936b06940db8f0e924719c4380805500a6458447688e912c645c42d785b32422179417b95e91246547c1f193bb1285248e49585e9124526b602a8053008a014403880730c66415c81f8f431faa0fb41168d5a933b177c20b94a700a2264a4ccc47b24a625842b349939e863bd40cf81831f31260e0278eae92fb03dc0a293968a1308a428482b892f31b6436f84d892cf25a42ef89d512ce11ec854816d24aa49e44cf890712eb0dfca8f496f87020dfc4b7497180aa414c21d9044912301540288481112125a62ef841722d512462ef927b0922159a4b0c05500a213bc448c73509b1145e38e93ed2b29124624089d100aa014c00e80512152124426c873526ee26040bf80ff0a2e26ac32586530706446a28bc1872aad1246037807100da01cc20b916b1432155426f84ef092205fc8928a208923105c854848124f601bc036807100e619ecaab842b0782124450c80c102da245c92a8517213e0dfca8f8a288cbf06940d08e7e8bbf15942ef8a2d142e27a429888910a4e423453a45df8aca0154027865f12c2177c83189cd0a4e259e84689e692c3197c2b28055009e177c4e8489180aa013c448495984a20dc461f920e861f1c64187494f89864a520aec15d027604fc26793a28c2b1854886494b84e632ba4a4c017218524d652480c908d6028434e94ae9263005ca3b46bb87da1aea497c405269d0ec61d083e70761246e1f7803b01ba054c3d84913806a234e37187c1292122be3b982e127f921fe040807f0c61213e2e6884f088921ee385849c900b09dc9a447e18cd61c84270887e8f1f100c24d44598e6a1c2c43d427b86da094416d81ed0e0a19cc46f88dd11ae258c400880f2176421c13d93231d66) (ReplayFast.packedGroup 6 0x65421384a08bb7338c09682ed25ba26b437a85db1f0a3b8c06d814d023e1f3c3f381cb1a063c9c0cb819f1ebe3a7ca6190030afa4022681c12d1a031c6468045dba5ba338c2ed8d03029208d437a812d0e320bb40ca84a119fa109c682803719e64d6c18d87d31efa3f3c4a38fd29a0b3b2c7798ef90afa08d47698ecb0636413a681cce3211e338c94182ed046a338c681814f023e1f4c01b92dd0dea04b438c928d094233f4a208f151e7a251c2138f4099fb015467e4d03a5ba1bd44d6812d0e323b04680d1150939176e67192dd0dd204b41848053221243342ed8cfd825a065467e818e99ff13340a04cfd8dea04b438c809909420e9451b4ce399e2338a67dc12d0e3232bca43928c99e3014c09681d1039a4b7418490cd0dd21bd4884823b0bb602241e483fb2565338e8078cf10566338c1768cfb19e60c6c7ee4cfb825a3bfa67cc15b19ef26b409d4cf3829e4e6c08f4cf1839a26b409d8f4c99df1a0c4aec7092161248e4ae892299db0ffc262815f0a1533ae0e8808899d3149c5c54ce78a6a4f4a672c3ef07424e1a671cce319ca08dc1148fc699cb338c7e0822d1fbd338e1158239046a3f0a670cfc904523f8249cc2f105ee3ea228dc6670a3624e266ed3730761336e0a9909899b3057c1e44cd58462522a41cd54106a21f5441c837498071c9c6014c4d89c2273a61fc73b09b130be2fc926a98473c0c7a7819f1d09308661081b1033606b473c4c21949a06640cb8e7a95932d845648197033a39fa5b0cc2115922d82610ce831e0206e47a846358c6a02b25b4c14f0f6d2d3e73a843b1de1001e1f780068107020c4fcce5313f12d1e1a185bc968b0ed40184b3b8c521004880950895f31a549eb47ab86e2094433a87ab06a90afe0b982be9263059c078893080ef094403b427b91be258c13d84bc95e71a3c578c25106e24faa00bc04f002d2bbe37086f509312bb60af823f0792088c88594cf0bb52bae01b94248537038ca8583da80231fe4424801084ff077c14d80530b7643cc508827e893f0f6c8ba847d093d2b7e9d193fa95af4f6c3538c2095a71a84a8d4acd82660cb40094ac983322da255ec1e70445260e3c58a9713052aae16d82dd1631260e4c18ad4952f2a5c299853915912a5e56e852f15a518de16d8636950703940444a7194e238fc06b8ed894e3036406f8e3c8483014c1208088945f078c10742b585b60db415a49df84a256ca4c1c545159525764ae85330a722cea4aecb470a8a2cf2491cb5b169e14bc5a2486386fe218a48fc17123ee421a48ec3811515246639a938a91b33d6c7b686a71eed09c61388e5c913f2e441be8c4290c72ec41bd8c008c4b194c32586248b0707142c148618e520c7a3c2c53f0a7630ba388c54118451c1e6a7895d13be31e2368cb8d05b22cb231bc2d915190a8e1518a490ccd0c361d6846d0931076e1868aab0706076a2aac70306de2c92186c1db06f218dc579830d15be155457686c911d623a442f9171152e03fc57786d115e2526c541812d0e160d0c83a83090dd20b8c389875f09be13bc56689cf0e222b5a368c63715e62a5c07f8a4515dd155631b8af30da20c3456f81db06f21e14474870715e2259c54183430aa91e1631b8af329be2a5a2aac719025a4b7418486e905c61c4c3ad430d8c6e2bcc2aa8a83061a2bc457c836f164a2a5a186c67906191556186855515de0d0ca0045558c6e1554579430d8c6e2bcc18686d195de155607f8a96861b076c1bc8aed0aaa23a45228af112ce2a0c1a195f3025a0c322aac63715e615540ed83790c6e2f9457946c98a822f9220ecfad1ff20bd4773414386fe15040b981428837106c20e80308c2f0b8c10541db8d92185c56b8a970c6e2bcc3688aab06fa076c388c63715e6247c854927b02da05ec29690a506de2a0c1a1862a8c2f1e140ed891f0a4e185c56f46d183b61b4456f891f0c2f075430b83968da31e1436887108f0b2a5c31b8af3070240ba0edca970c6e2bcc57780ff1556076c38841f9a2ba3cca0edcaef152e18dc57980ff15561e145788767070215346fb88a303b623ac0fc8983150507c60ec822703e24cf49ad4711966a2b5a368c5270d9342345784637a46e491c2968acd0c6e2b5c2ac8adf157a1b44576869121922bbc27090c50e6e2bac1e692710bde1b2443046d18da22b3454b92470c6e2b5c09b8abd0ab22b7c397852d0b8a0f3438885e50eda227c33d87e310c612dc26f84e121522bbc0b6915d118631348eb8379037921de7a593f720191fbe11a8d808c6f11bc55e84130a9618dc28c816d02e60d9c5554637952e21dc42f863715de1c84237854b026e12e41e686d1873e2baa31bc6a308de104c2a5873129d645441bc8aab152e05cc16e81370e5e1464517953288ef106c31b42338b0a23643bf41f985c24cbc09692f503f24e7c0b6928706f24b5c48f8a710ee608cc5778923068e2b3454b872721422bc49958adf293e13fc0e2849b032a11d61dd8c3e84670b84997928706f21c742a6879119aa23a20edc6fb11d6224c38e846d03b62a0c946921725ad076e38e81db0a4e14cc8d292c083b711bc566847708ea1b5436886fb11d6224c40788ed0e3a1d9456f84eb03aa2a5c196962b157a1d2434b841307f238c417e823303b622acafe92de83b7247c48c891d03b607c43f787a30116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4e94686f506824b7204dc12d0d4a026c21582d3018206540c985b50eae103427f850525ae0cbc18492dd135a091c37a862d03a20054044818111aa4fca2dac12d077332ec94642d385a6026a0e9c1cf03a60222169c12d0e320d0c83a83090dea0b8c25085bb0e250ae6206850a845f15f47f7418d8cda1bec169410d9d3a3e040cf8f2281371a9404d40b79eb63c8c0d78ff481370434206812d0e3224543198631016e05ac0c684a10dea11e497a850b0b6e07fc0ea809a831b0434206812d122a18c435086330e3227dc9ab85b525ea0ee4377822f014a064a05bc12d0e324b7418486f50571000e0c683430006063405b84790dda10340b5850b03aa02dc37686a5000606349b291e30dea04b497a85b703fe026a43ec66d0cde24ca41cc38d2b411bb600186a5021902de001818d0d4a4a349b280b7060647ba05bc6a5025a000c38c80b709410a3e52d83aa831b21f4147409b8de21b9c37686a10c6a283404d80a50319176e18d87b287731ba437786330c620ee43508635013628da147d2dd051e1a94001812d0612091c374840d05661c642ed8635290a18b231ac6a12a8d17ee7b68adf1f31176e1ce816919d50ae69ab84a0851f1c64147875d0dd24b72147c87d0d4a000c09692b326ae0c22117c6e9080e551c51b83a50772420c2f1411d829e4e6419e40a384c6028c1554117a5b20ae2086c12d251a126c37a80b7a6ae4bd2032c2e50dea02dc3074003856604b417685db00ca2364001810d0d4e3bd407c811d0fa61f0c147410d85da39b477f80f9023a1f4c3e1894b2045000e2ed806505662364001896502ce04b417680e9045e1a9c11b8ef5203200dc07c811d0fa61fd40868f43028a045c31a8245079240fc2fd84ac8c6b406477a871925ea33047db4117845e1a9c09685db1dea04347a18145009200dc4b29019046e019415988d900060bb482683f9022e17ee15b8839071a40aa086c2ed045e1a9c09685db1dea019415988d901f204743e987f512ca03a400180510c6a17ec122810d19f517ee80c8ef525ea0c445768fb6845f259407485db00ca0acc46c800302ce04b41768eff01f204743e987f5108a08bc2fd905701be3d3466c8245079241241f49389120a40f41148405125d33668118eff0e324bd47df8cc18dea09bca158caf125f280c83745fb845e0bb409685db1dfe019415988d901f204743e988450fea2594074800300a217ec4978cc1048a521c66c840520924e2481e4cc1a0463bfc97a83111f7e2bb6171826f28562bb4837492f87d20fbc824892f207917ee2ed9056845f0bb409685db1dfe019415988d901f204743eb887112ca03a40018167251a126c37a92f5048a17ec660905720ca41848248f4d0af205441fa822e9983259431ad28d08f211fc9fd45fb80aa0fec0444065800625940b385db025a061466086a7046e3bd4732901901ae09cc9098f43120a18d41f283ed0bf6023481f80651d5e01547db80e3048a0222660c2ed1cda3bfc06b902304e602cc3e087d1086a04746608f4c95bf065c7a149658bb6435c681812d0e320bb456f8d090d4e3bd482989650ae240fc82a83ff097e0ea2684d0570afa419256fd0d71a121a9c56f8ef49a13435c56f8efe9a0f2af486692f49a0b09cc0594d038bb604b4176928d093611e48ba8d030d4e435c77a903f12cb00dc11b80db029a2592681c5db025a0bb477f90d715be340c2be857f20b5340e828857b20950f6e07b8138875345d41ed83a909411f1602487c49a033d340cf8eb898c33b0c0cf8e748bb71a942ed80f118c22fb4678c12d01e2573424d4c6183aa176a466c12d0e322334204842723ea030425086f525ea4cbc1228021290d233609692d48bb7000c096819501da176c204816b19c61bd48fa80c125ea4cbc12280210111176e0968047a5aa0652001c5db0d4e000c0239004895b01344664047808e03c435284ad17da21f49464adf829a047c87f805e895b000c2ed86a7095a401243ec6f525b912b6b07856b0e3204b44fb80030bb6011c2c7858d1bc63b949bb9007201a2b7c1fc8f2901ee12b4718462b829a21f2147c6a70566399480c894b11b1011e96e86f519c5000e2ed82ed046e18ac67992dd0dea1a9c159812d0e321a946578d010006032c235839d19f233c47a1831b1fa9000e2ed80470c564b7437a812d0e3212841768237029e047c3ea8829067a18043e987c30f9e00dc353828f2326318402680031a06338c2138cf919e2391478e82730159340e96e8d0319f233c478f4d0399fa3e52680c2b32be520761fc941c8c57176c353804725ba1bd409687190942340440e862b025a176c353804725ba1bd438c84a11a0220740ca8cf119f208dc1768ec302923bac7208ed504e60c6c19b95510165340609692dd0dea1c642508193084e3bd2315c0d101ae38dc027809f0c5520760c284271d8d011e0a980db0bb608dc1768047103a0a3e08f89050faa1804147481d8d4e4b7437a81c519c607140968195033e4ce47384047838a04b40c792dd0dea0b5c4d6815301b607142ed823705660bb40b68d01006e047c67987d30faa1f3c41487e7067a072c391860118c2464c02680471a060e4c1bc8325103a1f8c0e1857119fa3ce2680d2dd0dea04b40e285db0d4e34046718ebc9a034b7437a812d135a3402671c12d0e32) (ReplayFast.packedGroup 6 0x4dbc7fa498393062a5c5744d3f80aa00c450683a5094134f638a93ac9a7744ac896801a8553192c32982a89a7309bc1398e4898cf090c690441b883651d2101c20318cd34de01b91069a674ecc3564d278cd619bc0ed4d218c2e08421efc3df1ea63c5c0d78f9e87bf0f7c0cb819d1e9534260c382d299eb0d0c1ce4b61834e068c74045c383fa170a01fc03f248d2b2678b8f9f03723a42166c2cf059a0052499c14d02a63b9224acb6115920f7e78381a31ee900fe67a8933030e24cc1ef8493007e323a246c40908590f7e3528cf51266124c21684ff0a062164a61873107be1e6c69384330ca61dbc24a83cf091a1bdc0818361025a28e4155470f8e1e3e2a182c305048e4d62499cd33267224cc2c58cf528ae0e1c35d49339a661a944998387219233d4a2b8d21080a342435d4d33a1921a946998589257934ce86481951a1210142164d019a023e82696cf2303423fa2694c0cf01aa38e2075c0eb1f3133d667a858b1a5254c4a3282d29a573e1c78b831b1efd34a667a858b031d24be8d8892e9a4f105c2b04d25828a053c7944cf5a1521582647cc8f13e50a1e1438cf49a43547455f879a9a3f1a241454d1d828e054c7944d1b9e9a3c8c3538f429a331a9c8194d17863a0c6c7fe4d159e663c8418b8f289a23059415c45fb99e223640cb85fb0dda1a9c7a645918b223d4c78b81ad1f21342e72c8e6d0d4e39922c8c5911ed20684783459183361642681cd031dbd34262c593709a073bfc3538ef499fb06647544cfb848e473a169c2d319f63a1c0cf8f0699f706640cb8e808cc703943314cf1a1ae3e02472c0f711c90e9e8f783a722d52af606f814f12d10c3e8668abd061d0e9ea0783a68c2f185c8784ceb94222d1457646178c2e0c22671ca3721e12936a7b8a4c99b305ac1a64cc1810e4e0265dc15312d1026e125809a98c3054c8824c238ca24a72610c64b2b392d76344843096a70944a0f48c58e2a231200ad45d00292d3e35182aa9623529499c8192919b2334a2d8c6a92131a9448485f916b92bce580836f15612bb60188a0d075521561b783731545027642a809c95bf1c0c7d94a83881a463a538cbed08592936014952a93ef06544f9c493085924161ff922880cb019448249ef8dc22d4a4b2c47f08f6562a499c40926f924be35185f4920b29346108e83036e3c023fdc0db0ff52336517820f0b521bda41cc235023b0bc408e45ad807216b41f9918c903b171c588423d80a608f404446ed8dda3d6a389ce9d1eb606ac79146ed9f02065c79146bb93d63aa47c8819f1e6518b6329825f04ae4aea294c14f02a2401a24fc0d9019a3aba23ac03728450fee11c881c87a3009c015818086733dd475b81b12061080606e8904802b00540c041fb9cca5144757409b809e2a0a03ac7d30f865242032cc21184606940d08e768007000c096806501364a3406086f508f206540c992f525ba36740fd839100ea0f4204dc6a50136102410081d505ab0744235409b80ca026c100938d03a207540e6812d012e1c641c8838f01824b5c96e89ad03261ba437a875b195e142c00a8a1f030250f40df4201825a5494032409784020cfc1844075809e025c506406580ea0194071812d05a9046e18d833880cb01d435281d500ca33c405bc1d103aa2fb2032c075025a0194001871907f6127c946847913e611d405b811a893f04b40c98003288211d405b8ede88eb000c72c43fb83aa04b438c839106a24b7437486f5218a4a3465781bf143d046e24d811b07f6127a1e8cedf1cb202de05b87c10fa24d6c791411b9db63b6476e857902350d461218249061102dea488e9c80cb01d404d818500ca18b405b88cd06a102de1c881d5000604b49dd928d26ee11e405b435180ea026c032862d07220754096818500061c641a88caf09da1b9c23d80b793e620e42b180b686a301d40e680e900ca061404d862d072223641c692b9000602241f183911fce0d448674075825a01d40ca432f8a1e14a203ac06500e900461f6801085a73d4c74881ab1e2d019603880650b6901d60968075032903ae757819f1e85038602780e1011101d604d812d0e3218b41a08075009e038435d808923ea4cbc657802b08f64abcac5407585a6000c23a810d025a01d4169809b0c5a11d41a0834305da03ac1c583c9065e0f443768712920b033c75747139e2e3a440db8f908ddb27ac300d02f0afa40aa1e8c05902fe1bb401b87131e2e3a447d08f991f2e051430086030bde10ec06983d08ddb3184766432f99c627bc37a832e88eb04b4188d441031d01d604d812d031e18b416980032c1e13f4280930300ea0c0c197808901d603840864075825a1c6497a831100ea1bd425084270d7611d42cb85592b151aee027806488eb0b4c280812d0e324bd437a84a1084e583c0c79303013618b4001810d025a0b4cb07818f0a024c0c188807525ea1bd438c8cfd213e13fc2b5809901360bb41c591f50c1e0f8c35d86ed0e263c5c7488f971f423e647bd814501a611d2389c14d023e1f3c3f381cb13d6037481546ed9dd63bfc77a8b4f0bf22f5235dca6d1256299c57989908c5b04b418492dd05c647d410542d3a51a1bd416985b5867e4b72169c09b05a511d608f86bb0fa5046e76d8ed914e23aec737811b1dad0b4e94686f5025a126c0ca82d308ea0cbe01091f5265d)) (q (ReplayFast.packedGroup 6 0x136215dc2350575289e0b188da8dbf135402a8a2689af1b6436f84d69c3b0c644634d8b8d4e116a43fcd8b0baa21fa6f8c1551be1352e39d8d4a89f7053c0a98ec889f313ec27c80888c17182c4ae4e1982fe2d6c58680ff164124e649c8ecf05de3b8270ac3f50625384e27591668a1303442844e1188f61272707d41b0025383620182d48cd31a24334427d83da19cc13e4d9b84a21dac8a74ccf85ba0c7a4f0c4e1199d23e63828d9a8c7346ec4f088c90c7223e22c1c4df0b05382e37f8cce9c0f12bc2c04e05a3de302a701c7090c4248b228cc46f0a31380670085490a8a30a2700cc350a9e316256bc41315ad358e397804298671c2c3af46198e1613fc8f783c1186515762f2855c8557167c6b1425f84be0aaa10fc21f0c3254626ffc6fb0e8937de58b80ff16e918560448a190c2933be3058cef0a0d02e634480b8936b1a046fb44f3a1f213cc4da4dfd8dd21d726fbc3c10e2a54126f6c5f90979213e1e6884e9bd70b2ca374cd199a223720c6c5ef031933be8ba8cee9bd31c0c3808b50822f08d408b4a2b878228aa2a1c5431879379e38c90f10dd21d6a32dc65b2379339e6738fe8887b023421e4ddb845608d47e24d8f9a5203347484d8d846a03445b44d8b880251141204d67810a37da6a9c23527cd187e1238d208c3b187c30e808899af023c04a8e3893073a9c7b381ab1e6125968158579205d1d4e20382408e9f0fac1fc902680535224014947e8d7f1d4c3a786f68cb7194c32d86be92473d4c74881b11f21238e08581408de740c40d08f4a859b0b34375c6f30dba1bc437586e519a50b3684682cc8e2328349448030859b0b341b382cd0d0705e466b44cb9d4e3cc40cf8f8e859b379c341856709963e241668f630e22063a265c2cd0996379c8478ddc8e2351940cb8f2a899755b4166c2cd251a04b437a849b032a4b742da83bb017a37a2166c2cd1b8205b46f38ddd0e22132c491898305b609441ad919d11c625948498ca892cb424c6b347119bce0b342b38dc11bba3e246f5816d0e2225946008c7919462ba46218b5b08261a4433782db16a525966ee8f8902da362c3858965020651946a98ea31e55362e6ee817f1b160dfc6c747119bba406c0aa867b1bda0b2c34e8fe5014a017c0c087e701ea048c3e781191dd10b366e083d101821a240ca8103025228445a295071bb60b32341c71118ca154462145c38d06170a431c8632b8230026c5cddd02fe36346c54dfb85fe204e409920e9b17362c6004ddd9bfa37ec1b98ddc9bfb2d645908371150137ee573836d17fd363638e8d8c8c931c0c16d86489bef01f42354df58502319a6f8c14b02ae3c22138c153028e3c92137c26f1f5e09c47f14de79bce15c26f7ce951e32067c7bc4de9868202226f3cdc10abd37963738498968b1a2461190a30866097412c8b4492cb259424e4ddb880610ca6eccdd91bb5378e23d887a807b00f45f24ddf95420dec55a4ddba56e04ca6ecc3810265375e5578373164d09be1378e5704ee3e92137c27304de39421fdc15707f537560a48f109b9b084c6524dc9884e371e0c3849a9b8b09841c1949c8757100c1fe83aa9ac319d46b042ab84420aaa6e1c37f07022e2a6e0c56724f536fe37d92fc982b194c15548b38e3a4edc3a345198d1e56b428c48ad8ed630522bac8ad116515c62b885749b7b1c2c9264dbb84be2ab21a3d0ab22e21eaa1a2c347068936e636f86e70eb136d631387589b63119422f80889b5f096401845759f3a41742ba90629b5b11ec6d5c5670a3d369e816857b1f2122b64568f9b0af23e622b8c5711b4d36a68a491be90eb104c43a95fe9b4f3e7c2bd905e8ae315b42b88f9a8997132c6004d739ae62ffa6c9ce8f036e3c4a328c6510cb21b022d6c0050b5a25a46c94da3992e2fdc07f8ba89b434ce449a842c9ae735cc6544bab99462fec07f8baa9b3723ac40788ed12c607b46ccd087258a0bfa49ac0e71269365e7a395491ee1365679f8f4d0b8e3c826c5cca916b6362c5744d898cea36226c7cbff155256645e94d8d8f2223a485591711b1a363c4b387ab1501363e5ac93d515cd3636ae88bfe9b171bec33a82db1b1309443244d7f99164f246464d7d881a1024361448d880a12326bdd039289241126bcc00507e60f9c7034d778e3a1bfca6f832d255535ce07f8bae9ae34674a544d6d830212526b4d04527623f626b2c5350a7e30d26b1c7670e4a489489f4345868a02226b0c67103b50ad633982b49abb45ec5184d5b930a0a52331c04f0cc5356618c8ee4917f0a7c14b85e28adf22fc2b78f990ae241522b7c56f0afa3e7a6aac6a510b135366a68d55035a06c47404d559d0e06dc7834d4d9d523ccc0d58f689a97296ca264d4987420f9c1e94cd58d4a4db2564cac916c32d84ab7400781b2001a15fc37d057d2aae0a78cd48f0b15043c246d195561b420a1c5270285351e1bd95ba93af19b443448c587ce4e22311c77113ad0f6e0a283da88fb11f446242038c46080a284c04b0a11298633d8a608c1f1bd4307484f8d2a213a28ac5350a2914ae06f852a8f7b1c0c3de41218dfe0482243c771090d28f63328a3c9a8b07dc2f38c089a333dfc790819f1d35339e68c902a986330c42a08ce68cc315f47a1464f8c9e19826a0cefd1a8240326a1c0e717d9350617a8fbc92a303644a84a97a0aa) (q (ReplayFast.packedGroup 6 0x2be0c18ede813f4d14a484093830a3962048cf8100fb071403e86ed021a2e3c79181a31fea530c7f7857f013e032c0248d2d1b42373c6e58ff3045e36046d281cb1b5239643f387eb2386210c97280af08ae116c3378093012254f434895029b5308b41528fc49b4b01f40e2933902192e3e01b80351dbe061c72c457f87ea0fa41f78ff11fda3fac09fc4bf22e9039e08491ad171d01f603e81c5235a0e7203ec1091eb6066474e81011dbe03d40128da51fe2032403e80e71fde15fc1fa813f094a38c26d2c94f1b49032e06580c89b4b057c7fa819d24263d6a6d0c147029a3c8c2258ede99a70754b0e8a20893f3aac75783ef271107ee24f942d03f5135e178822b08e9096e12d877301820da48b1913d048636840f19287039e0b3c1c2838f0aca0654094844b0112123416684d719a5074e2bc905e839f096c89e9163048603046d281cf03a620b41dd842c9b4b096c89e916304860304a928129105a10b41dd8a209b43096c0608a652665367e47688eb114a224c35492eb0e89366e5108b4491fb13fc47e4d8f80a20b4a6c5cd8b2bd60e3c1c895f49b171184a7e441b82fa106a05ac0b528221d7a3cdc6a30f35361686681df221655326c1c40d122a02226bcc55b0b2935d674d831b1d0135be2ad91869ad71cdc2f1474183de217225ac3210e8212d26aec13714d1356e28084fd143135460018a868de31bc488a4d439d4a3e2c0cc8f649a5f42345d74d23a11a2e2a687c2d30896063a670cf7f1fb6069c5c78e9a9837423460d4cb199c232c41b9836f154d33865f98adb06da2d320a0c6f102810cd606f83351c2932f664f8cbb87821662288c6950b3e104c3b5867504a22d4c6cd93df11ae14443c040418a820dfc1b7804112ce235c47490ae8a2b149c28a4cb58e6a1c2c23c86dc9937290450c86c098f717bc41a4c5d87221aea5f0c675241d2f2e393919f0a8a11bc8af4bc791d64bca4aad0a902ee255412e8dae883f109420f8666974708fca884b8f872e0a741ce4b6f903229a25abce012a1900665118018955b40c47c881a31e6529a6391930087730d0c1dc8cf50ec2049c0534a358e56213a518c381099500160028ce08d63001435844f3800a13ca35fc0050d7d28960028dba940f00145564999800a368228dc0050a35028e00280a285470014151427f800a09fa0aec00502b924d60028934890b001424248f7800a54e2471c0052aed029600280a490db00148b647c5800a43823c9c00521bd1d1e00294e8852b001414a4111800a044237bc00525f51bc600293a28dd700149b146e5800a4d9a32bc0050cad041e00281068977001425d4667800a199a36ec0050ded1ade19f83411481186630c80128cbb1a3c3498cbc8cab1b1cae742b1870a46c435182610562449a326c3431c3519261c093fe8c7b457435d461999122e8c07f8bee8c1f4c4466145ad8d1e1e4c5c745a982aa052c78b40e5800a03946ad45a78e3a1d1a2d2c6e11bf9066e1bc819a8b470fdc6c545198a8a14622bbc36f0c9115ce34486188a3b149c6d443cf810e0f3a287c8e3133102ae0558d8e89f70b7447b403b829200ea255c15709f5097e350825e88d316246a1421f8d42087a1eec03516dd0f3e0388c5c82370fac3e241138d0229a2054c2e50c1d01de33a8076807708ac08d40098462326a002c009000a0eb432e864d1a4615da004c03b000a0eb42d185a50b5202a4038805300aa28940048d6f1b0628c46ba8cb5041500260548051022600ec512805500a601140388009000a0eb42d1864d0b4a16a41ee8a1b079e32d42b992bb038e16b21eec03b01522894028804f1aa2067c68740a9800a0eb45ab8a07024615da004c03b000a0eb4054805300aa28942bb83cf1b0a15cc0048be1095502a66c280a908d21bac713865d0c9a16942d383dd08c600141d683cf0b121974378851d0812168c2d285770a0221b4416822500122f845018e2f22f635ac6cf850e815302a42344009801200147048cbb1bc1143e2878c7a89a701b4039846a815300ec2d185a5015218a220cc0f3081228d200bc16b002d02a692492008077197400283ad0c9a10cc01d81890aed00ee01d86e50dba10643ad80a908d112ae00283ad0b4616946cf8d5c88331934375803b049205ac00283ad0cba1adc5e58409002e0a1e31e838b0d7500ee1ce86eb02d600141d683cf0076061c277812309a60a1a01dc6eb0eae193432a86bd000a0eb45e583cf08124df43758757236636cc2d285a70ad613d420c84ab1af2361401d8d2e850f04f41434a1d8e56369201dc005007600240a68d808617091c1854a1b82fe286c2f48a1c944b01cc0388a2481434e8405094708d6b11ec5e38e108d631ac435a4d159a2a0c6471b4e3b8292054c78b42b1858e0ac26edca0d093933863b890e29247376c670419b924606940cd8e869c3b15949d48566918f387471d88c69a2f3f3468b8f329be3407c80e8579203137560428087069925964b2902c84e337c41388dd51f050ac611182b09c8b330466c4e43a67615821eed0e907b938fe11684ac9c7b00dc01d8eee9c773ff471bc31d1f9138ce6948d8f1c9538760a48e1c8ca7194c8f64e2b87d60fc481a4c338e6a13bc6194cd388f2334c24c960b09a9212e23c84a087a70e841f3884b07a5389630e91f49c471bd426c4e1f88f2) (ReplayFast.packedGroup 6 0xa1c5949237070e2c545a0817306f604dc0fc8f6886d30a1c5948369028605fa1b4c28716522c541be8307850e2ca4954960d150e004c34780768607075406095250252048c5a28d9b08ba334a143c3670606257c1b48b4b251e2ddc2a6828711d6217c2b583af060e2c521d7c95f0d050c1e26f8c9f139e2d02181c303251e2dda181d08d02fe2dd459a8367169605b4299852711160a1a144d08d16e90a1e9798b148503054c06d87ee84f714ec8bc422d846a08e435540c99f2233f47b440a381460322105cd77002507ee37884c7252904ee13d93b481e7125c87340b391ba4ed2058d1b709b102ae1a1928103064ae2048c6d91bc900ee75280911d2202ac0c2803b1d4201441c68d4c8157024474880551d5a014c74d80511d02008403880591c7200d405581831d0e335c07e80b31d560f9c1d080f3075e20fc41e87a30f820764058935f1d2d03ce71c80911d2202ac0c18e8719ae00ec75080531d360bb418388051d2d02ce0288e8101223a4405581831d0e38e401d8ea100aa3ab40298e9b00b20a1c2498eb102960e4403e827307b902ae71c80911d2200ec75080531d360144740802100e239d40a280f31d2e02ac0598209087e09a40fd813a8167014474080531d3639d40798e9701223a4401d8ea1004201c417684350fa61f0c116820b04d202cc0fdc0d703f508b673a80511d020bb421a87d300a63a6c0798e9700763a840a280911d22015475680590b763ae411683ed18ea07ee1c8807c815702ac75540f384ee2cba049c5ab19ba0462048c0551d5a0144740802100e2051c04980911d2e082421f82690b5603cc71c8d2902763aac1d094c700aa3ab475583e704d20144740814700b2256a09dc0551d5a014c74d80590b763ae411683ed12b503ce04980911d2e01c401080c1041102460288e81028e015475680531d3600e4113813b1d5607ec0798e7501221f4c21389471d5d03ce0288e81030e03ca0fdc13b1d56014c74d822700720144740814700aa3ab402c8e391a5209dc5978e75050e124c75a8eb1095e15ec189413b80a63a6c11380511d02051c02a8ead00b20f9c09d8e391a5209dc4ad413b815604ec73a40ab80a23a0402a897d1d59024e02a8ead00a23a040558e75012634a4100842712fa3aaa049c2ed00a23a040558e75086a1f4c42287c30f9e00dc0a381c500763a8402a8ead00a63a6c01080591c7e3ae41408e9706060a243d8822900fa110c75583a125b6014c74d822900fa00ec75080551d5a0084038820b263209a471c81fb012653443ab8eb0888716ec98c819485130154756806f00e2344c1f383e907d63aac7578eb10b761d34375428185da014474080ab1cea10d43e987f5006e051c02a8ead00a63a6c02c822716da251c8c98e391d5e0f9c2138eaa81570bb401d8ea100a63a6c1838e97015604ec71c8277269a2db209dc051038a3422055c1c51a52061c6c7403b80a601447408d75007604ec14080ab1ce90a1e1f383eb1d56124c7584281825a04ec02980511aea24ea09dc327004201c417690dd1d2e082409d82811d4a0bc473a8189073904ee143813b1ce90a1e71c803b00a601446ba8e8102920a1c74881831d4a3a1c07e81390fb6470c4a581ad00fa0e3c75442879d6a01c4176802121ba3a5c104801f0d0e10fc38a8e39006a014400e81c51a52064435d8ac9050e19140c042878076014c0288d751d3608ac02a8ead1d02344c1b0817d12ee265c4bd84bb0a4e046c75840f3832e3a1a01dc0511d02015475684af1d6200ec17680f3050e39d4249828921ba3a5a144c06f094a014474080551d5a12bc75884b11d6e16245b2807300da10fc44d846a850f00ec09dc2f11d4903ce09d87d300a23a04079935b1ce903ce75780511d02015475684af1d62014c74d822b029201642498eab093e2104003891b1c720624748403b80a23a0402a8ead09623adc2578eb1094a014c6ba8e9b04560524037807300b223cc0798eaf07d204ec41387d300761cf4285858b086a3a4473a820109261ec4420849e827701547568eaf07d2014c0288d7511e63a042588eb7095e3ac474d822b029201644a391931d22162c4c0845312e503ce02980511aea24ec74080551d5a12c475b84af1d62129474d806f0b122d9439e803b10461f3c21a812d1ce902ae60683da8127089404982291d4201f420580f3050d024e1f5822b00b202ac748814d006a0a243d8409185ee10d203ec09100fa3e0409d8f2301263d6c38981ad035e038c7f48ff5015f26141c394a70ac9024e03e8f81015e01f47c0809300fa3e04a528e9d03063b7c03e8f8102763c8c0a2809e815f04ec79180fd01ee02bc7ad413b82b6484c09d8fe11eb60e3422b413b88963b7c7ad80f902763fbc193844307ca10242058ff11c2e4cfc252931288873d6c2bf87cd109204ec7f780f102b601440488dd101121bb47f5884328a6129426284c31fda3fd40358443126a3a72421c6ed0896126a376c13b1fde112c21381928aff112c76f89cb1fcd04ee2bf844b1dbe071444b8fe11fce357c7ad89cb262604ec2618ff10fae21c42668fed07d612940a784e50af23fca09dc15b1abe3d6c09d80251fea06cca388e9c8aff357c7ad845782b604ec0128fe903a206c40648e9c845f102c120410d8fd20ccc65340cb847212b2048c1d50121)))) (q (q (ReplayFast.packedGroup 6 0x13840228539004201bc0118b650f16157c82f402192c20084846805500a20634022944d0dd249044dd402180a20634027802103aa2b22010c18d24f601140dc8257008a008497989808043095c02a8051031a135426f8045003e007401088eb1126258423c8c9f1a961c7437d8dff0952286a12bc02300da01cc23580450a82095c4438885228e41fc89f83690d32177a1b4ca0b13b2149c4604257804601142a0805500a2063426a84df089a013c5b08586831b01143c5836903aa159427b84df087e06341b481d5038a14b40228023089a4ea40b6817d07c6095c2c38887110a42ac83f92e884af27441bf869700ee095c48b44f786d20154028897909ee4ea40c18e1089ef01143c5836903aa159221fc36903aa01143c5843f0aca423402293a9112205f44dd443f86d207548468a29038a14b40228023089a137c2608587110a41fc31a8798831b0da40ea818c86d3008c036807309ee11ac27b86790cf606fc022878b0aca05f41b489bb00462244686875724010da64b0852d09ee06fc022878b0aca05f42ac816d087e26e41bf90ef008224ac9428368887f06fc27b80450f1615940be852d0ab205b421f83e306fe43bc02080ff12764a1447f443f8df612040be8045004601540288979187e4eec92c8599087e109c3cc896f116e23b44748d6112c642ac8b8920f0f0e255c37889af24ce240a2acc16d0a5a01144d5837f21de42941b78917250a253227bc1bf0046007c00e85890aae06043a6924089a7013c0288494896301540288441a0be13dc82342c58d720112158c5390a6627b203cc06d00aa01cc03c425784ae0b1434e91e4837315342a08a088273015402885531e8e410c257905880f301e42354045827206e402241bf809e363a0dcc1d5003e0074010804f00a20e1c15892470ab206040324063941e11bc4fe4045808a04e4011804f00a200ec03181b90b123d140cf8f9a83730114031804f00a22b22031c04f007604e401180510b1a163c7a281b920bd011609c802308c204e426f802300a2075403185a90089018e027803b00aa014406780cd24ca392c5028979084e1662022ca630272000c4b5856b03aa06fc536844109be23d40378055008a0144038806324ca3604199834d24ed018e53181390ad607540df8a6d0882137c47a804500e201cc38983130b8a17bc03186311f411106027803b00aa01441f58a52837f04e426f80230ad60754027803b00aa014439e8961140a49940aa80cf03961f9c3f491c323aa52442748c25084e38aa09cc1bf0271103e50583cd139906fe011806d00e617d42354139945a04e450b908d14ea149c7148023089a01bc2078441140a258423c81bf14da134c25884df0e9a4a344cd896b0d0e56d2269c53113d112c6502896114da1bec29381bf0bca01542c08889110e0f0444991471af61d1436684b0888304e450b908d14ea28b429384a50a5e157c831440f945a149c02a904500a23d242268a430fda23843d6840f12c228142978e06881f28b4037807314da103c502850b2595103e0388073037e18cc31786af0bbd06fe02a80530bc235a4527418d89a6008a09cc02300da01cc2358417235e105c33d89e90ee2013c01d93c10ace05b40be89c50d3a1d1c2ef8937149e167c34a87931a1a42541bc85e514ea266c45a867506e21cb416e883116a6227422085cc804757bc207818d03aa007c00e8021004604e4419418d831a06fa207c18d037e06340ea813913d2013c02881d505a605b4564852d13d6423435d813917ca23a4855838313ce267c4b988b512ce03fc48389450c9a278a0c6d5ef081e06343128973026e48dc4e4462580a210ee1c38f32881f57bc0c68055009e00ec1c3843a831b0de40c687770c4a21b20c6c37911aa015403880730c4a1e6c36c87390e6218c43c4818d14be292c4f38a01081e299a0c6c07111aa01cc1bc879b0e6218c43bb86a30ede189433382570e7201540278053054e0acc3d3818d136e07dc4dc89a3081f17bc839418d86f2013c02982a70eee1a8c3b786250cce095c3cd8731056623540c6837b1321063620787a30d2a06323d1c3711b22000c494440f930e103c18e87a2831b06341bd898e8f4f27744ec89e3133e241c346837103191e8e027803b00aa01444c48f3e887740ac21d9028881f013c01d805500a63f4421d8fd48273013c02a840f00760144075819f08763cfa007c7d90ff2003c09c479380a6013cacf478781fe1eac47f477f8aca4eac2b3474d80aa01443748e228e2701540288a4f140a11e461f46f19b2249544a146ed86fe249a35fc6812aad1aae39986348beb1a6c46a804f00e20b2c1c385f48d0f1afc46d4683977a1dfa2bfc6910f4d12c6298921a893f12043b8873518d5125e340895c890f1c749f685d888af1bfc37e800316c5114e38c8a370db9110e60b8b7106da2bf21d7c69b0f250c1e16681831bc50a2653b8371162d0a1e14481f986d207e45a5890d16ee0a1c594837f16ee0c1c1b4c3af002607e45a5828716520da45bb868f06fe01dc9548a8686d30a1c5949237070e2c545a0813706f60da21eed27929ea100c060936d10b2239c33443af83f22d2c1d78b7702fe0a1c594878712be0dfc2a0869d25522a1c877816d090d0ebe1438b29162a0dec34d9177168204dc1c38369aab63cca0fcc36916ee) (ReplayFast.packedGroup 6 0x20e7fd87f51cbe00d4078807d01ae08d4065919320460f9c1f59013203a05a412b8753048e3f2c7d880832636124c904442f809e10ba106cffb1be608ac11a82391f963f9c1069022876737cc06c80cd20320e9649a8ea484ff5294752420d921e26b413f41df87d60fc480b83a52025040e08181df07223fea081c10102060a6414b8d4c83bf003480e8157064e0fc407a8025005a077c1218eeb092a08342d5937b076510fe4a89342868b05ac1a2850a80ab090c02a41e5874a4e4421294810baa07944e086668497092c03c41e1880a0034a6094b1048e078421f8d1e8e2322345f046f18c2211622d8c89311021c64b1286f50b61195646f88ed0caa45fa2f3c5992202387a17ac5e7109d002e024823105ea2bac21a93550fa6002c6e946cd9c8e38e40cf8e4a8d8b0e0c0ea8399072e0b1c164834b05be019235cc5472a511abe35781408d6f0eb484346afa52a112c9bb46ad84ce05e48ad46abab520dfc6b8465380062c6a326d58b0222063a31fc561248d07e638186fb03f2000c0094639817a00ea31ac1d508c219ec34d95fd0bea1b02317c53f2a41151603884ba855711bc2a282aa851b0964146461392120a1a2d4d52d0321156635283dc80ef0dfc03b40ab868602ac1cb446788ce1a642ac807f0b51119e34c84670c250ee60ea8cf5058e0b2403183b900c9189e32985871739189640c87de8c3b14fc11946158dfe1c74649436389fe1ccc1b181d70b790d5616e835488a7149c37d8638802b00542294307802a0c1a1eec01507b90c0e00a83028c0300546c140f3802a03ca0e7c015039d17d600a8d5a84b7005412d45e1802a366a20dc0150835177e00a89548033005400c45cd802a1ada1dcc015077116a600a8c9a8b1f00546634419802a10622c3c0151261161600a8dda8b03005471244f9802a13e22b9c0150ae513ce00a84f28ab3005430a4539802a28aa290c0150c39146600a95ca89ef005438844d5802a36d21a2c01506890b3600a82cc89a700546d844b1802a2d1224ac01519c5120e00a8aec88ef0054675446b802a312a0ebc01503ad02e600a80b8887f0054a43400d802a0032168c01505a1103e00a862687c7005423b4113802a044a1b4c01514c90cee00a8a6085bf005441642c5802a1482158c0151481095e00a90be837f005451e4181802a28da09cc015289502a600a8754814f00540534089802a28ca03cc01520d501ce00a848280e30054054406f802a288a036c0151441019600a87ae80c700543bd4055802a287a029c0151431014600a8a14809f00545084045802a2832018c015006100ee00a8088804700544a4401f802a279200ec6011f2100560228015211a007400f802314be23f44dd401f803a013c6e2801e8047007400a81d5008a014c027805100761e4c1538065136e0b0c0b6837f125222d48ce88f1004500ee00e804500de1c9c031801503aa0de403689b7131e04dc07f82dd00261aac523842311d623a440c90ab064249cc1938e1b1251008e022806f0e4e018c3c8401d809e00ec0298023089a0114031806f0e4e0074336802105660a9c1c180550d1e1e3447688a50f4a1794a6a823711d245c4855801503aa15ac0288079159216249328073033e1fec6ca895903ed0076022806f0e4e018c347878d11d62064011844d00e20084159801c80e34234954887c803b423400e8a13166a26f4022801506fe01bc3938997026e0b748e5832080431a3c699401d8a1a01bc0228139003a007c4db82bf131d007e031801503aa01140278051070601c4518898e803b00540ea8021008a1e2c00f801d009e01446e285691ad904e62868139030201bc02280790a310606846841313cd04e6022868f00de1c9c031801503aa008c2268053003e007402780510cda45fc47688a50d5a0acc153838303020b4a03cc16d002a07540df4073828e05547a2406f802a0754027805115920084038806f134501c601080450f162cd42b4406f80424234500804506fe01b44fd868f00ee4aa4485406d8046118400a406380420b1200ac021008a095c1b482b104ae008400a807913d9005602780510042095c022878b0ac604e41bf8071069e01bc039806d002a260c24a838d06d2018c522873d00a6050c0b98a010c7e3d5c7828f5d05be0cea03cc04504ae018c011807900421e2c02a855f081e411a09cc36904ae018c5228021008a1e2c2b1843f08d612c44d289bd07c604e2258c04506d2095c0318a4512f6265c8df870320f624ea235c02112ed10fe0108257008a1e2c2b1836900c6291402780510e520e0421f8a0113da4cac293816d1b2d10fe0108257008a1e2c2b18051070204dc798843f0706269221fc0450702014401082570f16158c09b8f31009e0da40318a4500de01b40388073070626f400a85271b2d04e6293813886d3095c01080450f1601444f88a090a8a26041b489ab0ac604dc1c083831e610da64c0802113e2011412b82bf14110636335882a80c70084022878b1b820114010806313fa1c748468a010df627c43c58023089a27b42998527228a425c2c2816d038a157c2694063808a018c12b8a090a8a1e2c010806f00462d942af84b080c7095c0c6908d14ce0114393802100de018c50786c50e021c0c51d81f9025a0f1212bc021008a06e63c58dc0831b0114010878b1b82)) (q (ReplayFast.packedGroup 6 0x3dc0a28401053604e402d4057838a00a4796870f0342015c808406180aa01847c584e70ad600a479680071dd6051401b80490e1e0684808829d00fa020c6c080611f1600a479681971eca024c80c81a320420fa41f79017027e404a041c229054a3f2a035c1851cbd01860ea805480b73a9404f8e5e80ab016c80c80291e5a001c77580f7028a0124030806b1eca06ac0d68ea520220e3c1c682a500fa3fec7e5892301be0c6c3db811919e60f9402a87d280d701840c28e5f00523cb40038eeb01ee051404f827e80c3016c80c80290e1e00a479680071dd63e2c06e80f7028a012408c87d30f9e068440387e72022072c14e82a500fa3f2c114898b08aa0af202ac2ed00523cb40038eeb028a00dc0248ffb2412015403e80df046a464ca4783f720260784811405b8812016c7b280291e5a37cc035405b8126061472f8061081203c40b4803b044a00a479680071dd6051401b94a51d4a1b4c06681b7292212fc80887c1202e0e343e8945f086a016c8114061881200a479680071dd603dc0a280370092024c0b4937101e2061401d8e5f00c2008c11281190766405c3e984ad0a16020a049d4c30125018620493710e160ea2003c00701a2001c030901901e200a4796816d035e06ac0d690211d4a40442c680ae80c3001c0148f2d01aa3d9403080e303563a92030c061089a001c06cc18913e5018680e83f500523cb40a580d51eca11340038161009237c40308e5f006a0364a3c87c10f8e4754371885b044a116c01d84e509d212bc30190170802408a02bc29d054a015c03e40d58306001a068c1831ec901ae0d583a480d306147b240618312001e0358e5f203e001c80e81911f1615ec0948123025a035401a80291e5a051c02481a10e1e4044a61829d203201f41fa82811ff60184809848f00d2408c11b86db0b4501a67c580d5006a00a47968147009237cc3438a2706c228e439e8fcb04524742030c0d528c1001e80f80611f1600a46f980070afa406420489350e1d001e72f8493202604b40c8803500523cb47c5814700920684387901129860a7480c807d07de001c14082371ff64d2c811406180c200a47968f8b028e15ac273806b1cbe01a42498589202651b480c40699f1600a4796859b0126530c034409ba2ea404a049c0290e1d01ae0148f2d1f16061c034c1971ec901860148f2d1f16068c810402d89ce3e2a014c02d1f1600a48109571033a039c7b2402d889600a46af802d1dd63d9480e9021203e15b4a5f87d710760cba02bc2291f9500b60ad8df300ae13142639017005a10240788a3f044a49fc07a810b02021bac77590131c7a01a47fd814f00c20e3c08c807d07ce01343e991930106034498b4061a02201841ca40699abe3d940149021071a024a030d017049200341a8823d00aa50347fd90231f96482418b881c805b00a48108057098a405c80c843907d2357c02684c7094a37cc88a844b02163bac01b8061071e01f406f86eb202601ac426838d1ff600b40a7806880c301848104093836a4042030d011036a3d9202bc15b00ae04f202dc2472411015e6ce8f6500524084012947103663a92014c94f005100b67fd822b046a08e411881551f963f9c8118fb10206404a014c10d0052056c2648093005a397c06680d901ae3a9480c8fe714920a842c6838f0a46390c2b2402d812600b402b9016805b00a40ad933929263a9401680d304ad015e02b90130052016c7fd810d03123d94775901d02ae511a02bc02900b63fec086809303123d9477580f9203a015c7f394bf0fae21c40ad8427203237c406994bb1d4a408c203809a80af3bac02b80611b1a2c447524093a03a00a421f8e5f031204347b28eeb01f2016c7fd815701d2405c02683eb0f6e08d411881551fce3ec480980931be903a60868f6501f200a4074805b1ff6055c0ad9339076201643db8225047227fc811443f80b63fec80e8157021a3d94014815b0baa405c266949328ca00b47759341087e40622eac10d1eca023c01a805b1ff640742ea87c928f517560868f65011e016c7fd802902b608d411c81551fce408c0c580a72031016e014838d2022016c752810d03623d9224ac3911fcd04366af802880b700a402d838d294a038c4c28df302ba1b640ad84c9021908369c2876283173394809410d8a461e6c2b2405b83aa00a67c5802900b6125480e405ba8ae016c66f818a80b7515c6a140298baa4fdc10690170baa3e2c2738ffb02a617b480e83b10bee45d4014933928ca404c80c8e5f021a016c00345f7841a405c2f6901d07623e2c2ea84e700b2519408645ed841a405c2ea815f0d6651a2106c94f0baa519480e83eb1f1601342ea84e727ee0436775810d203905567fd8231041904367c5803702aa36047fd8f8b02aa072c086862a841b08347d845d58986407426690171f16139c24a901d07d63e2c0aa84a510d5142e053902289cf035406793171cbd12562bd901e87630fd40ef8257a6824062065c14b095e404c81183ed006a01240658fe7092a0ec4535883f108e21246a485c70bee3f2c12b8068892b01248119013095e052c0658fe709be0fb401a84951092219c27395830bfe1ea406a83911f1512560658fe707da00d46a485c70bd217b47e5930504af0a640668ea481970fb401a80d7046e1ec43d49305108221241d885e91a91) (q (ReplayFast.packedGroup 6 0x77e3478077170619b40da8ba906e652643628bb6837b1a3c9548b3503b601dc5c141b7a126076a0dac1b517062e4c0db8ba10a4e38d44688d6129ae2ed20dbc1b5170615ac3c595a2836b15ac3c5804102862c3c5d08b9327821a5c03b81db29ea0304344828d076a02a2006c205001a00ea0d8c08700fe331401d82d1061506be2cc82cc835b049c01d41a386820cfc01d41a18e7230420cec66504ce0994241419baa22450a0cbc40f0d8503260cd80c88317112c945416782f61cc432b869b0cf601c408f416191ba23ac5c3415b8d4a359a0aac64b1829054699c82a6829f01fc5d1414b84a62d5a09fcefd1e9640344728fda827b184c7074139827230d42978c28827314dc2988c58823f05dc0be81e9000904368fa83c10d0245ac219840b26f9042e07b862281eb503c07a41038df6114c46585e523ea3582080c25106e214d40b990c70a2a0d6c43c86cb11c21e0207cd3d121cd03de20b85390a0a496207ac5e328fa1772077c403012103a62a090c081cf0b2c67a40d58e2a32f2068c15109c903361c58c5c81970304258400d8e2a0032057c6ff05f1029e37e8a56814301fc1e7409f882a4f3204dc69b0cf901a603483948117028415340839aea3a82035c5030a0a00ea034c007072d0026034806a800f0e4400480070e3202bc16181cd03aa04b418483c518cd01760c186b480172e041b88a94800f0b0c0048007001607541c8838f0106024c03492872616538ca698183030a022c293805c80d31dd4034837306de2a32049ca9506e62c32045cb0b06e62a4a041c009071e020c943930b223e05d40bc81831a7e11da041c2c3000e002c846806b953e2e2c1b68b1680c30f5426c4009a11a002202ec0611cd23eec13b8a76801300240e6924106ce01bc37086f5030632ba004c00b00120b2c001813280130024003800b03aa03bc1c7917300d6060c1618ddd00ba35348178f69130a51d4658817319d101ae005800722e60e441c782c300ba3ff477682f100d30a24583400d877e1484acd4009872233e403580691abe001c846800d00160e441c789110a82002402ec37f1b862a341b98b068013056c7fe903100120404a328cdf29261294816805d014e259202ed0330e9e08e402e40099ed23ff4776800901f20bc49ce940f04563f32035cd5f08960862034c39103aa002c003908d001a2ebc5c08cf906de2c32030cefb05e2402a006c38f00c100267768ffd1f6a00247b4400b8016112c0c18391071e003414c8d4c801b345468b400b81260e441c7809f001a4a0403080071ffa34947998d1705220a6404d915b1d523ed40c28e6129fe033400540619abe020a006c00d039a01bc163809f012603bc1c8838f000e3ff40a782f100d601841438cf91e6601a4642830f0faa1834414903304720cf2030cffd1bf21884384806103f610141e480691b0a1702035c09f07220e3c7fe8007058e0b0c006808b012607540e28c670c2e01ac7da80d51bba2aac2a094df104623bc3e787e3139632140de408b87220e3c33f8a4500d500360e6806f058e027c04980ef07220e3c006808b080a0f240038ffd204a40a40a780ca801b0734163809f012603bc1c8838f001a092c4ff80071ffa14a4812902901970bc408f87d3108a2312035cc670c2e01ac14340af8e620344613409f8052027c1c880af19f2032a057c2c3013e024c1c880af05ee3eac04d94d31f9200ac18e927f1e51035616183912192244492085a50dc21ba4068c00d0eb502be1c880af01973ca418e8fc9053206dc750409f81260e441c78319058600a417880af013e4a049438367251e534c0c2891d1e3609dc723409f8722024c01482f1015e0b2c18c81d5013e48dc86490c50dd243c4143837b16422c9c58e803f1fed027e049802905e20b2c6ec8003013d02be6af931319f20d9c91b809f87020dec59640938126027c1c883171dc9024e76a838f1dda024c6af8ec503620a6473a409f871e3bb204dc2c3281d024e1c78eed1d860e446ac406980d23cca045cffd205a1d0c819408386ca0ba493f406b92721072034c31b1f990186310876080b70f048b5868128160b7a02bc0c10bc100b620682408053015c016800780ae00a479680071d4a03340d580691cbd001ea529339000e064a02bc05700521c3c02b8ea500523cb40038eeb01ee051408c81ab0fa63d943e1949100d5015e02b856b00c240746f9805b07ca0fd449a901880b7015c030805b202e020c80c8c2d01c6018480e80291e5a12bc0038eeb28e24ce40458e5f0316024c04d822502aa059c01d409b806e532ca3d409380523cb40038eeb01ee051401b8049080e408c2958fe707220a7414c8155118e4042041c061203a00a4796856b1be64ce449a8e5f0806102c065405b80ae15ac6f9805b07fa24d202dc05700c237c202bc05700c240740148f2d000e3bac07b81451be638c408c83f507e20fe41f581df0f9a40648099023202e10943ec939107b607947e5831d063640447fd82a30b0e1c3a02bc061203a00a479680071dd603dc0a28049094a12bc80b81190fa6015ca1c809a80af00a479680071dd603dc0a281190fae21c4030901d095e405c2528df300ce13a439e80571f16016c7fd9583046a08ac2008fe71f9643b443f82910d61016e112805b204608dc24a405b82ce00a479680071dd6) (ReplayFast.packedGroup 6 0x4234654441da11a2e5a20ad08d1799103e8468bfe8803423463143fda11a2f221f4d08d19950f6e8468c70879f423460f43cba11a330a1e2d08d18d90efe8468cb28767423462743b1a11a31521d7d08d19910ea68468b04874b4234496439fa11a305a1cbd08d18710e568468c8c87234234643438fa11a29721bbd08d162d0d968468b7886c742345a14361a11a2d321add08d15110d468468b6a866b423456d4333a11a2b42197d08d15890c768468ae68637423455942e9a11a2bda14dd08d15f908968468c7e837342346224167a11a30220b0d08d1959040e174803081f31c6409686b5031d03ce38e8381258e214c475819f16dd026e04d8aa101e62a5408186351535026e84680f3152a075404d8a9102062a6c47e8a9d0e4203e454f816115262cd45478a8d22621a5c47588930f7a29dc0ea93bb09be17d4b13416182062a6c04d8a9101e62a54afe867b151e137c28086971796119c1e68a988207423404d8a9101e62a5454f866d02c2059c5508727020606e454981d506c653f454c844d00422b5c54741b9a11a026c5488aa1153e040caae88e922e219b40798a95166a2a349da83b914ed059e8648161844a42340b08aa1153a2a7c336809b15220e7c54c868d0bde059c5478c7b29c62a4a0b3d08d153e1bec04d8a910eca2a3431b8cd127690586846809b15222a743908a9f0df619b40798a950d1e040caae816103b607549e78d9e82c3423454f8a9d0cda026c54887210206557447585f9024216c453b410381362a442a78a8e813742340798a95153e4fa454984eb2c1e497c53b809b151e07542a5859b1ade57f4231845d15422a6c2c78121153903e684680f3152a2a7c38086fb03b62a7430d8d8a81e703e408180f901e61ce44d940f9a11a059c5468a9f1542010453b871901f22a440b08a9309021dc42b593c124a64a340bd854482cf03e4548816127562a4a0b0d08d154214cc54f852701f22a4423c8167153a1bec38e816111262a3c71a84a91ac1059e0b38a9b15422a3c8468a9f1c6a4f446b04167a11a2a8454f852711a22a3a07cd08d15422a7c07c8a930a3a2a3a07cc4a501f103ce079810386362a6a079c10301e62a4a081d08d15222a7c5478103053503ce5478167211a0ebc1278a9f01e6358484690a902da11ec54f8b3502f62a342bb8a770e3201c4869416795220a6c2708a9913b603cc0ed40f9a11a11ec5478a91153e06e4550831b153642a493d8b35075e03e40b6817b02ce2a341278d6101362a742bb84e114ee276c38c807121a62a620dcc56b03710c6e54786a3219242343528a9f153a1bec2238a9322ee2a443f0825303b50c3e38c812d008a1282185c69d081e014c35e40f58e2a03d20a4d08d1241045e0a4811683a7418c0e9905485f301240a485da85ef041ca2d86dc854b05b49e042a3966a0a943b8842b215249eca9d816d02f614b417b871900e20a8a17bc8d7217641fc14382f7183a4bcc5c442f785b60dbc1ad83cb04a20dfc5c242a588560bdc42583c105490bde9d58719050e424c17b8ab127d2177c060908907b90bde38c82870e2a4ed4a4d8d6111c6004a152c771085611e47088caf193e13c420b927b2946148c15184c102f604440be82a500e20a1c17b8041180d0bde14390930eea484402b8af2854b307465b80710ce24ed414342a389763842150c38700d10a6e57d8a9c85230a44935410ba3de47d4085864519f50a661a4834b05bd0a56228803c852307b4339870504a20db416d8831105e258c400880f210e254c991817105fe0fcc11a8d36851f0df4a6e90ad114503d68f7802f01e90a260f68881101e3662140c59d11d622f447c42058ed2081213fd5f927c6088452d426782520b7a132c893101e58aca8b80ae84af25c49dc93a727860ccc19a4253882e43ec086424b8d7242dc5d64191818206440c980070246032a120c03100e60a3a0ddcbc5199106a60d486f31f3d06a60dd81a91e2d08f620580f1007508960018a76840b0b741bd82048433259c40b8a68840b11bc32186b908de56c20f2c42908420a520f0c0110f5105160a2852a83bf4f7490f86bc837b0dec6ae411781ae09cc08b41b595d205fc54a80ff155106865f9853117b905be0f2809b83422e840ef8ba9044a06845d0809b173605bcac08bb4834306845dd809b043106860d08b8302de2ed40de8143175106860b78bb503422eec0de81b48343026c5cd816f03422ed20dac1b51751077e04d8b9b02de2ed41bb81df1775026e1028bb903c2026c112c1b51775026e1028bb903c205bc5da8afb176e089404d85e508a6238c5d04225840a2ee41128b8303b608a61b88028844b05bc5da869b29b24abc0ed802906e62c3a102c16f0cf22ed20f0cba902de2ed40de8bbb02de18d45da416f82de2eec0f09237007d07860b78bbb070e07845d4816f17761a948d88bb3040a2edc31485ef20c2138410cd237173508160b790c9177507968468bb883c305bc5dd838703c22e840b78bbb0f3a46c45cd8bb3172620d42f285ef22de2eda0f0c16f121a2eea0b7d08d02de2ee20dec679037a2ee20efc9b121524aa40ef41bd837a15342a98ba127d22e6a0dec1bd1742556485481df966a076c0b68bf9170506f6230878b0a1a0754836859682df06d45d481bd174215340018b0f03be076c0e7816f1705))))) (q (q (q (ReplayFast.packedGroup 6 0x9ce03384d6847708ec74b4245833e3c6c909823b83323d5211ac58b050d088e2958286843b033c14e8e9683eb00a401c82ef04620dd441b88250fe61b8c19e81f526360f9439e85fd0b5618ccaf68fdc82a300a47bd82ef06ea20dc3f9931b2bda3dfa068c38b000e3e1c1118151053a3a840cc8f6128ae0e2c80380071f0e08740a88223053a3a84067900b0af6072c3f491d5021245742258cff094a3b9480083eb01a105467c3900d034e0542111c29d2b250876499844b1a39054614e8ea081571cc43cd407388022cf41b98aca80c302ac39a836702f24a1c034817500e60d240a8802300c200c2026c04b009a07dc2e889c2841735843bc4169898e0ea40f68364828b2f949838012827f0a3c2aa8a84827b326461e846315c631cc5aa871f0df60b6c28840e39f0e3e6c1fd8fa081b32fd429383ce810f035c682402d805a01560138068805b0e1c06c873d005a0754003807d00aa038c0438567107250143838efc81c700b40ea802701c503661c380d903aa4dc41ff840502d22d940168087000e159c03e9405046a1c1c77e905520762af482340e38ace5014383900c81b307549b883ff080a021c01393131e523ffc800897d1dc900b60ea818501c600b46ce81d5030a021c003802700fa015409e82732ace036209ece551c82391c4728e5a81b3021c0e880d903aa01541c18007004e00b4491873d1b3a03c400481371d86047479440f186662a941b78a7c805b07540e88387005a03c4035821d0ace0b1208bc45d06660db41b140a183ee0d441b682e8805b07440b4802d0706021c0ea83d101424dc4660840507fe088c55f923081430e1c0ea87070ac607446ce8185010e001c013873d00d601f402a80a1022d03c60ea818501c712349b84093812634ba06cc02702d218046f340a1805201f46a0823b027d009e0ea802681171f7431e4027804e03c4204838d00464dc404594ad016d022e0b48027081203c401d8a030b0e0e3402a84090346091420c80a10552066c6868c8308d2148400485310a820e0481840498ac61c1c54b40278116021c00384dd071a009c8d8879b0dd21cc49b88cc11c8a10144978d0701b1009e003807d0116021c26e86c3071a009c9b884051c7a0c9c7228049255e000c6ec4027868601540b4800700fa022c04384dd071a0c9c09e82a70552038c1a4803b0336101471e80270092320c2908381001104f611f81d100d501262f1902b20663bb4024814481b3009c97a408b83a2036491b84dd000e1b0c1c684df02a2091411f834901160aa40cd80290b7e320c00485210a620e048198ce7041604f20a8c4f919b103660b4833f01b2038c276803a804f0aa4316815105164aec013947081b30cfc0b4800709ba0e3415381d107924f8c06c8d0689bb09340e885c08917440424584dc84530fa49548229160501461b3924102f2014229ec3711b1108e6239932304710c1e1838daa852b14f414a4645839a074401d46438e6a16f231ac2510c6918e631c8112835306a4556463d98de1544628455b9562188c143428d8ab646220c9c18b123106360c681f6808b0304146812d03260112305c52101fe0022283c60b22ea141a31ac37d0d0a445a2fac4f50be9020627f85bd0102075a314d2111ed6029a05fc0bf0075170e38a83c10b8602e424c462392ce23a41b78c13233642ba11cc1ed1102203c25e908702e20bfc11c83f316d10be611582f88b170dcc1b68c1a8837000c1434389871203220f3c3870191041e0f3847b093a4eec083841b1471098e854817b00e103263cf80c90b1613f4280806f0731032613180c88c370dc428842638f361b9c36c84990d461dbc91a948904c6107a309c00700f9183e0c28c2081931e740ea80c88bef488c99291ac8beb07546bc40c98c7a03222f6c6e92ac5178e7fe93f71e6501fe03f82c72a89178690792110e062c8a2efc04f0865177693d8bd08bb74f3c0b345d5983a30642ea8b8c80f304b40e681d10c0204b40e683bd03a2245403c45439aca31cc2a58c3c810f07440ea808689273dd47a581ab1d6d05260a48420810f021c0c4849300d212340114139827231cc2a18c5e89c72b6457185270535040629381008927138c0c48c8f0312124c57d8a7089c7060c6d6818303120e3400387070ac601f4014900d1eea39ac139808f1aa5021e0c48c8e8103021c040806508164442033c06705e20474271862a822f403473581171e95064e05281928bab000c5968bdf0e4617542f285f923ea302a2eac691079e19b419682ed0df64f94b1582b3119e232445291710d522b7c226938d0a411706206816b007505763b8815c837742340dd41a1a11a0682004d08d0011115e84684568887423422145b1a11a32c22d1d08d1789163e846896c8b1b42343074577a11a19722b6d08d1b8515168468d7e8a7342346fb4537a11a35ca298d08d1bb914be8468d448a5742345794529a11a2f52291d08d1571148684689108a3b42343ff4515a11a24fa285d08d23bd13a68468c9489cf423453944c9a11a2962263d08d197113168468a6e896342344ca44afa11a2efa256d08d174912568468bdc891f423459b4483a11a2c02233d08d18a5118e8468ca088c3423463b445da11a2fa222dd08d1655114e8468c8a887f42345f94439a11a316a21ad08d16e110a68468b588843) (ReplayFast.packedGroup 6 0x14fc1d9404b80c605b402583af07661a5c0998381218223a48558065073e277c954829a80cb05f4031c03900c6155c02593c080c7498c01c404baa7600e693083c500960ebc0f384630a764a3c0f38463073e432401c80128097018c02580650f164abc23d93bb025a13fc6d5907502f606042b38a4c809701941c083c50aa61e2c09b872f09920e3c21a82d900ea42442bb842311d623a440c885f21560c8485a832b06520854031847b00ce118c59a839f00960c1c0b684df09f6134460184b704aa07242388473078e41f203ac065078a10d4350806300ea546456985e5077e020c44084bd0f8a0a6a041c553178d01d621a82d90702154c10990b510322f1a033c2d9070204dc39784ff07664b1c47688eb113a206419083270b7a1ccc3b08ae5212101961c083c50aa6004c03284351aba2064475814480cb004c95785a280c70f141c882bf073e0e042a9878b026e0e0c95385691e61012e2b58dac807304cc16e834f078a138401c81bb0722012c0b690a8809704dc397804b096e0f0c1bd86a300b20a6c4ef882f103232941d98213079a35ac848405986f604dc26d89c70186084c0e186251949012e29d837b026e217443290ab0fca207c27d89df03863294127829b0186084c1618b4e80730dec29d846f189a05cc3a0401d803a40bc20c8da6806f11e41ea809e806b0d2c1248001000e0b2491c806f00ca018c37086e908161d62015c00100d100461b2853908b5003e1c181ba800b08d41114001853a00d402c8001000a0a5c06880290716001c161844b002212ac0078d871b6e34c471080cf04e500460af911519ee00aa007c00104860e2c1618005089634842d582cb006a0a5c0688007001e3b3476a8ef70332069c1158ec51dfa484c8ae84cd099e02142528ef1117e0fac1cd86311dfe171c3a1801111421812007c007000a112c06884ab006a0b2c161829f052600e40008243071634841c18059052e00dc0078f9b1fae06640d3822b1ede417c909915d099a133c04284a5208222fc1cd863120c20fb40f0400f80520bc401b844b095601641fd800f009608ac7ac8ce11fba457426785b70b72146a025c2f100ce11d2007c03709563dfc071822b0b76003c7c94039819e034c71986e51f3100d60008005052e090c06880290716001c7488d1305863a6c0a9822b0896348473a82f100723ac401a8e33015a080201cc71503f500ae01594d2806b00dc02c83fb1d7216ec755800f87e211d2002c2c3000a001c0688e3b00520e2c16482cb07060a7c1498297053a012c03a800f0072392c7bf8e91001208ac1768337296e208a007ce331c76067c71c80831d3600d4004822b05da0cdc8c882f9104215ac3fc800f21b6086c1e38eac80eb38cc02c8e3b1e2e3a047238d571e4208ac564891300ea15ac2c481cb1e8a1faca1c841f1e6901d66ab90db1e7e107c1f38f348097001c002829d1c66016414b82c901a238ec00082430716012c7408e471e423d0c01a822b11a60f941fa83f707de00ec7a28d011e6a05942dd861e8097001c002829d1c66016414b838305960b240688e3b0002090c014838b009600e47258f7f1d22002401a807504560bb464287b31d9a0f940d6404b80b2067c71c80831d363abc01a8133001208ac17687b308aa4642002c0d100520e2c025829f05260a5c14e8005010604240cf80cf000e3d0c16981871e923b0c2be82f10c5504260cf8d570dc9012e003838b0072001600080290716001c1c1829f05260a7400489ad15920b4c0c3958b1bea1a040024039852e34aa000c00700020e2c01c83092bda012c2258d2a809700e4000800700520e2c1848f7b2bda3dfc068823105de012c19b844b1c75012e0ec88210ff2085a01cc0d10052001c0008f7b05de0b0c1c3838b06f20acc01c835b151629dc0a88729069e182c11182cb150a19b469d85e50ec20e2c00382c9058e0a5c27c92951a5500e6068800700023dec01482ef05860e1c1c5827904da00e414e8e9107060d941bb872906f20acc165845b08860a5c29c868f1a7634ac45c85e503661d844a78f9e807300e40148371000e00047bd827905860e1c14e8e9101a60e0c159852100120b2c6eb868f199a192201cc02906e2001c0008f7b04f20344177803905860e1c1c5837905660e0c290800912821ca41658dd7052e34ec69585e508960c4407140018586012c0ac800104760e0c14e80d1070e0e2c1bc800705660b2c1638297021100060f9838b0612056402580d10052001c14e821d00de112c0c383e5000107ce1c5958c80030164118803902a61ec400086cc82130164118802905de00e40a9852100121ca40848cdb0dc631842a088370c160dd422d8b2704f236fc2be8020821301640b681f319c234644a781091fae33fc1f58fd083e700a400485210e520bbc0a9831503e6072ca6f854111d242ac0fa89df06ba2a1431d824483eb00a417781f5164e09e4122c455004107ce290823105de1f9c3f487f1104a07cc19e93b90c16375c221423b800e0a74687421d853a0e2c003830908960b4a0acc29d000e38cc10080cf015b344c14f82930dc900063f891c305de09dc00080ac80970344014838b052e3e8c02582cb053a087474b819f048a3c6c042815902be3b4411d8fb9006e0bc4084915d034e0fec7de8fbf099e33fc45f839b2301)) (q (ReplayFast.packedGroup 6 0x4ab46408ad919de31f42ce86710e0216bc18688ba809f00c462c853b0ad61cf4099800f009e03140318c890ac6537c475881900ca2fbc042807580ea2d22042c73d0062316429d804f018a15ac0318c890ac604cca6f88eb1032019483d8bee80cb04cc1c0800f0062316409b872f05ba188c6528321169208ac08e850f025a3afa031c00f00c62fbc1b780991691013e2b5870b0062316409988d720fe537c644876f0e6205042b0827a8063013c1c1836724824a1c08781790dc21ba4018808500ca13bc27b408588f213ac0c580b080cb019404f801302663224027924106ce043c1c1928702f200c437486e104c202145a4847918e635dc03484df0bee02c204fc04f24820d9c0878383250e05e4018826108f21a8c88d807f2102296c04f4085a55e013e032808501a2003c5f7837115b20dbc5a4812d0ede1ce437b82e505c61c6423c804f093a47cc06080b7032903460328bef0266003c06288d721764ab43fe408580ca2fbc30c806509de322423c8133001e15549468b4880cb2cd409980650e6a13bc240887b08961364385875924f6179c2e98dbd003e42a432b82d72a764fa40078765019e060c08f83dd084a012c6168ca3187a2d545718c911bd21ca414092c680cb54ec93d93e9001e004c37d806518322f5c57f80cf07b901969f4927b003e004c007852d00ca03fc4748c0522e2484404280cf89021dc438c928d04c612ea05fcc810c5202fa062c00f242202fe00f8c7c8173007c5af405b8a76016a032c013260e0dfc03240ad8d2e1a4c623409986860a82042c3dd0095020e0ea802a80eb0dcc12d8ad880d713d491a8299005700ac1ce406597b21df452a405b8aa230f201cc2d5016e1e3a017c68916ba3834219401f805e007c01bd1ef03fa02e469e401f805e00e400f91ef23ea091c1e08037157e126c27f850115060b7c1d34037a3ea47bc123802f078200dc24d840d150601ac05e842d05aa065201bc01f007200bc01b8659021900de1e08abf01e900be8fa802f006e10342e14037a3de00bc0fe91f5048e0f0438a8037017212640b280bf022500de01b802f803e016c873803923de47d412383c10e2a00bca3e8065027201d431885c50106157c823903b07a65194688844081071cdc34f80f480eb01948f791f5048e00e4104801f00b6439c00983c1001e1034205860d085a06240c3939f009630b409e8bfa80cb47d401c805b003e019404284fd0816044c0c4859a80cb47bc8fa8247078218c4032809102ca18e2032d1ef23ea091c13383a680b7007c70180f700b6380409c80651856543202dc05b0ae600de09191ef03fa00da031c3850155016e07b92750072007c8fa85e5001e016c03a837300c5016e8fa80f724ea007c2f2805b00eb2b6457a8ac1106a2b3a02dc03923ea03dc93a801f0bca016c031cb3f16922d9c41a8b3280b7003c33a805b23de47d401c940f19f603dc93a8115003e07ac38a870300c601d41938813060101d69bc85e50106157c1a9800f0e0619d48498fdb208e237c46b85cb0b92227483f910f00ea31ba041c7730bda12146134063801e1c0c7019275003e47d42f28063113223a40328c2b00ea31bc89f8c6880eb003c03a8c51143a311a03ac76d226232fa032d1f505a2058c05e811280c71c0c9fa405ba4ea00e400f91f50bca003c025805b03ee2c9c5f38aaf17b21db4381871080b703dc93a81150072007c8fa85e523de07ac007876500b619d41288063167e2d245b38b330b3e1a543b684132171018e33a811523de07ac38182db1bf5016e0078a8515ea2b04567870305b60bfc8e9876c8097375c1b78371150900e68f781ff23ea091c1e08681007234f424d847f081a013c8b5843301da00ec2808d66807347bc0ff8715024a04ac027805b0219007e8f791f5048e0f043408715003e1dcc01c82e103fe22bc65a863115062cec2059327033a11dc2178099229900e600f877308f247d48f7871519760da42778a8319f64b4a01bc04f0219007e23c871523de47d41e08cbb048e103442584ef09e22a0c096803b0e7602f432782f6801f003c1d78387003d003e00f878b001e00dc009401f803e0e7c01c837b24c100e601c804b075e1ce43cd404b80960194031878b0aca40c201bc01f073e012c1c88039094611e4277870b251a10ac2cc8443024604a41dd8056803f0d9c01c80750e720e1400f825b05364a1c0df817902ea00c421a877300ca018c1da89b5006e09044cc83bf041e42440f680830e16004c5668ab6810711dc01883b509ee212c2778ced097e060c6f740758ee60194031804b00720ebc03a838306ce4904943817502f21b8437a8031076a00dc04f84f7109626642b284ef19da060c265407587024982033c1b104790196930803900ca17d41d7872909ea1cd4031804b07224b2421a82d90766075491a869708264b1c1c0844d11da23ac429896310a2206422283c300ce0c9c190812f03561364236887480cf00e496484350e6a1d843ae8e1b0bca1c2414d84bd077d019601c83b309d601941d79261258e23ac40c880f11da21441c0804b0722104c34b801303761c8c2b580630992583c0ea9235086a011c22682d90dfe2b34534811501e6214c222886105fa0314113838302363e32032c28d0071018e02583910a960eca025c03900964fa4231404b8096) (q (ReplayFast.packedGroup 6 0x115a018c2cb23e100be16595ea803f03dc8734019849a1702009c0e50145003e014801903ce003c009834f003e4aa4025401f826600643b7800f00260dc4017850d003e00c457184e303b60bac46b887321764ac2018c12d0e32025c3448191018206540e881cd000e183c01d8045195d0066007801306e200649548afe8027003c00c802f0026149c0188c191946073c57f8373255e2dca018d28f0ede003c01780130a4e14345fd8047019200c40ea828d060600ac0258133064e1c64096813710ee1e5c3264013801e00bc286804f00a21dbc94790c9070e004c0fc80c9003e4aa45fd820b009623744708719025a217c3d68133189a2f9c39c928b0b061932028c0191832003c9578b7306e6096c57f404f803200bc2a58c51008f00bc2a3850d0a8600c6947828d17cd006600c803100b6011c3218012808f006402d803109d607540238271005e1534099800f25e623a48b888eb11262064407856b094a0e0439e86fb01fe013c16c90931c1658ac5348acd10c20fe4272813510de38c43fb82fc809f13acb078051164d011e018802f0a9a04cc02d92f311d62064b078381025e112c709842b002603fc5349241164d006602d80312c1e018c0ea81331baa13ac00f8303009e019491a804702520062018c05b08f204cc3948381005e15343c5800f25e623ac474889322e200c400f8c91242201645fd8bab0c46327c9468b5480b3003c00f8c910e0211e402c928d25ae137c9068c9e80b3003c5aa825b00e100c6099800f005e153497988e922e20bac3948381265605b40a18031003e003c0c885a100b2076a02dc05b005e14343c585630a9a003c927802f0a9a04cc97988eb10be016c00f850d0f16158c394800f0eca317c648846f026e273c6b184b909be2d541e1850f088101c61b98ae280b704cc017850d003e016c0ea8303009e0194096908f2b160f44087932e80cb00bc2a692f311d245c4007804b027e1782031c4ff03aa02040eb83bb0121016e0e7801f02661ca4017854d001e4bcc47588e922e24abc031846f00ca016c05c4065a2e21d944fa81b680c7003c59f9093159d016e00787010b3a1ca4017876508de476416b924080b3424c05c404f801e007c6b04031803e3012017c05b00ca2cd4017806300b100be032841700c6003c02780130df600c4099807100ea2f9c5eb8acf01820f74096802f032901d60998137009e004c2708065006242a48ae80631e923d14157802d17da198478b405b8062019493d80630acd01665fd80630062317c099804f0026003c1bd806500b604dc37d8bd704322b8c5aa80f902da0162038cb3500cb04cc0318c730062019462c804f0026138464485631aee09ec2878b4880cb00c462c804f0026018c63984e1001e01941c380710f4202fa038c06318e600c462c804f002604cc00786fb00ca031446e889313c22d24ab58bef237617945e188d72176217c46f889d09c21c8c296807115b209441aa8319062e30d425b8513078624946404071809e004c007806318e61bec0188c590266019406288dd112627845a4956b17de20646e689c680cb003c0328bef0bda0e14279807480cb00c462c8133026e0dec007836f1692143c21d406380c6013c03281e70c310196031928f191204cc0188c59009e004c1c0834f02964bcc47588191aba4abc5a44063966a49ec0278133121a018c09b8031011637642b5800f002601c460c806504324a54016858916e63c5c7a180dd0c5604b47614071809e04cc03181371bb21dc4009803101fe4bcc5ec88eb103229a459387190d5e3ccc0008133009e004c07f813725e623ac40c8a69164e23bc3f188ed113a42a400f816d180a070cac280c303ee149412f817b00e24cba032c13300c604dc007804f0026306410c93bb16e5018e0278013006204cc5f380ff18dd013e0318b35009d018e864806309fe04cc03281370e5e018c6ec804f0ee200c4007870b1bc636f4357811522ea021460c8c5105ba02641908817101a0ee45b9870306de0bea04cc137064e16f439993ef197d0216018808b0266019409b872f00c637640428bd9258e23b4475889d1032217c04c8321064e16f492b87330ab9026639786d5254212e43868a50810b00c4045813300ca04dc3978dd9001e0b7404c809f064e0d0c1908b3306de021204fc09900ca018c099800f0b7a1ccc0568b9511d242ac9568bc11581026609982dd00ca04dc39780631bb24b1c475881906420c9c041406580c6013c0188133001e2f9c63784ff1bc60b746148115258e23ac40781d507722cfc015870306de0c9c17d40638062159c93d804f80c62d2402783b918e5018e099806517de018c6448555001d021640b8819215623ac88b8641181d0196099806319120e040188b5718b204dc397808520f62d2416c8321103201944758423190102160078327010a4b5c9514085864e04cc0318c89070200c45ab804f18e613fc62c81370e5e003c3b285bd24ae169439985e51902167c21188ed11d222743da85cf062a09841c188bb06d6129c8ae8f2e80cb1ccc099806319120e04018804f18e6316409b872f186a4b1c475881906420b645a38b4880c7013c639806307122fba031c04f18e630d48b785e518560c9c064837909fe00c462c8133026e1cbc385800f0eca0b74190881b102e258c44e90ab0eda) (ReplayFast.packedGroup 6 0x1ce02780370a6101b608b80e700da00dc039405f88f6017a039c0730e7a0352039c03f01ba01cc5d8809b01262e6458687270e0605e442b95790a9e227a039c0dd024e1ca40be8b3d00e61c0c2aa9579006a2f8a0bec12702fa2a0438182d90aaa2aa459a8ad5055649d4570417d81ba1a3c3948af102f2013c59041798d1e19b438183732af2443c01a95c2824f00fc0938ae880bf017c18341278d0200fc6218c650e5e2d6c16c87030a0e32740278c010c36042c63c40bb864e05f43b0406d807e039c0b78c9716a2045c027855517ed00ee1a182070bae080c1848621024e00ec03680ba822f13a408b803f255e14dc073817e822f00fc21081170d1e4aa4027803f0842103c2988178829315642984117807e037402781be81f300fc0bf8b350a6d03262308d2f0852142c274840101921ca42ce870508de12243ca8808819300fc0a440aba3de0f040ff830e814b2c2c5eb8a7e80bb04b448a8616807f00fc0f3805d246e18fa031c4df1b8d00fe0148003007e018c486855880c700fc947876f060603043448063000e0b3c07c8191014a16a2031c0c1006e19a466a938c807f00fc94780630a1a0322031d53b0b61018642a8522807f018494781d50a62012401f9313001204dc7fb80050e6202ac38580628093012408b4061833615ac01593f700c20f7ca39859080c300ac9fb838700c1066e94781e70a610126078837306e22c7200bd295002e05f40b5819b005a2b241ef81a9000206dc0d0401782fa05ac0cd805f005a00fc27f870b0a061d443ab8349252a2b2400b8663009106dea6185968343017c01f82b916ca01220cdc05f007e15a202fc03f1b8200b493d858902fa05ac00184fd00de4d2c02f417d805a00aa0bcc1b70639048e21f919f08b9044e24a845d081e07dc0d084510e560bd42ed8a34819b0fa41ed83cf082a076400f839481971a8408940b5815a10c203fccd5047901d6acb8c0080e344fc0fb837f0dda4c1c6244065815a03da030c02b00c20e62027c38306ce013c034922300c34974066404f83fa0e6201ac26106f200d42fb8068806b013c1bc8061000e00ac01a80070056019416392af04c21dcc66c859b019607940ca406585924abc28c80351ba9018602782c7000e4abc1bc928f00d249041b392870dd205f40bc806119b201c42b181a880c30d9c0be800705924a3c030925d00e9013e0fc8379009e0e64943836704c207ec0e8819b06ce4a1c130812300ca490437486e1043e02d401680b700fe122ca8e404f86f2013c0fec1d1033607f411f806883fb4a1c1b3826103f75294156404fa50e0d9c9578261009d07e61bc928f05061dfa027c393009e57dc92d404f809e0e4a0ddc51d037507d604d8381075101661bf95ff00b223a436a92ec809f013c15641f38116483a0f7c66d08a218720f0c003091d032691b863f007e461406487972189077e954832e83b3151c0b9846f0e420b74102813706f607bc40b885d0969044e228869110a22294222898d10d10176089805d0f2e49ea0ebccaf055e0d1496e405d8192044c39c87310db2075c02e90a883af065c1cc41af8e3a1c8c5c640758e0e158c03a84ca8247357c992927e81970a0c03480070bee1aea03ac65f1b25015e0608075032a015c09180ab0002032a03ac0c1000e347c0c8825904ba01d202bc3030e1603040ca81290246015c28183bb035d06ae181847b214e05dc0d5403781821a2401b91ef0782048c0fe85de839f30045d88bd715d1072e37d86ff08b5070e21c92ff095906fe29b817e8377108429a8394836f571469741b388f64eeca0294751b5a13041f141b187b202a20d6c12d05463702073c3430e32000c96e80e70dd201a44808062835749e4a7a8403019635540cb41a788f60c1a0cec50d0a4e1594831400fac12003a032c065001d00e635280388333578c00741978596003a0c9c6a50ba9062e32d800e806300c400741818616003a0bac1df001d05963528252801b00340074163832e003a0afc6f1001d00be017800e82b31a940fc41538b9a003a073c0e7001d05462c0800e829f1a9416a414da92e003a0a5c8fb001d051e6f5800e828b19f40074141944a003a09fca07001d04f6328800e82731354007413589a6003a029c053001d04ce6be800e816f1a9405b412f8d4a2fb2095c46b001d0496304800e823f57ec007411d973a003a08dcabb001d044e4d9800e821f46a4007410dabfa003a084c8e3001d040e87e800e81f31a944ce40f7a2fa003a07ac33b001d03ce889800e81db0ac400740e5aa02003a071c6a526ad03769e8800e81b7315c00740898112003a069c8b7001d03468fe800e819f343400740c58d4a436a05fc611001d02e634e800e81631a6400740ad8cf6003a051c677001d027e232800e813b117c00740998d82003a048c6c3001d022e37d8703050d017e2b5859b19e21404275807d01b6017c681814d01220534045405f80fa33c4a328d1b028e17ec0c380291a16021c3df805e8123346c981809d11b1022e06d88b0810b1c2c0c940758e16060c215802d0b0901c62b286de80cb1ab4165839900d207440e6846b004e189c04481972bf636e484e83ab05ce040a031c38d005a1d7202dc34f0c1501662a4887480a30dfc125404f8492053a005c00b1a5d012e067927a808f1c5465d40458df6)))) (q (q (ReplayFast.packedGroup 6 0x13c00f86530cda38d40e2857b0066000c01f873504d21cf40278b1f0ee24f0424082a30e1613bc08888cd0252061c8b4806f04dd0136005868f00ee19b42a0804f003e01b40fb913f0e4a23b4475885710a2229440c86f90d96194c03a89d70afe0adc0538041007e013c0fb85f30be2002c22887250a820134347873d0702024c1af8c6110c20c842e3958e814f000c49e4093807e1794027804d03ee137c04985c7079a218419383fb05822682049c03f009e07dc2e884490426030c0aa87590e6a159c461901480db1a3c03b8541009e1a84399806d11da23ac47488ef10a2229440c91710f5a2f8432986f90d8e1b2c22889d70bca5464918821307861124020838110c20c94193819f27961d7a036c68f00ee150402792f30083000c583401f80160bb4381801f0cea0dcc027806d0a820104a73909311ba235c83f80a70a4e02ac04988570d9e2dfc085847b0e160a240b740ab809e424c46b907f0155029e02780410a82424c46b907f0e060dcc33a94e7014e02ae5bd8a551711029e02780410a82424c46b907f227e07dc46f88a510a21c0c1b9867529ce024c62085ad0d1e2dec5be81ef08a2275c0d284490bca0f0c9f14093809e01042a0913f03ee02b4018406d807e013c00f8703001601b45ef810105b614f41528c3a80db00fc00f8703001601b40808bd705b614f40b693c1174d01b601f801f2126237446f8963009e0dcc38182ed001601b406c93c108f63704085817b02ee302c25e85e504fe07dc049926705121c2c60e406d801614fc00f83730cea01b40f78233089a0192036c03f009e26fc005801f2126237c452867500ea14fc46e889306e61c0c0e381c9014e1a0c317844f00da30747058b8c814f00fc005804f003e424c46f853f12c60bb40539087181600fc1e0810b0aca40da053c03f09be424c46e880f009e0dcc38183ad014e126c08a82ff03d607b470240a7807e0bb402786d0812700fc17686d080db00fc02789c305da03743688c0b00fa0aec4ea401f80164aa4027806d0a7e0bb400f4075856615fc0cb406d807e2a8c0208ac6803f013c01f870300164aa431b801f156a14846ef85eb15ba4f040b683d70216358200fc03f00164aa404d801f0e0601049638729070223b447588e9114a224c8b8806d154e4f040bd817700ea11444eb85e50216370413f818d03b501d601f93c102ee05ec0a080a9058a159c23b83b5097e371c0a5406d8a4e111caba820b017211b40a384a90ab5007e01f800b009e007c9548ac6803f01049548aa2802b00fcad1400b809e00fc0058c0100da15345c092f311d2005404987010ce2539c03a8197003e14542ce8bd308261a5c454824f021e2aa4135807c8127002c027840e80eb00fc005804f1802103c036801500062c8403a803f0016013c0018b211802103c554909311ae2e0483f864880eb015c0bf854d024100ce01f803280db007c005804f17d500ce00b82cc80174aa401f803315d2002c1bd803f006610841b88251002a002c16e84b2806701b400a8701001603fc0bf80e70066155402b8a8080db002c07f817f00ae002c07f817f01ce10a4385837d069e007c00a85ab063a14c415a87350191002e036834f003e2e7c954800b094501b601f8bb0803f005400f806d012619cc03a8d2f12fe04ea03ac01f012609440d5834f00da0bb429882db002a1c1403a847b0e160a2441791a0812700fc0d5801f069e01b41768531002a1c1418e8ae9164a026a036c03f00ea06ac036801f069e039c2988b0d16b62cf45408635166101d601f806d003e0d3c23d80751c321c649dd812d04c6075a03ac03f01f2007c1a781ab036a0dc400a867302fe1bf403682ed05b607b40498881101e12f4057817103e61cfc5cc897f00e9024e33980b280eb07b4128867305b6237c46e8801047222b2039c03f034d017e01f805e80db00fc00f834f0ee200542d5806d0e6a32d4277842b0e160b5c0828aef27761d641d685e5060a105ca3a816d030e218c225810703d2179ca0380d10a62349c1ab883112c616bc3808705085101b601f817f003e0d3c00a886300da2ec40258e192c5e06ac574406d807e005407c8671003e0d3c431817f0dfa1c7407f8b910d2e48f40d5800a803f00fc00a801f02fe03e423d8b35035e30044d489a7006e1294431807511d6224c0368073251a137c278927b1bfe029c48284c10bca05340fb4073807e007c59a8c01002a03e4338817f035e218c37d8bd30d2e48f40d5853080db00fc0bf80150006095c70c4037a4f6009601f8566803f2cd401f8015081e30045c08701003e0bb40128863029246e2012c03f1702007c00a8c01015a04245e98aa9258e23b44b194a1019d007e0738b20802b00fc036817f002a013c6d14015807e045c03680370006426c0cb92af036a01cc33a802900fa09ac1b8801503660094049401580064abc0cb80f303ee009401f812d255e1c544319085082211f4049877108f6384400f817b235e130400a4093825a4abcac5807923e9009601280aa80e700fc84d809302fd00de08b806d006e01ca06ac2d9065a1c8c4078819015e0bec19081f1063d01ce039804f02fe00fc049c6fb039d01ce01f8073009e3862039c03f02fe1c7437d8073069e0dbc16d8863266d01ce01f871502fe01cc0278b810d0200dc13292270369) (ReplayFast.packedGroup 6 0x12602a804f009215b436488e92156000c028801b1a8e077a028cd2306b24aa400440498a1a008602c800a803701ac00d850d01b2001c27780848037104c34792a9009e006c25180510006012200dc05500d6002c02792a90a9a008400d406d809e1172035c50d00b3001c0ea806b03aa005c07c859480ab001c02c8055002e461401940598a1a03e402ac0070e6a001c01981d501010096041800a8043002c027850d000e125418d84130cde044c39980ca803714cc286868f11da048c2938654800f4aa4001802100aa01bc012807711d245c47d9805b00de0094010805500ee23a48b88fb311d6206438e804f0d1e00241c080070bca17bc2fc81f7003629e41968d5d17fa0cc4078401b8c2a47d45914007804a19b4010806f000e015403b88ed114a013c47491711f6623ac4498009070201b447787e30e3a1a3c3b281d50ad61aa4b15801b0b2637fc02c894114f224f406f852d07ea1b8c9ae826b06261f2c655813702da07040c780950896031c69a8437115101de38e804f0bb256bcaca837f0a5a15342ee405580de013c010868f004a015403b8003000a3ecc46b907f0c922e2202ac04f00420094558837f00aa23a44b38d5080df0564012406d8d1e08b4301897480b325d40ab848680ab00844938be50bb214b42a6927b186d008600180250116013c010805900dd0086954804f024e0154012808b02423ecc46e88d72176008403681748043224c0958021013501b6956825124a24b8c0b690a9019101660838bd7255201b202ac14b02010096012804f2552026405580b301860dec001807502424f54617882f02161c543408264804b4aa4027802518361a3c241825100aa114c0b988b907f901560128483009e306c347927b0a5a1aac20d4025804a0c0c003402580aa03fc012809a80ab000c02780550ada56bc475889310321c7422d81cb1a4635741968bfd2c561174a9f82130bca57e40a04025809e15b401240558a5a153493d843e808b00449ea962b1a450096003804f004a176447588190d1e011402a86ab08ba357469140558006013c00840458006001c02780250bb21c7434793e90072011422d825102e601640f04045800e23b44b1804f0d1e1aac6f6925f02cd00e61b086ab087d0096296854d0b1e49ecb07843f2b4a0d82010d4e50dfe0352003c05500420364094802503a2001c0a780b7018a01f4201905f208e40ec1d0803900520e340228e6b2672061419c4045841a021a01cc14f080640ec003807d02b601fc833823703a2031482380b720be40340ab80391cd6035c4b44039831200e2012c02b00aa33540ad80030699008602a8771028605dc0bd808d24f60094066852d166a3354226800302ca06ac6e482111a4e000c014802b000a048419380450e3a1c6c01085f913f2076a066ccd502b604bc25f84c1017a11dc0ca802b26c21212046c14300aa053c05b818307c10156005808d08a203ac02780e3028649e40c280290d7e10b40668529075a01542968491014a04141b8806680ab013c005926302920152071c0eb009e023406c812900ab001c54b802900aa0304344828b050a038c87b4055800e01f4353800b08a2033483181d30af2009c02a900d06f2000c291812105e6121a075c00b011a11442b7852d01b22cd493c80290006148c09080610d1e1254355832e819b2b0c233837117b5023600580cd02860234075856e811b07340e88007294a061403e80291d5e10b4732808d087a3f543a99057046e1c5a075c025001615d426180eb267227da066c0d902524152029c053031500fe01f80cc82fb00fc0fa4179807e06ea0bac03f032505a601f819c82ab00fc0d64011807e00420a6c03f02d1052e01f822880b700fc02d4149807e1e120a1c03f2781050601f858c827700fc2a2412b807e377a094c03f1861049e01f86d0824300fc2904117807e353a088c03f09cd042e01f84c6821300fc2624107807e2c62082c03f17bd040601f8c1c81f300fc2b440d9807e1592064c03f174d030e01f8414816700fc1f440af807e0f6a055c03f079d029e01f83ca814b00fc1d84099807e0ea2049c03f072901d601f836480e300fc59c406f807e2cb2036c03f1515019e01f8ac680c700fc56e404d815a02e40298181013e0262020c03f278204fc0b6824f09f5007e0058541003e004e01f80b9032e02b4032811b013e02740d189ad005649fc0e6823d00ce08bc48a86ef0026060c70e8492803f00fc00f8033050e1c7404592a9032e002c2a0804f0082028c07980cf00e2179447588930e8a46ec26f804702162c740ce80a4808300fc00f8033050e1c74045804f00163584020804d00b629e2026c03f003e013c005803301160a1c38e8d610082148c0cb807d017215040568065023605d42f2819d1ca616c428b842700c64f02020c54129ce225458440338066065c05c80650236027c04e812b0047008c0154033800600cc336801f001601041bf8143255229fc53d805f052a1c2c39a84ef1625010600f8033009e4aa453c403380161a3c03b866d0a82013c00f86531c6a00cc32a88a513ae17940018b1f08b2017a019c03f0cda002c3478077009e007c3298e35009a09a439e803300062c7c3b893c102161c2c02f8cb5145e1cd415184ef0eb2060c0c380410bca34e41c087291a7500ce005868f00ee)) (q (ReplayFast.packedGroup 6 0x169a006c001001a013c01492a90241003e014800b0a82002c29f80032552019c1b88373020a4abc03840078002065c001800b009e001c2968149025214fc2a08481020a147c0c2802923ba0dc46118066800f0004001801f001e09a40278013000d003e00080b900020734007814501ca08f412380c101a5003e02780030016003c0b48063006e012c003400f8002007c0014009801e1414004400f801e006c039400f80160054000870b032e07340e88163027203bc04440038002002c008817900060364007801d03a607340e8809d0111003e0008003015a00c40cb801101b2229c0058133005a15bc04f80228007000c008804f0275000e0008197015a000c1bc839900d201942c380ce8007004406c800f02f20084000819700061d9c03e8029002e38b447692a9009e125418d8697082609ac13a88aa80430d3c01492a900b6001200ec0110016005606c8570801f0004006c197025a005400e81cd03a201e432281a30122047404b85b506121bbc00690f3126a003a00ec001032e005401580b901e900560008133077a100c2038090802300dc025803700362cd400a80108037000439a870b02be240427788a702ba179a00ac0150002008439e800b000615040cb801b0ada00742588d232b52467414888f102de108c07984ae803b000c13482ed004a20bc47592c70039009600080030ada009447490ab27aa03740008881032e059c25e85e5023a000409f40258002206440782d900061ca42b6800b0a8209a417680e908461a2c0a38025063e084c06880a102e20582012c0010016000c074868b028e15042b68423258e1ca4407888105b21cf43b3832b065200940dc870503da010c25e908705fe0fcc07d860711060462012c36d0929008600d8001032e0054000800b00061504176856d002e23ac4748819112642ac9ea8c1b1a461c74022832d05b20c7c2f282130122047408f94752986003a00dc021035600040cb801b05d202c405f811a804306ac2418003013603fc59a831a8037000400580030a8205f421188e92156026c00a80410635005e001930722c2119a001c00100060374000801b014e005c05780b30006008459a809308de06648fa800b022e02942f284e115f1008600b803f0005006e00081250005005e000800301461c5402383c109e2502c0a881352a4d000e95480010132000c00b810b01661bf400d80c30e4619cc010812d25ba009402e8617061227bc26f8cc103d643cc1d681030b66029c4b185e92abd00860598001067e0d0437e80c30e461c6409692af0156009409a8020804b04b495780ab0e32030c9dd928b0126081405740218002167439186fd064e1dac16e8021105e19cc26f8027032a063c0b689df06f21d2446788c912c622ec23684a1195e0eb407091950bca014a010c89323b211b48a9401b8002065c06180b30e460754af992af07320c9c0a980ab06f248d4048908f09be17940b6874b2466277a00bc0e70005002600080b9015a013404e80da800700240578003002e0c9c48040178216005c061807505b202642f2801b1325005e001800908b202ba001c009015e0534085801b0002030c059872300ea0cb438282d9013219cc2ce811102121e0c48f89931022202c2f285ff0bd2200440a90bb014e040c1098323063e00d405580030ed609444e980fd0f7209f499181dd057a0e8c04788028013053408580170042030c04c807501661e0c4058815001206f40554017802e024c59a81208043042c0a68017012601d404c802500421dac59a80aa804b1c1406182d908da1c2c59a8289015620bc12891a08043030c39784a50e0a0b642ce87bb2456258c40584bd02e2179405d401781861cbc03a870505b20264339859d0ed211bc91586d7111e202c40f9087075a005c059870b00360bfc8388115157d006e0278120802f1e0c0908009806a3572001c0750156026409092508003013c95480010006001e09080288003000400b856b0066001a000c00100364aa419a80170a821a3c00180248003002402780210002005c2a08007009200e401e85e5186500e601c80070e6a005c01086c911d242ac2b5801b0c7619ac337803b00aa01442ac870903b501569548334807719bc335863b000e1cd438c8051066a00ec1124051a7524ebc47b40498072005c01086c911d242ac00d844d08a20e5c9d4927902da0cbc4ef841c807300e433792a9063500e6003801b087e00e424f80170042125414a85e52752552c24b83b703c602a201cc01700421b2447688a502ce19ac01c852f10d2125201cc01b087e001c00b80210d42125414a85e52bf255349d48221036100060008021806a15b2000c00706860c9c00b801b0d9223ac40c8001094a00841b081c305b212b2010c001094a002600b80070ad6017a000c017000e4aa401c802906861b244768001004223a485588eb103221444b183270a8215ac3478b35028600240b68729003a1144028850b199e22e44ef83210c76191c1d28131052a214c22283ed0a11007602484948003005c309807d0002007201cc0070686005c2a0801b0d1e0cd4012c04f0071008600b85410d1e0d8c19986ab00d9005e003800b03aa00849f480170b360a640124049891e56a4197401b809e015400d804909290146001845b000e13bc385804700ae059c2cc86b70635) (q (ReplayFast.packedGroup 3 0xc00081d5000a001c0b5810c800f000c0008197000a0934076813d03aa166c00c8001017a02d2002c083000700040cb80070732000c003800f001a001400480ff0df60de498388eb11d2224c1a3809b0002065c015810f064e004408e4009800200140038009000600ac014836f050e0d0419f80ad026a03da002c00d002600240278bdb0006002c014800525522ac433a8e3502aa2fc2002d2a90009004e027800700560004001800f001a02b437d832700261a5c45985e5019d004e000800b0006001c007800d0df6065c1cc802906f24c1c47588930b4e01ec5e185e509be2f3c08e8479021e4a3403040118bca) (ReplayFast.packedGroup 0 0x8003005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35558 : (runProg 6 (evenMask 217) (s35558,get4 s35558 0) p35558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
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
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,(R (R Z7717 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨(R u68 Z1854 68),Z5571,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z6634,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z170 68),Z3749,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,Z5081,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5828,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6916 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1314,Z5190,Z1314,Z1314⟩,⟨(R u106 Z2281 106),(R Z6062 u94 94),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2951 57),Z7173,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4344 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u15 Z1572 15),(R Z5424 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2475 u64 64),Z6340,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3183,(R (R Z7433 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3581,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u65 Z26 65)⟩,⟨(R u87 Z956 87),Z4660,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u102 Z1954 102),(R Z5717 u103 103),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2706,(R (R Z6688 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3793,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1165 87),(R Z5101 u91 91),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5848,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6991 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4170,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1364,Z5333,Z1364,Z1364⟩,⟨(R Z2345 u110 110),Z6126,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3002 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4385,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),(R Z5482 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6400 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3263,(R (R Z7488 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R (R Z7826 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4690,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1990,(R Z5736 u103 103),Z1990,Z1990⟩,⟨(R u53 Z2729 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3840,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u87 Z1209 87),(R Z5144 u103 103),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2221,Z5867,Z2221,Z2221⟩,⟨(R Z2909 u128 128),Z7051,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4259,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),Z5387,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2411 15),(R Z6194 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3068,Z7281,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z730 15),Z4418,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5502 u91 91),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2610,Z6474,Z2610,Z2610⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3721,(R (R Z7848 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4718,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z2070 102),Z5799,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2749 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),Z5173,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R u121 Z2934 121),Z7119,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4306,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z5405,Z1485,Z1485⟩,⟨(R (R Z2449 u79 79) u103 103),Z6266,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3103 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4543 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u103 103),Z5551,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2663,(R (R Z6530 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3464,(R (R Z7642 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R Z7728 u110 110),(R u1 Z12 1)⟩,⟨Z911,Z4624,Z911,Z911⟩,⟨(R u68 Z1862 68),Z5575,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,(R (R Z6650 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z174 68),Z3760,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z5086,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z5834,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6937,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1335 u94 94),(R (R Z5316 u91 91) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2287,(R Z6086 u110 110),Z2287,Z2287⟩,⟨(R u121 Z2974 121),Z7191,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4353 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1594 87),(R Z5428 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2485,Z6350,Z2485,Z2485⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7450 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,(R (R Z7781 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4668,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1966 102),(R Z5721 u103 103),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2713,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2713,Z2713⟩⟩,⟨⟨Z225,Z3803,Z225,Z225⟩,⟨(R u87 Z1177 87),Z5108,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2193,Z5852,Z2193,Z2193⟩,⟨(R Z2880 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4176,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1396,Z5337,Z1396,Z1396⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),(R Z6154 u110 110),(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨(R u57 Z3012 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4395,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1700 65),(R Z5488 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3327,Z7513,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4702,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2002,(R Z5744 u103 103),Z2002,Z2002⟩,⟨(R u53 Z2736 53),Z6779,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3859,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5157,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2228,Z5871,Z2228,Z2228⟩,⟨(R u57 Z2917 57),Z7077,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4282,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1438 96),Z5393,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2415,Z6214,Z2415,Z2415⟩,⟨(R Z3075 u64 64),(R (R (R Z7289 u64 64) u110 110) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4520 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1776,(R Z5506 u91 91),Z1776,Z1776⟩,⟨Z2632,Z6486,Z2632,Z2632⟩,⟨Z3382,(R (R Z7587 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z4726,Z1076,Z1076⟩,⟨Z2076,Z5807,Z2076,Z2076⟩,⟨Z2753,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),Z5177,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u42 42),(R Z6014 u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2938 121),(R Z7134 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4311,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),Z5409,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6286,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7369 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4552 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z5557,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,(R (R Z6554 u94 94) u110 110),Z2668,Z2668⟩,⟨Z3471,(R (R Z7659 u64 64) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u1 Z17 1)⟩,⟨Z916,Z4642,Z916,Z916⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨Z2697,Z6662,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z181 1),Z3776,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1156 87),(R Z5093 u91 91),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u106 Z2176 106),Z5839,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u53 Z2809 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4161,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1339 u94 94),(R Z5322 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2302,(R (R Z6098 u64 64) u128 128),Z2302,Z2302⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7197,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4360 u91 91),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1649 96),(R (R Z5457 u91 91) u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6364 u94 94),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z3234 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R (R Z7795 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5725 u103 103),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2717,(R (R Z6708 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3827,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u87 Z1181 87),Z5112,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2207,Z5857,Z2207,Z2207⟩,⟨Z2892,(R (R Z7030 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z499 15),Z4183,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1404,(R Z5366 u103 103),Z1404,Z1404⟩,⟨Z2403,(R (R Z6168 u64 64) u128 128),Z2403,Z2403⟩,⟨(R u121 Z3026 121),Z7262,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4402,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1736 u42 42),(R Z5493 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2582,Z6440,Z2582,Z2582⟩,⟨Z3351,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3684,(R Z7838 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z4709,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,(R Z5749 u103 103),Z2038,Z2038⟩,⟨(R u117 Z2740 117),Z6801,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3863,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1223 96),Z5163,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2235,Z5962,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4291,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,Z5397,Z1450,Z1450⟩,⟨(R u15 Z2419 15),Z6226,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3088,Z7304,Z3088,Z3088⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4528 u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1788,(R Z5534 u103 103),Z1788,Z1788⟩,⟨Z2639,(R (R Z6492 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3415,(R (R Z7617 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5816,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2758 53),Z6895,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,Z5181,Z1300,Z1300⟩,⟨(R u106 Z2272 106),Z6030,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2942 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4326 u91 91) u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1509,Z5413,Z1509,Z1509⟩,⟨Z2458,Z6302,Z2458,Z2458⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7392 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,Z4596,Z887,Z887⟩,⟨(R u4 Z1833 4),Z5563,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2672,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2672,Z2672⟩,⟨Z3489,(R (R Z7681 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨(R Z940 u23 23),Z4650,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5583,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2701,(R Z6674 u110 110),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1161 87),(R Z5097 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5843,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u117 Z2833 117),(R Z6967 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4165,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1347,(R Z5326 u91 91),Z1347,Z1347⟩,⟨Z2321,Z6110,Z2321,Z2321⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7212,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4366 u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5474 u91 91),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z6386 u110 110),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3603,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4683,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,(R Z5730 u103 103),Z1982,Z1982⟩,⟨(R u53 Z2724 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u102 Z264 102),Z3833,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5140 u103 103),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,⟨Z2904,(R (R Z7036 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z517,(R Z4254 u91 91),Z517,Z517⟩,⟨Z1418,(R Z5372 u103 103),Z1418,Z1418⟩,⟨Z2407,Z6178,Z2407,Z2407⟩,⟨(R u121 Z3037 121),(R Z7274 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4412,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u106 Z1746 106),(R Z5497 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2601,Z6450,Z2601,Z2601⟩,⟨Z3357,(R (R Z7560 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3692,(R Z7843 u110 110),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z4713,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2053 u38 38),Z5792,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2744 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),Z5168,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨(R u121 Z2930 121),Z7112,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4298,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1471,Z5401,Z1471,Z1471⟩,⟨Z2430,Z6234,Z2430,Z2430⟩,⟨(R Z3099 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4536 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5538 u103 103),Z1805,Z1805⟩,⟨Z2659,(R Z6518 u110 110),Z2659,Z2659⟩,⟨Z3422,(R (R (R Z7629 u64 64) u110 110) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1094,Z5074,Z1094,Z1094⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5822,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2781 117),Z6902,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4126,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨Z2276,Z6046,Z2276,Z2276⟩,⟨Z2946,(R Z7168 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z633 78),(R Z4338 u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1553,Z5417,Z1553,Z1553⟩,⟨Z2465,Z6326,Z2465,Z2465⟩,⟨(R Z3179 u64 64),Z7408,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z892,Z4606,Z892,Z892⟩,⟨(R u4 Z1838 4),Z5567,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R (R Z6600 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3498,(R Z7688 u94 94),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7721,(R u1 Z8 1)⟩,⟨Z903,Z4618,Z903,Z903⟩,⟨(R u68 Z1857 68),Z5572,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,(R Z6638 u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,Z5082,Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z5830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2786 117),Z6917,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4136,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,Z5191,Z1316,Z1316⟩,⟨(R u106 Z2282 106),Z6074,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z2953 57),Z7179,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4346 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),(R Z5425 u91 91),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R Z2477 u64 64),Z6342,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7439,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),Z4662,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1957 102),(R Z5718 u103 103),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2707,(R Z6690 u110 110),Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3797,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1169 87),(R Z5104 u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5849,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6998 u94 94),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4172,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1365,Z5334,Z1365,Z1365⟩,⟨(R Z2346 u110 110),(R Z6130 u94 94),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3003 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4388,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u1 Z1668 1),(R Z5484 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6402,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R (R Z7500 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R Z7827 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R Z5737 u103 103),Z1995,Z1995⟩,⟨(R u53 Z2731 53),Z6750,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3841,Z281,Z281⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5145 u103 103),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R Z2910 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,Z4260,Z546,Z546⟩,⟨(R u96 Z1433 96),Z5388,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2412,Z6198,Z2412,Z2412⟩,⟨Z3072,(R (R Z7282 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z731 15),Z4419,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5503 u91 91),Z1765,Z1765⟩,⟨Z2611,(R Z6478 u110 110),Z2611,Z2611⟩,⟨Z3376,Z7576,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3722,(R (R (R Z7850 u64 64) u110 110) u128 128),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4720,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u102 Z2071 102),Z5800,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2750 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z5174,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨(R u121 Z2935 121),Z7126,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4308,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),Z5406,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2450 u79 79),Z6270,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3104 u128 128),(R Z7359 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4544 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),Z5552,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,(R (R Z6532 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3465,(R Z7647 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u1 Z13 1)⟩,⟨Z913,Z4632,Z913,Z913⟩,⟨(R u68 Z1863 68),Z5576,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,(R (R Z6652 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z175,Z3762,Z175,Z175⟩,⟨(R Z1126 u94 94),Z5087,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2164 106),Z5835,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2806,Z6941,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z4156,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u94 94),(R Z5319 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2293,Z6090,Z2293,Z2293⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7193,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4354 u91 91),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1637 96),(R Z5429 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2487,Z6354,Z2487,Z2487⟩,⟨Z3211,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R Z7786 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5722 u103 103),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2714,Z6702,Z2714,Z2714⟩⟩,⟨⟨Z228,Z3806,Z228,Z228⟩,⟨(R u87 Z1178 87),Z5109,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2194,Z5853,Z2194,Z2194⟩,⟨(R Z2881 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u106 Z482 106),Z4180,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1397,Z5338,Z1397,Z1397⟩,⟨(R (R Z2372 u14 14) u38 38),Z6158,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨(R u57 Z3013 57),(R Z7254 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4396,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,(R Z5490 u91 91),Z1706,Z1706⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,⟨Z3331,(R (R Z7521 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,Z7835,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4704,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2003,(R Z5745 u103 103),Z2003,Z2003⟩,⟨(R u117 Z2737 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5158,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2230,Z5872,Z2230,Z2230⟩,⟨(R u57 Z2918 57),Z7080,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4286,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1439 96),Z5394,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2416 15),(R Z6218 u110 110),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3076,(R (R Z7291 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4522 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1777,(R Z5507 u91 91),Z1777,Z1777⟩,⟨Z2633,(R (R Z6489 u64 64) u128 128),Z2633,Z2633⟩,⟨Z3385,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1078,Z4727,Z1078,Z1078⟩,⟨(R Z2081 u103 103),Z5811,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),Z5178,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2269 106),Z6018,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2939 121),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4312,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5410,Z1499,Z1499⟩,⟨Z2454,(R (R Z6290 u64 64) u128 128),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7382 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,Z4590,Z864,Z864⟩,⟨(R u4 Z1827 4),Z5559,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,(R Z6557 u94 94),Z2669,Z2669⟩,⟨Z3472,(R (R Z7666 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨Z917,Z4644,Z917,Z917⟩,⟨(R u53 Z1885 53),Z5580,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,Z6666,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z182 1),Z3778,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1157 87),(R Z5094 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u106 Z2177 106),Z5840,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u53 Z2817 53),(R Z6955 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,Z4162,Z436,Z436⟩,⟨(R Z1340 u94 94),(R Z5323 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2316,(R (R Z6100 u64 64) u128 128),Z2316,Z2316⟩,⟨(R u121 Z2979 121),Z7199,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4362 u91 91),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5458 u91 91) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2502 u110 110),Z6374,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7796 u64 64) u128 128),Z35⟩,⟨(R u4 Z986 4),Z4678,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5726 u103 103),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2718,(R (R Z6710 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3828,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1182,Z5113,Z1182,Z1182⟩,⟨Z2210,Z5858,Z2210,Z2210⟩,⟨Z2895,(R Z7031 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z500 15),Z4184,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1409,(R Z5369 u103 103),Z1409,Z1409⟩,⟨Z2404,Z6170,Z2404,Z2404⟩,⟨(R u121 Z3027 121),(R (R Z7264 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4404,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5494 u91 91),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2585,Z6442,Z2585,Z2585⟩,⟨Z3352,Z7536,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3686,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z4710,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2039,(R Z5750 u103 103),Z2039,Z2039⟩,⟨(R u117 Z2741 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),Z5164,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,Z5966,Z2236,Z2236⟩,⟨(R u57 Z2927 57),Z7105,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4292,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1453,Z5398,Z1453,Z1453⟩,⟨(R u15 Z2420 15),(R (R Z6229 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3093,(R (R Z7306 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z799 78),(R Z4530 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1789,(R Z5535 u103 103),Z1789,Z1789⟩,⟨Z2645,(R Z6494 u94 94),Z2645,Z2645⟩,⟨Z3417,Z7621,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,Z4731,Z1090,Z1090⟩,⟨(R u57 Z2099 57),Z5819,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2760 53),(R Z6897 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3914 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1301,Z5182,Z1301,Z1301⟩,⟨Z2273,Z6034,Z2273,Z2273⟩,⟨(R u121 Z2943 121),Z7161,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4328 u91 91) u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1518,Z5414,Z1518,Z1518⟩,⟨Z2459,(R Z6310 u94 94),Z2459,Z2459⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4598,Z888,Z888⟩,⟨(R u4 Z1834 4),Z5564,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2673,Z2673⟩,⟨Z3491,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R Z7760 u94 94),(R u65 Z23 65)⟩,⟨(R Z942 u23 23),Z4652,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1914 117),Z5584,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2703,Z6678,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1162 87),(R Z5098 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5844,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u117 Z2834 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4166,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1349,(R Z5329 u103 103),Z1349,Z1349⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z2999,(R (R Z7214 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z708 15),(R Z4368 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5475 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6390,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R Z3259 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,(R (R Z7816 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4684,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R Z5731 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2725 53),Z6734,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3835,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5141 u103 103),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨Z2216,Z5863,Z2216,Z2216⟩,⟨(R Z2906 u128 128),Z7041,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4256 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),Z5382,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2408 15),Z6182,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3039 121),Z7275,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4414,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5498 u91 91),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2602,(R Z6454 u94 94),Z2602,Z2602⟩,⟨Z3359,(R (R (R Z7563 u64 64) u110 110) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3696,(R Z7844 u110 110),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),Z4714,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2056 u38 38),Z5794,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2745 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),Z5170,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2240,Z5982,Z2240,Z2240⟩,⟨(R u121 Z2931 121),Z7113,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4302,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,Z5402,Z1472,Z1472⟩,⟨Z2433,Z6238,Z2433,Z2433⟩,⟨(R Z3100 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4538 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1813 u103 103),(R Z5539 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2660,Z6522,Z2660,Z2660⟩,⟨Z3424,(R (R Z7631 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R Z5077 u103 103),Z1098,Z1098⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5823,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6908,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4127,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1311,Z5187,Z1311,Z1311⟩,⟨Z2278,Z6050,Z2278,Z2278⟩,⟨(R u57 Z2947 57),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4340 u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1565 15),(R (R Z5420 u91 91) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2467,Z6330,Z2467,Z2467⟩,⟨(R Z3180 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z895,Z4608,Z895,Z895⟩,⟨(R u68 Z1848 68),Z5568,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,(R (R Z6626 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3503,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R (R Z7722 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z905,Z4620,Z905,Z905⟩,⟨(R u68 Z1859 68),Z5573,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6642,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1123 u94 94),Z5084,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z5832,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6923,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4146 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,Z5192,Z1322,Z1322⟩,⟨(R u106 Z2284 106),Z6078,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z2955 57),Z7185,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4350 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1583 96),(R Z5426 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2478 u64 64),(R (R Z6346 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7442,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3583,(R (R Z7775 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z970,Z4664,Z970,Z970⟩,⟨(R u102 Z1962 102),(R Z5719 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2709,(R Z6694 u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u65 Z218 65),Z3799,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),Z5106,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2189,Z5850,Z2189,Z2189⟩,⟨Z2859,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z476 106),Z4173,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1367,Z5335,Z1367,Z1367⟩,⟨Z2347,Z6142,Z2347,Z2347⟩,⟨(R u57 Z3010 57),Z7243,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4392,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1689 65),(R Z5486 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6410 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3319,Z7507,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R (R Z7829 u64 64) u110 110) u128 128),Z88⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R Z5741 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z6751,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3854,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u87 Z1212 87),(R Z5146 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R Z2911 u128 128),(R (R Z7067 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4272 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1435,Z5389,Z1435,Z1435⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨(R Z3073 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z758,Z4420,Z758,Z758⟩,⟨Z1771,(R Z5504 u91 91),Z1771,Z1771⟩,⟨Z2613,Z6482,Z2613,Z2613⟩,⟨Z3378,(R (R Z7577 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3724,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4722,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z2072 102),Z5801,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2751 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z5175,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),Z6006,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2936 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4309,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),Z5407,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6278 u110 110),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4546 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨Z2666,(R Z6534 u94 94),Z2666,Z2666⟩,⟨Z3467,(R Z7649 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R (R Z7731 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z914,Z4638,Z914,Z914⟩,⟨(R u68 Z1864 68),Z5577,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,Z6654,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1127 u94 94),(R Z5088 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2166 106),Z5837,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2807 53),(R Z6942 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4158,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u94 94),(R Z5320 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨(R u121 Z2976 121),Z7195,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4355 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1638 96),(R Z5430 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨(R Z3232 u64 64),Z7456,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7790 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4672,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5723 u103 103),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2715,(R (R Z6705 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R Z249 u14 14),Z3823,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1179 87),Z5110,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R Z2883 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4181,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1398,Z5339,Z1398,Z1398⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨(R u57 Z3014 57),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4398,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,(R Z5491 u91 91),Z1712,Z1712⟩,⟨Z2576,(R Z6434 u110 110),Z2576,Z2576⟩,⟨Z3337,(R Z7522 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4706,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,(R Z5747 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2738 117),Z6798,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),Z5159,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u57 Z2921 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4288,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1444 u91 91),Z5395,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u15 Z2417 15),Z6222,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3086,(R (R Z7292 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4524 u103 103),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1782,(R Z5508 u91 91),Z1782,Z1782⟩,⟨Z2634,(R (R Z6490 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3412,(R (R Z7604 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1081,Z4728,Z1081,Z1081⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R u53 Z2755 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5179,Z1288,Z1288⟩,⟨(R u106 Z2270 106),Z6022,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2940 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z599,(R Z4314 u91 91),Z599,Z599⟩,⟨Z1505,Z5411,Z1505,Z1505⟩,⟨Z2455,Z6294,Z2455,Z2455⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,Z4592,Z882,Z882⟩,⟨(R u4 Z1828 4),Z5561,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,(R Z6560 u94 94),Z2670,Z2670⟩,⟨Z3483,(R (R Z7672 u64 64) u128 128),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z7751 u94 94),(R u65 Z20 65)⟩,⟨Z932,Z4646,Z932,Z932⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5581,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2699,(R (R Z6670 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1158 87),(R Z5095 u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u106 Z2178 106),Z5841,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u53 Z2818 53),Z6956,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z4163,Z440,Z440⟩,⟨Z1343,(R Z5324 u91 91),Z1343,Z1343⟩,⟨Z2318,Z6102,Z2318,Z2318⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7200,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4363 u91 91),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5460 u91 91) u103 103),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6378,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3237,Z7468,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3596,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4680,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5728 u103 103),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2721 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3829,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1195,Z5114,Z1195,Z1195⟩,⟨Z2212,Z5859,Z2212,Z2212⟩,⟨Z2898,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z505 15),Z4186,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1410,(R Z5370 u103 103),Z1410,Z1410⟩,⟨(R u15 Z2405 15),Z6173,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 Z3028 121),(R (R Z7271 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z721 15),Z4406,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5495 u91 91),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2598,(R (R Z6446 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3353,(R (R Z7538 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3690,(R (R Z7841 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z4711,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2047,(R Z5752 u103 103),Z2047,Z2047⟩,⟨(R u117 Z2742 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5165,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2237,Z5970,Z2237,Z2237⟩,⟨(R u57 Z2928 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4294,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1469,Z5399,Z1469,Z1469⟩,⟨(R u15 Z2421 15),(R (R Z6230 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3094,(R (R Z7319 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4532 u103 103),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1793,(R Z5536 u103 103),Z1793,Z1793⟩,⟨Z2649,Z6506,Z2649,Z2649⟩,⟨Z3418,(R (R Z7622 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1091,Z4732,Z1091,Z1091⟩,⟨(R u57 Z2100 57),Z5820,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2762 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,⟨Z1302,Z5183,Z1302,Z1302⟩,⟨Z2274,Z6038,Z2274,Z2274⟩,⟨(R u121 Z2944 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4334 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5415,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,⟨Z3158,(R (R Z7396 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z890,Z4600,Z890,Z890⟩,⟨(R u4 Z1836 4),Z5565,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2674,Z6578,Z2674,Z2674⟩,⟨Z3493,(R (R Z7686 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u65 Z24 65)⟩,⟨(R u87 Z944 87),Z4656,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u117 Z1917 117),Z5585,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2704,Z6682,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1163 87),(R Z5099 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5846,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z6981 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4167,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1358,Z5331,Z1358,Z1358⟩,⟨(R Z2342 u110 110),Z6118,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3000 57),(R Z7217 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4378 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5477 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6394,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3260 u128 128),(R (R (R Z7485 u64 64) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3620,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4686,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R Z5734 u103 103),Z1986,Z1986⟩,⟨(R u53 Z2726 53),Z6736,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3837,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5142 u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨(R Z2907 u128 128),Z7047,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4257,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1420 u32 32),Z5383,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2409,Z6186,Z2409,Z2409⟩,⟨Z3052,Z7276,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z728 15),Z4416,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1750 102),(R Z5499 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2607,Z6466,Z2607,Z2607⟩,⟨Z3372,(R (R Z7565 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3718,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),Z4715,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z2067 102),Z5795,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2747 117),(R Z6843 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),Z5171,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5986,Z2241,Z2241⟩,⟨(R u121 Z2932 121),(R Z7114 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4303,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1473,Z5403,Z1473,Z1473⟩,⟨Z2439,Z6246,Z2439,Z2439⟩,⟨(R Z3101 u128 128),Z7350,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z833,(R Z4540 u103 103),Z833,Z833⟩,⟨(R Z1814 u103 103),(R Z5540 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2661,Z6524,Z2661,Z2661⟩,⟨Z3462,(R (R Z7632 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3743,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,Z5079,Z1101,Z1101⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5824,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2783 117),(R Z6913 u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1312,Z5188,Z1312,Z1312⟩,⟨(R u106 Z2279 106),Z6054,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2948 57),(R (R Z7171 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4342 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,(R Z5422 u91 91),Z1566,Z1566⟩,⟨Z2469,(R Z6334 u110 110),Z2469,Z2469⟩,⟨(R Z3181 u64 64),Z7421,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z897,Z4612,Z897,Z897⟩,⟨(R u68 Z1851 68),Z5569,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,(R (R Z6628 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3505,(R (R Z7704 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3548,(R (R Z7726 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z908,Z4622,Z908,Z908⟩,⟨(R u68 Z1860 68),Z5574,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,Z6646,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1124 u94 94),Z5085,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4148 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5313 u91 91),Z1328,Z1328⟩,⟨Z2285,Z6082,Z2285,Z2285⟩,⟨(R u121 Z2973 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4352 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5427 u91 91),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2479 u64 64),(R (R Z6348 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z7443 u64 64) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z7780,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4666,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1963 102),(R Z5720 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2710,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z219 65),Z3801,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1176 87),Z5107,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2191,Z5851,Z2191,Z2191⟩,⟨Z2878,Z7006,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z478 78),Z4175,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,Z5336,Z1394,Z1394⟩,⟨Z2351,Z6146,Z2351,Z2351⟩,⟨(R u57 Z3011 57),Z7246,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4393,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1698 65),(R Z5487 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6422,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,(R (R Z7511 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R (R Z7831 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,(R Z5743 u103 103),Z2001,Z2001⟩,⟨(R u53 Z2735 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z304 u23 23),Z3858,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5147 u103 103),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2225,Z5870,Z2225,Z2225⟩,⟨(R u57 Z2914 57),Z7076,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4280,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1436,Z5390,Z1436,Z1436⟩,⟨(R u15 Z2414 15),Z6210,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3074 u64 64),(R Z7287 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4518 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1773,(R Z5505 u91 91),Z1773,Z1773⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,⟨Z3380,Z7586,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R (R Z7852 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4724,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2073,Z5805,Z2073,Z2073⟩,⟨(R u117 Z2752 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5176,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z6010,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2937 121),(R Z7128 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4310,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),Z5408,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6284,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7367,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4548 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5555,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,(R Z6542 u94 94),Z2667,Z2667⟩,⟨Z3470,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R (R Z7732 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z915,Z4640,Z915,Z915⟩,⟨Z1865,Z5578,Z1865,Z1865⟩,⟨Z2696,(R Z6658 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1128 u94 94),(R (R Z5091 u91 91) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2171 106),Z5838,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u53 Z2808 53),Z6943,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4160,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,(R Z5321 u91 91),Z1338,Z1338⟩,⟨Z2299,Z6094,Z2299,Z2299⟩,⟨(R u121 Z2977 121),Z7196,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4356 u91 91),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1640 96),(R (R Z5455 u91 91) u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,(R Z6362 u94 94),Z2498,Z2498⟩,⟨(R Z3233 u64 64),Z7458,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1973 102),(R Z5724 u103 103),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2716,(R (R Z6706 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3826,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u87 Z1180 87),Z5111,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2198,Z5856,Z2198,Z2198⟩,⟨Z2891,(R (R Z7026 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z493,Z4182,Z493,Z493⟩,⟨Z1403,(R Z5365 u103 103),Z1403,Z1403⟩,⟨Z2402,(R (R Z6166 u64 64) u128 128),Z2402,Z2402⟩,⟨(R u57 Z3015 57),Z7260,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4400,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5492 u91 91),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2581,Z6438,Z2581,Z2581⟩,⟨Z3341,(R Z7526 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3683,(R Z7837 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z2035,(R Z5748 u103 103),Z2035,Z2035⟩,⟨(R u117 Z2739 117),Z6799,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),Z5161,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2234,Z5958,Z2234,Z2234⟩,⟨(R u57 Z2922 57),Z7086,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5396,Z1447,Z1447⟩,⟨Z2418,Z6224,Z2418,Z2418⟩,⟨Z3087,Z7298,Z3087,Z3087⟩⟩,⟨⟨(R u78 Z797 78),(R Z4526 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1787,(R Z5533 u103 103),Z1787,Z1787⟩,⟨Z2635,(R (R Z6491 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3413,Z7616,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,Z4729,Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z5813,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2757 53),Z6889,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,Z5180,Z1299,Z1299⟩,⟨(R u106 Z2271 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2941 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4316 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1507,Z5412,Z1507,Z1507⟩,⟨Z2456,Z6298,Z2456,Z2456⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7391 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,Z4594,Z885,Z885⟩,⟨(R u4 Z1831 4),Z5562,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R Z6562 u94 94),Z2671,Z2671⟩,⟨Z3488,(R (R Z7677 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u65 Z21 65)⟩,⟨(R Z938 u23 23),Z4648,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5582,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2700,(R (R Z6672 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1160 87),(R Z5096 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u106 Z2182 106),Z5842,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u53 Z2820 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4164,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,(R Z5325 u91 91),Z1346,Z1346⟩,⟨Z2319,Z6106,Z2319,Z2319⟩,⟨(R u121 Z2981 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4364 u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5462 u91 91) u103 103),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6382,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3256,(R (R Z7473 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3601,(R Z7812 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,(R Z5729 u103 103),Z1981,Z1981⟩,⟨(R u53 Z2722 53),Z6713,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3830,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1198,(R Z5139 u103 103),Z1198,Z1198⟩,⟨Z2214,Z5861,Z2214,Z2214⟩,⟨Z2901,(R (R Z7035 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),Z4188,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R Z5371 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2406,Z6174,Z2406,Z2406⟩,⟨(R u121 Z3036 121),Z7273,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4408,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u102 Z1744 102),(R Z5496 u91 91),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2599,(R (R Z6448 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3355,(R (R Z7556 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3691,(R (R Z7842 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4712,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2052 u38 38),Z5789,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2743 117),Z6824,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u57 Z2929 57),Z7111,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4296,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1470,Z5400,Z1470,Z1470⟩,⟨Z2428,(R (R Z6232 u64 64) u128 128),Z2428,Z2428⟩,⟨Z3098,Z7329,Z3098,Z3098⟩⟩,⟨⟨(R u96 Z804 96),(R Z4534 u103 103),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1799,(R Z5537 u103 103),Z1799,Z1799⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,⟨Z3420,(R (R Z7626 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,(R Z5073 u91 91),Z1093,Z1093⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2780 117),Z6901,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4125,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,Z5185,Z1305,Z1305⟩,⟨Z2275,Z6042,Z2275,Z2275⟩,⟨(R u121 Z2945 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4336 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5416,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,⟨Z3178,(R (R Z7397 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z891,Z4604,Z891,Z891⟩,⟨(R u4 Z1837 4),Z5566,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2675,(R (R Z6597 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3495,(R (R Z7687 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),(R u65 Z25 65)⟩,⟨(R u87 Z950 87),Z4658,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u102 Z1951 102),Z5586,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2705,(R (R Z6686 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1164 87),(R Z5100 u91 91),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u106 Z2186 106),Z5847,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u117 Z2843 117),Z6990,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4168,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1363,Z5332,Z1363,Z1363⟩,⟨(R Z2344 u110 110),Z6122,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3001 57),Z7221,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4380 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1659,(R Z5481 u91 91),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6398 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3261 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3632,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4688,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1988,(R Z5735 u103 103),Z1988,Z1988⟩,⟨(R u53 Z2728 53),Z6742,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u102 Z270 102),Z3839,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R Z1208 u32 32),(R Z5143 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2220,Z5865,Z2220,Z2220⟩,⟨Z2908,Z7050,Z2908,Z2908⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4258,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),Z5386,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2410 15),Z6190,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3061,(R (R Z7277 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u15 Z729 15),Z4417,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u106 Z1752 106),(R Z5501 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2608,Z6470,Z2608,Z2608⟩,⟨Z3373,(R (R Z7566 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,(R (R Z7847 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4716,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z2068 102),Z5798,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u117 Z2748 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z5172,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2242,(R Z5990 u94 94),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4304,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1484,Z5404,Z1484,Z1484⟩,⟨(R Z2448 u103 103),(R Z6254 u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3102,Z7351,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z840 65),(R Z4542 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5541 u103 103),Z1815,Z1815⟩,⟨Z2662,Z6526,Z2662,Z2662⟩,⟨Z3463,Z7641,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3746,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z5080,Z1103,Z1103⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5826,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2784 117),Z6914,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4132 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1313,Z5189,Z1313,Z1313⟩,⟨(R u106 Z2280 106),Z6058,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2950 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,(R Z4343 u91 91),Z645,Z645⟩,⟨(R u15 Z1569 15),(R Z5423 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2472,Z6338,Z2472,Z2472⟩,⟨(R Z3182 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z899,Z4614,Z899,Z899⟩,⟨(R u68 Z1853 68),Z5570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6630,Z2681,Z2681⟩,⟨Z3527,(R (R Z7711 u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35558 ok35558)
