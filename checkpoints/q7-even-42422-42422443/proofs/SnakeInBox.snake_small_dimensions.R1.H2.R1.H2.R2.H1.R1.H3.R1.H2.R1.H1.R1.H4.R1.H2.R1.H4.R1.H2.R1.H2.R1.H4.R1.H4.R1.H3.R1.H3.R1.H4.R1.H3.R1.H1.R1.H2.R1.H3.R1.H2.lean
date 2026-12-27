import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s29143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 927840489888661556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 1022424877887946778) (lf 56630687948871) (lf 56630687948871)) (node (lf 122609976598687) (lf 972859988790083606) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7379454317793767374980) (lf 3359079) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 8043591158634331406380) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 1044959921408114758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 972885277557686304) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 981879285692973100) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1035933479491911732) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 7674512145478718750734) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 1044942872669356080) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12550627467) (lf 17047224327) (lf 12550627467) (lf 12550627467)) (node (lf 106115557187757) (lf 963886881375436884) (lf 106115557187757) (lf 106115557187757)) (node (lf 1777753) (lf 972858889278324756) (lf 1777753) (lf 1777753)) (lf 3178761))) (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 139650191835190) (lf 56628003266595) (lf 56628003266595)) (node (lf 4899528773) (lf 1022438072698765348) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 738675004505620506) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 8043708252224643252268) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 8191020978444014092300) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 891802890870849572) (lf 2056429) (lf 2056429))) (node (node (lf 14295408787) (lf 125353251864622) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544200349672429731860) (lf 78068547059726) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16443547829) (lf 7674728341350577111096) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684796045) (lf 1035944471588290644) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117047) (lf 8412670172889455689804) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909905947) (lf 8560036929110215540756) (lf 52232909905947) (lf 52232909905947)) (lf 3326223))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 126456723390566) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 118753900298288) (lf 15638012101) (lf 15638012101)) (node (lf 128108474179749) (lf 90163174998048) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593105863934074886) (lf 3391869) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12282405043) (lf 139650459451438) (lf 12282405043) (lf 12282405043)) (node (lf 8191291231262545068174) (lf 972854491231813644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893005) (lf 7674737337554715590692) (lf 893005) (lf 893005))) (node (node (lf 6715326495144419672198) (lf 105565331169334) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107974313) (lf 1144030865799151670) (lf 101717107974313) (lf 101717107974313)) (node (lf 8117540287063797563540) (lf 936826793187737614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144050110474928310) (lf 8560262136579375169606) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 105014031999119) (lf 139653412601861) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953551032) (lf 1144034166481567830) (lf 12953551032) (lf 12953551032)) (node (lf 6241869909) (lf 7674737328758622568468) (lf 6241869909) (lf 6241869909)) (lf 3277089))) (node (node (node (lf 598057) (lf 3293529) (lf 598057) (lf 598057)) (node (lf 1044936279962468516) (lf 1026937273877037140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14698537163) (lf 1022424880169648188) (lf 14698537163) (lf 14698537163)) (node (lf 131407277777095) (lf 108856349163552) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 112160790339660) (lf 3288604689) (lf 3288604689)) (node (lf 11363464596172608782356) (lf 7527091336166825705524) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448465) (lf 7305739392490930634764) (lf 14027448465) (lf 14027448465)) (node (lf 17114718439) (lf 8560145025396877279270) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393367) (lf 139650460082234) (lf 12416393367) (lf 12416393367)) (node (lf 11584834533905444192282) (lf 7896161328929044070458) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610110881991) (lf 675621311187435540) (lf 122610110881991) (lf 122610110881991)) (lf 140204310257855)) (node (node (lf 2885984291) (lf 98966650126382) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 124804502126612) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070935) (lf 972859988789952534) (lf 14967070935) (lf 14967070935)) (lf 3375405)))) (node (node (node (node (lf 155659) (lf 3309881) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1026919681690992692) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 103360737280032) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967087321) (lf 7305739397988488773654) (lf 14967087321) (lf 14967087321))) (node (node (lf 2885787659) (lf 3506535) (lf 2885787659) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 7896026213243641315372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 1044959922616074328) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 990900775847247904) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 139649519812613) (lf 12013756563) (lf 12013756563)) (node (lf 31339772698647) (lf 1144026467618357300) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 6124994650483552600078) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 1044943972181000240) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 1035940073541779532) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 139652205379668) (lf 12685107373) (lf 12685107373)) (node (lf 12691760790363645214744) (lf 6125057704176870785044) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 954865386187817018) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1022420480646676518) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 8117315074638915878938) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 1144031964639707180) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232104501263) (lf 6789077436038792790028) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 6936804524210208047140) (lf 2056431) (lf 2056431))) (node (node (lf 7822230218758660702340) (lf 819754097153851444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 918839889314283574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 936826793187606542) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 8117459206319666413624) (lf 974951) (lf 974951))) (node (node (lf 103364428988556) (lf 139652204912724) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866527) (lf 1144034165810479180) (lf 140200551866527) (lf 140200551866527)) (node (lf 12765570287405265141786) (lf 882786895388868628) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3375445) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 963882481047224396) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 122052435230768) (lf 1663051) (lf 1663051)) (node (lf 8707908163813707907236) (lf 891802890870751264) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550856883) (lf 119859653066798) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (node (lf 1941709) (lf 882796790993518630) (lf 1941709) (lf 1941709))) (node (node (lf 7896026205551422750854) (lf 981884783251111990) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 1144040761403949110) (lf 106115288703145) (lf 106115288703145)) (node (lf 1761367) (lf 7305739393590442262542) (lf 1761367) (lf 1761367)) (lf 7986815033)) (node (node (lf 855771350710796430) (lf 810742501530304556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 1144040763819868250) (lf 13356277955) (lf 13356277955)) (node (lf 14832853205) (lf 693636809208578070) (lf 14832853205) (lf 14832853205)) (lf 3457315))) (node (node (node (lf 1384583) (lf 3490139) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 1026938373388664918) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 990895278759051324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 122052099309600) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940559) (lf 125354929856612) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 864793395116589108) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712329) (lf 7305793435686459179020) (lf 1712329) (lf 1712329)) (node (lf 15906709713) (lf 846777889042399280) (lf 15906709713) (lf 15906709713))) (node (node (lf 14564139161) (lf 116561118535764) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 1144034164602519610) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441649815) (lf 8117243013746342936596) (lf 119311441649815) (lf 119311441649815)) (lf 1148555359906676926)) (node (node (lf 11476967587) (lf 112160789856302) (lf 11476967587) (lf 11476967587)) (node (lf 125907571876035) (lf 936830092997951508) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038159) (lf 7674584207470803320854) (lf 14967038159) (lf 14967038159)) (lf 3408175)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229469349) (lf 105565331374134) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486173379) (lf 124809334456352) (lf 127007486173379) (lf 127007486173379)) (node (lf 122060556402896) (lf 8117423158830949711894) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 1144016571476688940) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 639588115048153100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 6789149506826970382372) (lf 909411) (lf 909411))) (node (node (lf 46732801122323) (lf 98964972404782) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 1144034164199866420) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 8117243010447808053262) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 999920069864292400) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868939) (lf 139651668041804) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058221) (lf 139652339597398) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 7674584206371291693076) (lf 14564384921) (lf 14564384921)) (lf 3244301))) (node (node (node (lf 106501) (lf 3342663) (lf 106501) (lf 106501)) (node (lf 127005875314855) (lf 1035930179480633402) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 1022438072832983078) (lf 7047094345) (lf 7047094345)) (node (lf 59930430971941) (lf 891797393312710682) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 1144040760732860460) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945547) (lf 693631311650439180) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 8117396144929766834212) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 954862085975212084) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 1026926280371372086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510599237829) (lf 6789140487533087719438) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 8117423179721670639676) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282450497676) (lf 139652339114070) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1144019871287656606) (lf 1144031966921408590) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 122610245001371) (lf 999880487445331988) (lf 122610245001371) (lf 122610245001371)) (lf 3211543))) (node (node (node (lf 139269) (lf 3359063) (lf 139269) (lf 139269)) (node (lf 7046832169) (lf 139651668230220) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 891813887933464632) (lf 6107553867) (lf 6107553867)) (node (lf 65428391796839) (lf 1044925280483049504) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1187857) (lf 10604290094) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 139651801792558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1513254010252525584) (lf 828739301008605196) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906480301) (lf 999890383049981990) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410071) (lf 139650191646774) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 981890284366020666) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52232641470487) (lf 7969849201842958352398) (lf 52232641470487) (lf 52232641470487)) (lf 7047159865)) (node (node (lf 999903581552427150) (lf 918828892587393068) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 14161600707) (lf 828739303894351884) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 8117261029244364079126) (lf 14832853205) (lf 14832853205)) (lf 3260709))) (node (node (node (lf 1384581) (lf 3318163) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 1035947771666677850) (lf 12550774955) (lf 12550774955)) (node (lf 51132458688525) (lf 1022425980218163268) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076843046387410583718) (lf 936849882931986464) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1543675923) (lf 17046945927) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 8043618184630142189620) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107603027) (lf 8117459182130410602508) (lf 6107603027) (lf 6107603027)) (node (lf 15973843152) (lf 990893079265738800) (lf 15973843152) (lf 15973843152))) (node (node (lf 50031738707979) (lf 119859653435482) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 954875284074168396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 7674539170375017906196) (lf 122609976533143) (lf 122609976533143)) (lf 3227907)) (node (node (lf 8338730055520019054755) (lf 119857371365422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 124804636475414) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 8117315072439892623382) (lf 14966972575) (lf 14966972575)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 963870386419318838) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1022418281489170468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14899937488) (lf 8117540252421261557782) (lf 14899937488) (lf 14899937488))) (node (node (lf 13624270987) (lf 3506539) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 1035933478955040812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 666609712812425228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 8117315080136474017828) (lf 614443) (lf 614443))) (node (node (lf 83418980840614172431630340) (lf 112159112134702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 7527109351664846848054) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133264076821) (lf 7010456380421731205134) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 7674701319752812838968) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 963886877550231636) (lf 14832328853) (lf 14832328853)) (node (lf 106115691405495) (lf 1035953271506518116) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 7231871355800711905300) (lf 1794139) (lf 1794139)) (lf 3211535))) (node (node (node (lf 1155205) (lf 3490125) (lf 1155205) (lf 1155205)) (node (lf 8486322021408760414342) (lf 116561118740564) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 103360737280048) (lf 14564270279) (lf 14564270279)) (node (lf 13134568224772871192612) (lf 7305739400187512029210) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 105565330522158) (lf 1466419) (lf 1466419)) (node (lf 122609573945487) (lf 828739301008474124) (lf 122609573945487) (lf 122609573945487)) (node (lf 1941613) (lf 7231979450987862016036) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 139650057412660) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 1144026467752575030) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 7969741115451901263886) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783927) (lf 8560181070686570725444) (lf 17114783927) (lf 17114783927))) (node (node (lf 122606218076311) (lf 139652607565914) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115624304824) (lf 1144031967324061780) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224362949183415074970) (lf 7674674278363839266836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162395))) (node (node (node (lf 204817) (lf 3178841) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 1035941174596911182) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 999900278990553144) (lf 13758980291) (lf 13758980291)) (node (lf 57731273252903) (lf 1044926379994693664) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957263) (lf 100066162434102) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 139653278367790) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448525) (lf 990868890009862156) (lf 14027448525) (lf 14027448525)) (node (lf 7449731119) (lf 8117396146029278461990) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 963872583899070522) (lf 5972893717) (lf 5972893717)) (node (lf 33539064422427) (lf 7896125300132025040954) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215151126) (lf 8191345238716696985614) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 19327623184) (lf 981879287370694700) (lf 19327623184) (lf 19327623184)) (node (lf 55530505150531) (lf 1022407284896333838) (lf 55530505150531) (lf 55530505150531)) (node (lf 1810637) (lf 828744798566613014) (lf 1810637) (lf 1810637)) (lf 3227943))) (node (node (node (lf 1646737) (lf 3424613) (lf 1646737) (lf 1646737)) (node (lf 837764100167843978) (lf 139653413060710) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 51132458639373) (lf 1022439174357893188) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047258185) (lf 891817184522125344) (lf 7047258185) (lf 7047258185))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 954868686199095348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586627) (lf 666610813397794830) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 990896377800671280) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 126456723185766) (lf 12550660251) (lf 12550660251)) (node (lf 4094124085) (lf 139651668508748) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 846758097832902676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 29140078370853) (lf 819754098831573044) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1044959918186889238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610245099679) (lf 855766396733620246) (lf 122610245099679) (lf 122610245099679)) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 954862087652933684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 972862188551864346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579551) (lf 990874387568001046) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1138699) (lf 3408231) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 1144013272941756460) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 1044959922079203408) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 990899676335603744) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403111059) (lf 981879285827190828) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796951) (lf 139650863104052) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 8117234003248553295886) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 936857579513495600) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 17047224455) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 981901279884951636) (lf 12953559227) (lf 12953559227)) (node (lf 5973401685) (lf 990873288056242196) (lf 5973401685) (lf 5973401685)) (lf 3211529))) (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 105565599809594) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 1044959919126413348) (lf 5436416071) (lf 5436416071)) (node (lf 811075) (lf 7305649328194964455450) (lf 811075) (lf 811075))) (node (node (lf 42334217707533) (lf 3391859) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189316623) (lf 1144027566593130540) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271347279) (lf 675616912067182604) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941707) (lf 936838887815643172) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 126452763508782) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 8412553067204515938358) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544200348022960848916) (lf 828740400520101902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443416757) (lf 8117450199120411656248) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832279693) (lf 139652204494853) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117023) (lf 8486457149184428113996) (lf 140200686117023) (lf 140200686117023)) (node (lf 12765570287955625001034) (lf 828743699055116308) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178773))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 17047224478) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 124809065988144) (lf 14564335817) (lf 14564335817)) (node (lf 134705543946405) (lf 828752495148040224) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550840499) (lf 112163071557678) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 990868890009731084) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 892973) (lf 8117459195324550135844) (lf 892973) (lf 892973))) (node (node (lf 7895918115861830975622) (lf 918834388467810358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974297) (lf 1144031965310795830) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406036) (lf 990869989521489934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974953) (lf 8560280160873489334360) (lf 974953) (lf 974953))) (node (node (lf 122606218043535) (lf 139653412855910) (lf 122606218043535) (lf 122606218043535)) (node (lf 1597507) (lf 1144039664039788630) (lf 1597507) (lf 1597507)) (node (lf 6241869901) (lf 8117459186528457113620) (lf 6241869901) (lf 6241869901)) (lf 3293473))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 1035944473131794516) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 891816086956720188) (lf 13893197963) (lf 13893197963)) (node (lf 131407277777063) (lf 114354578391072) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 113260301967438) (lf 5436088337) (lf 5436088337)) (node (lf 11363464594523139899412) (lf 7600878312461798129716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1712333) (lf 7674674273965792755724) (lf 1712333) (lf 1712333)) (node (lf 16040911055) (lf 7674737338654227218470) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877015) (lf 112163072024652) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 1144030866067587130) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804653084887) (lf 6789077440436839301140) (lf 135804653084887) (lf 135804653084887)) (lf 1148555360443678942)) (node (node (lf 3422855203) (lf 100066161770542) (lf 3422855203) (lf 3422855203)) (node (lf 97926090784102505085681668) (lf 124804502257684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 990874387567869974) (lf 14967070927) (lf 14967070927)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 1035926880945750068) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 124807723647008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967087313) (lf 7674674279463350894614) (lf 14967087313) (lf 14967087313))) (node (node (lf 1812062219) (lf 3539303) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 8486322023603420708908) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 999920070199853148) (lf 114912724033677) (lf 114912724033677)) (node (lf 893027) (lf 990906273405468704) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 139649520541740) (lf 14161240211) (lf 14161240211)) (node (lf 65425170161703) (lf 1144027567130001460) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 6789077437138304417806) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 990906273405468720) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776331) (lf 139651667558405) (lf 102815008776331) (lf 102815008776331)) (node (lf 106115557138605) (lf 981902379396579414) (lf 106115557138605) (lf 106115557138605)) (node (lf 14564384981) (lf 738671705970737172) (lf 14564384981) (lf 14564384981)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 963872585442574394) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1022424878693253158) (lf 5973286981) (lf 5973286981)) (node (lf 1859779) (lf 828746997589999642) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3539315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 8412697176895033917484) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 7010438364923710062604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 7231952429390097743908) (lf 1958091) (lf 1958091))) (node (node (lf 1237015) (lf 837768495663366196) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 927847088569040950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307530389) (lf 990869989521358862) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 8117504242315940200504) (lf 974935) (lf 974935))) (node (node (lf 120956615032972) (lf 981902375571374166) (lf 120956615032972) (lf 120956615032972)) (node (lf 140200551833759) (lf 1144039663368699980) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610379350219) (lf 891794094777827348) (lf 122610379350219) (lf 122610379350219)) (lf 3293461))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 981896879556739148) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 124809468690480) (lf 5302231115) (lf 5302231115)) (node (lf 9003056068993060733092) (lf 936838887815544864) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 927820697673220230) (lf 3539325) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12282388643) (lf 125357211287598) (lf 12282388643) (lf 12282388643)) (node (lf 44535523156041) (lf 7305649320498383061004) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941677) (lf 891803990382477350) (lf 1941677) (lf 1941677))) (node (node (lf 1253401) (lf 1026920779524898870) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 918839889582719034) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232775721031) (lf 7674674275065304383502) (lf 52232775721031) (lf 52232775721031)) (lf 860249)) (node (node (lf 999886538786652302) (lf 819749700785061932) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13624713411) (lf 1144040764490956900) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 7231817313704694988822) (lf 14832853197) (lf 14832853197)) (lf 3178789))) (node (node (node (lf 1646727) (lf 3539291) (lf 1646727) (lf 1646727)) (node (lf 3959775267) (lf 1035945572643422294) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 999902478013808700) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 846777889042399264) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 126454441230341) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 7527109350565335220276) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712273) (lf 7969876222341210996748) (lf 1712273) (lf 1712273)) (node (lf 130857723298000) (lf 882806686598234160) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 972878684850667668) (lf 116561118552148) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150620029098) (lf 1144039662160740410) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415255) (lf 693635709696950292) (lf 135804250415255) (lf 135804250415255)) (lf 9408965512754617893054)) (node (node (lf 12013838499) (lf 113260301500462) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1022435872601735188) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 8117306065240637866006) (lf 17114587351) (lf 17114587351)) (lf 3522863)))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 918834390145531958) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 138003473989664) (lf 127008023044291) (lf 127008023044291)) (node (lf 122060556402896) (lf 7969876227838769135638) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 13624254603) (lf 3391851) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 918839888643194924) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 639588116121894924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 7231871364596804927524) (lf 909387) (lf 909387))) (node (node (lf 46732801155093) (lf 100064484048942) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 1144039661758087220) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 8559964868217642598414) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 7010609525898806263864) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 963883579015348302) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787683500) (lf 1026940574693621850) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 14564368585) (lf 8117306064141126238228) (lf 14564368585) (lf 14564368585)) (lf 3260685))) (node (node (node (lf 172037) (lf 3375437) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 139650460270650) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159881) (lf 1044959919260631078) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 936833390257504282) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 11215841098488869093392) (lf 837768490630152238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609573945543) (lf 7674539165976971395084) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 7231970443788607258660) (lf 2056395) (lf 2056395))) (node (node (lf 10256777044238889312262) (lf 1026919680013271092) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 1035933479626129462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007239381) (lf 7305649321597894688782) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 8117450201319434911804) (lf 7986667575) (lf 7986667575))) (node (node (lf 120958896734348) (lf 139652339130454) (lf 120958896734348) (lf 120958896734348)) (node (lf 1144019321196298398) (lf 1144034165944696910) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224371956933029675210) (lf 1044916484390125588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227927))) (node (node (node (lf 204805) (lf 3424599) (lf 204805) (lf 204805)) (node (lf 7046897705) (lf 954876381304094798) (lf 7046897705) (lf 7046897705)) (node (lf 5302214667) (lf 990893079735795768) (lf 5302214667) (lf 5302214667)) (node (lf 61029942616103) (lf 91262686642208) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1140973581) (lf 10604306478) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 139652204494894) (lf 1482805) (lf 1482805)) (node (lf 1513254010252492816) (lf 882782497342357516) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1957999) (lf 6936804525309719674918) (lf 1957999) (lf 1957999))) (node (node (lf 5972893719) (lf 105565599604794) (lf 5972893719) (lf 5972893719)) (node (lf 864792845495894168) (lf 1035933479894564922) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 65427317907527) (lf 8117423154432903200782) (lf 65427317907527) (lf 65427317907527)) (lf 1693418338057388088)) (node (node (lf 158331889188880) (lf 927836091842150444) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161633475) (lf 846753702403866636) (lf 14161633475) (lf 14161633475)) (node (lf 14832853197) (lf 738672804677025814) (lf 14832853197) (lf 14832853197)) (lf 3309861))) (node (node (node (lf 1646725) (lf 3514795) (lf 1646725) (lf 1646725)) (node (lf 11611234443) (lf 139652607754330) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 1022431477776384068) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870067985174806694) (lf 990893079265738784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 94566925844524) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1144016572013559860) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933395) (lf 5534689832924518449166) (lf 5704933395) (lf 5704933395)) (node (lf 15973810384) (lf 999900278654697520) (lf 15973810384) (lf 15973810384))) (node (node (lf 1270046982567772170) (lf 125357211557988) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227823600260169882) (lf 963882483328925772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116066455) (lf 738671705165398036) (lf 135804116066455) (lf 135804116066455)) (lf 3260675)) (node (node (lf 1351717) (lf 125354929586222) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 846759199962005526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587295) (lf 8560036930209727168534) (lf 17114587295) (lf 17114587295)) (lf 3309873)))) (node (node (node (node (lf 1138823) (lf 3359043) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 981884784928833590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 846766896543399972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14765719760) (lf 8191345243114743496726) (lf 14765719760) (lf 14765719760))) (node (node (lf 11476885643) (lf 3539307) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674252) (lf 139650863038508) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 13355938164704931299370) (lf 828752495148138532) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10182981059645284720644) (lf 116557158711342) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 7600896327959819272246) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 8117261024846317568014) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7969849224932702535736) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 1026937272199315540) (lf 12684845197) (lf 12684845197)) (node (lf 106115691405471) (lf 139653279121508) (lf 106115691405471) (lf 106115691405471)) (node (lf 52233044189267) (lf 7305658332095684329492) (lf 52233044189267) (lf 52233044189267)) (lf 3244303))) (node (node (node (lf 1220741) (lf 3408207) (lf 1220741) (lf 1220741)) (node (lf 1035927981128999046) (lf 117660630368342) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638012103) (lf 124807723647024) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 7674674281662374150170) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 139650190983214) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491847) (lf 882782497342226444) (lf 131406606491847) (lf 131406606491847)) (node (lf 893029) (lf 7969849213937586257956) (lf 893029) (lf 893029))) (node (node (lf 118208171532435) (lf 139650056749063) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 7822347328837284118582) (lf 3825639449) (lf 3825639449)) (node (lf 121510330671253) (lf 8117315068041846112270) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8117540277710028996676) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014032031887) (lf 1035953267547095140) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 1144034166347350100) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224371956382669815962) (lf 8117396136133673811988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178785))) (node (node (node (lf 598033) (lf 3211609) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 139651802447950) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1044959920468590648) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 101158828245024) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 102265185673274) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 139653412601902) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 999876089398820876) (lf 14027448521) (lf 14027448521)) (node (lf 1958119) (lf 8560118003799113007142) (lf 1958119) (lf 1958119))) (node (node (lf 3825475609) (lf 981886982274367546) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455804051498) (lf 1144026468021010490) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610110882003) (lf 675621310113693716) (lf 122610110882003) (lf 122610110882003)) (lf 892989)) (node (node (lf 158331889188880) (lf 1026915283644481580) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042021443) (lf 124804099604494) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 855766396733489174) (lf 1826911) (lf 1826911)) (lf 3260711))) (node (node (node (lf 1384601) (lf 3457381) (lf 1384601) (lf 1384601)) (node (lf 1417261) (lf 105564659367980) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1044959921273897028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047258153) (lf 972881979022753824) (lf 7047258153) (lf 7047258153))) (node (node (lf 10134659219) (lf 105564660080684) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 963875885453852724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107586579) (lf 6789068429939049660430) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 891820483057057840) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 126456723202150) (lf 14698143899) (lf 14698143899)) (node (lf 4094124077) (lf 954876383585796174) (lf 4094124077) (lf 4094124077)) (node (lf 9076770979996205891734) (lf 882786895388737556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 55528894308389) (lf 837768497341087796) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167501956) (lf 84669039509530) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699612367) (lf 882787994900496406) (lf 140202699612367) (lf 140202699612367)) (lf 3522869))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 90119) (lf 90119)) (node (lf 95119098552483) (lf 963869286907691060) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217785703672605851654) (lf 101161713991712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699514015) (lf 999881586956959766) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1006739467) (lf 3424615) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 864791195556429868) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 1022438076188426328) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 1044942872669356064) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 1026915281966759980) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930791) (lf 7896125296833490157620) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602707) (lf 675618011578810382) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 990900775847247920) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 963882479503720524) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 1026937276158738516) (lf 103916399665325) (lf 103916399665325)) (node (lf 5973401673) (lf 999880487445200916) (lf 5973401673) (lf 5973401673)) (lf 3227913))) (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918836589168787514) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1022418281623388198) (lf 5973286983) (lf 5973286983)) (node (lf 811043) (lf 747682203760377882) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637904994319) (lf 1144030865128063020) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 6051207673089068548108) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 990882084149395492) (lf 1941675) (lf 1941675))) (node (node (lf 14295441557) (lf 17046741038) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544200349672429617172) (lf 882783596853854222) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 134705476960436) (lf 8191237175415384080440) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14832607381) (lf 139652204896340) (lf 14832607381) (lf 14832607381)) (node (lf 105015911309471) (lf 1144030867275546700) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765570287955624935450) (lf 846758097833033748) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195157))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 927853684028194892) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 124809334456368) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 846766893925957664) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148170915) (lf 116561118134318) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 1044912086343483404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 8117504231320823922724) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 954863185486839862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719529) (lf 1144034164334084150) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002017000365523092) (lf 999877188910448654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974937)) (node (node (lf 122608365592727) (lf 139653412872294) (lf 122608365592727) (lf 122608365592727)) (node (lf 4765294659) (lf 1144040763551432790) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 8117504222524730900500) (lf 6241820749) (lf 6241820749)) (lf 3326241))) (node (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 139652205101140) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 936852083230507068) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288199) (lf 118753161773088) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5436219409) (lf 117658348478550) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 7896026217641687826484) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 8117396131735627300876) (lf 14027432081) (lf 14027432081)) (node (lf 17114718415) (lf 8117504232420335550502) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393365) (lf 112163072041036) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881943) (lf 7674521155976508391444) (lf 122610110881943) (lf 122610110881943)) (lf 1148555360443678910)) (node (node (lf 87650737709102135901454371) (lf 102265185058862) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 846758100450377748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 1044917583901622294) (lf 17114587355) (lf 17114587355)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 139650057617460) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 118753900298272) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967054545) (lf 8117396137233185439766) (lf 14967054545) (lf 14967054545))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 1144014372453400620) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1044959922884509788) (lf 121509793800333) (lf 121509793800333)) (node (lf 893003) (lf 990910671452045344) (lf 893003) (lf 893003))) (node (node (lf 7748434236364146507923) (lf 139649519812615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1144030865664933940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569875) (lf 7010438366023221690382) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 999913472794427440) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820747) (lf 139651668025420) (lf 120407194820747) (lf 120407194820747)) (node (lf 12953559221) (lf 1026938375670366294) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764505) (lf 7231862348601457147924) (lf 119311441764505) (lf 119311441764505)) (lf 3178765))) (node (node (node (lf 1597603) (lf 3260743) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 981886983952089146) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028805) (lf 1022425978204897318) (lf 7047028805) (lf 7047028805)) (node (lf 1859747) (lf 855768595756875802) (lf 1859747) (lf 1859747))) (node (node (lf 9731940491) (lf 3252619) (lf 9731940491) (lf 9731940491)) (node (lf 61027123585063) (lf 1144034163662995500) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 7674521151578461880332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 7305739405685070168100) (lf 1958059) (lf 1958059))) (node (node (lf 10256632912558071889926) (lf 105565196951604) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 963875885588070454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785989) (lf 1044913185855111182) (lf 121510330785989) (lf 121510330785989)) (node (lf 974903) (lf 8191345261806441168952) (lf 974903) (lf 974903))) (node (node (lf 120958896783508) (lf 1026938371845161046) (lf 120958896783508) (lf 120958896783508)) (node (lf 864796144299327646) (lf 1144040762880344140) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610379350171) (lf 936830091722620948) (lf 122610379350171) (lf 122610379350171)) (lf 3326229))) (node (node (node (lf 1368199) (lf 3473749) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1026932875830526028) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 846777891659677752) (lf 6107537483) (lf 6107537483)) (node (lf 9003074083391570215076) (lf 990882084149297184) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927828394321764486) (lf 3383707) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12550824099) (lf 17047224366) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010252525640) (lf 7969732107153134878732) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906676941) (lf 936839987327270950) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 1035927978779656246) (lf 1677910037) (lf 1677910037)) (node (lf 864792845495992488) (lf 927847088837476410) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 52232775720983) (lf 8117396132835138928654) (lf 52232775720983) (lf 52232775720983)) (lf 860217)) (node (node (lf 999903581552459926) (lf 837764099294576684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 138001326563388) (lf 14161584323) (lf 14161584323)) (node (lf 1810651) (lf 7305604289999667413014) (lf 1810651) (lf 1810651)) (lf 3195173))) (node (node (node (lf 1187973) (lf 3244381) (lf 1187973) (lf 1187973)) (node (lf 3959775243) (lf 139652339318870) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688581) (lf 1044938474623098940) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266394278) (lf 882806686598234144) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 114358941237388) (lf 126454441500774) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859493557) (lf 7600896326860307644468) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 8117450174931155845132) (lf 1728595) (lf 1728595)) (node (lf 15973843176) (lf 891813885987192880) (lf 15973843176) (lf 15973843176))) (node (node (lf 1269787) (lf 117660630179926) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1144040761672384570) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976631447) (lf 6789095454835348815892) (lf 122609976631447) (lf 122609976631447)) (lf 3162371)) (node (node (lf 11476983971) (lf 116558836432942) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 1022438071625023508) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967038111) (lf 747680004737122326) (lf 14967038111) (lf 14967038111)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 927841589400289334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023109831) (lf 1022408385884373028) (lf 127008023109831) (lf 127008023109831)) (node (lf 14899970264) (lf 8117459187627968741398) (lf 14899970264) (lf 14899970264))) (node (node (lf 10403045515) (lf 3441003) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884109) (lf 963875884916981804) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 7969633027961332547596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 7305658340891777351716) (lf 811083) (lf 811083))) (node (node (lf 10182836929063844724740) (lf 102263507337262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 1144040761269731380) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 6125012664882062114830) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 8117414170323392626744) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 139651802243150) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 1035947773948379226) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 8191093040436098662420) (lf 14564368537) (lf 14564368537)) (lf 3326221))) (node (node (node (lf 303109) (lf 3440973) (lf 303109) (lf 303109)) (node (lf 819747502366670982) (lf 112163072229452) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13490512069) (lf 101161713991728) (lf 13490512069) (lf 13490512069)) (node (lf 13134568226422340206660) (lf 990876586591256602) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 1369121227842846736) (lf 105565196288046) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405666967751) (lf 738667307118886924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1663147) (lf 7674692301558441803812) (lf 1663147) (lf 1663147))) (node (node (lf 10256777044238822162438) (lf 1035926879268028468) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 139650863120438) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 7674584203072756809742) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 8560181067388035842110) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 1026940570734198874) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691421881) (lf 1144039663502917710) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224371956933029675162) (lf 7231952420594004721684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277079))) (node (node (node (lf 335877) (lf 3473751) (lf 335877) (lf 335877)) (node (lf 11342766245) (lf 963883580558852174) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 1022438074040942648) (lf 6107521035) (lf 6107521035)) (node (lf 65427989127239) (lf 828753594659684384) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 2214731791) (lf 98966650789940) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 139652338729006) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513254010118275088) (lf 936825693676109836) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7449927759) (lf 7231952430489609371686) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 105565599621178) (lf 2214797333) (lf 2214797333)) (node (lf 864792845361676440) (lf 139650863153210) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 52232641372183) (lf 8117459183229922230286) (lf 52232641372183) (lf 52232641372183)) (lf 2089211)) (node (node (lf 158331889188880) (lf 954857689606422572) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 1022424876948422668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 747680004065984534) (lf 14832804045) (lf 14832804045)) (lf 3162407))) (node (node (node (lf 1253521) (lf 3375461) (lf 1253521) (lf 1253521)) (node (lf 12550758563) (lf 1035953269224816740) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022435875822960708) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 999900278654697504) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 810742499852582956) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 918839889180065844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 666610812324053006) (lf 6107619411) (lf 6107619411)) (node (lf 15839592656) (lf 990895278289027120) (lf 15839592656) (lf 15839592656))) (node (node (lf 1270064574753816586) (lf 125357211574372) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548349) (lf 981896881838440524) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 81367081943060) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 29140078338083) (lf 126454441230382) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412634141899923931268) (lf 1022424877619511318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099727) (lf 828744798566744086) (lf 122610245099727) (lf 122610245099727)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1026920781202620470) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093574) (lf 1022420480512458788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859683) (lf 84665616826394) (lf 1859683) (lf 1859683))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 8043699245025388494892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 6789068428839538032652) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 846766893926055972) (lf 1958125) (lf 1958125))) (node (node (lf 10268876947) (lf 117656804573230) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 7822257256844736544822) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995510293) (lf 738668406630514702) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 8117423177522647384120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328845) (lf 1026937272333533268) (lf 14832328845) (lf 14832328845)) (node (lf 140200686117051) (lf 139653413339238) (lf 140200686117051) (lf 140200686117051)) (node (lf 52233044189211) (lf 7674593213570546450452) (lf 52233044189211) (lf 52233044189211)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3440975) (lf 1351813) (lf 1351813)) (node (lf 1035927981061849222) (lf 119859653623898) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399365) (lf 124807857881136) (lf 14027399365) (lf 14027399365)) (node (lf 134705812644037) (lf 8117396139432208695322) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 105565598990382) (lf 3959857203) (lf 3959857203)) (node (lf 122609439662223) (lf 891789696731185164) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 7674728330355460833316) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782145171) (lf 139650057429044) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 1144027567264219190) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704470204565) (lf 828740400520232974) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8560280149878373056580) (lf 16577781943) (lf 16577781943))) (node (node (lf 122606218076303) (lf 139653278638180) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953567420) (lf 1144039663905570900) (lf 12953567420) (lf 12953567420)) (node (lf 1810525) (lf 8560117993903508357140) (lf 1810525) (lf 1810525)) (lf 3211553))) (node (node (node (lf 335897) (lf 3227993) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 963886879093735508) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 855787289937690684) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 104457765781536) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 102265185689658) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 6863008549512073887796) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712335) (lf 1044912086343614476) (lf 1712335) (lf 1712335)) (node (lf 2089199) (lf 8117414160427787976742) (lf 2089199) (lf 2089199))) (node (node (lf 5972959257) (lf 1026922978548154426) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 7822347331036307374138) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 119311441748167) (lf 6051207677487115059220) (lf 119311441748167) (lf 119311441748167)) (lf 761917)) (node (node (lf 158331889188880) (lf 1035922482899238956) (lf 158331889188880) (lf 158331889188880)) (node (lf 55530505183301) (lf 846754801915494414) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909938767) (lf 882787994900365334) (lf 52232909938767) (lf 52232909938767)) (lf 3309863))) (node (node (node (lf 1646745) (lf 3506533) (lf 1646745) (lf 1646745)) (node (lf 26941055131685) (lf 139649519829036) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 1022435875957178438) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 891820483057057824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403094675) (lf 105564660097068) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 981890283963367476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 7231790287708884205582) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 936856480001851440) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 17047224325) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 1026933977623855182) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061472918) (lf 891794094777696276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 55528894341157) (lf 105565197156404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 124804904910874) (lf 1630279) (lf 1630279)) (node (lf 140202699612319) (lf 891795194289455126) (lf 140202699612319) (lf 140202699612319)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3227961) (lf 155655) (lf 155655)) (node (lf 125905424130211) (lf 981883685417205812) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821732469624815622) (lf 124806918242336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9371950412022486253726) (lf 7231952421693516349462) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812045835) (lf 3457383) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 7600878308063751618604) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 1130524467245318232) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241449) (lf 936857579513495584) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161207443) (lf 1035922481221517356) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930775) (lf 8486421107193269551156) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 6051207674188580175886) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 999907975236206640) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 1026932874152804428) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 1035944475413495892) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 1044916484389994516) (lf 5973401625) (lf 5973401625)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 927843788423544890) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 846767996055027750) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 7010510430214329516058) (lf 1876195) (lf 1876195))) (node (node (lf 9887797105876965343236) (lf 3473779) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 61027123601455) (lf 8043744281021662281772) (lf 61027123601455) (lf 61027123601455)) (node (lf 43435743043599) (lf 675616913140924428) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 999889283538354212) (lf 1958115) (lf 1958115))) (node (node (lf 14295670933) (lf 17046757422) (lf 14295670933) (lf 14295670933)) (node (lf 135801968320663) (lf 1144016572147777590) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237843) (lf 891790796242812942) (lf 121510599237843) (lf 121510599237843)) (node (lf 2023543) (lf 7674737348549831868472) (lf 2023543) (lf 2023543))) (node (node (lf 14832607373) (lf 139652204494855) (lf 14832607373) (lf 14832607373)) (node (lf 140200551866551) (lf 1144031966787190860) (lf 140200551866551) (lf 140200551866551)) (node (lf 12765561280206010400794) (lf 855765297221992468) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227925))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 954875281792467020) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 138003473989680) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 882795691481792544) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 711647915559436422) (lf 3473789) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170899) (lf 117660629778478) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 6936714439023520940044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941733) (lf 846767993437683750) (lf 1941733) (lf 1941733))) (node (node (lf 7896026205551489900678) (lf 963870384741597238) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 1144039661892304950) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002018649834291348) (lf 7010591488410552565774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986815065)) (node (node (lf 122608365592719) (lf 94568603566124) (lf 122608365592719) (lf 122608365592719)) (node (lf 97322144410151951708749891) (lf 1144039664308224090) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1567303803656110156) (lf 693636808134836246) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3359011))) (node (node (node (lf 1253511) (lf 3473755) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 981902377114878038) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 972880880249536572) (lf 14698504331) (lf 14698504331)) (node (lf 135805324288167) (lf 120952453464096) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9731956877) (lf 119857371734106) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 1144014372990271540) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432081) (lf 7969849200743446724620) (lf 14027432081) (lf 14027432081)) (node (lf 16040927441) (lf 8191345251910836518950) (lf 16040927441) (lf 16040927441))) (node (node (lf 14563877013) (lf 113262583668814) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 1144031965579231290) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415303) (lf 7969669061156398088212) (lf 135804250415303) (lf 135804250415303)) (lf 1148555360443547838)) (node (node (lf 11208532131) (lf 12886196270) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1022424877485293588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 7010501420816051503126) (lf 14967070879) (lf 14967070879)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 837769596852715574) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393151171) (lf 124809065988128) (lf 118211393151171) (lf 118211393151171)) (node (lf 14832836817) (lf 7969849206241004863510) (lf 14832836817) (lf 14832836817))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 864793394579718188) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 5460875833932270125068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1044956066809085984) (lf 892971) (lf 892971))) (node (node (lf 1220629) (lf 139649520558124) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1144031965176578100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8043744303020015894674) (lf 7305586271203111387150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 999917870841004080) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 139651667558407) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 1035945574925123670) (lf 12953559213) (lf 12953559213)) (node (lf 14564384969) (lf 7305649324896429572116) (lf 14564384969) (lf 14564384969)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 1026922980225876026) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973352521) (lf 1022435873809694758) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 882790193923751962) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 1144039661221216300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 7969669056758351577100) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 7674674287159932289060) (lf 1859787) (lf 1859787))) (node (node (lf 10256777027746147745798) (lf 105565196967988) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 981890284097585206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 738668407435853838) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 8560280143281303289912) (lf 7986798679) (lf 7986798679))) (node (node (lf 120958896783500) (lf 1035945571099918422) (lf 120958896783500) (lf 120958896783500)) (node (lf 1144019871287689398) (lf 1144030867409764430) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 122610245066907) (lf 990873288056373268) (lf 122610245066907) (lf 122610245066907)) (lf 3162391))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 1035940075085283404) (lf 3825606697) (lf 3825606697)) (node (lf 5302214723) (lf 1022424879901212728) (lf 5302214723) (lf 5302214723)) (node (lf 1892455) (lf 999889283538255904) (lf 1892455) (lf 1892455))) (node (node (lf 927828394254614662) (lf 94568604295212) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550824083) (lf 139651667558446) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 7674593209172499939340) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676909) (lf 990883183661023270) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 139650191630390) (lf 2214797335) (lf 2214797335)) (node (lf 864792845495992472) (lf 963875885856505914) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106488855) (lf 8117414147233648443406) (lf 48934106488855) (lf 48934106488855)) (lf 729145)) (node (node (lf 999903581552459918) (lf 105564660285484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13624729795) (lf 124803965386764) (lf 13624729795) (lf 13624729795)) (node (lf 121510733455565) (lf 7674539171474529533974) (lf 121510733455565) (lf 121510733455565)) (lf 3227941))) (node (node (node (lf 1253509) (lf 3244383) (lf 1253509) (lf 1253509)) (node (lf 11611234467) (lf 1026940572411920474) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1022424880303865918) (lf 42336231399437) (lf 42336231399437)) (node (lf 8781695141208057757862) (lf 891813885987192864) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1204243) (lf 17046945925) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 7896044232040197341236) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 8560172032700990390284) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 936849882931986480) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 50031738707987) (lf 119859653419098) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 927853686309896268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 118211661586583) (lf 7305604288900155785236) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 12013854883) (lf 117658348077102) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 1044959918052671508) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587343) (lf 7305658333195195957270) (lf 17114587343) (lf 17114587343)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 954863187164561462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7896134315035445444742) (lf 124805575999524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14899970256) (lf 8117504223624242528278) (lf 14899970256) (lf 14899970256))) (node (node (lf 11476787339) (lf 3457387) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674276) (lf 1026926279700283436) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 5534689831825006821388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 7674593222366639472676) (lf 811051) (lf 811051))) (node (node (lf 10182981044251920580612) (lf 12885991470) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 864793395250806838) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133264076869) (lf 693632411162066958) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 7305766438277950718008) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 139651802259534) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 139652608032858) (lf 34638576148527) (lf 34638576148527)) (node (lf 977398781112287384) (lf 6789149498030877360148) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162383))) (node (node (node (lf 565253) (lf 3457357) (lf 565253) (lf 565253)) (node (lf 1035920284480454790) (lf 113262583857230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14027399367) (lf 124806918242352) (lf 14027399367) (lf 14027399367)) (node (lf 13134568226422340206628) (lf 999883785980215322) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 13758734477) (lf 3473785) (lf 13758734477) (lf 13758734477)) (node (lf 1369121227708629008) (lf 139650056749102) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858267791) (lf 76969035431948) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023323630321834) (lf 8117414159328276348964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 118208171548823) (lf 139650056749061) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 7822338321638029361206) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 8117306060842591354894) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783959) (lf 8117459212916736180292) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014032031895) (lf 139652607549530) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115624304824) (lf 1144040763014561870) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224371956933029609626) (lf 7305739396888977145876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326231))) (node (node (node (lf 598021) (lf 3490135) (lf 598021) (lf 598021)) (node (lf 12416524455) (lf 981897979068366926) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 1130524465097834552) (lf 13893214411) (lf 13893214411)) (node (lf 65427989127207) (lf 990883183660941344) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288473615) (lf 100066162417718) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 139652607197230) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448525) (lf 972854491231944716) (lf 14027448525) (lf 14027448525)) (node (lf 7449927727) (lf 7674674288259443916838) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410069) (lf 954865384510095418) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 7600977394952135344186) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 8117504219226196017166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 19327623192) (lf 963864888861179948) (lf 19327623192) (lf 19327623192)) (node (lf 1613893) (lf 1022438071088152588) (lf 1613893) (lf 1613893)) (node (lf 1810645) (lf 82466593570838) (lf 1810645) (lf 1810645)) (lf 3211559))) (node (node (node (lf 1384593) (lf 3391845) (lf 1384593) (lf 1384593)) (node (lf 12550758539) (lf 139653278842980) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 1022438074846249028) (lf 51132727140365) (lf 51132727140365)) (node (lf 7047274597) (lf 990895278289027104) (lf 7047274597) (lf 7047274597))) (node (node (lf 5570207763) (lf 819749699107340332) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 927847088434823220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151123) (lf 6051198666989325418510) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 972881979022753840) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 126456722931717) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 1035940077366984780) (lf 33539064504365) (lf 33539064504365)) (node (lf 8191327264458147414166) (lf 828743699054985236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3416479)) (node (node (lf 55528894275619) (lf 17046945838) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 1022438071759241238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140202699612375) (lf 846759197344661526) (lf 140202699612375) (lf 140202699612375)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1035927980457377846) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1022424878559035428) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 828746997589868570) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 1144026467081486380) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232238784583) (lf 7305577262904345001996) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 882795691481890852) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 119855693643822) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841239) (lf 7896044233139708969014) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544200349672429731908) (lf 747675606019473422) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16443547861) (lf 7305793459875714990136) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832607387) (lf 1035944471454072916) (lf 14832607387) (lf 14832607387)) (node (lf 106115691372703) (lf 1144027568740614220) (lf 106115691372703) (lf 106115691372703)) (node (lf 51133398278171) (lf 8117315071340380995604) (lf 51133398278171) (lf 51133398278171)) (lf 3293455))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 125357211762788) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 124808529051696) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644005) (lf 8117459189826991996954) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81605370723237347941498886) (lf 3375485) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 954865381221548078) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 936825693675978764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 8117450188125295378468) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782210711) (lf 837769595174993974) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719541) (lf 7896161326730020814902) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406084) (lf 891790796242944014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 8117504250012521594950) (lf 16577650871) (lf 16577650871))) (node (node (lf 122608365592731) (lf 139653278654564) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953567416) (lf 1144040763417215060) (lf 12953567416) (lf 12953567416)) (node (lf 51133398294605) (lf 8117450179329202356244) (lf 51133398294605) (lf 51133398294605)) (lf 3244321))) (node (node (node (lf 598041) (lf 3277145) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 981901277603250260) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 882808887701962812) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563297027211302) (lf 107756703318048) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957261) (lf 12886196357) (lf 5435957261) (lf 5435957261)) (node (lf 11363464596172608782372) (lf 864791196093300788) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 7231952416195958210572) (lf 14027448465) (lf 14027448465)) (node (lf 1958095) (lf 8117423167627042734118) (lf 1958095) (lf 1958095))) (node (node (lf 10268893333) (lf 139650460065850) (lf 10268893333) (lf 10268893333)) (node (lf 11584825526706189451290) (lf 1144027567532654650) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441748119) (lf 6124994653782087483412) (lf 119311441748119) (lf 119311441748119)) (lf 208914457788476)) (node (node (lf 2617548835) (lf 139649520746540) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1022424877082640398) (lf 55531042054213) (lf 55531042054213)) (node (lf 192420910907470) (lf 936831191234117654) (lf 192420910907470) (lf 192420910907470)) (lf 3326247))) (node (node (node (lf 1646761) (lf 3539301) (lf 1646761) (lf 1646761)) (node (lf 24741897609229) (lf 864790096044785708) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 1022438074980466758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257893) (lf 936856480001851424) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013707411) (lf 954857687928700972) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1026926280237154356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698586323) (lf 7305577264003856629774) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 990899676335603760) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 17047224453) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187765) (lf 139651802726478) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076798001593970114710) (lf 936830091722489876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 918833290633904180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 43435608825923) (lf 846761398985261082) (lf 43435608825923) (lf 43435608825923)) (node (lf 140202699579599) (lf 936831191234248726) (lf 140202699579599) (lf 140202699579599)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p29143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c7d64fef8eae3fba448c04d112142661ba83c0a12f1d5484b476d8eda0042849c0e52125425e2f78762a12b126c269509388464002848c0c7012e026435b508f80c604543d28782a11b106c31583d10e39422e358827704ea1c74844c5070a1200ba763c6b10d5e027c41b4df79d8e3ba41848df6a10f00ac011846887a70f4c23480230a1d42160d981ad011e02e2257c4af079e1062258c4b10c0d420e35f81fd0511420616483a50af941fe02785769ebf17b47af507d9d0618cc726507b887210fc1ea43338096013419950798dbe136437850778dbe13843785075872e253a839c8f711e60e5c47c465d8c421b5c398865c9f6b112c7da507189da151232ec2230cb941be35d861f10ea1fd445f863905c614743af47e5913e1f92836c039007e138c24c506b88a23d2a834c03b007206a27aac2691ea93f0636f8fc0a0cf1b6c3765065874e412a2d6c03b0072005400981b3035216b40c9455d8aba1c72831c2d10e394186134839706b5417e01d803d05860e1c17e505d85be21ee43d889f0ff1416e1c682f4a0b321e445a87e2a0af1ab437848a5916a13b445250558bae1502829c5e90c31414616d8e6c983b07f460e5025a04a018a827c063204a02aa826c4e30dd5412e36e8764a0930e7c1df5047807200f437686ad05313b6e01e803f1d223b6c3198ed4a08b1b6c33650438c063eaa820c6df09ba1baa81fc4ff0ba21512442c885116a20f281ec2c9065540ee44f887aa07317c430c479780821e5a05ec04101791e5e45d879701791e16456878500c51f1642381d5102e1f12800c4d32002018a81bc879116a231281ac1610101216642c87af91761eba819c2691f4d40c644388669147230c4518700a05f40bc547837914fd40be1bd837d15d140b60ea9019a0321eca815c0e103b93dbe42d87a5917a1e923c7c78f1ede0ada814ca8306f22a42813c063014a40968068782a04703c4097502182c605027c7cf8f0f1d1ffe45a87fea03f22d4452c8a50e0140763dd901b91761e5a42ec85d203322b43df50178bb6186280ac8871021404e020901180c61e1445687bf03a92156397855710aa196a807c841201b22f43c7500b92160dec4af500981660a6a803c39715b1401615b90038fe6077443887c28f0f018c3c3885ea0031e1445688428f9f22b43e74fff937a26fc0404ffd81d202022a3c4eb010115062a087090a8d3fee0bc8f5187123d4240ac815103221aa7fcc7550e6a1b843b24fd59faa1d92429c8b510a53fde40c88149feb2004443c89f110d3d3e2f98f4e9f4b1a6c7d288109fe73d8c45f4ff1906e1ada7d4c6211f513fbe35787170b713fb6200865a9fd7115c2474fe9888202027d6c45b09fe173c2dc4f498eb23d1c1b88f49059a0b3c7d64fe787360ef27f2c7bb0f7322ec3dc4fe38f0e018a7a3c7590d6a09d413b8f469fc31efc403c8ad100d3f7e1c18fc49fbb165430a480990e220227edc4f50ab13f6633486889faf1b243754fd58e220daa44bc8970d353eae36e876291831d6438d82cd059e3eac2dd47778eee23027e9c2c90fd13f462268f4a9f9f0fc42474fc582f23f127e5c6d11f953f3613883891f9702dc14d4863919a218a7e4c6dd0ed13f1e08181489f8b1d6416483a506d93f0e2808503005d3f0626e86f08afb1cfc09f83328aef15f438785769f7f1b7c25f446388c6117c0174fbd86a20f0232fc6210cbd3eee31486e3082a1cec3394fb98e6e1d8a7dbc25904aa191a448c6290c5a08da3bfc77f11221a6a7dac75f0d3622fc46688909f6719fc37648698cea1bb23bdc77b10d13ec62ca80809f5f02dc14e4fad88ce3eae232802e906f18ac316802e901b227c41b47eb8c4e1b3c7bb47e98e7e04fc19647798c42203440887770ef21fa44418897055e197c253869a8efb1df43f5434f869e1a6a7d4c4010cbd2156443889f10a93e9e34d88671f4b227c44b4fa3857e0d6a7d0c2691f3f0afc1b04f9d89de155a419c5a308fe218c46688329f37218c46688be9f3303ec0944235809a08d23c3c89d0f0d3e5e1e484188cc7013433182369f2b00fc049848501710bfe01e825503ce086217ac2f50e160bfa7c9c15501e604540eb8f918f4a3e3e45e87bc9f1b14142da4f8b81b6074a07fc10101fe1c727c4c2c306d53e1e0a0873f02853e16160832c9f071c4438d85749f03156c2b1871c9eff00ec0b280809efb079c10b82150e420be27bdc1e7042d3a1e12e86889cfb39f421184211cfd39f674384291cf93de61b381ed04f13dde3ac82710d6d3dd60b484471ee7013412b80809ee316c435b4f6f917a1fb27b6c04f08760202449c6290eaa1cd438e46fb8dfe1bec34d865d1126230c44147cd917a1f327b5c255009a079c11c4f6981d6398a413c8bb104d3d9e2f9861490173d943af88bf0efe202c450835b0d2e1c027b2c68b0d1e1c041ad88a5116a203a7b0c39b1ec13d6627f85c9031b1d5c2f18f58831306240c6802e9ec723344054f618eb209c41c0836e9ea7187c35f8f529ebf04fc2bc4f5d85860bf2322c6270c893d6e09381ac8beb1d5c28285f51eb311842d94f57918620327aac2bd06b53d4e0fe86389ea309c41b7434f9186224a1a6c34f00f60d327a7c75507461da27a6c2bf06bd3d2e27885c10b453d262dc871b06e13d1e2dc850b0a1a00ba7a2c7390ed5) (q (ReplayFast.packedGroup 6 0xb7a893c3a705921ce48938764a2670f8431c513184260bf2897c3871f11443e1c3910e895b114436c84aca25b118c35b50bd8e4242f2895c3b3077544a61ce838303231d9c3b48711032143ce37190f28d2b1a542d151138d86444a893c6ad06e6067c1b5512581c60772891c2bb22214486360875e8ab3160c2ac511f8b06147a88ec6c11f35446e0af8140a233084c32351178e624456111865d1feb3fd4186511386fa1d7a888c6210e62407a887c2c306d9233636c88cca21b09dc1b750d189ea4344850435d857e0d723fdc163028d1c063fd87009fe3095c11d43678e061c2c3b281918d5a0daa0c7c191031e0d9c7f8510b8e46049c2a151098a861504883c71f07e9441616182f8a1930e2486450d589de4352881c2130d9e1932880c267057a0d7a87fc4ef0a3d43f6138836aa1f7116c2e985b8a1f30b0c38e50f78692020284bc45b212d43d626b85cb0c2d43ce20a84bea1e30f341f950ef8e6a1b843b150eda07618d2875c3fd0aad21161f086bd09de147c42688492076211431a85570cea0ff433550e38bae186a338c66b0ce21a747db90e2a1d306147a450e783d60852872c18507063d22871c23503ce191a870c3c9082d437e35d88670ef640ec46486370ebe07cc1ba82f4a1bb13d42c19042a1b70fd429f50d9833a03b286bc25904693e1e0818f86a1ab160c2ab50d390a222ba868c77b1129410e1f090428eef1ddc45850cf8b021d4a866c103219705840a050c984e20dc2863c38706e1431627a85831e96430e2ab885310c916967cd85a4a183025406750bf8cee3e8635e8fa0a08716fc8218fd0a17b084c17b50bb8baa186a7cdcf9b0ebd42e6361875ea16f176430d50b587060daa859c027018d42c63b787989f9f1b347e750af812a03222e7c5cf09fe16ca856c6350a3e42ae427887ca1531aec31a50a78d9a1c7c1f88644a14b03a406650a38dca3ee2850c4f50b86427e22685a2a12f172c2d950938dca425a848c6ab0ec54196278904f88a2168a821c51f2047212c4324fed820605027eac7830fe60ada7d7c5e10a0a16ca7d0c3e10c693df635d875e9ebf1b943b1483d907a214c2ab48cd84ca223a260c6ab0981230e1e4841a917b0d3c44148bb8c121d8a3bcc6d90ef122d60239092916700c482748ad8092424242ac62110a922ae01e8f7c91531cbc7f648a78eaa3f52450c24f0679227e21784d2913b1cfc7af489b8eaa419244cc0432045225e3aa9042853f1b2c14f48818da23eba43bc3971f4118d630f8634822b00cc08a465b8c42196a100c0350401080e01a820283ff00d40ff43e5806e0f921f1c03707c50f9e01b83e6815300c405440a580620292053c031014d02ae01880aa8263010c098412f808604ba09ac043026904ce0218132825b010c09641198066046205dc041017502fe02080be818301040604227808a089a114c045045108960228224823700cc08d422b808a08aa08bc033022d10160238404880f011c2034403808e100a205c04708151026023840890e7230c43b47c9919a1f221e3c8cd078d1e26466878890a323344404845919a2142008c89d0021208644e88208fb722743ed47d1913a1f423c9c89d0f251fc644e87f08f3b22743ce482d913a2112415c89d10591dc645687708fb322b43ec47b3915a1eca3d3c8ad0f4d2066456882a9007206440147fb90321fea3f3c8190fcd215e4398856909f21cc427483990e620e2447c89f112d079644f81e490f322d445947f7916a1fda425c8b51095209645a8878902f205c412488d902e223a423c817108d20c640b883090e321c444647f390e21fca3eec8710fb91f4e43887d28edf22f43b7481f917a207a3b6c8bb0ed91f5645d87d48e0322ac380489591521c0240dc8a70e011f2645087008d37226c34d47c791321a6a3c5c8950d350f1e40d83c683cb1f240f247898f8e0792031c78b00c51e0e3c480628f031e0c03147738f02018a008c77300211dd63ba80108ee31dc4008476f8ede004284ec3e10d7a1204050829d03e618e231bc61f0c6d18e630f8638895f013c257507b8c5641ea810c04b2041412e3aa904aa08b18a482250798d9241e27e6c6d11f9941b6364906c9ea31d647a84ffb8eb23fea7e4c7551f913eae3aa8faa9f731d547dc4f8780963e1a84dc25504693ede3138fb69f3300ec7cc4f97809e3e5a7e3c04b1f8d3e363ab8f8c9f131d647c44f7b84aa3dea7bcc09b1ef108de02682368473013411c423d809a08f220dc04f083510660278418882f013c20b441d809e10723b3c7550ecd1d963aa87648ed31d543b447638eaa1d8a3b5c7550ed53d163aa8f448477013411d4217807a085a2dbc7570b6d16d63ab85b486e71d641b945bb8eae16ea2d9c7570b6516e63ab85b883e318b40f843d58c560f52065c0490195033e02480ce8ce718a433941438096050a0a2c04b028905260258148828f012c0a340cd80920332063c049018d032602480c8817300e405c4129807604a20a0c04b0281191e31386468c97189c32546718c5219c2337c6290cdd19b6314866c8cd718a43354215807a085210ec03d0439086601e8218843700f410d43f5807e0fd21f9c03f07e50fe601f83f887ef00fc1fb43fb807e0fea1b5c75906d50db63ac836c86df1d641b743718eb20dc2324c6270c911936313864c9f5b) (ReplayFast.packedGroup 6 0x466493052bd810a4aee06980bca57304140a152b78872105a95ac0f10a750c662aa840286230c64188871c87c7403440f83e2a56713fc2da52b191e223bc04043e388f20f8c00680a6a37b011c8de52af802a007404042f18026006c04042e585e20b9438e52ad8846127c26752a183724a8232fc8a31106197a955c2e504314aa612f8688a54f04a417382f30e394a9612e803f01d6122c94e917d00423ec2951c1552339024604880930d6d4a862b2914aa53f00cc0ee87bd0f7e1e943c28007022d4a7632083f4a537129405e51ad888246b294cc2ab017548be12a922ea52f128405e529580ee01fc05c802707e5465e0199196a5271b2c378514b82c6452a948c81f10511dae372876aa14717fc851528f8d8e4102946c1b92295120e0758483012602e2945c0f305b60452054c28101514a2628c885d83aa21742c452878c7e0bfa942c1630aca050a941c14f01f240b4096528181e6056428c8f6f822e3dbc2c4456d8ada041c0a1527f8206408293ec027019549ee12081df040549e612f825b0c8d466e0a680f1233501e603a80790b2d49de07090108a7707547c88116897b10d425e90e0890f10f4243853b07e549d604580ba97f3153c5fc487390e6220a939c095106d49c6025804d23052f865f08159181d49be4138404a4db0534930c0f10259320e9308c7b0852320a5f5c15d02aa2faa935c7a9022d49a6073808d018d499e01e80390539499606d9263810e02928b7c34d22de0d4a930c431085a31ca92fc08d0195491e21c9246a4bb1ed4097525b911e20441af4ba380ee01d41aa4ba1974619dc5d04859825e21642c4525981b6021c92bc0a524ab3e3c0ea52539ec61fd2928c14f025d493e0b48354a49b0314262524b8c4e18b412e8218a493097414c50ad8d7a0f8485652478c5218ac2b0841a85670a8c1595245887a0fd2611c25f0dd92fbe6118bef05b6316a45ac4a1116905fe0c1817f005d490e37286051e89446639091189fb310ec7ec47878f0e1622920c7831012228291fc82b10bd48f63678644a477058c2b48144a473058c2b492378872165a7ecc2591fb148d61e483f6a46715bc2b9871ca4631ef43d281149f33057c7cc522f83ce0852916c2cd04ea0daa915c67321ae19aa914c64d04ba19121f5c6cd07d619327a4c1850ba63d22913c45b0b9616da460c71b118116a627a85a8a44b0e9c7a2522387c247ea910c25b0439447601482188deb42842e1911c8de71bd434e86f2a09b1b2482648a98c4222a290fc2bb0e661f2290ec4152282485c2bf8673204209640148234a43705840a348c18b76119c46052198a0a15d290bc4150e7615d290ac3d70c69461e1378273230d484e2f08f8ca3cf479c31b52118bc2425a3f6c0dd0562029480687eca41f0b1c07f82fca41b0b241b5520b8cfe1b6c37552098b221862903c6dd1f7148163a5851ea407223c40d52018bde43ba8ffd0f107e60f242ba51fda076219a8fdc63508f647e641c887ca3ef17943b151f584ba08728f9c44107f547c62008854a3df1d5439c91ed85821c728f5c26706b53fae26b8feaa3d3084c3678296a3cf21cc45851e582460d2c17a51e3858e047c17c51e189fe174488551198d9e44628efc143075605128d7d1af07e5477616d81fea3b70514082c107020a1c728ecc8310f41475e0b185690285126634e86ab0925124624c86a309211f1607187c5099d4756166827506e11eae19e88090f55122631d848907e9465e8cb8780a3a71a9435a8494a3a31ba437386b6a39f0bbc09451cd888e1a248e5864ca36b110436491b4a3971b1c34451c98c1e1bc28d9c7210c99131e41887b68983130426347f38dc21daa159c7830fe60aca3e5d1b30f95471e096800f0449471621d841c8b9f116c2e751c38e061c3c2a151c18d3a1aac24a51bf902e1eb23cbc08b0f2d46f6213878486631a8c35a829686530cc43888328a37714a429a871c8f4f053407881170f4e02f28dcc021010146de443881aa36b18ec1fa51b38faa089a8bdc0e722f51e9e3d3879aa3630f241f9858b21c146be26b8416a35b19041fb51ab82121c728d4c0e9096e032a8d3c0f1022d46960f58218a34718fc10c51a1863a0c5438e519f8f9e1e44052519d81e6045a8cdc89923331ec48cbc7a5022d465627183f4a327002405351918406463e114918d8faa1f2a8c5c7d30f55462618481df0451461604291848f3340343cc5161822a45840975187858e00ba8c2c0bd0f32403405340c9811a039c06451838e321c3419751818e46049c17c82fd22ff096c10b4fe9807e3fa28bec64107f545ee04680b89173215c45c5179857e202a8bbc0f9025945d606b80d51cc545ce04580bca2e3038c06c8d2089a300cc01b80351b191336266805b09a145be0b282fca2db31f46178659191145ae28c8116a2d313d42778bbaa2cf043401748c3886a230a8b2c1df03fd458e08a91618f4a1ec28afc7f705c1457616d8cb8a2b709347f1515985920e641b65157873a0e0c8aac36d06de1c443568764a2a71af489951518f261ea28a7c3d10a1d45362268480a297040c0a1514985760c3a8a3c27107120daa8a2c739074e1d928a1c2c907320daa8a0c6e30e761054335513f83fa18da89ec2bb203d44ee1bc8f54a2730e6419f837f077543f61c090fca26f1ca480f513583fa))) (q (q (ReplayFast.packedGroup 6 0x113423f53c987124d0a9e3c3872685407680e81d4a4ab021c06d9254a78b03cc08a5163a2c604b2918c0f302aa48c27c8cf9103a94e9631093a4a787176c7e853c188c2178c2db5063805600b483150aba15618e29dfc523229a043c05081a8a77b221c45453bb8d7e18d29dcc6db263947e68fc914ca76f147c4278894a76b21e43c553b382f6179c2da53b18c421b5444748ab91560bd29d7c5050e394eb636a877ea29b16fc8a6527987221c848819119042644c485e927908820a7c0598f7ea75717b409f81cca23f13bc88f522787ae043c2914ce399c611cc66f41898bce489c9a88188a753179c0bd9226a74f07340e78f9922f606aa1b0c36126ed4e96397901ea74720943c5535f8c421ca49af47758fa61dd29d0c6e10e6a19b29cfc5830a414e76131888ea73703f4094436190ca21ac80f8ff70d2e0d829ccc43f07e54dde2df9376a72f0e440919380a72b11442d353838b7e11349c15393879a4e3a9bac6270d9e440c9ba938ea6c34d840c9538d807a00e414f4647a3664e343235391879a4e322acc72b0ab14e3e8819119271b11041f944d789ae115c24a538b8056064a8d5d1ab032544c63909130a7131bfc44753879e5611d4672513d8e5a44f29c2d2cb0c914e0e7d39376a5ef040c97b43cb879611a29c0c5d9016e06ca9bfc07700ea0d4a9bec70f0b754dee310873104464caa9bbc4f126ed4de681d880d21394dde22685a6a6eb0f2c35b53738d3a4dc6355848ea6c70f2c1fc420b841600ba366d22926c60fca325c6470c9610d41e486cd07e54dbe0b381288827013c209802ea1030b243f4908104ae08da9b6cfa70b4d050e0b18142a69b4d342d9536b98a61f229b4c4f10b4d4d9e025804903a14d965e48bc50bba2eda1b2c71b06ca16e27dbcfb7245e199c3234fb79f6e08e29b1d22900fe110410a8646a6c3009c287535f89e2228a914c64d245208529aec2c9074a0dca04bd0c1019e025c1b8535b81f6050a9acc6bb0c6d4d5e2f393558b9a4d440bf85b50b6e14349a9c467005d4d4628584650b654d3e01683d12419268631489a1106d4d3638b86b6a69705e49a4c2c3219145163658271052d3dbe8a286ad1edd3fd61118ff5268f19dc32e53458876105a9a1c5cd21d1484628292108b4b11342e185a48a8f13a42a351eb857a0ddc8f553419022203c81d87f70c6e1d3416f43b9866a0ee232fc6210cbd4a7e0aa929e831f1d640c751b9807e46e298cc15526314a9622192a4a513057494452a782ca4a9a29dc1550a7546be21b91aea18b1cac862508b8eb2422a846c04f211920ce226883284e70e4413952c581f24b121f1c0db07c54cfe0a781d4a39b097c8e651b1887a46c27c9c0331f2522ae12a88aaa41b1b84906531b82ae4c6a945c15725154a5e06c929681530374054529b81b24a6a331c2590cc5308e3658c22a67b055408b518581a646128eec24b23b94cee22391caa41317b490450f58bc643d21e3c623078d079631281e48f1318943c4489f81ca227a996c163265914f612e853ca64710ec991531f84ba4c7a244c445091112d621d84b4a34709748d152ab84b64aaa986c25f25b54a76220929ca5b3096496c5165848245928e7c165239d22a636a88a8a4171b1c905517581b245d28b8c0e522e122660a68898912f1cdc44b489b8e72226a91ac4352469497e073925ea4870eac92147f38e6a1fca881c7212205438621a90e0895f10dc257509b83ce426a7cbc4351f2d3dee01e8f7aa41b1cd49154f6f874e4832440c2c726190fae0ac8f6e84e71c84109888107d609cc137802f058e047c17e53398e723eaa99bd2cb0cd54cd6138838126670e744534815902a0d7a998c73d0ce54cbe1fa802701714cb62b58144a657228c3fe830ca65310bc0728772a5bb110c2cb453d88824b72297c52f0a7a1c72993c1b5215d48fe91f8588a64b077c10053238cd210620dec1bd215d4c8635184c4a2fb11048be531f8c8208628dcc4e309d646e41f9516b81e605648b5531d8d961bba98dc2db02354c6628e853aa62f1a7435682968f871f4c3e1531580420fd2989c7f10f814c4607480caa5e303ac978530f813a026c35b52f38e3e4bca25ac661096a1062986c2c5005d4c2e0168216890f0f2424353098d8211342e1847aa60f1cdc82550f98eb243e2982d0c91eee05f60c0817d106d43fe2e290fea607112c23d45758c5618a438b870d0aea4c0621b8418a5ff29b452d85dd14e54a361d2910ea1fb0b241cc90fc8adb15b494685b8a5fb14142fb85b2a5f71b6c335526181e2498297cc429078a127c18c51a7829a469a2b8c57102854bde0b0831702814bd61f992cb079612fa979c6c70c8d4bc624580b8a357042c8d552ef88ee4bb604280d3014d0a3614686b6a58f127c96352eb9fc61ed444c52e9806e10a47f152e78872020294bc08b252d495692a80a6a5cb10dc25b8416a5c71f040ea47778eee1d4a970c4c7080d4b7e39e8688a5bb190434452db82d20d42948c40725220f9a96cc669047148c691881d4a5af10dc2598416a5ab40b444c52d38f760772968c44107ed48f610a923d04314b3e0b492cd888e165a965c3c9086a0fca964c0df08ea029a95ac087014d1dae0aa92b48bff1cdc2ff876aa58f108c20152c5829e40b409752c384be0202960c5d1257f13fc2dc5261829a) (ReplayFast.packedGroup 6 0xe8c7b385f31e9e185ca4186e509ca058ca0e54df8e1e0eb43b354dd871a52241e054b3a966186aa6dc5c1172d192e84d864aa9b3138ca6bc6dd252543ae39a90ef280e176c87554d589e213bc5e054d380e200f401d806f06a60bd2273c38d09cd52761c6949ca98f19fc324413b8276531a198c38f04120cc239bc397156d180e39b83a30c05534623d94cf89921862830c2bf20c153365cd93b716f1532e0bd81caa40f17ac90354c990d24452a63c11f021945860789160a98b09a41ad548f8e76523aa61c3c907e9530636f84c2a42b036c80846ef8dde123c33a9214a00b0384802512d8dbe44b2959c5d1256549ee2eb8f5a90b3054c42c4775806a1dd493d4fb18e3e15142a183ef1f6113de27b8770a97f150c2a2859307e952f60f3931ea7b31b049ec54bb8bc25252a5cc3f50a8952de3658fc0a96b185c30d85ed29674dc4a528596a9630afc19c81fd23d60ddca57d46d101d52b626e94ab8be2185aa54d3710b2d529e21f8544a94b05a40b383bb037e06b29b8c6c909c6111c21f93712099528e04083510166084c14f533b89ba18641e08fc10de61a8c99d53ed8db64fb2a50c25f0de54cee879825f267552562eb94948bc713742f1548b8b9a05ec2f394252566522aa4fc3d70a8952761a5912aa9370d2c2a354998b1617a430854978bae13f42c5910aa92b162c30a45e38b9a178a3e5c1df0f96080aa49c5e7256543b640d874b21d952462f48616a91f10542bf546383fa1afc9a045b78dbe518a241c38f0bce17340bd85b70c2a185ca41848302ce06aa2f1c5e30c2d16ee2e685bb0c2a0efc35186ab261a1bb2a46d2930dda1a0c2a3548b8b9a179c0bd94830c2a059c0d65489a90605a430a54878d461aac376548580ee01d41a854838c2a4b7430b50cf8cea433aa40c0fd26dd51fe27186f28cdf1b6c337547d8c4246dc32e547b910e1972a3cc591026e048c1a5816aa8ef1764a3ac4e30c2d4ede30f83e1276d11762e69424816302c422e8494a8e71cec2bc469580ea1a52a09c15f0289452619c91488b634f5c40d418f8b62063a9bec2691fe542fe36b82230c42480c43486fa90e74d1c43990be8bf71eec02c44e79f961ab427344618bf611849be9412a8e31b2c3764ff386b63fcc3af4fb38db63eca273c6cb0dda4a4c222838f09ce0f02105c025041551be094807b043151b63fb82dea2af06148ab53838d8a4e0a273c34b0692020427386f0881f103c1ea546b809601240e453858cfe1b6c363922b270a41129f6c6c70cfe4fb29c2d09b2709457e8af88c4a8d31c0c825546784b64c5c611542f8446203c3ff830ca7db4fb43374695826e50720ecc451285d075e46288bf203e218c34a405983ae01640ec546583e60a2aa31c4d91fad51860828148a8bf1cb4111865d0e9a0c3280ac877202a19727d9c6c71f6551761349442a8b70d2c040545984b208ea82cd05921054f9639e93e4a8af0cd41df487b83fa44fc43d82e2a4a70af413381fd06be494c1715455866a1d4a3f4c39f0fd1514e35f944ea8a3407c2d1c8650b45408e29090230b4544ce35e91331f4207cc33a93170dd9513e15e837723d607f49a0544d87c248147d0544ba88621d2a24cf6310e9511e0cf83bca88b3e9c9ca54438db2112c3bf54418b8a4482a1fc347077d4f5e22893d6a87b0e3c1de5019a03204caa1dc6ad053519163638644a6a74d449a985b2a8731b2c14d53ad8c424eb29ffc38327fd50de1c69435867e0eea8acc38322b150ce46688c6a8630af4134835ea483093c920542f88024312a16d137118950ae0d681b3011e064aa14c7390742412aa13c185219150960bd85f8a5fb03540ea4f8d8e6a4cda2fcc5f91f1942462da85b70e1e4242105c647041516ee2d9819f0b7517de97e86ab0bed508e35a85b8a7c300f401d82fca6b7057c9ad53378db64cda9cec80d2076187c35e939d2139489e3679226a66f19fc99b8644916322c47ab93e0a8431cf4822541f84aa08daa0ec1d1039a0254065528d82f24a32a0dc7090afd50662bc85770a0e1062a0bc1ab282b497c0e554138bf63d7a301c6030ecd50461c38f6ea81f0e5482545f78bee3ee2a06c7390756412a9f0d3e11145502e21e83fa9e8b0eac3018f44a2c703c40a69162a787104c91547f3a7861fcaa04c2c102460d0c17c54078dc219aaa02c43f07f5500e1f9864ca80318143f9436189e20d82323c03f007a1932105c20b0c8d4ffe0bc836ca7fb0ea488753fb87523fea821c4f120854dae15d936aa73f13bc9cf455989de15622e5c4e30d92172c22d8494a7f3188436a8451111d4fde0e78f9922f606a289bc621226d489e10991b3244e44c29fac84b0c3e3e841f0901f27e71d1c28f53f18e1a0b241d2935d03160ccc0c38836a1171cfc84553ef82f20ec27f2cfe503a9443e0bc910ea7db4b2c32253eb8b8a17045d453d5857e4f520c4c5cb03114fa60e781cd1f32497c0d553e7821e06aa9f2c6e30cd542f61c890bca7c713bc9d253e18d2e1bfc1ad53d589de4f529efc5dd20d54f7601c803b03554da62e09368a18f0b0c863530387c24c0a9edc431099d4efe1f093bea7b3112c44753d78db2223a3e7c7cf0f22498a9eac73310151f6e3ed87c0a7a701340278672a7a308943ed87b48f871f0c10153cf8e5a45e29e6c16d27554e562789394a797)) (q (ReplayFast.packedGroup 6 0x1b7436586ed04be4a4c27584e9287a0e549c683791e9e02c4288872d057e0d641b0816d07d21cd487793d30c163dfc0d643e9866a097c33a84e90e5a1a241f489e1222a282a1f4c4e9069646e4881435991c2516c4ff420b841202c4288820b07d20d642e28a5086b30c041ab85110412082c1f48f31076650f40588a510d8211841ac848386f6277a230c30106ae0ecc2f08505077a0e342dd43e98b9a5094241948a86b30afc7f993d51e31082e05882bf27d60fa4230835904161b044ef8a9913ed0fa605893eb0412144415f8301175226e44db8ad70d820e5c1348ff306ea0de41bd8b11155a0fa43658bc71f82187c899944b1765082e05893eb0e5a0afc27884610d821134345889506b202c49f58ad10d8e1cb415f8fc11f66142c3af820b22222312285c20906ea0dec1e088b107790d6615f872d09e202c49f584610d16113436082090a220c041c786cb287a4e341e08fc1072a0cd4a338361279e0d641bc85b10a161b6c7d99293137e526c58948958bda225405893eb08c21b0415f872d09e21a2c5688fb315252b4615f8aaf15b22a66133837b072e3fca549c461089a1b0427880b127d60afc54993cf0ebe0e5c462913715b52a4e104837506f60f041de933b11632ac453e8335072a09a42d84895857e1cb427880b127d61184345844d0d8208242888301071e1b2ca1e938d1f820f041ca833528ce0d849e7837906b216c4285873b0db63ecc94993d3162651e42a345b18e5a0afc310881b2656223c11186d515a1142e5e58b15138a0fa2230c4f101624fac10485110e5a0afc1808991131a2b3c1cb8269279e1d6c1bc837b16122a7c1f486cb17563f0430f85b1173d082e1058bc71f662f22105c1d726ca3ecc5da85dd17850826288835706020824903820b0bca1184458420b841628f4104835704160c041d6904b0e221c0c7fc92071476142c346c39713cd082e104920701621cb415f85f321de3f247d583950e061c4410584ef0a162e54564862104465294a3e450b89de082436e872d057e0c042e093d506ea1d6c1bc837b0a1611341b0868b06b22a4c310935f112a480c3fe8883109e1b5c3468ab5244e29ea549cb0115322e6410990bd184645ba285c0b10e5a0afc5498ac316ee1b2ca3e874d0a15082e5c58b73171e2b1c278844d0d82188436b82692405082605885110e5a0afc5bc897f13061714360912b172213bc2c194cd0d8e43d49e792d1072a2e5c52185cd02f6179c104820b274d43d639682bf06f20dec5818a9b21ea2b32968c1d70ebe17744628b7f27c613748f2d20b173944ae8958b9708ba290a895c0b116f2171439682bf09e21a2c5cd8acd072e4f3c1bc837b16062a6c87ad1190cea19fca3e8b9c8bfb0e8c2fe8fc8a1db173435585b288c317942e68f6702f6520c230816702c6505a285c2bf299108262e693b326ae179c30a86170e12142c10484432805082e39085cd27664d5c286850b04153c661338aa89a8f0ce458148b1875a3f22346cacb28be2e62345c61f276e0f8435e90ec87d30e3410991e5271e440c1f4838d07820d24a5144e58bda1852058c2bf0e5a13941bc80b1240e51dc2ed81d70bca1b7482686751a8e0ce453384ef0b0627c43a983971161075e27885c103ae1d7c345868d203e21947a54f178e6a501a6a3d397016344ac79892d106020d5c89583b3287a1764271861b26e21b2405894b309ca0ce428894b508b6484487a848f0b2e033c87081691a8e3c6478b84a114b552d615f8ad7155a44eca588811101e2f1c44387ff2416517c5e454b3a25613941bc84f10b823cc49e7512ba5a213941bc8511057e17649d494b309c644aca3b8ad7071e17b41cb913b155a2f04407946327c62f1c9058bc8a9674b4427283790a221cb415f84f10b824f3c1cb94a9071e51dc53e85db03ae42e2a54c5d922554b4652184e505a60c041a683390e5a0afc2ec93a9172e51dc27885c10bda17c46298b9116fe22543bd93de88b3138c24a849123821164968904ca94b1d349954f31872e27da301c86510d6407c7fb869706bd16b621f859689cb16b430184e50b82529450385e51e6152963018a0d09cb180c2d685bd0a2217049d48b1109ca2bf2798cfab0e1e425a301c5ad0c063cc4a73835706025292a4ec4e3293a52a430d54a5871a0ecc1de4f318b7a0d5c18085c1148628f422d85e529be16ca301c5ad1e6216f41c685112255139630184e4a257138ca5a4f318b5a17049d49397172d16b679885ad09de1524288872d0bb244aca5284e50dba138ca3b92930bb6179450382bf03ae28144e454a59e6227f49cb912b8bb23cc42d685490a220d5c1808b0309c651dc30d8ab726e20e5c2cb93d502d20dd4a52912a9e63539c79853978be651da798c5ad0a9213bc9cb838d0bb2144483684e328ee52cc7985397a72e2e5c9d48a42a72f138c2ec85110e5a0afca3b861b0bb64dc40eb8597272e2a6c502c37b217116b62d694e9161e14442ec94e109ca2812a74d20728ee17b45064ad584ba0bd22d6c5ad29c22b54a73c6dd29cb138c36486f095ab0afc4d889b309ce2b54554839704d21b0c1bd8ff2a9c32e44a3b85f3147516b6903947729c20e341ab85ed0b5a3cc61c685d906ae0c0447884e713ee0ecc4ef839706f63cc2a71c5ed28ed538690385d909c6290c2f6861689cb) (ReplayFast.packedGroup 6 0x13fc54c481b8b1613f444e47fd83da08d23d9cb270dba1ecc58d84dd0ffa200636386f08ffb2c8c86e907916311ece27785c1164e160c395906b08a2219c43290c52076212c429887908024e7c592810f21d619d433f875316460cd49ac90df05b62b722ddc7b30fb2471a1b2c085017507e61eb854082773e841f091f88257160428d94d0814716ec5aa80a3172e260c4bf93c7148616ec5aa80a3172e06141b28b7902560dd42e69213172207e445f813b115e3e3209dc185027507e6360875f02771714a498b888257260c4bf93428147028c521813b16060aec6a38301069a0d945bc85c30e5a206c5c485d718a63cb42f690d11721028e2dd8b55148605e478c8acd0db204ec58182bb1a8e0c041a6836516f2170c225849b130225f439685db0bba2e440518a9b07123d347fd91d50e221c6c167839503f204ac18788010ffa52545c486cb273a4d7c5cd9385173907e60bc81cb0af2497c2c58591025206a2051c5c308961b041be9113118e231440688cd0fee21e46298c4d180a0b8416f8b8b034e01640aa81f917a21efc0518784903704ec58182bb1a8e0c041a6836516f2170c78c84f120ca219c432903b227a4fd489b8c5318b22e6c5ce860b241504ee1b28b791e3216ec5aa830102760b0c22586c1159a3d3454d88cd0c3e18845838b9a82770d945bc85c31e32112c36085bb16aa1cb4433813b09ea13c45c89497171104ee566830105863d3454d8265070e260c4bf904f0b4e17740b68a4317220dc48ea86a50d5a09dc84490bf173a1cec09d93c286cb3c644c1897f0b762d5439683011e362a6c36184e306ca2e5c2288f9510363d1c5cd920b173a1b54566826504461bec33a86f29e8f16ec5aa8f191e362a6c361830112fe260c1b28b9709c63d1c22886c9159a099436c834f11064d1c5ce86db0de1206e2718f4708a23d2440d4f95860216ec5aa897f13060d945cb84e30bb213d42788b911712162c30d4f49919a2b327a3c61f0c4247945cd43658bb23d2422d818527520d947a383b106e53e363968301069a351c9b58b029e3716ec7e68b549e332dfc78d85bb16aa16f47c68b970b863c627c6c18527813c6e5bf898312fe16ec5aa830109ba3c6c6a38b0305763e3454d91131f2a231c5cd8887251e482c33a8b9d0cba2b327c6c6df0d963e3438c86af26093e56889837d03fa51b44624f8d8eb209c43658f4d059a0b3c8964f4da28e4fbc8644f1b89ba16ec5aa8301070e0b0c78e8f1b024e1c8c78985d705fa096c1a985950c353c6e4bf8983070e4d0c5cb84dd171213c47a68f1b0cea410435290c702f2290a7a6c5810b06414c5c84f1d8d8e3f0278dcb89173642b478cd07916f13c4e1c381270e4644125e1c69908fd2e5627a85dd209d2e2e5c58753086210b49844b8b885610bc9844b778b92524a44ac3d7021e15123c3d02524c91bbe42c80030f0d16ee377889517362aac56683970b762c1e7d98b9c912b1bbc58186bb0c3e2aac6a38301069a02c45c482bf06ae1cb41d78acd04d20e5c7aa8b071022203c5c8903b0fee44f42c582e101ee3c6c3a583eb085618d23f0c5dd0de91bbe0588b89057e1cb439181270bae225454d837b159a0e5c83085bb173a1b6c7d98b9b0dde1d3430f8811101e40ec80f93bb09da527a377c0b11712225454d837b04ce1b0ca4b8b910bae049c15f872d0602187c52188af0f92407c43a88bf101e1d7c7a6816d035602843f0937f0dde13fc5cb85c329ca2de2377c62f0bae049c391910b0a8a164c9978f950d92122c37748af89da13d454c8b968fc31b0c2eb81270e461f8445788bf05161d7c0f982fb0e36442c54c8581172e1d4c2e18675209a2de2583c2bf06b6203c80f84ed09ea2e5c54c8a42912b02c45c48127130625fc44a839117361aec5668b07066a1d3417a81f30c6e21d47b1887702da49ea583c0b1171225fc4c18acd072e0c041ab83af112a2e6c1c885d7057e1cb47fa8b9d16ee1a0c3408b071e261d7478e4b078722175c093835327021654583910a96ef1b6ca384b078a8214041fa48958722049c881889522620fb48c34b0581e2465a568c44d111d2aae1bc8b028f9709043e54a998b9a4eca549c39b27fd2a0635893f092071afc89f490183d64aaa458c5ed292922563678391024e440c109829d22620fb405788808f171afc89f81fd20b917de1338a7a8b771cb483085b110221d34a3d45b1857e50bc830450b8bca1a743518461a3ee1c3c2d9436182d20d4a1aec2691f4a41821acc5eb1f71082e888878a841317cc7d540b18162144439682bf0412082c1ac85cd0bca185487785810bee5374a4486dd1f923eac1ca870f0b6a16cc0b686a307820dd41ae86ed101e3fdc33a887911961d4c19c9441160a4f8c58343598416082405886dd240e3d3c1ac836113e20e5c230436186b2082c39682bf03ae0d842ed83951f9111865258a670b8a4f521b0c4f10b824f3a1acc20b240e1b7410480b10e5a0afc1ba875d06f20dec1ac836115022a744808903154e13bc3458aab0d8e0fa61e086f10692526a1b0c35906f60de43ad875d0412082c36e8f4f0162144439682bf09e2271c4e489d104d2113434589db0d8e1c8485f8f8d13b90d661bc83750412082c36e8f4f0d964a4c376938d078213a4275825f06b2239ca2d8a0686b308241ba83c10416)))) (q (q (q (ReplayFast.packedGroup 6 0x174c09187210e46166452888f111de51dc83c86c9216e181c22c93710b2202d487b45d3824617645288123148607640f181230ba61d0c35d8fb906ea45ba3a1c6bb1f72120c2de86bb0b9a0bb45b4468b81620dec546467b86f62a6a2e9c5cd0246290c2ec83870b7a076435d81e3227245bc2e98acf05da2b5a2e9c5d90b7a048c52881d90d76048c0f1861f0e121c0c7d083e105da21d443e8b45155a213c4398265223e2f24a218bc11a8e2eca176c4f11f421134176904289e71b6c91543f98c3e471a117c1e904f1048e117870907f2048c4be94da82470fe4384822f12fa2e5c1fc822f23ee2dfc11781d903c61c8c27985d9216e51dc9b885db0b2e41ac0b4812321bd13cea71822e87f34844117c22f230e13cc117c3f903c607643848b79045e171459a8b9123ca42b454c84f1172d13ce1c681d90d760fe40f191d522de2ce4593903315190fe60f181d90c3e02c427986bb01462b042e98b5b1f4208bc7dc887516ce0dd42f6916f26762a441fc8b5e8ba702c427980a31582076435d861f0e1225f48fb8b6916be170422885d306ea0e2c3af94331521174e0518723295113ce3858a9301450bb643e85db215a20e4427812b20c908be0f181d91f4221f442783e10b0643fa0f1d13f03b21c8c16982ed09e648740f18a650e460b4c0ec82ed227e13cc90e81e3171226942e1844d0e061b6c33a93d3208a1aec30f870b15a60fa4552913d175e233443388c7172a1d7c5dc83750fd2174c379907b045e151a0f1c3e109e2170c35d867b0e861d2c345851f109a2124425903b101a218c4629153261245349bb875f03c6037c14387cf03fd13ce35d8677175a2efc2df84f107c21d2c28f8b9d109a212c81d880d118a454c89984f322990bb60ec867705da2f243848bc520122eda5e2c1d90cee44fc1768bad0e462efc2e283e117921aec33a844b173a1d2c2e694871f5e2f1487f884d109640ec40688c522a644cc24084f38ebe0a1c55842eda5860bb42798b6901622d145cb8f9514e513ce96182ed0e0619d48228b9706fe44e4539839b245a41ea176c6db237213cc8dc913f243a17140ec83e10e421c8c38186db0cea19ac91a93d3208a1c243a6874b0b9a16cc7918f3b0d461ad4176825702d21bac799854724ce402a279d13f243a17140ec83e10e421c8c38186750cd648d42ed85e109e62d9c05885cd16862e443a6833f1e454b0e3918b890e46269433a87030db64f4c8228fcb0de6095ca4d513f8cea51fa86ac451288941ee11a8f3d86920f022e9c5ed0e121c0c2c881370af1149639590d488b7116c36484e30ba5144e2e68fae89e7160c395884487f30994a2142f383b20bcc37c874521590bce0ec83e10e4211ac39187090d7a3e8443e883926060fe48f984c90896120406f903b116e213c179913f21590bce16984f305e614943a98157022a1e943de81dd1d050bce3a785131e460bcc6df43f989923cf49b183f907f641ec30d521da58629449618723174a48745ad80b116723e545bc52c38e464c149618a46a60b4c1499583ab1ff14cae9828ff9074228d2982d21d25864b4651280b114254b0e2f990eea5570e847fc4d478bd2351a90ed2ab0e164872955cff9073a0ea451a521d94a22a4c5bc42898516037414452118e4647e61c694a8a3ef1c8439185f11db947962c0889ca3ab0e7ca1a50439fa2410c433874b20763e828e3c6bf119946e638491ab8b9a0614a1190c69fc3056c0ee8fe1067945461c68fcb22a20ef287dc6db0d964e34a4648ab8e421c8c38587090e061b2487d921108b242dc0ca88ab2939461e3858a92a1a3176ca3b4edd88ae1b7c27186c921a1353e77a8d4f05463b728b7c7210e121c1c38287030d964e341e082e506920d2c82e93170a8e13a437693d30d11454619f83b2a28f0cfc7e5513f8b02186a899c6cb071644ca13fc69904fd44f626e86f2a25b028414f512b84ca0d3a888c6070b2243de87b8fcaa21709a49eb43e98d960fa2882c42309a90fa61c583e8a1eb41ac2e08f9aa1db0e7482550b789c642da868c4bf246a176424750bf8d121bca84bc44d2405419627883e10b7e148a82ec6cb262e1bc22e9c5d3091d414e26490418b9a185a819c37b1f71409622886d9206540262e6818c9f7317147d090370ebd2e1627893be91570cfc8a588ab065d07660ec87230e422e145de81d90e461c84381904b074629826a3c6e324391d961348ad883b30764390870b0eca3ee4549872103b21d946a38a769f970e341e04fb98e4207643b28d4718b229dc7cac39f286d351e0ec87210dc23fe47a78d468ecb2e6c87785f3147d076639081d917361d940ec87210e162a4c53b47658e4207643b2943718b11d960ec872118b20e7c53b41d98e421c0c0ec86dd1e9e1d946a3c39d0742351a0ecc72117321b743818f9517261d8c84985db0bd62df40ec8b8c9f2b1c0c8fb4f8d8746412a7a4c37f06d91b462ec80b70da211627a3c6dd23ed3c6e38487030bca43b48fb4f19873a0dfc1b34d47945e02c450e47e9867e1fa23b3c3a90be61d9a62ccb4701622daa13fc27f0901314e7e891fd22a5301621c841a97a30e3c7e54b8b8d9640225b6d30f23552d4e8a891a6964b04942a04b2389c61242583c445258526064c08a3095bb13fc2e485b293032db436e8f4f16a525f62f39096915f) (ReplayFast.packedGroup 6 0xc8e35d8fb8815f4cc419184d924e21c64383897f015e0bec1c88127034a068454d8b8902fe536c5eb4a8184b208da057c32312fe4cc426c927117b22a0438b86b10e321a7c316862b05320684057819b22cd2f661918b030c4e2e6c4bf8629173a4cc426c837524e21ac434f862d0c562f6414c80b70712069c0578b7916aa05fc01782bd172e04f478c8b9121ee23125ecc32312fe4cc426c8a8187262a0452144d98e32189c38382f7260a2e6a0bec17d06e10c8e99892c307821364610837524e21a9c313869f07060efc1ca839f250a1bc47f7832326ae2dac56081fd182e30541518bd909ba42929abc6c30c3a189c34f82bd04ce47ac7f988110b7a40ec48189bd15b205fc5e38fc122162ed286dc399077d15d635387170c4e1a7c31587071f8253943788575088a182c86d4c21a6ae0f025ebcc4518420a045eb535d8496093c60b5357877e0e341cf8a0c89b30f0426c838f071a2a0a26cc3c1070613641ca83be89b30f041c784d8a6671a9c34f86f089b30f041ba927125861abc30e86270d3e18a4557890b15622a4435d8a7d0dae44ec1348811206640ec44785bd0c6a05fc1eb846d155a2a7c228848f09b22a8a998c6a70d3e4a1412e91e4a6570e2c1e05321849e038415b53058d621a7c14b8b03183a2a6a973c6290c5615a420d52c38cea4a16353869f0dd930761be8c1ca4f319dc5df51e38e321ecc35886270d3e18b4383838d05ee478c5d88837015e0a6a939c035049640420bfc62d0c5605fa8c1c1c325093fbe7f79182a4cf0af41bc82dea43b2f8c28d8c3a9fdf0964448417f82fe3fba908cbb9175e17745dd478798162f5460080db02aa1e1a8fcc10324e547de16c82db1d6d479637891d5888a3f6a8e3c6a50d5a1bb28dcc0db059b05540e942779fbe0b3413b4b6f889a11445b750d58c421b5486a4ffd88863ff28d5ce4d1cce0a046614233805a08cc20c4fd38d3a4c825d1c17926b90b360bc82cc866717b4a0e42cd874a04fc0368013235646e213bc3a51fa61cfc1648333027e4a340bc8ba306e60b3413b91b9819607228afd15f0ebd23764b086dd12aa3d3c46e512b8dc21cd49e950b18db64cc2844c6c32255420621c923b0ad200ac20b460184ae08d208cc119001e080a166c13f0c020e949ae82cd04ee4204844948e92d742c405e496992d225ac04051ab8c0207328c3c3090451446e07d911aa2df013c973513fa90a0eda7a4c2c31e9144ce0db927ea22340c459950f789ea4e9237ec8630dfa413a862c32b036e0cba835c5e526a9414e05093e687730e5c15f9061061a0dd41dc4437886e106a819c2bd1fe52cce3978b32a04b1c3c2d78762a01708cc9984f5b89e2407a37fc38d1eb51bde37e86f70dfe202a804c39529893f6e31486270d113f5e36085c327953ea6463903b12053c6635e8de78b861d7a1e7c6730cda0f3c9a24d47857a44ec1bc94ae978b097c1a84bb184ba085a166c2cd04ea0dca5a7c2811bcd2cce36a8fa8946313d480f497d8dba4cca478c39b1ff522ae047802e8fd31d5c9d747b3824600f401d82fa8ecf05e486347438246478c08f917f1eb9028e0518b348e4728540588a268ce323c4515464b83b22cca22cc2c10fd10c0e33f86710c9619b2176c6cf24f10766058898082470bb4091942905da0c0c0ec86bb02461c0c84987430e46116430f89e7146e226c9ef902514450c0e3a181230e0650a43b342ed86061d0c22c81230e061d9c1768f470f9d1d9e7a38a3c860711643b380b102461c0c84987430e4613bc395858303b2187c3d993df08a2177443290c510a621e480f84011fb60c0c3a9867521d628c48768a408f671d0c51b82ed144d1d9e09187030e861d9c8768a108ecf048c38187431e8e286c09187030e863eac2ed81d90d76424c39184590c3e1ecc4f18a15204a41aa3a1c1230e060822391c7430e461164091870311563c64381812308b21c8c3a188ab0ece28ea455c8731f1a22ac478c0b1143122ae7c68a2a90e72d3c0588b2c8f9f28b40588a1a8e47048c39183ab0742481c51d4743a40e048a391d46902450f7e1ef86790c691c8636e8fd68ba72d745ca8b6089cf19dc454445988b2048c3918703041228e222cc1230e461c0c7c6909314a6048c3818f471f1a1c8c52f81232852481c3818f8d03b21aec22c861f0e46114451489ed14ba285c13486d90e5613d415f920288b3048c9fe87230e0643b451c42ed9e32048e391812305da2e9422c89a9134a139c5c444598e46048c1768ba51352269439087090ba62e241c691f90bb241e422c84e3216e185c05a937121ee16443e786068ba71c8c09182ed0d922e92176c72302462e24176870b15262992179c6f517710bb6391812316c61c8c091870903b22e241c6916f154a0bb4133837b17120e3435d83bd07820e5419f8ff3057e2d02176c5c317762a6453241e396c60dec552412383b2048c1f085c503c63e8443e884f223e20e42e982f30d761d0c5d8887305da2eca439c5e11f5e1124829847a8e87076409183e10b8a078c7d0887d109e447c2e9870909ba06343a1949117811d0e2789043215a176c2c0861082471d0c0918a428e8722ac3a188729157048c52848738ba6048c390872328ee41e436490b720da11649b880b510e626e48884873871a45bc2e981230e121f3e8d588aa8e87)) (q (ReplayFast.packedGroup 6 0x3e158810d189e055c0078bf501e208e45ea8291022a30a40984291821a313c313862d05a60b6c16c8c1f18c20a4410d4239801e2fd40788043056231cc0868c4f02ae00cc313862d01be04c408a82d305b6307c925821b1876320c13d8fd4826303c40218c73021a313c0ab80330c5218ac3d187a90f5e3f8c20f8c83084631c420d854902620c0418482391855003e1588c73021a313c0ab803300961ac442187a917b618745ef80410f0240343e682b3183e0b6c9458115180203bc00781ff0e6e2f549768287182e30cc63047378c5a18ac01c88aa85670ac46398bdb00661ac40868c4f02ae18745ef80410f02403442187a90096043c38c862d0c561c1c01e82b305a60be408a80ef01e600bc600808f17aa316c97642b3821a30ec0208c4f02ae00cc313862d05fe086c615827b056518761588c7317b6210c3d486b10096043462781570066189c3168c3b1122307c01e91f9180203cc08a82d305b20bfc925821b18c230ac63d827b05221cdc5ea900d0c39224642187a918760ac46398bdb0d62012c0868c4f02ae00cc16d928b022a3004003800f23f21e0401c87cd17aa0a040ff4843856230a41588c730d620434627815700663f8c0228c2b108601fc448484380660ac463986b1021a313c0ab8fe3008e31c441686290c56425420c46b1883e10bc21186b118e9187604380dd01490ac660582b101c230ea1efc24f18750ac60868c4f02ae07740868c4f02ae00cc30e86270c521ef43df87c10f4a1fc407a8c1f1876093c15882d3022a001c3a6878518f6107c74342b1821a313c61d824f02ae00cc31386290c5a18ac925821b05fe086463d827b185601fc8de82b118e20a8c20c84b717bd03d63df88070f7a1f343d281570066092c16d931b022a0cf4003800f01ee03d4396878503fe080c3e486bf10ea0f7a3c3c6bd23f504363c3810c8fdf021405247878d4e1a7c61086ec821b043c01987170e3218b43158c73182a30bc6158045185230ec1218c0b02aa3cc463787ef05462f7c02488430f0e00e4073808d005e04340634787908630bc6158c3b0486011460a803317aa3b1c3c34843987630bc6158033008a30a41218c0b02aa31cc60a8f3118de1fbc1518bdf0f0a210c0dd909521811fbe60a87850fde0ad2798c243008a1e143f782a117c53b1e313862d04f60a048bf8c1e8b6703cc2d94c5b982e30ce0cf8c76982b107c60a4c2f84ae2242614cbdb18e530563138629182930760698364982b4aa46414be381ca0ad25edc0e318152cd62a486290c5615342aa8c75180a31c239bc045048e1e02358d2e718e118d6078908e8b67055408a4575810a18a4315929b257631cc24d84a9260231c226cc04b1d8d0dce06a80e117b50dae12c91d483172fc407d8be2815f18b459a86270c6a086c2d98575015e18a411e818b182a0dac1ab8397185e1cda0c5c62d166a189c31a821b0b6615d426c8305183230cc31480af243a316c2d98575072a1ac438c935704460dcc4e1818a86d70dac314862d015e08f459a86270c6a086c60e85b30aea30541c187371e6207f4548436b8c5218b4057823d0c6a2cd42d98575072a1ac438c836b17ae4cc461446358aea2cd460e85b3015e136496186290c5a08f431a924b0d621a7c85a4f31a00e2daa62dc5750b66316c7988a32a16b0e3c14b4c5b983a15d41ca86b10e3242d2619cc2f156d307656685b30aea0e543588719072e290c5aa898312fe30ca59ac5b30aea0e5426c86b10e321ecc59a8c1d072e290c5aa89831867062c1b94c1d959a2cd62ba839509b20efa31acc5b060a30ca2d9c575072a02bc26c83bf166915d605786270c6a2d1c26c86a70d621c6434f87070aea1bb437891d504ba0a5c17b8a8d183a2b9a2bac375015e189c31a8b470c522d2433b86a70e2e1a7c3158707250a1bc422285b30d76138c7e08b3907ea2cf47dc8b410aea14fc2e48b430fc22d122d9c6a70d3e1bc41ba80af0c4e18d45a38629169219dc35787170d76138c7e091c90c1a2ce459e85b31f722d145a087e10b162d0a612c03b0c5a18ac04a80fd005d18d661291e3071e18d2434c2671fe518d68f1863514fa189c56c8c250d4e1a7c1c1838d15822adc4348feea3c718d4566410d83820432617cad903fa29f211cc6290c5a096411c4c258c6a2b3426c83c08c6b02bc05184d90c6a22561c183c08c6b18d405786290c5a08f426c9331184a25843a683391866478c579463589b20f0431480af185e02c48f2862704462f2c96182bf06ea5314408880f1fee40ec3fb88cb0c6a2ac47f7838d162918d61ba86290c4e2f2c38b870707162c5435d875f06720b8431a85bd112930be96186290c5a02bc11e84d9186630943a78339185e111c7ed806904ba18a431680af047a0d5c26c92c318660afc9af8375298a2044443865d23c62c529afc4d90d621c6434f870718520a5c17b8bd6a6af0e5c998c98104462b02982c5ed223522ce14088b289b31364942521d92a2271411189268317061c0c5883698874874621417d8d621c640be47378e6e2bca938cae706f22c9a8f2cbbf04462d028b3cb55072e2cd2345ca910d162a9287bcb39174a02c45ad50298fce0a2a7f7c903289247aa610c25f23a9305e5ea847718e52f662c18b8897af40a41be837b15e502be94280af09b3097c353869f23c9) (ReplayFast.packedGroup 6 0x191c15e8945129a1c0c2e084f10e52412c1ca880a8bab23542ea94290dba3d3c46b48ef9e3630a22eac8d511ea0c1c009837512be0e3c48588f9134a17544db85d1188623ba2eac2690d7617544c685c31e3211b461e903291f330fc5ef898c91eb2494a14891291ab0c1c317801306ea00ec01c8017007a00fc038807306020aec11a88d5124a245436e86bb01620ce448d88f50f1623cc3659293208e0a6434482631ff243bc1ca860d182e3fca47ac9250cea19dc9d0892291ab0c1c00983750602005c00c807306721cb446a895f17ce1aec13490750b6240cca5889c30b7a242c36d8bfd17aa4a4c91584dd082d235619c8071002e0c0411a82bb0d76235447a81fd0f1619d433b9341274241844c048f58d761cb419c8071002e0c0411a82bb0c5e00ec01f907311f23fd463b9061016240cc483880f18f216f49d08879219e150246ac6dd0c5e005c00c807100e61b2c94990470d121cd491590ef096622969038416860f004c183838f11e90c1e038806f127250a41a88929002e08d4488801306ea0054361826511aa2294495839d1ff24c1c49a814504460c1c49986c70c8d0c1e03880730c5e19dc3448df31db60c1c77048a58e5a244401d803f20c20afc1cb80b1101e3fcc4988c6f0b7a187c1ddc8a50a89004e03780710776004c49c43bb80e201bc4d88013a8520d4436e803b007200540098f4f18b60eec0d4839d032526c601c803d053e242c63d89b1059232024d8c039007a0a7c485837d12be0af4641892504ca26944d890b9117e3d8c1af816d20d126c62e08c5b136d15f649282650d8601bc036807100e642e47f988c5072a4f8c958857d1361320e15e892504ca0df43618039007a00fc60a89bd03fa3acc66385d5131a11b423c875f1fe630f646382a71879320654988ee98f70df4492806f00da005c01e807100e608d44a7835106723aa476981fd04463ffc62a89c291ab1c0c49c8f8d11a931e64cd946311fd31de134826711e531d61118b3298e743bc2f5841698e30e3c9c6469b88ee3bf2237c1231eb911b61be86c10c3e07f42388f5308da444c46387e508de223a236c46d08f240a434d447186fa1b0443a887f104a1dfc3f388c5051611c4889446f88de0a2a637c931182a24ca630c383228531563638c5498b700ec01c85cd0365315601e803f298d313e1c5829e98970aec6054c458b821b047cd8fd0988705ec9ee4c3f87c2171461d4c3d8fca420a61dd113206e3d4a619c3830779133e02184ce985f266c4a580b112b930b6363864898571d3c3a68f42979f0b045e74c29807600fc81f4c25807600e41ba85d70365307e19c82bb05bd305e2de85408bab17548364c15807a00fc38f86c70c99302e30f901e8b4b1b042d24b35966a534a600ce4305ba39aa5fec03b007e2fe6381870f0a892fde83e8e8e97eb10047ce4bf18d761b0c4824be7929e2694058895e90d31b0c4344365810a034c26c836497bf17648364bdb92060ddc82c4bd5807600fc2c58540979f0cfc3d94b3582460b049f04435886a530a421c1ab035a0a5405c452b9f3214ac29c871c906f1ce484947318e6251f225cd3a312050f7e35e9222826312cc09843738a3649820c5d2e1113104c6314862b260104b69e8812c811b0384421837301c630fc068818b009200e4046883701de04c462584b9019504c602c87bb0f5e49442a48555026230f20c5c0490072023441b818b17e204345fe8b3525461e941ef4b35809200e404688370316043c00783d70a3a310c3078c44960b03cc29d48ab88463f8a448c25f1fd1211e1298c549087038406d8bce8fdb011c0228c2c85630ac463f47a1a03a49d23cccc8917f232023cbc0f910b1003e0078795a666189c315843d23291cde12f8f7e8d630a8c3f64575829a4582267c14d1609107e3ee879e856332142a78bf68473133c3cb883e821b012c0818736801f302c20f8c79047230041588bdf001e2f9c06a8197032a31845ea810d010a15d426cc7990149107e0078be7047230040ca841e84730ac45ef823909b218349238c0b18e631c406a8423252e12843d0884709a5136638686a70521107e5ea82b117be08e420f8c770c1a491c6398c1718e212848c242b1883e31dc0078be70092309460084d905622fd4605814f0d622f5460b92548d6313643588c790092003c5f38c250d3e107c357848f0e2e16e463b803b0c5a18ac046802f024218742f8925e8d6313646398bdb05622fd459a8049001e2f9c6128c01258a302a158c4d918e601240078be70472107c63b803b01f60ac441b8c79010602345ea8c1701be029c3ca8847255a31c421c92e689b308e424bc70d0d4e10de30682918ec602ba11cc00f17ce08e40d08c61083e1d7463b42398522302c0078be700762f5406d823917ea03ec26c8291083e1c1c38b853f18162f5406d823917ea1abc34f84970b7231dc358861484730a446008437181631d411c92c48d63070c30e429198ea302c0ae800f17ce0a440cb819517be31845ea80d5021a021492b461d8c3a17142e18a5e8c3b292c2e08a46886f107c30d42398a92153c11c441f801e2f9c0cc81a5034630046308c0b17aa0434932900d07bf1ef402c42b38e1a1c5c025804f0af50ac607d918285230124612423998e204c6314862b086d04361428c3a801f003c08683df189d))) (q (q (ReplayFast.packedGroup 6 0x1a3c13f474380521d0a3bac0450ee921ee35f887a8777011c1dd43cf8d560f3a09dc6bd027524661bb9252822b053408a450781aa49d2207c507081d245e0919408922b048c87c4913824647ba17bc12305ed0bf609182fc85f3048c17c472582461c92488c123234514e638287070e121c0c29c92a692170e048a2477583be1dd2483c7031f6d2416363933691ff1d5c9a648fb8246483a47cc3c9235d23de1279276822b03c408a48f591de23ce334908c91df048c94348ab81c622aa474c4750b61237e0a680f10aaa003492e469794460dec4e745a38d321a5c2788f5b0b45130e34e86a30985236e6618e8b08ea3a0a46bc44107e21a2246acfd123fa3e82468c31f0e390bee09182fa919715943fd48a582ba075244bc68320cd1e860098b068f3b155496240a9850202a400582008777109c1dd440381aa1e8207ac15701b603d47c5400d8f3a20ac05e800d080522160ab82db06791ece1e2842107cd0b9638e82e5234618fc95486db20151d7612d82ef223a473a32dc429006e038c0ad87808b5b14dc0b385ac8c9f196c323c885095517f68e991c109220a64320931c8bab056c0ee45b181b64ad22bec42908623ce22b8c2a505463b7a238cd431a760a846a942a7977a07f435f861f057a099c1bb857112062f6c43d878b1fde21d443f8157049e3d8c3f3835f05120a2c8ce87a90fe21e4c95a8471054e0ad22b8cbbd24f21b6c33a81fd0ae20ddc13381fd0d7e1fe43fb903b0fca23147a9828b222611e48268ba48ae31d34933451585760ce489a4417836e4bda1ddc03522b501ce09182c705f901c60a9812e80df348c72a82a31cb501b67388d23094239ba01fc013009640d201ec0d90942030201cc5c11f364da200ac6810dd5004e03780130246005415c838d27c10056009806f179e01b435d861f00e6005401c894f122609a401e875f1fe623141ca88d70bfa412c44b89490e4e28c44a3403d802601bc5e7803900e60dec01f88f680730054039801300de2f3c03686bb082e00e4492907517ce09a46128ff280730054039806f00da1aec01c837b04ce3fcc1cb88d100771b747a74039802a01cc037806d0d76004c01c803d00761d7c45f8f6320c2313c479403b80e602c41ba803b007e175c47f403f98e201ba00ac75d002900ee01d8039036500562de801300de2f3c03686bb024600fc4a78015129a19dc83689431f72170c4a28c29129100fe2de8073002601bc5e7806d0c3e105c091803b007e1cb405883bb20c201c44078015203e41c45f343bb8b7a004c091891b20da30a448c85c3123d01c603980b10e5a01c419a806d0c3e004c091803b007e0e5c8308ff5101e0eec4cf407380de105c4af86dd1e9e236a038c01300de00f401d905a80df105c009891712a601bc3d982b90e220b040398397128101be4bf807100de0d4c39c820911bd01ce0098b3506ea105c4a9891704d225fc03686bb1fe616f47a3906d12de170c4b1406d882e01b401f801312ba00f42b8406d802600e401e803f00da440c627897280db15f4009803d007e14548d98973120a2f3c1bd894b20c20afc1cb8811101e221c3ff801312e62f3c4a5807100de01b40398fff28be00544dd45158a2a1b1c482451586f614542d886c712e516c60098bcf0b61005690080148b6315f413484170026048c363894b0d9230bc15f8397130e3fcc61485c3136915f6009803d007e24842b8c6c723651456009803d007e1ae48d98bf0882f004c091905e874f34841558e52865b0de49be430789523c0a11bc6752741006637285ef0ed1005e16d8e40802b005c00c8073255631cc9064013802624b4009897f00e2004c037835500da005400b803d007e01cc48b83070cea0cb44b98c150d8e31543268969046e25e4381870b074e105c4a043a78e5200ec01f82bb067251f41118ed50a2a365a196c30700e201cc3178689065a254c39a86dd002e006403990ef113617bc452922a865b1cd435d891706f209a4a07913b20663fdc2de88cb21de41b42f289631e3225ba183c5d512e61aec46a830712a6191ca0786cb289e23ea183c5d512e6235436e806f002a005c038857d12f241143358307046a0e9c91282c90ae20cb22bec917002e01c432782370b6215f246ac917002e01c439a8739046e25e42bec941067215f2323c9170dba1d5446a87350e7225e44a083970c8d235636e8755003201cca07864712f243bc33585ef1149191e48b913b04d217544b9803b007a1b5c33b8bef0d76187c408888f0892471c35b45d5807a00fc61645b18e720e9c81e4417865e0cac90391de860f1cd436e8017003201c403990450cd608d47a29243082d004e0098383060d15f61118eda860f0c1c0098375002e01c42ea85b1285226f44af8c150d8e315432382bd134a08dc4e1870b11aa26dc2e0857d071e242a46ad429060223d436b862104d20dd401f8fc108b626544c686c10c9317147da45b18baa0c1c00983750b6201bc036807100e619247ff88ef185d192660a86c70c8e3c6c5f345b191aa0aec037806d00e201cc19c872d11f2192460a892112ba0e5c2d889bb1ffe1cd47c688e88c9300f401f899b12ae246c3638c550c920e5c4cf8675222923e6396803d007e14440588c2f122a256c3638c550c922604278867528f923564a5894f127e252460a86c718aa) (ReplayFast.packedGroup 6 0xa32315c5290c560fd25becb99171a2df42558b929af305540ad8db8980330046b98d7705ae35e2725c2db1e552b265648d7e802f35d400b8e5a9b5b0b6c3574acb9b5a3bbc16d8ea2959339c416d8e4a95872b0c5648f19159533560128e86997f335465f4ccd808e33326a9cd531ab605446bb4de9a34e4c6c6f44cd38852334a66ac0e119a932fe66a80e501ba32fa766c4c508d13b1e01980350062326a262c027271513062608439098924a638389289d5309e4743c0290325140e28184ff28553a0e0a7815b1c1539fe04580bc8c5718ac8314dcfa546469c6e74e6b81c6010c0a792e925c5371e6a98dc69a13010c6844dc7a32e133c0798dc6898b1b9426284c108be106a2bec0e303aa1efc3e08785115615f26f0c03701c637826dfc0431b7d341e0708d0686d30e0c1b481ac9a5334a46834d0f82aa343a72ac14f2032074a722c249049e390a694c0e51a5137ce6f98f0108423c226f9c42d084e3bea6f7d30f005d378621490109b7f011c0228dee9a1301140208d089b2f1f341014d678086359a65ad15d1969300660082d905b639126c9c0411a2136366fd84751bfd358e84d8d6320f5359e0208d049ac70b1417e4d5382ae05540a68dd89a8710a41f34d219a4236b269dc16904ae0d4a4e1c54513864c540404d219dde37fc41e8ecc99ab348406d80e319a9348665b80df1cc5104e2098d2101a632da689c14f1029343e0ad814f1ac5039e02480e70101341e8ba91711a810f5621e83d49927341c68983bb1a1d322608d83bb0f51104e06d80d519250f560758c88858f0b14163888108260f5260ac151182933260aa8cc89a53035c6944ced89164a72674c023028902ae14080aa999b01046874c9181ae037464844d989b24af2665c1551f22046a1e8c3d10a8933260ac814d1bc102f680e80bc994b053c0ae8d6699130bc49784c8381c2037465c47ab82060512357c1570f56046a249c69f0d5e124a192c32526592346295812311a1320609182e90e3931e663c8ef118f709247584c798496093c7524c77a37e1eca639c15b24e531c6886802e92930b244a44c6f857a0ddca2b878a80170a8c00548d18abe234246fc4a911bd316e25084d292bb132462d895d1e6d316e23b847319d12d4e5a980a498ab055c8cb4c4f8daa47c2625c3c91f05310e27a90c31729118635a86ad0bca1182009c04900250c66211831883d307a410a411982ae0b6c08c4c3d8c824c2c94e4c2f808649da42ec15d10b930b632089010e3a13f41fb4c2981d201240b487a0984b312c4ed49bba13609644dd4bc3901a2f0a60bce7f08f232fa60ac15702b6356a605c2bd057e2b9a5fec64123e92fc6026825901011b3615d87308c9b0b4436683f30c992fbe90f884897cf056c47b41eb83d6086a578c2bd15e1137e1338f9e89b7137c26d8080854f2c3455282a716c52f7e01b8035006233225edc397144119360f5864c979f14c4a0242d1805600b41684b198196072a575cb1905762baa578caf105762c82557cb2705762bca232c46508ce00ba54bc2c5042d276e4ed8aae83bf077c12082012316469a4edc9db152e2f3c7e44bd5849e40424edc5f313b52f3e1d189da8f2b1c743ca853e859f3cf410b4187859e061c1b64b7584ba097c17d44c389861bc259ac42b07cd2c1e1cb832c94630af460549c3a94e150a4e0c9c11706170c5b849c18b8217145ba43f788820f341fb4101a57e16e40808128937b096c14f49bb8b760bdc1628234936f0fcc1fa871f0a851a4e24583f28d231a4c348945082eb03e40ba45bb85820bda096c03302aa03843b9400b848616ec3cd80bb0012002c096481b894a030240ac0d3203a307222cc9b50bb6166424d936514f211641cf8b9c88b32e7440d8bbf0b8209dc4c0813f08a2116458a81cd057a0de40b68039272a1a3c40a49b58bb64ce21c2c4e124990a7604880b8846308c4341942084270e149a48271058644c43678213032a0a724d8d1e70ea5141e3338f6a844b141c20f8224934b0c2494149a1806200d401b80331b26326c2468d8c933f00c401a8ccb199a153c652499b89d6186a4cac8c50ebd258e35d89631ef926361d489878dba17cc3b44969806e25a4799418d8dca063481293c092ff138c85d4979872a44ea07fc0ff26dd25de15d911692e7137481c496f857a21ea4b4c031006e00cc67681a11b7d258e81b896291d725dc4e086dd1e9e23aa4b1c035006e18e24afc2a50a0d20f6184916289571cbc20086d50bba114427a883d0955257679f847519e1004e0098ffc82fb004c0be417f802605fa4adc01320d5255e009916e92a7004c874494f80264f1a1f4c01307d125360098fb0831f004c0c7494b80264d4a4a4c013211506260098188928f004c9e4494580264d52209c0130825250e00989a09283004c9a145478026151a139c01304e522060098880927f004c87248c18026230249cc0132109118e0098462926b004c7e1493380263dca498c0131ee924b60098f6c805f004c01740818026020234dc92d0d363c2c23a8efe8d3711e434d492d99b233542398cd29257090c1278ed692531c5ca4f800e924b1c5c38787150e125182107c07f09164a5410783fa86071b6c18149238bd24cea455c047115502a612480a8865b0af4196492181b64cfa48fc3792065246e35e930284ff)) (q (ReplayFast.packedGroup 6 0x37467cf90a6989700cc0188c9c987b13f42bd4bc58492093c1218e908f2b05945e24295987a1e52147c28f052a1ada1b6c36d18962a5a68dcdd11a3638d40058e288d9f010c36745678842109479d455d8ace157281acd2b1cae378c739800b1ccd356e01980351ae5332609f839f03a11e56664879502a6356a69fc28104012cf659e8b5e894b129424f8d3e920324041b8503384ba085265accb5193140a619c8b16a04b011c0208d4896530ce4594502389fe150a80cc1fd0d7e0a2a5fac72f17e9401e13393ac9173160c29288b90ea5400e39588a921a61d4a58ecb1d1fdd3ede5bf840117392e0627a84f1170131be6588e2f08ea38ca5b0c6210dae2b42597c02d08351c0657e8339165d14563808514919b1b0c466473189c6125636484948df7099437d873090e721cc5c04b5d965e02c45c14b1d872a31ba55fc0b11689174e5b08b5d157e2c747db85d298871cbc20085dd0b06310a645cc8b240517563dd85d49fff0b0417d4ffd83a21eac0e74ff596e202c4594440d8d0210327f4d347130112b615584ac9fab0f5c88f4fc3974a02c459c4b3d975e02c459e4fb9912e02027dbc22322213ed630f8f029f4f0e8c7e44f498e3e191279fc4f50e561774200904f1886219c443874b11513ace2288fa71729193e200864e917b112c45e47078e1a1c1a6c0c4ef236d103620693e4998f3cfc3784c5587363d22547c733057e407a06bccc708ea3aca005c0d70015230e35186ab0dd50f4660288c307a1180630083c08f2b30f46648d808e33093c06b8c548e2f39cc6c182db1c99042e0858a8e8e0f1c1c38c87170f293aa61e4929c8137026c7544fb1939e0df44fe4f9f8d0e1a14040492b8492093c495922f1d5d3e7621e90f09f37150421e91089f2311045f84f8d85820be279ac42508663cd27a0c42d08423d0264ac08b010e3252102c20503e13e2e4fe83791445136604284d89f0706b476d8f389c3309c4a1c43b7873e3d741db421984320f0269cc2a5054234e24dec15d029e386214dc70f0a7d0866365829f053626f413782189eeb45ec0e44f73824647b205ec0d501793db60588b428ce319c452e4f6b81d6350277cc6c31df1024635b8091045d3d7e05980ec9ebb0d1c1a28080939327244fd837d139927261bc837b13913a366f18e890a9e3a3273fc0d51cfd3d16075829c9e8728cc51080b114c9278e4f689e301622792713d32101c2400a68cc73b09e5345668c82a1054a345268ccd190546389a79fc6db1bdd3ce61cd81cc9bdf3ccc85f4c7b849e31ea21ac43524163e5a66accd5098a040c6f7466b8db61a0c3354f37884610a479b4cd999b2399c06e8cc299b3038406d8cd89e67111c22186f29e632cac19c8af69e570e7c1a283be89331b2424c4f2789e2408a790ca6f140e30fc4ec4f1ba98a0d6c13389c69e331a8c35586f09e130e143519076893312643784f039efa1aec88588c69e0328a45018a4713da1b041964efd988a29145268efb8d7643d277cc6bb13b5062e211818a8b63329c6c685b09d83459c5664dc19e4e370416d8ec09bab34141518dd49dd3226409780f91ad536366c68ca69dcb209c2034ecf9ef60e4417f4ec5a4aa3722752c3b5249d36563dd87bd0f5e40348c9812e981703e492840ab81ba02aa557cc0b155d2bc61698af0870b1b7c1c2481b81b2206a442c24b1109329612091888e870e1c3a14c3d82aa32925c2c25d18791a4e21e869288bf0904992440f88be103a377c6bd170904ae28c812a8d9f054c37745fd8d9e17f2327c6d50c9d32866ca828119413a6e3d78898969f2d3c6554d55808e01046aa4e8f91563852743cef105b63a92722c0e101c63c2a638c04718e1390612e81f09a7b43c4965857e9a5f10fc97a4cf98e06506a0bac08b02e9237e21388de99c733e469e82db1a5d305e7228e410496396a46dcc1711b532ee671847708f23c8260bccbb182d0c960e783250395355e0768d569d0b056c0a78e0c9ca705546dd446588ca4afa10ec2f50439392e7478e8508f23312456c5d70c2d1b9637290b318091b967af870d0dca1d5425f86a31159382e39c83ac89bf274451284df14250c6624f8318992306ec86044139922104a6f4c44d00711e9e25487a69aaf49240404cbb88ee11cc65d4b9385d209748d242d785ae2e4a694d1a71bd2382a547c5af26c129ee53d8a8f065a29fa690d34f0a1d341e00b8dd71cb6394c41e8d7485af3a6c6d182d71b1532460708c9095f3341c69441519e16054406b8d5682a3054478547759bae387465b8e411ca603e4043877492533b147258dc48ae30974873453395963482238c57108e23b3c77c4493925214cc293853109261c72494c9291d0d2ba65748af901622b7a0a8ce171e563b946ab800b82a2002a770c1b72295350604780b898e3010c70a41ef8ce648340f78892860f0c1c6a042f585ea0be254bd22d030e31c217aca9705e93b3e1558ece9dbf220417c464b8c962e1a76dc0fb28253a6e5c982dd05b23a6a005c309001533360218ccc9dab01fc76a4ed7858a0bea76ac07b0b2d3b4e0b187aa8ae315c42384d1f85420a9468f45cf89fe4d442e794b89aa71a74a1d4d0f9a1e354a74ec43908393a1e8dd84909ce3099c92d4b998c3e18845e542f1a55e0bc40c94b939d3a3ba416d8da485270df4542428d8526) (ReplayFast.packedGroup 6 0x1e1c5938695071a1d9455d8a8d04d20dec5028fb5118e2d1c9d88fb316911a5659390f70d8225cc59e84f1155e2b9c938912121ea1f8446388c50bb62d0c40691370c322d2426484eb09d22aec48d832d168e0e5436386951f711e1e05885d90bae235487b8b990b7a2aec3c3838d0eca2f2c548476587d21e6435686db0c3247a42ed8764979716f42ec85d71732235455d8787071a0b4c4b98b3d0db202c487b86c1089a09945e58c0316ce17b430c870d0781300e2ee85831d663c9c6068f9318052f2e55d8265071a048c36c90f70b7a05b40cc938321aa358c30f81d927da2daa3c3c97311aa2cf436c80b121ee1b0422684f1155e2bcc19c878713024dec891820b072a2314132943d0d1644823c3c6db179651c47d986750f0e2daa5e5caf3152230fc7d98b6a973317342eb8a7317763f4c05188d587063f9a447c88f16b62e7c5678bab0dee3c0a447c6c12242231c406930907c22dac56c8bb50dee442a3b2cb990d9611343608fd111aa219c33a86eb0d5a1b4c9bc888f0eca2daa555caab16a92bfe5a08ad3222e2efa55acaf7156a0fe457f48d59fa223544338bcb15b251ec5a34e198cea33561ba82c6953b1b0c3608a9c991b09942364b5d8522067424b4b5196ba2d4255ccabd01622ae2105c62104152afe5b48abf177532062eb85db0bda3e545b18b0d19022ee2621c1791e720e0c1cd8f6118aa4fda5f6cc4521ea2e7a5accb4115a62c1c5864b3394822fb451b8a3b166640c49ef4b5796b22d5c6218980990b02c44fc45d38ba62602640c3790de927b61c78d528a1328a450b8f01072e27b2231c6e321e6485c20a900b0a12118a63fc72d22911e1e22683e111aa30843c34c7d86fa311261bcc1114f130c67fa8b4a985f1af436289da985b4ed43a94c218bb6533a570c0b115c130662f786189823188436b87c695772b4c56080b11575303e04a9310980f28f451b8a3b0fc228d25f6ca411422088c4f3412b901a04aa5f5c72f0c9d1e66386932a8af3141426e84e90e7e48642bc841902721e623abc0e9215d003e007875697c3003c8e8455d801e1572147c00f051d2e860078c8096db003c7a24b2b801e3dca048c00f012126b60078cd4933b003c95c4999801e476a468c00f11a126260078c2c853b003c14e40ff801e03fa172c00f05c9261600791a08a57003c29547e9801e1fa24bbc00f16d9250e007930e8a5f003c2974915801e2452188c00f0621244e00792a69203003c9194105801e041247dc00f11f523d60078912908f003c7c047ed801e3dda35bc00f0d6d1c76007871c8f3308c42a347138d861b0454f470d86920d2c2a3470787323d741df46e1867225da353cb4d16550f161e2840683df1cd437081ee8c4f189c4f5469f87da085a32cc00f077a0f0418883b28c9b294453986f514d918b60078f87257118ae00786cb1eee0f3c714802d004a11a2314c26904ca2732313c9f513e23cfc4f744d986f20c8a167c2cf1471125e485838104e224041e04485977a2a941fc8ad2886f283419c8a2086d70cfc7c642cf8b0628ea163ca5114ca0c8c53b40af885202ba159c0d309b1024e0498484856310ac7a0429187023862146c43f0c55086e385864c82ff053c617417d8e360b1a098c2cf0435046621d88f4813b0274766410d84960462057c47501be4b2480784d4811b3b943b9400f801e4ccc24b8fdb009e012c148871305661c1c05784e3011a26143cc85c5003a006c31389430cee2672057c2b31fb6013c026804b052218a46468c3118fe0ac432c408d809e012c7ed871305221c1c15989850f3201343148989011a160c8b6400f8d4e003c999870d086d023631386291741003e38982910e0e185430d813102fe266c27184e9015e3d9c007861d0119003e14880af1ece186c0bf86150262003c38982910e0e3d9c30d84e30c39003e148817f17d6003c6428bed0a360a340be81ad036650ac08680ef05620faa046cbeb0522003c01b86270c52304463f8c85011a011c0ae9011047e1a247bf884719190a36353869f0dda2f845f58c2106d618b414687ed1332303c3a78c0685231a9c999870d0c160a424ccc00f006e0234808486986f621a24c2c00f0c4e26144cc83e113592fae63e800e92ab4c1476d492f92aa0de4497428d851a4d741248c188c5b189c316924b07222ec25f0cbeb17c125ee12e82f6851b4d7461b4091851a02424bac9750cee25ea7c2cf850b760ca439e941e8cb319644d74fdb80d601a47ed505b8dba411282ccccd133e3f8a82bd20b20892d360588b4c9daf1b74400422f845e3b5c13c4f71926a150a346ca110d1a288a3abc7571ee1413e4fe83391421411e3968a2080ff01f403f83508ffb09643fe50458de6472c3784c7d884210ac63e503f8de240f637986db0d1140e639f832ea06f4c4c15a4fd3957e2da2594c351073e0d5257acb2915e908ce1198a809e5b122c9654d599ab23cb214cd4e509c61b6c14c4f3b9bfe4b1c6fe42999dce0a62672c28119c93b9e35290569d7f1b7c7e986f09d77339c77b82811d753a4637886f30db65162729c2db1c911266254917285331bcc36584990a7a0a6270dc037006a3afa540c669150135666ac8f111c36002c7734485890a0f2a71ece3d02b6394a71ece7302ae360a5fbd1ab17ee276a714d0d7277208f268dcd1b1c79))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17342eb85d90982026426e84eb09d23d748a383c107060e3c97f8a73058a299204cc4c1228e07bc2e68a73013218640eb86db2526176c2ec813106cd02662eb860f0132067c36646278e4a1c7204cc5d70c1e18242e685d90b7a02640d286cc8133026475f92ff0d9a0dd4326409980f203340639269004e02640d48fbf06ea3014528920b0d821d7c46388c52076212c5328a7729aa5132260c12b0c96175c37285cd0c1243bc03c860f0c5613043138a388dcb028c325c12b0c96175c30783830d9b1bcc96783c08d2b4c341df464b8bae04ac304860f1daa3d0c87784828c571b9406644839e66416a237c9f717b628ca149c271071243240ce943883af04ac0eb829306cf175c53242938b9a175c2ec8fdf177632045d241d78256451c095860b03ae16f42ec85ed0bd207bc2ed8293058a50f41c7929313da1bcc1ca83c101660d1c7cf83670d821aec5d5436786ce0f4e4fb832d14190d9e3b28b5a83af176c09585cd0bb2075c7ca9139067e181c9958f1d14e60d9c241864c86cf2d6c5b590dd16cd075e2ec85cd0256182c2ed81d706ce181c36f929303de04c21b3c9731fbe0e7ca1e82c58e262f5c5f641d78bb2173409581d70527173453941ef9dce31820ebc973073e50f45e08fdf16d213bc54e872b15ae09a45d48b1117922ecc22582bd0c421b54901413193923114528412b83ae04ac0ec92070b9a175c2ec82930e6a43bc7fc82090c1604c41d689150e6a048c48286dd0c5611ba098cff921de182c2ed87350412175c2ec8123120a481c3aa85cd071a535c1ce81311a42224c0f782b9058a0ff430093a10cea3f2c19a83d306ce291c52e84f521422194395901f0a13187c53043d38ce21cac45c4131805204c447d429383ae04ac0ec92070b9a175c2de82930992182c7d58fc90e2210dc1e9864b0a122e0a325c3a9170621cc5c38f3f16f50f4e2e685d70bb216f41e98627966628f21e9c3a916a20f4c43985dd0d4d0f4e5a883d3072221cc5a883d309e22dbc6188f4b10ce2194406884b2612489c1f0858316f90f4e4398b6f18622ae47a58c4510ce0f4c4438b4d18ea192a149c12b0bae18642f98293147204ac30c829306ce17cc0ec92070bae14262de8a5314c63cfc52e43d38f0e0dec58b42938bb2175c2e6812b240e07640eb86190be60a4c51e85db0dba189c2848761122a0f4c2e985090ec2245436e880108dd189e9688c4525261a5a2e9c6cb0fd911be1c387430a1e00b43798ee71762431c0cc846e8a133b9c8974293825618642f985db03ae076490385cd0bae17642de94d70526174c8768ed70a11174e1c687610779142677c862725a219c4314844d1fa21dec60890dd14e90a4e095861903b2535c2f992070b9a17642de8a9d0c4e29c452b8a4b14ce286c4ec86d904ca31d431088bc83af075c09541d989ba30620ebc1d90bae075c2de85d90a12174c2eb8a3883af16f42ec85d703b214242e9920703ae43bc30c84dd1665075e90385d90bb6182c2f781d716663fe4905829283af17bc30585db0dba481c2e685d90b7a075c5998735241618ac77e8a3509e2113484f886710ca1b3439686948d9b2ad453f469586fa30920ebc3ad20961c9c7c581d7188a0afc57545d3a40e17cc104897321de3f24393839507521a542e98b37167e2cec37587e08ba71a542e982bf0d9a2e0440546cd97021b3234ac4f10d2a1bac391880b057a2b8457187e115c91c8e5ab8b1f1636177462246eb95d20de458b469589e21b3434a86eb2242231c443917913022bbc5598c7515d91bae5708b568d9b2ba415d8379157a40a49bd89808d2b13c415d880b16ae26048909123118914262eb85cd03b228f42f98fc907522d420ecc5d70dba17642de8f4f03b20d9c34a91290a111a5636e8f4f0bae481c2ec85db0c16535c5238a5d140627541be86f486cf175c2e686dd1e9e297a0ecc6dd1e9e481c2e685d70bb216f434a83670992182c26e912921de076433885dd0e45076627892d113c611343608fd1188a20cc3bd837513920284a1c82631822076450f43678dba3d3c903861929ae176c2f783670f32272477e43678dba1b1c90586eb0cea0d9c366478795162a1c79f8a888d9b284c4fc8c7d13950d9e36384f10c4e0d9c4ff86cd149d0d9e7e88c4510ce21941ba89c9110e212c1ce922d0cba0d9c9148fd514d51a5636e8f4f0b9a17642de86950c1644a43e746958dba3d3c903861929ae17bc34a87868f330e7461947879e42292a34ac6dd0d8e482c37586751436189c5338a0714e213bc3664293942616f42268fd1188a219c1d6903b101a2b7c1ba82930d9609c484e8b308257028c2eb812b14ca175c0958b410b7a23545b182bf0d2a2aec1cb8869154a0fa499587990db60cd4379867515fd1a562eb85d911aa2d8c5d286c10b7a2d62095c6951442176434a8a510bae2e6434a8f4302561e1c1098b5c8f0f2e642eb86951e8604ac21b86190bb63f443bd90430d8211344ef89f714ee09949058c36886f1c347e5412b870613c42de812b287a0a445ae83c11f660e540ce833521920ae44fb937b14f104ae09589df141a296c1be84dd202e3112095c72d13be1b0422684f113ee283421b86d904ca0aec1be911322be480c87a88c718ce176c0954765a0862daa34acb990bae17642de88d512e643dc59e844d0d82) (ReplayFast.packedGroup 6 0x13ca38838f266a1a241e0835123d24e3c2eb927b08c20bc2027c6dd1e9e50a490382af09c644ac02685cd0a16455c53f86ed11ba05b433a88ed11b24054469404da256238c47688e711a6233c47088e50daa188413286c50097170c7594049855e138c02485db009626a4033806500d201ac4c885c5009e4ac42f885e7132e01344dc404f8092019c032806900d613cc4d94049809626a40338065009201a40358983009e26cc9588ab519922ae2027c04b13520abc26e84e3132e26442e2804f13721774026d0431e7e26fc02689c4809f019c032806900d62acc958404b8bae0abc033806500d201ac02594951366138c4c1872b13221b0426e899708964ac4559936707a626e4493839f12c2170c27a85dd0db209a44a882bf1915012e02585d7055e019c032806900d6138c14d92b0809b013c02684c285371834264804f009a00842f885e70bda265c4dc89b309560a6a025c5810e961d142eb82af0992013c02680210c2a137427185db132e2644225804b137252ec4d9864f0537271433786db0cfe19cc922829a809716042eb89830c2a1d2c3a2806700ca01a4035804b09e717b4958404b855e138c4c885c30b321b0426e89970896176c2c084c9009e012c4d986070b0e1f84850864f09ea3a3455a886b138a20cc4b08ff70e0e0dec493895124b221da261c67f0cdd0abe26182af09e616a424d806700ca012c034806b06664ac22d4c4f3130613cca1e849b00ce0194025806900d6249c4d9890f25621cac36c82650d862b1455a941d28d626e44b085db02da114427a837b0b52219c9c4860289e74c1c7e4893d22562b5439086750efa176c27988ed11ce1b5420084f510aa160485b4ad58efa3f24983912b127a13cc47088ed11ce170c79f493d8be623923bec5e51f910abe157912b00d201ac82d44f380ce01ac2f986170c32175c2cb44a7a2162384472886721410abe261898309e61b6c356839500ce0194034806b0de619d43448ad5138a1884493806700d2254490e865d1106222c3be82af121e0e3c8f48fbc855f1b64027804d04ca422415784a7093a3b8a279c9270db2013c00f806900d64a4c48786c304ca4114379905729ca1c1c2798675137e2644388861f08da510c49e8875071a3e848c089a895ab0e7c95844c395aa012402786df09852b56034806b132e44ac82d4ac582f651aa55cc9610162254255ac39b02f251aa4d7d12b0bd626ba559c0490096532a54cca991e0d1c1e027804d21611b8e0d794810365136e39d86e31f7645049e982590b22136c78c84be88c745047dd82590e0e04e426d8462953335142508f0c8bef0afc83085f706b52a2e07580b895134e4c8814605a95a175c78e90a30c0a43bc0ec84dd1daa37ba440c12311021c72543cafb06722cb2372c6e505ed29fe2f290908a1b3e2c2e683750bce2a640bd8b77035a14349b7861494e3382c7e44a6b91de1c72533c83b1f1512b613484ac94c316545924105820a15ac3fd43f78d8237a2174c64105d22e8429783f6949f186c30b8847259d248e07d8145265a248a14dc7030535234663b81168cc3230c7df431f82ce49fc8a58f87063e234225dc66109764712263c4c7181529267d291ea93db0c244eac14f22ed265621d8a810cd22cba4bbc047006e1084808494982ba10cc80849238abe244a48dcb970bba2e42482c44517e123ee27e8f9a917b02548d444b38966438245dd32d117514e688d80fb26b60c7418a85391177157c38e48b9853a1b1c997489384be24b241dcb03107617cca068fc907522ba241dcb030be622bc57e85d721de3d9ca4a86171602160457d84c9095652b457b48378c1204aa400c4eb25251fb67e888651096314c16e906481af035c75a47878a3216223b2c4470102097c56a475b8162294a3a1c0b114c5041608290208e5f13742f786168e4704ac30a46138256184a38ac12312921baa383c04b20fd1c162e286c1057a0de47ad89948df711442e08f268dd70dfc8a144ad8e5e12b2372c1a505f5167e36a862108a21b0c1338e71200e480c45f859f140900ee01d8a488d2b1a5452443d387a6175c6214695974e00ee01d8b728cf705e462a465f8a8e1bc2256c4010c4213d422888a30cbe480c41d84ad1ec917fe310872f1b0222a222cc2230df5107e19f8f848837107c60e431186220d321e9cfdf070605e47c143a78e0a1c542a14367a80217fc20d42c795722b12162cd1f074d003606c84a10019075e0a980f1113214648cc4097812e16f42ec914703ae13ac2748f5d0e0e0efc1e08395071e0f4a0ebc097058e451c2e685d9098218640f785db03ae17a436d929314e60b141b342c7812e13042de860f0b16163c3798ee70cea17642e6914718c219ec34a89c914ca28cc5398a5b058e277c50682c5140a0af4278920b285a11621e9ca330e260f4a34ac38f252627b41e080b31eb919ee30784c10bb21bcc33d8fc0812f028c260812b0b22163c30786f31dce1a2c1c183c112464c3412f82c3218e020404b90d88d1745441d986948cf71b1c33a858b19aa248a315c37b0d151306260862b224e17342eb85d9106e1ce43aa80990b7a1b7445d8c07144628dc51c8a3d13ce28ec7c586970eb60de422882690db2048c36589771805193633d8b548c570264521413182c648e42cb8fbf088e230a04cc4c12852)) (q (ReplayFast.packedGroup 6 0x8aa0acc089057a187c0f281590f91079604488bf03ca07ae2e18379224107965d282bd06f241ba0acc0890166056439380b30c3e113435e877f0ca21af430f844d0efe1b4c0448863057a02cc33a85c306f244842d38963118e23140b7817120761fdc8a9863905c60b7c4d38bbf07b2055c08b866d0f46087c0f2876c82b30af42cc8ba50d764fac1bc875f118a1fdc116411381660224317861f03d60a9c2788159131e262c54f8b5b0d7e07f415e837704ce19e4126908305120a2c12881fb03e2029c089879105c624643ec87f90fea05bc81d8f630f9218e48f583db0ee21e2418582a103fd09361bb82bd03fa13c412641fb84ce0ddc15e81fd0d7e13c43c2879103f60a2c126c7e30fee28c4116c74905bd07fe32b822a83f7029c0f8c377010e11540f841598c5e07ac1538089187e18bc0f582a70b7e0f8435e844d01660224484890d17ae05620f5c1ff03f60e0c04481eb154a08b43f685db1886277a116c5bf0d7a1d7c1fb88c7118a05b4406884b0ddd07ae044837d011207f40ff81fb070618bc2e18963187e30ec4d383dd03d6025c75b8e7724423bd45f38f1483d70e0c0f541ff811218bc5d28a9f03fa2de41c185c106fa29440f5cfc51526310c0f587231d6d07ee5c48089187e2a6a0acc75f07ee231c462903b101a212c8a98481261205640fd80870862037c813411191e22942059c0890222197c0598b8883c30e248a240b38b8604ec55280b306f22d8c485829121fa07cc0508b4126b221d443e885110723f5c56984c90cba4a4c36d8bbe8167170c09d8aa5071e1b2c35e861f0ebe231c45f903b1ec64d640f9890b052e0a7c5b1826301662b4ca21906116c22ebc5328b41177e10341db4111822202242e0813b153e07845ad8b790d961704317890b092e3f040f9816d173e4d648fe939483c302242e0813b153e1b2c35d862f06ae0de43af88c7207618dc0f98b79071e50f482e8fc1072a1324447413b9f52444a088c0891f4216fc41288c522263e8443e884f20ca044409d887510c64ddc04385bf089a0f7c06f92630f1a1ee426c81728113187c5848b0d089a16fc35e84f103fe022409d8fa1215a0f7c06f887510fa10bc431884f26ee41940ac808701e64f143d187a90f7220b43c980a509a6128c0b982670efd02265848b0d011221341f084f10b7e4812044cb0d0d7a16fc1f0844d207620348a9847b229a093406f8431045a022413f919f03c108b658683e10d7a20348a6844d0b7e11ec06f903b22a607fc49b893b0c3e2b4425184d32002210480681591092212c43188c526d21d7c143926282b313c42df83e120ca056428f41ffa0862c320f0c1e104fe07fa0f8c4f104ce0af448c835f1022204c81d877b1ea614742d34149845a07c20a3d35b0ff605240a389250a861504015807d220d173e09385d7024617948f085930b9d1d9655e876513ca17cc560476593ca3e9c56047158bda1c82102c22d040919be855851e856712a4159420d868208342dd46618982186a04cc0990c35197e5d28b710dba3d3c523462d8bde1374330423783e60bfc11b9358802b005436d866f00ee197a00ac6db09d2005220fcbbb0eca297a13ac1230eb231848ac83990e2a245c13a862d083d1df62f987208ecb1b747a78b8288c70e947fd4415882a17a426d84630aed0cce2f6839f027e332430b80e90665136e2f484da8e8b01a482244db882a136a1f6c3ed005d006e00d88808e6f006c3b24723803620da309c01b0c251c8600d87228e2b006c38a40978036025a325c01b0c95026600d80988e1b006c3864579803615e2095c01b0255197e00d865e886f006c21b44c180361302383c01b1ee10db600d836c8dab006c6e8466f80363ee2327c01b1f3d180e00d8f5c876f006c1db45d3803626b2232c01b08c916a600d8d568b0f006c76f454780362a5a0bec01b02f913ce00d88908987006c3d044ab80361cda253c01b12b511a600d895287d3006c87d42ed8036253a157c01b07d10a6e00d894c831f006c0c742738036252a0c4c01b0311085e00d89468327006c4a2408180360bb2035c01b128101a600d854680cf006c1394065803624fa027c01b1181012600d89348077006c7bf402f803600ba010c01b0101007e36e86b6803b19d480a401b809200741048711003601a4027940d00ce0d4c035912b0dba51c434490bd0be62acc4c69207055e138c26e829a80370abc26e801b0042138c00e85f3156611a4104871100d2013ca06806706a6263490386dd0eaa007c13c86b70d8e085c01d86e5053500ee36e82af09ba006c01084e3003a17cc55984690eaa263400f82790d6e1b1c0348065009e0824387870300ce481c89584c91ece520c2c088dd1386043c093902f107623f44ba896f16f90076027803b003a1794026cf47030a29c200ec03b240e1b7415784e309ba007400d802108d201340c9403ba40e1b7415784e309ba006c010803b05e211a4026c5d300990bc62e68a7e8077013c01d8a711f5500ee90386dd055e138c26e804f2256176c30585e505e20dd425589af135600ec4c9891d12b2188436084a6895725c44b287e112cd0bc615784e309ba006c010806900d606bc54594710d120a6c93d938e853725c44b6896512ce24bc3f0404f855e137489582af00ce0194010806900d6138c36e94291e9e) (ReplayFast.packedGroup 6 0x188c2a48565027e15a46358c63258e102c632849b09522f7406487570351041e604815906363e34626800717ca0c040fb810718be10fc0c482cd0f761efc4138807110a306c0b881f08313058c2cb410782c6041c003815917ca00cc28e8c69031207fc10cc0472472318a0ffc1f700ba4b34808842d18d907de0708c38831305645f2803300ba15a46318047084240440718218820f0c6c62681591f1a0c9c190800717ca058c1808bcd0c3e087c35782db1836041c38e88ef0c8648e46368c5f18c6011c3d9881d103e209c32d817102374b74632410784aa079c0b18709020e157c4ce92cd247a10fc1e690f10312143a003c15917ca0c045e686250c42144460480070a6a14a44c28c4d1f1a079435782db1836046c11481f7184e07c6a5e8c6c82371f542fd4007981214440ac8be506021894310861f18be001c18d81ff184e07ec11487d70f4a207c99e87b301de475c631400798be001c08d8c090a2205645f283010c4a188430f8c4d03ca07c4381870b0e3e087c613832b04521f5c3d2881f25461ecc5ff8c630ad23b8210fc30105fe36b460d41f198be001c0f2851102b20c045e686250c4215140f886230c3e1f5c40f8d430433183c63241e5979a0914129824b184e31b460d8321064e29aa003c1070abe050c0ff8c4d03ca157c083814303fe149c280870f0e361c24604851102b22f94019805d0c46187c10c83e7103e205c3d692a3267a2ffc00381b50f0203545ee421986021894214842d084231946368c6307a24b9461c866917ba309c86282a3044a2ffa0ffcc090a2205645f283010c4a188c310861f062e0c6c62e8c2703f608a43eb87d90f4a207c3cd92a3267a0f9c5ff800900b606d494c8bdc83f7090c61c411b8a2205645f2830100ba189431186210c3e0b4c7c6831b184e046c3d187a90faa2084114806107cd07de1808bcd0c4a188429a8529130a313412981f18452309c19083270e3905c631186210a9215a46318427080d05660ac8171181105660ac81eb989a07961278c3882e30c0402e8bcd0c4a188c310861f02e23e64288853718be079461382290fae1f5440f87bb07ce016c0e941e586420c9c295417182b23134180805d05a60cf440387bf00b105be8928c6482b3058c02e8bcd0a720c5418d831d027e14ac61385ad06820bbc093804500f2317c4ab8c1b259e4b7401b824118ca15f4604405d979a1894310805d181205540ae815b029e2f946338c4d17e60564180831506360c742958c27231e045a0accc09029e2fcc0aa8be501f6056c626815d18ce017c0a58bcd0c46188430f8edb124648ec2a485110a6e318c9488c5e822f189430f82d305de080c60d411186fe09d207bcf8f2249022631780110d92138c2ec808908ae135c7f58edd246a17c493494c08113044400885d909c61b24044862f01ee51d430d85db0b024dc4a3f80df1e3219d412f848f07820f5c1ba81171df62a8a08bc4f1277621f442785c10a3d03de00880f709c61764089c6c91e32123a07bc11101120f5c2e080f716050446008862f0da103de61d8a9a81bf138c81e94e48113022431782a7002202dc5c4838f0431022658680110112299406f8b411fbe2e2206fc179154a0df40fe862f0576037c33a85b7175e114424287f9118e0b8c8898b89021e16f41c181ac81bf0aec1be80b386721e2a044cfcd002302240088b6302262e244788a648113044c04480b30b7e13c41f080f70a3e160422682710712037c7e885db26ee05b486482c90e41037e06f886681ef0e2413885bf089a213406fc6cb26f1022608980b307c21af40088b55071e0224426903b101a454c8a681f322590226059808909e216fc089801101ee4ddc0b68b55071e0f842918111106a203441288c701be454a088c5bf0ddd03de1f0886710ca1dec81d884b1192454c29180df85ba4482059c01116b6044c0888b78802302cc0448599002218c406f88bf01ee2e949f583790ebd03de06f88bf03d6022206fc0b3002218cc04481f70c6200d4089827b10c603dc2268117134e05642e1837903d6169484f88c702de05c427c80de82b3045c4d380890166044c00880f71ec618cc0fb8631006a0af413d861f03ca05643e484f909f616842cd844d057a0de40f5835f118e09b406fc80d0ee211ec240879101be02920acc9a7089a218c37c85c303d6169c463816f02e2203423d84810862037c0ac926283cb045c4d380890166044c00880f7089a218c31981f70c6200d415e827b0c3e13d43e485c303d6154c2d388c7078e05bc0b8880d0ee211ec240879101be498a08bc0890166004407b84f10b7e18cc08b851f109623140f541598f2220643b883c7093e19542044117811202cc00886310c6603dc4318fd10b7e113408b847b101a231c0f541178b02308207bc2bd0c3e2e9427887c90c6618c42cc93eb06f21d7c462884b27e5004608b8269159e0794431811704d609b434c868f01120af40598159134e268c2e1837903d6231c462903b0fee18e417182df07b2055c00880f701e6169a008c01124d5056630f84f107c216fc3e487470cdd045e044815909e2197c08b88bf03d5045e0ac84f10cbe1af422689a3134e13ec27c8089057a02cc30f8f630efe170c1bc891f0ebe0d7c46281710fee499c171825302ae045c3d187d50eda1e243298305055a))) (q (q (ReplayFast.packedGroup 6 0xf60008c651872001c31192a1020644cc76981b518d648ec62e854917ba318c15292c723b200f2002c033181210fc0b18c3900023194072805d01e601ec002808b010e2f745e980e7047e404429d8423011d01ee0798c09006630e40008c6501ca01743128623224a14ec3dd851104321db2000cc090002319c0038bcd00f649fc8108105223600ac29a8693035101ee61c80e10002319c0b1800700ba2f34312861f00f62f9407d8edb0a6e4cb42af89231f3231341698ba1049e07543e18c1a80f701ec6318047187203840008c6702c6001c02e803303aa1eec41387d5026e14443068c6b018e05143d5811900562ffc349808717a5031e0b186230c4215240b88407081631b403084a9018e2f746138259002504de02e81d50f7a1e943dd882702c6001c31186210a764a8c0778bff028a4a840da854918d62f74254840a80f730e4070800118ce001c91d856911f203bc07d85110a762f92000c43d1872001c02e8c0901c201ec09b800122362f940f68161189a093c114848b045a318c7968511044a4a7c60d84331d5231b2116c0e1008e10945ea4229887a160403d81370002001c88d812b036502363118621084a02320f6c007223600847f680eb035104de019803117ca2f4c0af80bb81d60082000c00118da10cc61c825100f63024070843d0452318c1e480bb026e00840748bdd0082252205dc05d25ca404c5ee4001981230e40038bcd01760004613814118c607b4114824f0492313460d816103ce24442838989133107b65e68621006600d447581ed17ca306c333802d05d24c7a114c04701c2001c02e86230c423f8c3b987c1104e101c2a48edb059a2f920f6c0350062306c6768bd282830f2425a8489028100061218000817730e460480e1000e01745e68061084a318c1e484b50912050461380bb018d050696c866903da12bc35b40c78c4a1884114407b98723024070805d0c4a188403b807b047e031c0a08c6d120a309c0ed87bb0faa08a611382a1054631740e08bdc828308fc2198001184e095c096c75118990006070805d0c4a18840008bdd03823174150822701771f6c0ed4001808a189431082a3044e1f543ec87730f36000405d40c7847e01ec03b8c09087a30e400386250c463fb40a0911b17fe008c0778be5045200cc62684f3126631b46138433008a031c0968bdd01161db2114cbe50046188430f875118da09744828c1b184e0b6c3e582a3018e2f72112c24b03fe462c98d41fb8b0201743c381f1825631a208cc6250c460514077876d25a5023e6318511247100fe7cc851110b9001e0478c2703f630e40f8822d04b60c043128621011e309c11487d50f7608945f280330232317c022800718ce01749948c65087a00fc60480eb23722f4a116c3010c4a18840478c2704521f5c3e6811918be07c40b0800718ce187c60d845f04f608b4217843318ca31b412f8c3907aa0a045e940a98f9a403430f8f2d25962f4c23580a8845b0c043128621011e309c11481f1044a1f745f280330232317c0b08045000e319c02e878301a213cc115c74b18d9089608c8c5f03e20c7418a808f184e0c045e686250c42187c07d852f1f32473c1698c1b0482464208cc08f184e08945f281fb023108960038c670856023c61383010c4a188408d88230fba07ec114421f8856046a0ffc6250c3e0b6c10141f1989a0c043128621011e309c12282290faa1eec60481e580ba40ac61c4189888216ec174825d0c824b7a08cc3010c4a18840478c2704521f5c40f87d5008a001c633805d0c46187c01b842b0ee60f9c28b8c6903460436604810781b62f4a047c00718ce2f3431186210c3e0c6c1908327189a041c288808f02be14bc62f842b07ce207440f88270f7a1d44636810d11de1c7427e899d0232318c203854b18d6070c6048bdd01aa2292086c00718ce0c6c62681070a22187c3118321064e2f34047852f18be10ac1f3875118da207c3de815f00ba306c1258c09021a03440e9410d84b224b44828c6318ca011c32d408f820e0c6c62683270642001c633830117ca3e340478805021a317c3a88c6d297a221460d410d800e041c1eb9054811f2f942888c4d18ce2f34311861f0f4a1f3440f810d1836079c17f871f0e3a01240478b3518bd023e5f28c670a5a31a48b58bff011e06ca083c31b189a001c633810702b31d44636411b8c46187c28d83e6820f0c6c626832706420c045e686250c3e041c08d871d165623bc7cc8c1b17ca221416d8d971009046e1938321179a1c240c481591872041c18d8c4d000e319c180805d008e10940f28c6501ca046c62f83cd235a16ec60d8f99006a2f9416d924083cb001c6338425008e017460480e10236317c9c883cd235a11ac2458c1b11662f4a0c4cc39020e0c6c626800718ce0c0402e86230c4215242b78c63008e1094203882f104e202445082d31f322f940968c0882b3318c21d88f28237001c6338425008e017431186210c3e00dc0318831102e101c2c183e6820f0c6c0f5400782c6001c083811b184e0c6c62681e504a6157c9668c6c8237041c0038bcd048a0904123811b189a306c636873f0abe15a418a844705c9046e1228247189a4b3c636410782b2302418086250c42041c61382290faa1eec003816300ba449408d4159860218943108107184e08a43ef883102b2) (ReplayFast.packedGroup 6 0x14dc2cb400798ca3024047801318be001c0028c67032a2f940008bf301e2038c02e91250a761eec3de87c10a221ebc3e6882d24a215240638c63008b0f2487092cb093611ac3e293db00c231b48d692cf0089001e0478bdd018a2f940008bf301e230245ee8c6501c6004c62f805d224a14ec3dd87c10a22209c3d7882d24a215240038c6321c24b2c24d846b0999001e2118006818b3024632805d032a06645e98c6901ee4bba047cc6500022fcc5ff80f9018a2f74045808e818b30240008bf317fe3194071801318be03940438bd3018a16f49628549018e318c25e8616818f3194604805d224a1eec41386230c42108c0638404818b00045f98c650026317c0028c6718d214c424681a325962f9463180c50aaa182463540e580022fcc07c80430c4a188c3b787bd1812319402e912481c300048cd8bf2818f126c92f40c58c4618840c54005800a3022047c0d90026317c0008bf30086017431286230ede011c3d8849b094204bc631854921c1011e312862312d50016632842f00022fcc071800517ca011c635854d011d011e0098c5f00022fcc0238bd3011e153c63180c50a221464965848d18d10316000876b17e5023e0008bf301e2216494488990a2231a403187b6808f00045f980f10066010c02e86250c4607543dd87af0eda2264042804717b9018e0098c5f00022fcc418803718c6176496540478026317c0008bf30a92153c25e8c62800b3194071858100022fcc0028c6b0c2615341808e54800b038c217801318be00045f980470a2221742a4854f18c612f48708bdd0936001480d87bb114900168b992bd0009011e071842f0026317c0008bf300ba07543dd8827006e318c965846b0f8a126c8708549258a3654002c00517fd00de31186210a9e101a009c03718ce187c311801308560f9c28b8c69043e2f940008bf303322ffc604812b0602068c0839282806f00dc6044045989a07fc60d4037806e31940008bf3008a2f9407880130c46187c3078c690a3a4c6402d83e6806f01145f28037189a302407186230c3e004c21483e508ea2f4c6a1851d18d200045f9819d17fe48c494183371cd500de60486230c3e004c21483e508ea2f4c0228be51a861474634803701c605a40008bf3008601740ce8bff008e1e942d982d303aa1eec3df87af0f0a275411f830106a1011e3de82cc808b00dc0228c6d085a30240008bf300860174310861f187209440708063111a19f2022c037008a30e40238c4d181200045f9804300ba23da03dc19917fd011e0238c650c46187c009804507ca059c261860f01d631a423c8bd2808f187c3118013008a0f9423a847317a6068c634404580c2016c214842118ca318c604800b888e002c5ee8c2901d2313401e87d50ba9002e0b38c39088e00045f9804509562fc4626800b184d0116312862101d62f4c0228c270546106c113404589c200fe991802d150100f60008bf30c4a18840b384ab17e231348c38c26800f188c31080068027302440f87bd03c9001e2508404800b06545e94001800a001c0228bff037231ac0008be51db600fc2a4803d18c50006002804517fe06d45ee800118be004c633842b1812017408d881f0f7a4bf2022c00118be004c633842b181201145f2851b023646fc95140458002317c0098c670856001c31186210c3e3b6c2a4803f18c60f14414881f07ce145c0f8403f981207dc0038edb0ade15cc2a4800118be004c633842b181201745e686250c3e00fc16981231742240460d82e7189a092c3e181da80270014604800118be00dc003805d02c6004c3d58bff008a31ac0e18bdd008203540458118808b058c00380130f562ffc6048edb17ca05140778029005600140008c5f006e01740238c63210210e424d8e7f17ba070497280c518ba061c1b38c6500423b0421480e3047e40440228601184d011e02e86230c42187c21088d10a3a31a43078c65224a127c93787ba8027058c0028c090002317c31085490aca15ac2b48c6b18c610841e288190f3621bc01e8bff008e2f740e085df17fe318c310849f18ca004c825866b0c1e31a42fc859d1791011e06a8498807b000462f84210c420f1440c886f000a06d45ee84a90bbd0016604800118be001c02e862122360014633927f0ff615a42a48c6308420f1441381ad0f76183c0b74005800e446c5f2800118be0174215851b0236207c40b885b0f5a162495185491f8e2ffa000cc3900ba302400087c120550006002800118ca001c311882b007a1fec46585490ad231ac9638c62807b20ac003800522362f9460480330002319461c805d0c461884633842f007a318c1168407189a152490d403d80023194633842f105a00f40038005223630e4023854921c2126c44f404798ce2f945ff80f325020fac6348511259612340d4403d800e001488d8be5006630e40008c6501ca0174866927f1f8e30246268c670a92093c21781fb10c2217c3e988ab1fc607fc3a88c63008a306c6368c2703ce4b62002cc3900023194072805d000a06d40db81b918122f7462e8c6b054a407440d40059872000463280e500ba2ffc0028c6b038607146048bdd18ba40744af4005800200142ed80070c25001661c800118ca03940038bcd02c6302401e8bff000a2f9407d8edb0a6e3e6491d932d0abe248c5d08c63189a306c023842318e5)) (q (ReplayFast.packedGroup 6 0x23d413183ad02dd05060ac8a35147222fc4318fd10bb6231427890ef0ec6290439c91231421041e4e7810704ca279a083ca4302b228d43608a3901d605041ca89e7020e05bca2083751ff206448aa8a410bde05b486a8a3682df056451a86c11472231c45f8b6110c61fcc52041078b32056451c86970d1a26d40834141948605bc4e78159146a113451c84f10d8203ac4f381411f62048ca088a1102e2290431086d708b24db433a816d238e431a0b8c735060505062cc8159146a1b0451c81072882176c4638b61028105be4e7859902b228e40758a230d2e21a408382bf136a28420acd4e7148505068778a40826f28e42f285ef0bd628f451b8a3b0b822e049ef886510960b3c28f412da942037a08dcd151c5904668fb8eb105ba3c5208bcdaf1b3e0a8c681411596220ce45a2411182ca4e6a086c7431301007e3aa801e802300445d54107947a311451a41058086364a081c2a31a2503de092806881d7171451a40e98982185a072c91502221d02071c4010c8e31d2070ce7b1bb6153c73c40dd8e46176430585d70b7a176c06e80e1018e2dfc5c48b7920862e6c9058b9d1e7e2e442f68a4281c31c8c06e85cd172d0376a0692070981031e30485e912e61302062c8250fee240c3a69134815347cca0586f2814f37546eb408f8c5e08da028c71f00a102360db831e80f709bc10240718dba51c2031c53505190106020871880bb056c713405b86d6358a02ac08914ed01461f7864f0c89011e1bc8a32807b111c5f8400d8846003201bc43d248a4bcc1f9401385024962005c5c30b8a107a003c58b11f50016016869e80030014633800117e601540038be501e201c43d787bb0f6e01740eb919b181231a428881d500b6018a002c00717ca0014604800b17a6036c0098c6300022fcc02e860d03aa31ac3dd85551d35004e023801318be0f240058bd3000a00dc95b8549236211ac01e40478016043201ec00117e601746ca80a6806f00045f9800717ca03c402880050086126c25b8bdd01a60214023400b806e004c62f800b0a220014245800717ca00045f9860d181231ac2aa876b18c603548d884b717b900de0058511000e03845f2400b800e2f940008bf3001620c43db8899000a004c62f8f2d18c6000401b8bf28017004c62f80051e5a318c3498027001631b4213800117e6188c3108407006f1554054400b800a004c62f92f104f603ac0038be500022fcc9528c1b00161f443d4811505b631340b484c28017001c5f286250c3e117c8ee8c2712623132003c01318be001421e86250c3e00dc0b3853700f6002c5e9848b01d6001c34983fb0042306c015929526de09ec88c8201231a00f2005cc39011a016c0098c5f006e14dc0008bf3001631b42138c63259611ac047900d0f7a029e4908c08811f001405392ed010e2f7445e8bfe801701ec01b81670026317c002843d0c4a187c047879f0016008401e825d0fae306c3e68d3e811f023402d800117e6302404787bb267d002e01b808d00b601ec0058004811f00140098c5f087a01ec01b87dd007a03a45ee80850fa614dc028800117e6010c5e686250c46406c3b68c1d01de0a8c9b78c27022e06244dd408d80f600dc028801318be001421e800117e6010c02e808d20361f5461c80dd0f0621c40478c6d007a002e0748c0917ba002c95e8c63095202a63068c6a811f01ec310861f0cf9023603d805100022fcc021805d0ee6036c604407b8026317c01b85371872093c1288249189a31b460d86410eb900de002801318be00045f98c6700aa023c5e9808d18d2121c6318425006e20c460487b7181601ea047c08f00aa00140098c5f00022fcc796819518c630245ff8425098e00da046c5bd011e02840468c1b0152023c2de80a1011a306c062801318be00045f98bcd0c4a188462680c70ea231b48d68641005a0f341e48b9328de2444631871d0312109401b8507105e309c3ee9186818f023c0098c5f005646b40ac40c583d602a68e780fd035d023604682491871023611580a9189a302402a8051000a004c62f800117e6010c02e8bcd01b6023472a8c6306020c240a08c268153023c02a80510026317c002843d00022fcc021805d095630240688c39011a075463180a90f79023e02a80050026317c0008bf300ba2f3431286210c3e14440628bd31812036c047885d1caa0754631806108660c043dd87bd1b2a0f2463681410faa1f34235929d184e306c6528203189a0b4c3ca40c58a2201540008bf3032a2ffc0628c0880ab152402a40c5a58a016c3cb408f884a48fc01b4055800a004c62f8001018a2fca028c0050026317c0008bf3006600d4018805500ae01445f28c1b17a6001c633808f0a221b3c2a480c58a9a153c63584b318c5023e0098c5f000a00cc5f28035183600c45e9800718ce03ac245843d041e45f401d812d18d9001e075843d02ce14dc1078020800b004c62f800117e631940028c67087e30240718007006600c45f28bd302ce14dc0ca8bff258a15242cb40458e76165a003cc651812038c0028c670026317c0008bf300ba188c0038c6b011e2f94078853b03aa14443dd87bd0f82209c3d787cd105a0c649288c630a920112047c007011e066430b4007800e2f4c6328c0901c6004c62f800518ce10fc0008bf300ba18246348477224a36540d9854902ce) (ReplayFast.packedGroup 6 0x1a842ae80af00b21eec3de8827201a081471b8e331b9238bc97c8e30840b4b142d842018de602a496593990c7618bc1e18e910eea01643dd8827040238dc9628e0484033cec9628e33258e38c20d2c21301a2175c2ec81fb0406016c2a4860f0de63ccc1df8fcb0782067c0d281a7071e03b40e08d0f0402081405493991a7a190431d802d120e083a102c205015f398c65b8e1d1cbe021c0574205840a0162107cd0f1a0e14cc107805925964e643dd83c3104e1ebc9638ee91bf9084e2eb85d903f6080c307805b2412152478c86f31e66310c0f2803d0042193c12f825d1e5602a41df83c1033e06940d3820f247207047df821183d62cf2107cd0f0a66341c89282058f761ebc7748ca71b1a3b12101c619025613ac27480f58c06412202dc1fb0bb2175c2de860f1e661b3403c8ed50de63c642cb819f034a069c1c7838d259e052c0b18cbf20920804101820500b632c46b58bfb1c4203d47154205802e341c6ba8dd7132a15d42aa8e6080b74b3c65f82010b0201643dd87bd0f5e40343d2805b186a3bbc6688da31bea467447493c511324a0c2a88bef0a3d016e02c87c1105a32fc967805b09361b7c7df8d2f132a14cc26984cd085236344d28ec880b732fc58c8027004a020c95b9399046a016c4d2879d1d95080e8fa82150d8e00947e08b18840331247348e371b62336c7798e0501ea2694753909b1da107fe0518b9b01120b0437241fb83e2079452141f78256186439f84e923fd07c60f2809683d707ac54c41ed8de610ec334825926464114016866283d7129418341e58bae07940f3c0dd28521c8a0f2d20721de3eac0ed87390255076e3078ed50905075e8e2841d09d21bca0e1c25f090500e622685c109e200e43af816d118e2314406884b08fe414c29041b5a81a1df2084c71b0596042413941918bc2173422e9213032217342f08193036a41020dcc6c10eee1d7a0dac4eb1f5e1a8c2f093510bea14140da859100d206e43888897260215fa0dcc6b5290e241472041b58bc24d442fa850528e615dc980861083471a9c5bd4191a4fe1c820c5c73f0fd106260cb91c281f703ec45d8eda830f0554816926c823f047c0d44171814240620b7c9db01122ab20acc0fd1225050668a8e250556345a08cca1d023217cc5a34119966228747d38b4681cb17a420a84db0c25016e6ff8ca7015e37ea028c21100a20082002c08d000a3b9c02d86eb01d5016e0468107000b00140938118800b02347738f89000a3dbc37583a51485010e0a68042800b023408c88ad05860be404686f316ea0d840028ee71f120e6c4be81190b163ccc17e81f3066a160433a84bb0de2415c35c9047136229da002c05b011a3b9c7c4839b12fa04642c582c30de62dd479982f902d222b42eb80050e1e13fc30386df0ce64112002c2c316ea0bf409180e50a8a00541f480052369046679982c3011a3b9c1b88f890de63c64091875902320be40b492cf108e15745278fbf16ea008409bcc9121b104660b381990b2e211c30b41078256186a075c61b01ba1862046c10701d64a34046812a820f03ac3ac934b02f21d9c35286ad035e13ac271829c81d710dc026408f89ba181a046c2c3011a0be417e816904b601a2046c16700d20b0c04691c704be25ea046c167088602349038106811b3cf407582c306e21d647c4808d023201dc0b384430762041c04790388233095c12a82f6820f049c2cb40eba21e0e941d4839b05861d6430784e30ece05e47a681af0d4a1ab45b640e98e821c72047c34106860082021c043006618d2026c0e9009a28f4075811901d6175c04780e91486041c51b92071476013451e8f3f148204dc2a08125024e0d341188354826f03ac0748a43020e28dc9038a3b009a28f45ca886720763cfc52083d721c23c5c33a867f215228fa047c0eb01d2013451e808f0233170c4bf8a34811f03ac2eb80e91486013451e9207147613d40838a37172a3cfc4328a4110a60464341808e82331cac8758c2b0e963cba047c0eb01d2290c0838a37240e28ec0268a3d172a1dec464886720763cfc52085d7133619d4340867f004228fc09290df011e3df47d881e11f15041e26e85ef0bae1842074c581009a28f4075858b0b2a164c51d8a4329ce28d408385db0bba28dc26e80e8820f1b74395804d147a13d485086f510ce2194443885310f2155c1fe8119020e18b451b41198e5619d43a9833502321b2c40080210c9e3f043418a3f146e139c520411981d63ec47898696809b290c2f28a4301d6046427f804d0b6904662e880ea820f0ff42008f17148103ae52180eb147e046433b8a411472056451a83e1020d04660758a3f1472056451a83e11f42290c43e9207109e28ec16790fe820f04dc87740eb820e288c0758a3d147202c45088a430e723d1a083c10701d60bb451e41079486279c0758a3d0bca1b7451c83590ec61da451d8739072a13bc0c340eb82b228d43608a3901d613c42268a43020e279c0a0944106ea05bc1ac8a3b02e227f47c582710fd63dbc4538a11072a0aec39981870bb617bc06e87611fa21a442d188650416212c52083cf069a426c08c939e830f27f450882bb21de2904827937a82e305bc0ac81071486084c8818a8907ae23d409b83ad0ed105be36e8a428283290c36e89e7020e290c3aa8159028227f41098a8926ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee165807a81630214069878f014902664f183a3058d0156058813300aa1b7404c40b180aa1b744fd80999e9e2ba202acaf315ce02c4586402b809a50a436e94e5240e1e6401584c10ce206342f28461094e29fc28581090c2a3f2487788ff02da1bb476a8f3313c60e543448449066219d436c862900aa188445488831eae0d3c36084de80ab043450f402b801a1304015872f09ba3f0404c86f30d8e3864366402b8c3a00340158a5d14a6299420f84f5172a3cfca14879910ca298c50b8a291f661424547402b801a00ac53994290f321f3a015c61d005650a43cc867102124b442ee875509e213043608c4506ea0ef41e0839d29121d8402a80a110661324366809880ab06bc0d9810b02b100ae2608a6d14a24bfc30386f529124262006d207000642dc00685db0bc2187404b861b099229cc5328a51188a13c4360837510660f04050870d003706bc08881b2801b025c30a40038b16000c2f085cd034d000e52185910b16070433a80551e323b9c00185d928ee1cc4a728bd10ab6158c05080b50d524dcc4fb864f07ae13cc53b87251f960efc1e0871d072a0dd41c182b90c52277c9dd887510fe3d8c3f38f1b203227ea001ca43012e162c30e8a430b22070402a858f0a92185c2f4855b0ac215942b18c7101fe008406880fd00063a2c7448de3084600347e583c11ce606f41278c151b0600cc975400d8ac23a2421185651bc6304c63885630ab6163c2c58549001a244c6c18033113215d40a687b505a63f8c98682430492395c726831305c900362b1855b0bd21524015802301de006c9868301026a033c3da800d1a55000e2a48a430b16163c30e85910382015430b855b0aca158c2f4856101fe008406880fd00b21eec3e087af000604bc01180ef24a2385c70a800d019e3442097ca43025e06648a8412f8a92290c2c5858f0b22070402a86170ab615942b1802101a203f42b08c711dce4c349b7830118c250ac72a89f7071e3a9470b8d691c2238541508423006605546f89277245e09246f5400380b21eec3d787c118e23f2c1e08e8506ea0e3c097936f03964b549288dc51b76370c001842317cd072e6388e171ad2383470a842300662f9a097ce85005600a40779399042a04bc4b48c7b1d1e385a0ded36f0342008c06780ec81fb311c7018e67258a053c96a8e351b5e03f40cb8913078103fe638861700ee08fc343825904ba097c39283fb1c363f2c07f80591c8a3a140e587c11e164ba477f40ff982640d407f80c9037a06aa0e5cc711d0a49dc79b80cd02a1015627584c30c9e3f2c02a41c18b021bcca3f860f00d213245398a6514a21b0401c837507821c34a338a0d06fa277a02ac05514e5069e0c88faf26a2016c30b94870e4a15e427585910c9d06969038a5a833b114488988c7117e1bf4466419986fe00120c5d0a50c35061e5468a850dba3d3c4e5417b82f60bc20a4cf6d16cd05060448b12827f240c08c413d9f6e2e42057c0af1d01013e2349427030a16ac027411b8282046a09bd007117d04ce6428a02823f059c96e4109944e1d6c50a40dd90760132063c4670d6a1c2c0c8859100d208c42578cf9027a052401740af88f23302043ccbb270e3c8a02dd2130bc204240c5403d8bae079401e80c701ba1c8c3058ee718c217348a385d90c1216f4043841f012e17b41cf83bd287a0dd454e875f118a2f045888b6929aa160c39582bd00b5021e06e87230bb2176c04b85ed073e0ef4a1e83750e262fb4179865e80b7310480f403d83f600f4307812b060213a426e84eb00b617342ec81e50bae2dfc057811f0a9207dc09f873f283208c4034803b0296021c02c87bb0f5e04cc7008dfb1ac2146c5c4411f92363c3c5ec8b90815f079402d803d09ba2dfc2e68b9703f6183c27485d7015e246c787874f1de502be095889d027e1cfc38d832f0aee506411986db1f6651c47bd81fe807b016c0fd81e50bae00f40578f3302c6165c09f80a281cf097c1b0403d807a02be02d80ea810f39946eb8d7506e6397a01ec05b03f617640f285d71e661bcc773803d00f23b542cb92cf02ce021c0cf819d02ee50e407380af1f66075c06581eb16fd02be10e82f5015d039e37986df01ce415c2c391f5015f0b5c41d4087839602a465f8086815345ec94986df24bd021e03c8ed5039602bc0e68f330b2e059c0a586f3259e2de47738f19035202a46c68c6f01f20ebc1ab876706c60a4c08f80cb09361b7c7df9057132a47d4683853303aa1eec3e087b9105a05cc269808719a5047e0128083046a08540b98fe51a0d039e78c86df1f7e104482240af9e3202ba054c1cb060202a4057d2cb27323efc93e40a99b1a31bc94180ae807b176402d81e516f23ccc0fd85d7241200f40e580e7023e02a2073c6f3034e45ec073825d20b902a60f2805b014500f62a48b791dce1bcc7998199033e06740bc8cbf2872047c09b803d0042193c39b825f04ba02a48178d071b1a37dc0c38da4826f32fc03b80ed03763b041a98e5d1bf2369c68792d4823f32fc2a483010e7e34f46c68e55015f398c65b84751cbd016e0fd820300b602bc09f839f288e0732057c1fb04263c2406880770bae1764101805b0c1e310c0f281a525b60e341de811f026e02ba08fd23903820842057c38d02460b4c90485490de650540d4811f239e0b9c10091cd002a) (ReplayFast.packedGroup 6 0x361c780e5024a03f2001c04d002a00347d98a7900061bcc0158a51008e4a3c00e8097070601941e08a73011a170c79f8a6c808f00ac001800d251e007400a89f70db228cc13486f31f6613a42758a5114f2112c3608621276220448a88047141a0d7489d8a21072a180c1df402b800651fa006c00328fe000c37984dd003a13a400a802b146629dc1c1806b000a30cc1e089f70db2012c0648b5d02d2059430a80fd001a181a025c9f714a2283464689de80570054001802b296e51c400e86d306ae29dc52889f70c3e09a49ec881122a20e3c5068979077900ae0158357002a277c133801514ee277c0019151141a11b489e801d0db227da015ca51002b000c36e94290f3201c41ac94e50dda1bcc01586b90d8e13742eb801d0a16005402589d106f6038a025c04b138e27bc1bd87e113e1012e02786290095013e30f89db14d229bc1bd87e080971b64225945d0f8e22fc3bd804b13b2286c1bd835c8097170c5ca8a0513ad00560848a2b0eca28bc51686290db2187c02540038cea013c05d80030dba50a4a72802b002a04244e68765141e18a40398fb31dae260426e86210dae197400e888308964222039ca2f0c3e1b043b285d70e5e007436c944308da21d44fd9359024e0e342e781f300e650aa00ac00300561b741ac94e5285202ec0278675002a1604223859500fe175c397801d1df203dc4e8818713ae271c4ed844b0e5a0afc31486d90c3e480c1ae84f51392173c4ec40f780320e541bd80e3089603dc50c81190fc22c7450d85cf13f103de133872d1f46204440788790ea60cd419c8fcb14120fe44f040e380320e5452689e91426187ca2986d913fe0d742e78451149501fe7d986870e890056001802b0dba5394027807f0032271c36e835913ae50a40c389d10bae041c4cd81d90c2a051c26486e9003a176c07b844b0db2005407189dc80ff000c00c802b0dba0d64a729429009e03e409684eb09ba1ba42eb801d028e185407b85e5002a130c09a8fcb0db2282c4ff8a070c4201fa096d429020d03e613386c3000600641ca94290cea0af47f791eb123e204440788870ffe041c00186dd06b250a4a72802b0b7a051c00c804f09d603dc37484eb000600641ca94290c9e005453a811928be27ca07bc12512720ed40b540038176013c33a89df146603e45068097163a29dc343812d0006003427e861b133603dc14d412d817628cc33a804f13be03e45068b1d14ee1b1c7e0801d0d0a3ecc04b8a6d025a0e541df812f1336180c237412f8cea013c4ef80bb146603e45068b1d14ee3ecc3638fc1003a04b41ca83bf066a16048018a78825b47ac40893bd14f103e68a38fcb0e1a03e205dc799017603e405d81ee82373c647e7812c817713a427580bb0c06436a05dcc33033202ec390930d112902ee1c181990dce138c02787590dd213ac14e8799078202343ca808f031e06a2027c11b01761d643cc90fd04e20e041e080f9011a4c345f08721009e12c207cc0f9020d02ee1c7811b077a0f0405d86dd28525364a6b83590056192c98687950e42179428181ad098a3e6a05dc335072a28cc4fb83b3068e02ec0f98d471419046e1c5819926560abc1de833f0dba0eca07fc34701c903e652180f903324c3444a8a4281f31a2c52140e5a87a0e3c064401d94b6006400e83a1146d007636e8019146e0d6452a8395142a0e744f594e5144e1d6c52282bf04d21b0407290ef14b21b5c07c8a5725662b740b6801d290d03e627a844d0415039636085e514ae170c196886914020abc4e940e19dce2e8a04ec5d707e22c8c53080b50da9026e26e80e480ff099c3618ad10b86231c50240539786231a00fc37b0b3d00664c380190e72412a00cc04d20963f242f281e7260e3fe400c81d7077e0ef490d8ff11b7e007c04e802b026a144408d838d290a01fc04d91c303421e5401d8413047e096c02980e1058a01643e080f919260aac1528dec81f301643dd87b90f8203e4962928320b20e5c2c28c9502e5038620980ff01c235446738ebb01623bda070cf350f2e03844cf901081ff37e46868cab169e02c2029c05f00a603fc097815d02a6376a097ce7b1c1e05fc77b40ff858a053c0ae8d391c01026e306809a813b062c852809b83861bca00fcff9077e4c1c1de904b025e1c3c3818fc90bca079c36e94e5003213140cb809d071e0e3404d807f003e1b1c95494bf01fd04d636e89ef13ea27c44f58f3f0b8653944f4413386f20af4256412f931a1e640264111a8b2521a086c10916b5042e0c18464821328942f98fa71695016e02d819081fb04241de85d70c3618544bf808f01fa0f02064c3c107d21b2ca3387451f8201a40108b2901923d7a084c1090bae06b40d983bd037e51dc30b8f6b00d2519c1e041098bae01d42ca81250c2a25fc0d68939037e50f2002c387000902ee98b829f20ba519ca388445017503fe379802b011d023652184eb09d2180c07f8a4309d213ac30183bd0c1a02341d940ff80061c8207ec4fd0211023604680fd09d613a430187210bb604ac03584dd09c60ef41ce90a50c0e003427e80ff021e04260d691c30a8223ec1e484170af503fe07e8603077a0e744fb806b14e606945288a0d0b8606744ef81e128ce426c01d811681fb290c44d834c81df111c0b48020808f011c50640c98192354a069c25725b5)) (q (ReplayFast.packedGroup 6 0x39c54f810d06f201dc5d494ad173e03649f5865f018e22c459c86950e5a13d400f8bad1f662eac30f851481cf012c0868077071e50f41cf818f1f8503661bc8a9f0e26099c4348a05072a231c46283bf27f21fdc19a8bad226a3ecc5d540cda28e2c22063c2bd06f20b4c4c5898f0a2202340608a9f0e26099c06383bf072a2b3c8f588691022203ca298bab0d8e3ecc7e08bad173e188439493b1226e442c3bc8449089e114c5d485c70442144c43684f70d29031e169808d01822a7c19a8347068a180c034899b0de616042c586750d2a1e2c3958bab0ea63ecc78e88b7175a4ef45cf40c181fe0242025c179073604bc2f68179010a0e0c33d839b188604b40e780f7009502ee0df800281572354001407180e21852051c0090145029e37886f30d8e47d204cc0d90471024e69b82a31d3102461c783c0810b0e6461940778bce006202dc5e1003101462e6861a808f00642f385e10bc6430406692c100f1010e03b86890e3e19648608031833603b2014c0bb003100765ba86f2803300642e6805b26a2144c0c986170c2a52ec2c88725018e081c03440198032178c0c9802520824c44a6580028033410400c85cd0c2a058c45792dc803317340c9802902861852004d2070006082439a81b50012175c0ed4009a40e000c10487350c0a263400c81b51d3a1c4438193970be60e8c1d583950eaa185c00480fb0b5a059c08f80690a22049c11f8047069a007402180311952334466f8ce1029e320c4bb4031806238347038e09084201641f187bc8063036c0a781d50f7a1f0480687f100623bb47948f1f08f2037415a810d0156351a018c0db029e07543df803112ee46f479285551caa2b1c06e86e1171d010e73a8dd91ce639bc7368cb90aaa11e434a401d832a03e2004c0030be6481c00c82090e6a18140da8e9d0e1e1c0c1d183ab0eaa00740d581b3036e06ec004948906220d840738d3b05d61444169823f082601440218e4f1c92374c6b98d1d11be3942021c4130122010c04c8093010a39a46eb87a71cc102666968d271a0a05346444043994632f466284270085024e140808506ca2d4c05340919b0a326467a8d7d1aea0a04159405199960144048814f192e357c6798d6105020214358409183aa1f0404980911b660eec6d5409183aa1ef43e6916501220a0464740939b420eec6cd409183aa1ef43e687bb20360a8c8b28815018232842548c9e80a3326c6c48d8b1aba040c67b40098032000c4c69207003a06ac0dd82090e6a18140da8e9d036e33340d9837502ee17cc30b84eb09921604388939707460eac1ca817b0dba1d54687800905a60bec1c8822f03e6426c20980910a2216545fc805100d20f5c1e58b85047e1adc35c80931896026466590111b6e109c6de40999cea376473785550351024e049874d1b0e379441e8e5881272df47f0863910ea20944288f63118a17dc7f48ac281230074001898d240e00641d181b307560dd4302939702f6068c4398b510fc230c2004c003131a481c00c801d035606ec0db81b30be6185c0da82090e6a4e5c30283a3075605ec36e8393008e002413d8d0f0a2216540349471082609640e081d50f7a403404887ef19f61dac6854091993a1dac654400983660e4c6878e9d1daa08ec13d81c1138235646a68f290012383200ec0030be6263490380190c2e13ac10487350c0a06d4388939707460eac0bd86dd0eaa497c0f081e504f61b2c0f381b70336343c17c8091012604445fc80551382007404c409181221adc0c187fd01ba300416b8bc52009079e19281ad210e0a3a0f2cd410172008c19241e18c2e13a4275948906c22fe461188b883b3008c54541d38a22002a0e6c6830d0200820c1c18328e20e4c0d941cb86f2299a0e1cbe7010d05ee0bd8002838332e4691806f06c906f672d8cb91a46390c14080b080f701ec01041a99aee466c6ec41a7a06e44920d2c91b16fd064667a88b51af905660018ffb0736118c05193fb000504e639f84fd00fa163409281390a820564884418f87820034a3392da801b0234006418d8b9213fc2c98191031a063c94986f320ba1b6c12e86890a7a1c7c0ca8544832316542c985e71eb2064496086ab2525064694986cb0de61ab486085a8831f066c0c6cf192581062e0e680028307413437994711ed506067438dae827f04fc0c3417f83e64bca0acc3c918790126383804902420fb429f40e98a1e03a2023c04702b1051e3608de6808f028c0238019028e2bd49cb83ac82b31c04827817b0145054e1ba806b0a19011e023904e828f051c4c6904e828f054c9038147150d054e53383792051051e00c83ad0c0a1f84798413591aa2634566412f87060dbc5498fdf1ea20f4c3918369035e3b6c7ba412d83024432046c593011904261278be281fb175c53040ef84be03ba031c063280903e6302941481ef17c40bc839b07060f4c2a3858b06da103a071c4f1224503562f881cc81971ccc63a82231106222c7ab8803077103262118f291d860b6c6e140bd889a11445cf40bb8bce000a04bc6f5188a2ee2046c4e921c501fe1cf871480e70e7c00140718c2e3dac371400981aa074c3dd87af0952155405e800924a1019626e9490809f13743069311039d012e89f80ca808f2634051402b9e66165a00ecd4f022e0b646a68ed905463bc200ac00106b9) (ReplayFast.packedGroup 6 0x40d40d08b051d0a36ec6d78117049e069a021c6db0d52186c03c84470c2e3c640fb92bf09fe010a024c617007317b4001400f8022132437386e900d2003c2c091c90c1a16542c88019005e0f041c18375077e0e54048803d0d821d7c45f8f63047200e4004400f805e003c120812a801f003c643874f18ad003e017861500d2052c37486e707820e0c1ba8091077e00f41698b6d001e057c092811d032e0904001807700fe071c082807312d2024c63c80490026075c96b8665229e19fc1688626812747d42b882150c7e19fc01680e880e71ba4274940b1f3a19fc31e821b041e1c72024d1ab1a56330c0588e668027336480885671d863c1467880131c7d003e01780910dd21b9c5b68cd90c2a01a40a584e909d60f041c183bf007a0b4c0b581ab038a4c9c4a185d300b616bc00781e91ef231e47638717030209e40ee802d0f824d144db87f11aaa0ad480881170126159c16d8f28805f00f433a82d303ce01cc11581ef057a03140bd80d50d0a19fc05182110c421ca404e80b703d622a42ff88830222228c2eb871f09ea08c402480e7204600b4012899b005d02de02d8231028e00442ec84e3016e17f204ec67f0422028c33a88c7118a221c89b88a903d6016c11884f10222175c04e858b0272266c32740d582421aec30f81ef0456079c06a80d71022000c03b823127ae081a06bc35b06be0e540b6804d014601dc9d58231034a07ac37a8011016e0a6206ac269040d031603981ef057a0b4c115867504f61b0c133839301aa048409d81fd018a21ec2de93410fc6043c880901902da02840d840d580e607bc15e803d03ce19fc1088729003e0336014823080e700f40f3867505a601cc118805b0032054c10b818503d6176c0bd86c3040e1b6413280cd024219fc108813d0c4222a44418889069e215c224852525820442066c90308da21fc00887e702e2172a039c59902b205ec1be86c3007a079c228867500e606940f590f50dea0444008809d040e048436c82650c3e12e2039c2430145019627180ea807b019426e807301d601cc223803d019a01cc26e80a301c20132066c5e309ba1b7c16980cd0bae185c94985db205e1bd411840cd8a92178c2cb800302c652b40668375033e03541ca823103de0af406b40cd846204440f782d303960004395870480e7137436f80f51e3201cc1df943f000617c478480cc829b02141698221010a05bc4ed814d04ce04bc2a486f50b86176c48f86170c320e542eb802b077d05be1698119163a062437a816f0bb622b2122c2bd1fde062406bc72b01ad04660ef85c30276086207acfc10d8e137436f9293007a178c33a82d3020e4c341df83c1072a0dd41c180d9030e046409d8fef0b862c8206cc733057602cc09780d7029902ce15d873301663fbc0c480d789ea170c40540b384320aec059403d807a019683c8010807b1b0401e84dd0dbe19d416980a3020e4a4c7e08581261a1b1c1e0837500ca1d7c06c88c70e5a035a032c5e30b7a170c03281ce81b31b043af81b9118e0ce406bd03b027d00f6122803d09ba3b9c5d18002807b52dc26e86df05a653947e08f19014e004435c86c723e6000ca5689730be23c242de803d1e6603bc06c84bf01ea3f6491c902f07260ca406b81ef072a29ec13e891e83a3000c7fe816103a107e605081a103f211f2123c143025a06744ed409b8422026c0f342458006175ca56424384ee000a120d049000508ee37a81de8473077c8f58188829304b408c814d160e04d2081c149020506360a081da8093175c02480e7803218340c640098012039a063c009018d069600481a48087002402140e9801203a204bc009012d02f600480bc83c700240f1400d8012003211bc009157508d6004862a84670024326413d801204f20a0c009028105260048148846300245cb416f801205ba117c00918b104560048114811f0024047422d80122afa044c009011108ae0048aaa84530024389422780122cf2112c009155d088e00482a6844300245eb421f8012535210ec00922d108660048a90842700245a0421180122e72107c0090e81082e0048ae6841300241d9420780122b32102c00915b5080e0048b668403002458741ff80122eda0fdc00916bd07de004860683df00245aa41eb80122e420f3c00916fd07960048ab683c3002459341df80122da20edc009162107560048ad6839f00245e041c180122f220dbc009168906d60048bb28367002458541a980122c520d1c00915e506560048a828327002453e418f80122a8a0c4c0091559060e0048aa882f7002454d417980122ac20a6c00916d5050e0048bb4826b002456c412f80122f1a096c009162504860048b9a823f0024586411180122e22086c0091779042e0048b62820700245dc40ff9f1a0b047ff8ecf065d012638f902300920484085407b85760ce439687f70ffe307c170830f03be0c32017c121024a01ec0174067971a019c54a40fb833e062207cc033006a364207bc027098a02e40d540e7883e484404b402b82d200aa071cccf196627b465640d9a2f63afa066c893097d031e5938b6301c62602025c1350ec90046001800916f2012c08680c7057a0042063c04b021a2c24066838d1f963f0c93d83bd0e1a175c0df86168023012c086807717520b4c07380c70b7a175c06c80111e3a2e7a063c04b05a6))) (q (q (ReplayFast.packedGroup 6 0xc400785bd005e0efc01e82d31e32186c30b8017038e02a406781c7004602540d58167025204042c581f6802f00f401783bf001e16f478c861b0c2e00cc223803100220244169801723ea2ff42b8825d245e0854053863f0cfe00b401286a90832211c01a807502ce011a01acaf9077e16f478c861b0c2e00cc22383c10b2e193c28880ed0336068401a8473007e01643de87c10f4a1fc40208db519fa36a46cc82a30211010695191a71b9500fe73e8ddd1cda349472f8d7b01e2010201ac3c10342066c04880351bbe39f47b48d7f1256133a01ac0590f7a1e946e78d711b7235944d28d9c8067058c01f401785a600bc04880330092005c57c800f0b7a186c018801107823a0c0ee87bb0f7a1f043d787b90f4a1fc401a8acb056a0adc36282650086066c001807703a634a46c88d711a022fa46dc8d6505aa4b14941817505521ccc27a9096808700bc0198af9002e3a0c0ee83c1001e00c42de861b0f761ebc01a861700860efa01ac447002216f40b381a1032e00d407680870d362fc402e80e308f20a0475e404992563a8c1258eee8067005c0178af9001e16f430b861b1e3200c400883c1077e00f4239804900da00fc0378ccd0066015c03081a11a1e018a030cbdf038500ce2de83c100c2108c01981a112b901be01e802f077e003c2de8f190c36185c0188017009201b401f801108e62be41e08383012219d40f685611a1248dc0eb93450cfe073428080ed033606842dc8d0f09a201643e087f100de40442658073056e050c58e811880e73bac6d482db1d3d01be0308bc500ad01b657c85bd0c2e186c00883bf00ea052c2c8816302ce018c9a284bb004e1bc405d884280c713442398ccd0066018402b88f704923aaa02bceeb18e63a7a024c031001e00bc2de86170c3602441df8049007a00bc0078031002e015c21a8af90b7a185c30d8f1900220f041df803f006a3334687803319c6077403087c1105a134c2508eed18e63a8202bc43500222be42de86170c363c641e083bf00c600fc01a8d0f006607740308249049e1f046988ead105a316a01ac1a10a6e03b432791f28067343c0ee87c1105a01b4019803500ae363c62d8cf680db343c0ee87bd0f4a1f0466685bd07820efc80888ab0996010c0cd800300ee074c0368d6f1cfe33fa036c76b25463732031c61b0c2e02441df804980ea16540b39399004e011e05c8043817606aa00bc02f001e16f430d8031002202441e0803d182e010c02380171592356c23b8473196a0124036806300ea165405c8027273101b68288e4680c700bc01e83bf001e16f478c861b0c2e00fc6b38031182e010c1e08047002e2b246ad801108e6012423b8cb503362be421a80630a22371c2118e531cdd018e2de861b0c2e111c01c8596809335ec21a8190808f00440b381a101da236c327853723e5010e0178c17001e16f430b861b1e320f041df803d029600fc68781a1067606f201fc1c50aca15b40fb4031801e16f40178091078200f4169846b0d92138ca7286d30db647049b980b524be066c0d08bfd1f2e2be40218031002e01b45648c171a46356c70f8e6f099a022c45a883f0296406c7c8806f017d00c6018805f02aa35e467d8db71ada128404c403195f20efc1ca81dd0f761f043dc882d0fe2011c26684d5220a00c40308c511c7200fc7768d4901e6069c15b808b093a05cc13282831491011e57c81dd0f821fc43df87bb204a02441698d4b1dde3abc71d80f91b8224ac6dc808b1cfe0adc079878503ea0ffc3b64043805e138c01e800f0b7a53948e0925f15f21b6c9b98f9705a602445fe83c10342066c364846b0086011c0ad81dd0f821fc40188acb1256340415a8003054641247488d9c80632be40ee87c1105a1354882806119fe36ac0d382a3000600c46cd4047805e11ac36484e3007a003c2de94e52382497c1e0819b03420b4c048937317fa1b6c7cb8043002e2b2460b8d5b06760642021c03302ae0b6c02180171592305c68e88b51c91010e16d815715f2024416981dd0f8220b43f8803f220a2b2c4958d35056a0a8c00180311d2d00fe7118d331d42100c15180031d2a00c68248e90801f00bc04883c1007a0b4c00785d909c6539436d91c126e6497c0d08bfd1f2e355457c8e3d13421c5c4948c7901924042007c003005e412403b80110122003c3438c2f07820e0c1ba83bf072a19d43af88c7118a40ec3ff813f05760364018851118fe0ce48cd915e806300bc1e08375002202440078687185e1d7c45f8f63209201dc1c183bf072a0b4c11c80890291003e008802f07820e0c1ba83bf072a0244169800f0b9a175c00190490d821d7c46288bf1ec608e411b8089065a052433f80c6801f003c01783c106ea02441df803d05a6186c30b8447009200c4010814b0b2a058c0b38003037e071c0d581050172009c012934507e640cc4b48c7912521c5c0c08f3724ed00c6169803d005e02441e0800f0092186c22386171e3201e4288804320ae411437880a70d4200fc0fb92bf008e00c201fc02f18f2034430b861b07820e0c1ba83bf007a0b4c82481bf038a071c08280ed034238f44948717030207746f087c10fe20ad4039803f0cce018c4b48f3717ce3c8a039cd1b160a045a021c61b00f21444068861707820e0c1df869d008641240df81c5038e3a440a880ed1a36) (ReplayFast.packedGroup 6 0x1dc11880070bb61bd4a3f8010802f000c0048007238e2e8a009c2d30456002410381ef03d64f34a18400f8012001c1a3834500d21bca004c0a3000e51fc379800f077e50f400b800900261834391816112aa06ac5458023219613940a240138012005c391800f287a001ca3f801b002606ac7ba80028027001ca3f83bf287a1c8c379860d077a13a427584dd00220b4c01d8165034208fc12d8257000613940e49311004e008c04192d7006e04a46df8f4917be0094009802d005e0ac493b8cd70e963372017ccef0e9633aa016c0590f821fc43de900d08f2036c90a80a51be60a0415a8eb905423a4a00dc00728fe003c1df943d002e1c8c00486f30c1a0ef4169814b052a0d440d0825b00060a540a584dd0022001c16981c92622009c011803702523d24288801b004b2fdc725874b015d006e02f805902ba053c4de87bd1c260f8c6574009800e1bcc00b860d0e46176c00783bd09ba51fc008816d032e00e400d80fb0a82438497d8029077a0dd461985a5001207540da81b7039e032c0e0401b8052001c0078017186651fc00883bd02da176c1ba85a50459005e00783bf1866001c37984dd28fe004416980190e42183c0b480d3002e303c0e8858b001611c411b40178c1e13740c5800327d2013c2c58ce8801f001c37984eb09ba51fc169801b0e42183c00792db076a519c49c80170b1601c47cc8024802f001c379801b0e42183c00783b528fe13ac16992db28ce24e4087825b01a600641ca84dd002200ac76d92f3004a05b400188d5037600b41698221000e51fc00880191a9e170c00b402d809604d41bc8919005d009601881ae801f001c379801b0e42183c26e947f078202440168f6b034200942c58595001e00c6a0a8002804b00941e08383046d0096003947f01221bcc0168a8b004a0f040d08f6b07060dd400d87210c1e00641ca84dd00220824a0a81632102003c0348d190b1608f4005826103e61b04196875f118a1fdc60f81e0805b00c400d83c10706024400c8395000e51fc0088765057a00b44348192806300c401e83c10706024400d8019072a001ca3f801105a6170c0ef8017022a05fc6a3403187820e0c1ba8091000e1bcc00d87210c1e0e54a3f80110d821d7c19688c50fee00c201ec3c107060dd404880070de6006c390860f00320e54a3f801100161b043af88c5117e1fdc7b182371eaa00c60f08339183e08646728ef08037000c00386f30c1a1c8c2ed839509d213aca3f801105a6235403b84e50036043c01e83c10076519c1108030807b006c08780770e46001c379860d09ca23542ed839528fe00441ba838f0063001c00482bd005e21a48f585c30016203c3fb82e303e607f4979812e805f1b040c3802f0b860622017c2bd0672457a00dc1bf0e46001c379860d09ca01dc46a85db072a1324a3f8011035a06ac1ba838f01422a2c01386c100120af400d8187005e002c3af80531fe500be003947f071e1bcc545802706ea13a426e84c9002214442a083f50c5e00bc03d8834805f1b0405081f91fae112c550401ba8fe004436086f304ce21a41ad800b102215043f29465006d002611d8202800f00a40178007001205a41a387210072006a00fd43d02b2082200dc02f001201f4003834702d21c84083808f11aa176c85b80110dce1324095816500ea0cd401e867505a6006c07e800d074e22e449c81ab06ea05b42d28225031206d40e7878b08962fac097867f0381006e081800b0d8208b410e809710660dd4050801a8013001c12f8335005e00f433a82d306a201a4042801f0b7a17342eb85d9002200c4110822903e21d7c1cf88bf077a218c0cf93ab0056002430c821f0bb6427c0e7872b0b0606e2018c25f287a2ca4001401f800e097c034802f1e32186c0778035002200c433f802905a60d4422380c10b02021419a803d0cea088400f81b503fe170c39481b8806b02d424a401f8cea00f40038335005e0b4c12f8351010a01a430d8581088e030401480310cfe415c36980330c2e176c00f818902f2064c09980030666060a00fc675007a001c19a802f05a6097c1a8808500d2186c2c08447018200a4018867f20ae1b4c01982bd006a07541028729003d00d633a8007066a097c034861b0b0200a4018867f0c2e00d40e090030072073a01ac03d000e00bc169825f06a201a430d84470c2e176c077819d0006170c1998011023601e2019c21903f6077c3b289810e521b0c22882650c4230b2018c029005e0b4c003825f06a201a430d84470182185c2ed8085007a19d481f80df0d7200441108031029a00d419180330446162c1014033805e19d458e81890066064a01ac12f026a170c12340338b863ed2018c02f007a19d40c781fb163a050a003c029005e0904003401783be04bca298188801f3b840a281d90355001e01783c1070600c4008800f0016005c27585bd012200cc01f80f7000e00fc0188011001e002c00b85bd011e3f7401a403f806600bc0188011001e002c2de83bf116200d42ca816b038a185201ac01709d600c4008800f005e0f041c180910cea193c2e1812f006a2a9c58e8b64806b00c4008800f0b8600bc1e0838306ea0efc1ca80910cea02cc1228b20806700bc1e0838300620044007800b002e13ac1ba80910cea043c092864f0b8604bc578887b031100b62e181d4802f)) (q (ReplayFast.packedGroup 5 0x40058335000a047c04685d70c060304275899b032a1bcc2c0858b0cea0804801872b03521d4c7d98009116d002e001800700020f04005800f0482082a005c001000e001408f844b08a2004400581da801f00040038003077e0e541e08383034602440ca826706ea3e8c40886c3276206a47d98009825a0fe40f24005800e00042888009000a06ca004c001000e178c7e086c70319001600080070a22001402a8001000e00242e085c503b6004402d801928fe539485b82010bb619d436d858109de313c0d440098002001c288800903b6016c00c82010bb6160c395800f0442065485c88c51096214c88f8bf507ae06a422d86db1f661cf400888450259003e001800100b60244060802b09d20142004c0070006000428881410012030427486850de5002600080070a2205047d981a908a2068c110819521721b0c09b40058156000a000c003071a451c7e58199066a1c3478c86f31dce041c33a858101de2e2c00485cd0bae17640f8872300220e1436080050da61b6c1168237017a089c0198269046a00540008649042500160018fcb0e1a1bcc8a38107088e0d2482b80090e4603bc78c81f1070a0e342eb85cd0b7a3b9c5c58199045a08dc113800503c604347da810a800b000c7e5870d0de6451c08384470692415c09180090bae0d2c3a280450de21a8478c8ee701de07c4002838d0d9a17645e7817d0e3a13b400885bd0b0219d40cc90ad045d00260019147071a0ef40cc820900063f2c3868617228e041c1c683bd0bda06fc37f86cc800b02b40618177013d000e00183750012028c1608917000a1b2c10680690102331c07540058006002400282328007000c066400b8b96066c7d640038146002400184e30bb241e40f3800b0222003c009858100721842009c45121a23d2c432884b09e2170427185d90a3e0f5c089400f800e0024001859908a20c0403281a50b023d2c87a86fb10ca1aec361916310a61564033400b8582138c2ec812700ca00742ca8593004200d405a86b311861244249873d11ad000e004800503de00a411880030a92028c00886c1001200a42e184f50dea051c2ed804d034a231c46284dd295a25cc42582070bae1604015813104d22d8408885210422043c39e920b01fd000e0f7802903d608c400886c100520024a4b800b0ebe231c051811107ee05b400193ab040e0e541348b610dee4f5c04d400981ba001e00180070012003c8244007800601dc1698231002e08ac00385490bda51dc0088147117e3d8c0f782bd040e4024009400783d60b4c00b822b000601dc1188007003651dc00886f5227a000c03b81a480370b4c00b822b0006) (ReplayFast.packedGroup 3 0x280030002001c08f85d7001206cc26e85e320f244f4a4c94ab0cc2185c0ed80110cea08042c085db21421bd4395886506ea21e4a2a83c08013001c0008003000a047c04685d700160034301800909d6112c08d8010801b001c0008003000a047c0078013032a003403b801e8027001c0008005023e003c2eb8615002600e410040138002001c13d8005023e003c4bf80110bae185424d854900261f8401481da8027000400183750442235403581f6801f000c00080070016001408f808d0bae4c342ca858b0de651fc0728201099218340088229032a00640ed84f50bba1f842e18833050a3c42004c003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29143 : (runProg 6 (evenMask 217) (s29143,get4 s29143 0) p29143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h80 h87 h88 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have good : Claims4 f s29143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z4941 u15 15),Z887,Z887⟩,⟨Z1782,Z6262,Z1782,Z1782⟩,⟨Z2445,(R Z7233 u88 88),Z2445,Z2445⟩⟩,⟨⟨(R u68 Z174 68),Z3784,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,Z5080,Z1088,Z1088⟩,⟨Z1949,Z6646,Z1949,Z1949⟩,⟨(R u120 Z2698 120),(R Z7463 u80 80),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4158,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5347 u32 32),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6895,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7665 u88 88),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4467 u32 32) u63 63),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1528,(R Z5608 u32 32),Z1528,Z1528⟩,⟨Z2242,(R Z7077 u80 80),Z2242,Z2242⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R (R Z4965 u15 15) u63 63),Z930,Z930⟩,⟨(R u4 Z1822 4),Z6386,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7308 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3833,Z228,Z228⟩,⟨Z1134,Z5140,Z1134,Z1134⟩,⟨Z1984,Z6745,Z1984,Z1984⟩,⟨(R u117 Z2739 117),(R Z7505 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4230 u87 87),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨(R Z2159 u58 58),(R (R Z6934 u80 80) u88 88),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2981 121),Z7706,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4572,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1586,Z5666,Z1586,Z1586⟩,⟨Z2308,Z7105,Z2308,Z2308⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4986 u15 15) u32 32),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),(R Z6473 u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2602,(R (R Z7399 u80 80) u88 88),Z2602,Z2602⟩⟩,⟨⟨(R Z306 u15 15),Z3874,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1265 121),(R (R Z5234 u63 63) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2025,(R Z6788 u80 80),Z2025,Z2025⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7546,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z540,(R Z4318 u32 32),Z540,Z540⟩,⟨Z1422,(R Z5472 u63 63),Z1422,Z1422⟩,⟨Z2184,(R Z6976 u88 88),Z2184,Z2184⟩,⟨(R Z3050 u124 124),Z7825,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z748,(R Z4705 u63 63),Z748,Z748⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5795 u63 63),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u62 Z2354 62),Z7152,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3730,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1018 u88 88),(R Z5015 u15 15),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u117 Z1911 117),Z6538,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2645,(R (R Z7427 u80 80) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z351 4),(R Z4076 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1311 u58 58),Z5315,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u120 Z2066 120),Z6832,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2843 117),Z7603,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4420 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u61 61),Z5542,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2220,(R Z7041 u88 88),Z2220,Z2220⟩,Z3256⟩,⟨⟨(R u1 Z817 1),(R (R Z4921 u15 15) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z6110 u80 80),Z1729,Z1729⟩,⟨(R u112 Z2428 112),(R Z7197 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z4946 u15 15),Z897,Z897⟩,⟨Z1790,(R Z6309 u80 80),Z1790,Z1790⟩,⟨(R u112 Z2481 112),Z7241,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3791,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1098,Z5093,Z1098,Z1098⟩,⟨Z1962,Z6682,Z1962,Z1962⟩,⟨(R Z2716 u124 124),(R Z7470 u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4185 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1349,(R Z5362 u63 63),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6904,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z7671 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z638,Z4496,Z638,Z638⟩,⟨(R u78 Z1534 78),(R (R Z5616 u32 32) u63 63),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2264 u48 48),Z7082,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z941,(R Z4969 u15 15),Z941,Z941⟩,⟨(R u4 Z1831 4),Z6410,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7328,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3840,Z251,Z251⟩,⟨Z1139,(R Z5164 u63 63),Z1139,Z1139⟩,⟨Z1995,Z6753,Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z7512,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z490,Z4254,Z490,Z490⟩,⟨Z1388,(R Z5431 u32 32),Z1388,Z1388⟩,⟨Z2164,(R Z6940 u80 80),Z2164,Z2164⟩,⟨(R u60 (R u57 Z3001 57) 60),Z7714,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4588 u63 63),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1595,(R Z5686 u63 63),Z1595,Z1595⟩,⟨(R Z2321 u61 61),(R Z7110 u88 88),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R Z4993 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z6481 u88 88),Z1871,Z1871⟩,⟨Z2609,(R Z7404 u80 80),Z2609,Z2609⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R u121 Z1274 121),(R (R Z5239 u32 32) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6798,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7570 u88 88),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z545,Z4338,Z545,Z545⟩,⟨Z1431,(R Z5502 u63 63),Z1431,Z1431⟩,⟨Z2189,Z6985,Z2189,Z2189⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z752 u80 80),(R Z4905 u15 15),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1689 65),(R Z5831 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2375 112),(R Z7176 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3483⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z5023 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,Z6553,Z1919,Z1919⟩,⟨Z2649,(R (R Z7431 u80 80) u88 88),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z367 68),(R Z4098 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z5327 u32 32),Z1322,Z1322⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6856,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u120 Z2897 120),(R Z7633 u88 88),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4430 u32 32),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1490,(R Z5565 u63 63),Z1490,Z1490⟩,⟨Z2224,Z7049,Z2224,Z2224⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z843 65),(R (R Z4925 u15 15) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1741,Z6145,Z1741,Z1741⟩,⟨(R u112 Z2432 112),Z7209,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,(R (R Z4953 u15 15) u32 32),Z905,Z905⟩,⟨Z1803,(R Z6334 u80 80),Z1803,Z1803⟩,⟨(R (R u112 Z2501 112) u128 128),Z7261,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1119,(R Z5114 u63 63),Z1119,Z1119⟩,⟨Z1972,(R Z6716 u80 80),Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z7490,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z450,(R Z4190 u87 87),Z450,Z450⟩,⟨Z1368,(R Z5396 u63 63),Z1368,Z1368⟩,⟨Z2136,Z6913,Z2136,Z2136⟩,⟨(R u121 Z2938 121),(R Z7682 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,(R Z4512 u63 63),Z645,Z645⟩,⟨(R u78 Z1543 78),(R (R Z5624 u32 32) u63 63),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 Z2275 112),Z7089,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3651,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z952,(R Z4974 u15 15),Z952,Z952⟩,⟨(R u4 Z1837 4),Z6434,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2573,(R Z7336 u88 88),Z2573,Z2573⟩⟩,⟨⟨(R u78 Z263 78),Z3859,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),(R Z5186 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2005,(R Z6767 u88 88),Z2005,Z2005⟩,⟨(R u117 Z2748 117),Z7518,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,Z4274,Z517,Z517⟩,⟨Z1392,(R Z5437 u32 32),Z1392,Z1392⟩,⟨Z2173,Z6948,Z2173,Z2173⟩,⟨(R u57 Z3014 57),Z7737,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4618 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1604 u87 87),(R Z5724 u63 63),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2336,(R Z7115 u88 88),Z2336,Z2336⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3716,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z989 4),(R (R Z5001 u15 15) u63 63),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6505,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2618,(R Z7409 u80 80),Z2618,Z2618⟩⟩,⟨⟨Z334,(R (R Z4054 u15 15) u87 87),Z334,Z334⟩,⟨Z1282,(R (R Z5267 u63 63) u87 87),Z1282,Z1282⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6818 u88 88),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u117 Z2789 117),(R Z7575 u88 88),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4368 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u124 124),(R Z5513 u32 32),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2202,Z7004,Z2202,Z2202⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z756 u80 80),(R Z4909 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u65 Z1700 65),Z5985,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u78 Z2381 78),Z7184,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R Z5031 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1933,Z6602,Z1933,Z1933⟩,⟨Z2663,(R Z7438 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4120 u15 15) u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,Z5332,Z1329,Z1329⟩,⟨(R u57 Z2089 57),Z6865,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z7639 u88 88),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z619,(R Z4440 u32 32),Z619,Z619⟩,⟨Z1498,(R Z5588 u32 32),Z1498,Z1498⟩,⟨Z2233,Z7062,Z2233,Z2233⟩,Z3321⟩,⟨⟨Z859,(R (R Z4929 u15 15) u87 87),Z859,Z859⟩,⟨Z1755,(R Z6186 u88 88),Z1755,Z1755⟩,⟨(R u112 Z2436 112),Z7223,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z914,(R Z4957 u15 15),Z914,Z914⟩,⟨Z1814,Z6358,Z1814,Z1814⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7283,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3808,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1125 u88 88),(R Z5122 u32 32),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1976,(R Z6733 u80 80),Z1976,Z1976⟩,⟨(R u53 Z2735 53),Z7497,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z464,(R Z4206 u87 87),Z464,Z464⟩,⟨Z1374,Z5419,Z1374,Z1374⟩,⟨Z2149,Z6923,Z2149,Z2149⟩,⟨(R u121 Z2943 121),Z7699,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4556,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1580,(R Z5638 u32 32),Z1580,Z1580⟩,⟨Z2295,Z7099,Z2295,Z2295⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3677,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,(R (R Z4981 u15 15) u32 32),Z967,Z967⟩,⟨(R u68 Z1853 68),(R Z6453 u88 88),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2585 u58 58),Z7346,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨Z1235,(R (R Z5209 u32 32) u87 87),Z1235,Z1235⟩,⟨Z2012,(R Z6782 u80 80),Z2012,Z2012⟩,⟨Z2753,Z7531,Z2753,Z2753⟩⟩,⟨⟨Z529,(R Z4310 u63 63),Z529,Z529⟩,⟨(R u60 Z1398 60),(R Z5453 u63 63),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2178,Z6966,Z2178,Z2178⟩,⟨(R u121 Z3038 121),Z7801,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z744,(R Z4648 u63 63),Z744,Z744⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5760 u63 63),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2346,Z7122,Z2346,Z2346⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5007 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6521,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2623,(R Z7421 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z341 4),(R Z4064 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R (R Z5302 u63 63) u87 87),Z1300,Z1300⟩,⟨(R u120 Z2059 120),(R Z6825 u88 88),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2822 53),Z7584,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4388,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1455,Z5523,Z1455,Z1455⟩,⟨Z2212,Z7031,Z2212,Z2212⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4913 u15 15),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1718,Z6046,Z1718,Z1718⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7191 u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1070 u87 87),(R (R Z5050 u15 15) u63 63),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1942,Z6618,Z1942,Z1942⟩,⟨(R u60 Z2680 60),(R Z7454 u80 80),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R Z5342 u32 32),Z1337,Z1337⟩,⟨(R u57 Z2100 57),(R Z6889 u88 88),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R Z7656 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4450 u32 32),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u62 Z1507 62),(R (R Z5597 u32 32) u63 63),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2238,(R Z7072 u80 80),Z2238,Z2238⟩,Z3335⟩,⟨⟨Z875,(R Z4937 u15 15),Z875,Z875⟩,⟨Z1763,Z6226,Z1763,Z1763⟩,⟨Z2440,(R Z7229 u88 88),Z2440,Z2440⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R Z4942 u15 15),Z888,Z888⟩,⟨Z1787,Z6273,Z1787,Z1787⟩,⟨Z2446,(R Z7234 u88 88),Z2446,Z2446⟩⟩,⟨⟨Z175,Z3786,Z175,Z175⟩,⟨Z1089,(R Z5087 u63 63),Z1089,Z1089⟩,⟨Z1954,Z6666,Z1954,Z1954⟩,⟨(R u120 Z2699 120),(R Z7464 u80 80),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4160,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1344,(R (R Z5351 u32 32) u63 63),Z1344,Z1344⟩,⟨(R u121 Z2119 121),Z6897,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2930 121),(R Z7667 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4468 u32 32) u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1529 78),(R Z5609 u32 32),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u60 Z2245 60),(R Z7078 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R (R Z4966 u15 15) u32 32),Z935,Z935⟩,⟨(R u4 Z1825 4),Z6394,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7313,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z244,Z3835,Z244,Z244⟩,⟨Z1135,(R Z5147 u63 63),Z1135,Z1135⟩,⟨Z1985,(R Z6749 u80 80),Z1985,Z1985⟩,⟨(R u117 Z2740 117),(R Z7506 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4234 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,Z5425,Z1384,Z1384⟩,⟨(R Z2161 u58 58),(R Z6935 u80 80),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2982 121),Z7708,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4585 u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1589,Z5667,Z1589,Z1589⟩,⟨(R Z2316 u61 61),(R Z7107 u88 88),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4990 u15 15) u32 32) u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z6474 u88 88),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2606,(R Z7400 u80 80),Z2606,Z2606⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨(R u121 Z1268 121),(R (R Z5235 u32 32) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,(R Z6789 u80 80),Z2026,Z2026⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7548,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨Z1423,(R Z5480 u63 63),Z1423,Z1423⟩,⟨Z2185,(R Z6978 u88 88),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7844,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z749,(R Z4706 u63 63),Z749,Z749⟩,⟨Z1659,(R Z5806 u63 63),Z1659,Z1659⟩,⟨(R u62 Z2356 62),Z7154,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3473⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R Z5016 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z6541,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2646,(R (R Z7428 u80 80) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z352 4),(R Z4080 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1313 u58 58),Z5316,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6833,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u117 Z2844 117),Z7612,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4422 u32 32),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,(R Z5550 u63 63),Z1474,Z1474⟩,⟨Z2221,Z7042,Z2221,Z2221⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z819 1),(R (R Z4922 u15 15) u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1734,(R Z6122 u88 88),Z1734,Z1734⟩,⟨(R u112 Z2429 112),(R Z7198 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R Z4947 u15 15),Z899,Z899⟩,⟨Z1791,(R Z6318 u80 80),Z1791,Z1791⟩,⟨(R u112 Z2482 112),Z7242,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3792,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨Z1963,Z6689,Z1963,Z1963⟩,⟨(R u53 Z2722 53),(R Z7475 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1359,(R Z5372 u63 63),Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z6906,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z7674 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z639,(R Z4509 u63 63),Z639,Z639⟩,⟨Z1537,(R Z5617 u32 32),Z1537,Z1537⟩,⟨(R u112 Z2269 112),(R Z7083 u88 88),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z4970 u15 15),Z942,Z942⟩,⟨(R u4 Z1833 4),Z6418,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7332 u88 88),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3841,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1146,Z5166,Z1146,Z1146⟩,⟨Z1998,Z6755,Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z7514,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z493,Z4258,Z493,Z493⟩,⟨Z1389,(R Z5432 u32 32),Z1389,Z1389⟩,⟨Z2166,(R Z6942 u80 80),Z2166,Z2166⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7719,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4592,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1598,(R Z5697 u63 63),Z1598,Z1598⟩,⟨Z2323,(R Z7111 u88 88),Z2323,Z2323⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4994 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),(R Z6482 u88 88),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2610,(R Z7405 u80 80),Z2610,Z2610⟩⟩,⟨⟨(R Z330 u87 87),Z3879,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1276 121),(R (R Z5241 u32 32) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2031,Z6799,Z2031,Z2031⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7571 u88 88),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z546,Z4346,Z546,Z546⟩,⟨Z1432,(R Z5509 u32 32),Z1432,Z1432⟩,⟨Z2194,Z6986,Z2194,Z2194⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R Z753 u80 80),(R Z4906 u15 15),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5856 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2376 112),Z7180,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1041 53),(R Z5024 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,Z6557,Z1924,Z1924⟩,⟨Z2660,(R Z7434 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z373 68),(R Z4101 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5328,Z1325,Z1325⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6858,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7635 u88 88),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4432 u32 32),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1495,(R Z5576 u63 63),Z1495,Z1495⟩,⟨Z2225,(R Z7056 u88 88),Z2225,Z2225⟩,Z3263⟩,⟨⟨(R u65 Z845 65),(R (R Z4926 u15 15) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6150,Z1744,Z1744⟩,⟨(R u112 Z2433 112),Z7211,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R Z4954 u15 15),Z908,Z908⟩,⟨Z1805,(R Z6336 u80 80),Z1805,Z1805⟩,⟨(R u112 (R Z2502 u80 80) 112),Z7267,(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1121,(R Z5115 u32 32),Z1121,Z1121⟩,⟨Z1973,(R Z6719 u88 88),Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z7493,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z456,(R Z4194 u87 87),Z456,Z456⟩,⟨Z1369,(R Z5407 u63 63),Z1369,Z1369⟩,⟨Z2140,Z6915,Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z7688,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z651,Z4520,Z651,Z651⟩,⟨(R Z1548 u126 126),(R Z5626 u32 32),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u112 Z2279 112),Z7091,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3671,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R (R Z4978 u15 15) u63 63),Z958,Z958⟩,⟨(R u4 Z1838 4),Z6442,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,(R Z7337 u88 88),Z2576,Z2576⟩⟩,⟨⟨(R u78 Z268 78),Z3860,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1205 u56 56),(R Z5194 u87 87),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2008,Z6773,Z2008,Z2008⟩,⟨(R u117 Z2749 117),Z7523,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4290,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1393,(R Z5438 u32 32),Z1393,Z1393⟩,⟨Z2174,Z6952,Z2174,Z2174⟩,⟨(R u57 Z3015 57),Z7744,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4620 u63 63),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1605 u87 87),(R Z5731 u63 63),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2342,(R Z7116 u88 88),Z2342,Z2342⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3719,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z990 4),(R Z5002 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1887 53),Z6517,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2620,(R (R Z7411 u80 80) u88 88),Z2620,Z2620⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4056 u15 15) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5276 u63 63) u87 87),Z1288,Z1288⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6821 u88 88),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z2806,Z7578,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z555 4),(R Z4370 u32 32),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1445 u124 124),(R Z5516 u32 32),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2206,Z7005,Z2206,Z2206⟩,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4910 u15 15),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1703 65),Z5989,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u78 Z2383 78),(R Z7188 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R (R Z5035 u15 15) u63 63),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1935,Z6606,Z1935,Z1935⟩,⟨Z2665,(R Z7440 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4122 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R Z5339 u63 63),Z1330,Z1330⟩,⟨(R u57 Z2093 57),Z6884,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z7640 u88 88),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4446 u32 32),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1499,(R Z5589 u32 32),Z1499,Z1499⟩,⟨Z2235,(R Z7068 u80 80),Z2235,Z2235⟩,Z3323⟩,⟨⟨Z864,(R (R Z4931 u15 15) u87 87),Z864,Z864⟩,⟨Z1760,Z6193,Z1760,Z1760⟩,⟨(R u112 Z2437 112),Z7225,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3621,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R Z4958 u15 15),Z915,Z915⟩,⟨Z1815,Z6361,Z1815,Z1815⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7287,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3809,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1126 u88 88),(R (R Z5126 u32 32) u63 63),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1977,Z6734,Z1977,Z1977⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7501 u88 88),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4214 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨Z2151,Z6928,Z2151,Z2151⟩,⟨(R u121 Z2944 121),Z7700,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4566,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1582,(R (R Z5642 u32 32) u63 63),Z1582,Z1582⟩,⟨Z2296,Z7100,Z2296,Z2296⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z4982 u15 15) u32 32),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1854 68),(R Z6462 u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,Z7347,Z2598,Z2598⟩⟩,⟨⟨(R Z302 u15 15),Z3866,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1239 57),(R (R Z5221 u63 63) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2020,(R Z6785 u80 80),Z2020,Z2020⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7534,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z532,(R Z4311 u63 63),Z532,Z532⟩,⟨(R u60 Z1410 60),Z5454,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2180,Z6967,Z2180,Z2180⟩,⟨(R u121 Z3039 121),Z7808,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z745,Z4674,Z745,Z745⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5767 u63 63),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2347,Z7124,Z2347,Z2347⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3726,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z5011 u15 15) u63 63),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z6526,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,(R (R Z7423 u80 80) u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z345 4),(R Z4066 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R (R Z5306 u63 63) u87 87),Z1302,Z1302⟩,⟨(R u112 Z2061 112),(R Z6826 u88 88),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7586,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4390,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u61 61),(R Z5531 u63 63),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2216,(R Z7038 u80 80),Z2216,Z2216⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4915 u15 15),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1720,(R Z6054 u88 88),Z1720,Z1720⟩,⟨Z2401,(R Z7193 u80 80),Z2401,Z2401⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1076,(R (R Z5060 u32 32) u87 87),Z1076,Z1076⟩,⟨Z1945,Z6622,Z1945,Z1945⟩,⟨(R u60 Z2681 60),(R Z7456 u80 80),(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4138 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5343 u32 32),Z1338,Z1338⟩,⟨(R u57 Z2102 57),Z6890,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R Z7660 u88 88),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4452 u32 32),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u62 Z1509 62),(R Z5598 u32 32),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2239,(R Z7074 u80 80),Z2239,Z2239⟩,Z3337⟩,⟨⟨Z879,(R Z4938 u15 15),Z879,Z879⟩,⟨Z1764,(R Z6245 u88 88),Z1764,Z1764⟩,⟨Z2441,(R Z7230 u88 88),Z2441,Z2441⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z891,(R Z4943 u15 15),Z891,Z891⟩,⟨Z1788,(R Z6305 u80 80),Z1788,Z1788⟩,⟨Z2447,(R Z7235 u88 88),Z2447,Z2447⟩⟩,⟨⟨(R u1 Z176 1),Z3787,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,(R Z5089 u32 32),Z1090,Z1090⟩,⟨Z1957,Z6674,Z1957,Z1957⟩,⟨(R u120 Z2704 120),(R Z7466 u80 80),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1346,Z5354,Z1346,Z1346⟩,⟨(R u121 Z2121 121),(R Z6902 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),(R Z7669 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4480,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1531,(R Z5611 u32 32),Z1531,Z1531⟩,⟨(R u60 Z2250 60),(R Z7079 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z4967 u15 15),Z938,Z938⟩,⟨(R u4 Z1827 4),Z6406,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7320 u88 88),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3837,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1137,(R Z5156 u63 63),Z1137,Z1137⟩,⟨Z1986,Z6750,Z1986,Z1986⟩,⟨(R u117 Z2741 117),(R Z7508 u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4250 u63 63) u87 87),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨(R Z2162 u58 58),(R Z6938 u80 80),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7709,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4586 u63 63),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1591,(R Z5671 u63 63),Z1591,Z1591⟩,⟨(R Z2319 u61 61),(R Z7108 u88 88),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R Z4991 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),(R Z6478 u88 88),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,(R Z7401 u80 80),Z2607,Z2607⟩⟩,⟨⟨Z316,Z3876,Z316,Z316⟩,⟨(R u121 Z1270 121),(R (R Z5237 u32 32) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,(R Z6791 u80 80),Z2027,Z2027⟩,⟨(R u53 Z2763 53),Z7553,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z543,Z4330,Z543,Z543⟩,⟨Z1425,(R Z5487 u63 63),Z1425,Z1425⟩,⟨Z2187,(R Z6979 u88 88),Z2187,Z2187⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z750,(R Z4708 u63 63),Z750,Z750⟩,⟨(R u1 Z1663 1),(R Z5810 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z7159,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R (R Z5020 u15 15) u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z6545,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2647,(R (R Z7429 u80 80) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z353 4),(R Z4088 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5318,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z6835,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2846 117),Z7619,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4424 u32 32),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨Z2222,Z7047,Z2222,Z2222⟩,(R Z3259 u128 128)⟩,⟨⟨Z833,(R (R Z4923 u15 15) u87 87),Z833,Z833⟩,⟨Z1735,Z6129,Z1735,Z1735⟩,⟨(R u112 Z2430 112),(R Z7200 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z901,(R (R Z4951 u15 15) u63 63),Z901,Z901⟩,⟨Z1797,(R Z6329 u80 80),Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z7244,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,(R Z5101 u63 63),Z1108,Z1108⟩,⟨Z1968,Z6694,Z1968,Z1968⟩,⟨(R u53 Z2724 53),(R Z7479 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z436,(R Z4187 u63 63),Z436,Z436⟩,⟨Z1363,(R Z5381 u63 63),Z1363,Z1363⟩,⟨(R u121 Z2128 121),Z6908,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),(R Z7675 u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z640,(R Z4510 u63 63),Z640,Z640⟩,⟨(R u78 Z1538 78),(R Z5619 u32 32),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2272,Z7087,Z2272,Z2272⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,(R Z4971 u15 15),Z945,Z945⟩,⟨(R u4 Z1834 4),Z6422,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7334 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3854,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1147,(R Z5171 u63 63),Z1147,Z1147⟩,⟨Z2003,Z6758,Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z7515,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4262 u32 32),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1390,(R Z5434 u32 32),Z1390,Z1390⟩,⟨Z2167,(R Z6944 u80 80),Z2167,Z2167⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7727,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4600,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1600 u87 87),(R Z5701 u63 63),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2325,(R Z7112 u88 88),Z2325,Z2325⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4996 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6493,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2611,(R Z7407 u80 80),Z2611,Z2611⟩⟩,⟨⟨(R Z332 u87 87),Z3881,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1279 121),(R (R (R Z5246 u32 32) u63 63) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6801,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u117 Z2785 117),(R Z7572 u88 88),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4350,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1442 u124 124),(R Z5510 u32 32),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2196,Z6988,Z2196,Z2196⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R Z754 u80 80),(R Z4907 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),Z5914,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7181,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3745,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R (R Z5028 u15 15) u63 63),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1929,Z6561,Z1929,Z1929⟩,⟨Z2661,(R Z7436 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z4104 u15 15),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1327,Z5329,Z1327,Z1327⟩,⟨Z2083,Z6859,Z2083,Z2083⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z7636 u88 88),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z599,(R Z4436 u32 32),Z599,Z599⟩,⟨Z1496,(R Z5580 u63 63),Z1496,Z1496⟩,⟨Z2228,Z7057,Z2228,Z2228⟩,Z3317⟩,⟨⟨(R u65 Z849 65),(R (R Z4927 u15 15) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6154,Z1746,Z1746⟩,⟨(R u112 Z2434 112),(R Z7215 u88 88),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R Z4955 u15 15),Z911,Z911⟩,⟨Z1808,Z6350,Z1808,Z1808⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7274,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3805,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1122,(R Z5118 u32 32),Z1122,Z1122⟩,⟨Z1974,Z6726,Z1974,Z1974⟩,⟨(R u53 Z2731 53),Z7494,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4198 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,(R Z5411 u63 63),Z1370,Z1370⟩,⟨Z2145,Z6919,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z7693,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4550 u63 63),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R Z5627 u32 32),Z1553,Z1553⟩,⟨(R u112 Z2281 112),Z7092,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3674,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z964 u87 87),(R (R Z4979 u15 15) u32 32),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1848 68),(R Z6449 u88 88),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2581 u58 58),(R Z7339 u88 88),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u78 Z269 78),Z3861,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5195 u32 32) u87 87),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2009,(R Z6779 u80 80),Z2009,Z2009⟩,⟨(R u117 Z2751 117),Z7525,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z519 u15 15),Z4294,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1394,(R (R Z5442 u32 32) u63 63),Z1394,Z1394⟩,⟨Z2176,Z6953,Z2176,Z2176⟩,⟨(R u121 Z3036 121),Z7780,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z742,Z4626,Z742,Z742⟩,⟨Z1633,(R Z5742 u63 63),Z1633,Z1633⟩,⟨Z2344,Z7120,Z2344,Z2344⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R Z5003 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z6518,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2621,(R Z7412 u80 80),Z2621,Z2621⟩⟩,⟨⟨(R u4 Z339 4),(R Z4058 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R (R Z5284 u63 63) u87 87),Z1290,Z1290⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6823 u88 88),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u53 Z2818 53),Z7580,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4372 u32 32),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1446 u124 124),(R (R Z5520 u32 32) u63 63),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2207,Z7018,Z2207,Z2207⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4911 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R u112 Z2385 112),(R Z7189 u80 80),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z5042 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6610,Z1937,Z1937⟩,⟨Z2666,(R Z7441 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z395 1),Z4126,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1335,(R Z5340 u32 32),Z1335,Z1335⟩,⟨(R u57 Z2095 57),(R Z6886 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z7648 u88 88),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4448 u32 32),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1500,(R Z5590 u32 32),Z1500,Z1500⟩,⟨Z2236,(R (R Z7070 u80 80) u88 88),Z2236,Z2236⟩,Z3325⟩,⟨⟨Z869,(R (R Z4932 u15 15) u87 87),Z869,Z869⟩,⟨Z1761,Z6202,Z1761,Z1761⟩,⟨Z2438,(R Z7227 u88 88),Z2438,Z2438⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R Z4960 u15 15),Z916,Z916⟩,⟨Z1816,Z6362,Z1816,Z1816⟩,⟨Z2507,(R (R Z7295 u80 80) u88 88),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z219 65),Z3823,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,Z5130,Z1127,Z1127⟩,⟨Z1981,Z6737,Z1981,Z1981⟩,⟨(R u117 Z2737 117),(R Z7502 u88 88),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4220 u87 87),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1377,Z5421,Z1377,Z1377⟩,⟨Z2154,(R Z6932 u80 80),Z2154,Z2154⟩,⟨(R u121 Z2945 121),Z7701,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4568,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1583,(R (R Z5646 u32 32) u63 63),Z1583,Z1583⟩,⟨Z2299,Z7101,Z2299,Z2299⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z4983 u15 15) u32 32),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1857 68),(R Z6466 u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2600,Z7349,Z2600,Z2600⟩⟩,⟨⟨(R Z303 u15 15),Z3868,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5222 u32 32) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2021,(R Z6786 u80 80),Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7540,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z535,(R Z4312 u63 63),Z535,Z535⟩,⟨(R Z1415 u32 32),(R Z5463 u63 63),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2182,(R Z6971 u88 88),Z2182,Z2182⟩,⟨(R u121 Z3040 121),Z7813,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z746,(R Z4690 u63 63),Z746,Z746⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5778 u63 63),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2348,Z7126,Z2348,Z2348⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3727,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z5012 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z6533,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,(R (R Z7425 u80 80) u88 88),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z346 4),(R Z4068 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,Z5313,Z1305,Z1305⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6827 u88 88),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7593,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4398,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u61 61),Z5532,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2217,Z7039,Z2217,Z2217⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4916 u15 15),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1724,Z6061,Z1724,Z1724⟩,⟨Z2412,(R Z7194 u80 80),Z2412,Z2412⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1077,(R (R Z5072 u63 63) u87 87),Z1077,Z1077⟩,⟨Z1947,Z6634,Z1947,Z1947⟩,⟨(R Z2689 u56 56),(R Z7461 u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4140 u32 32),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5344 u32 32),Z1339,Z1339⟩,⟨(R u121 Z2112 121),Z6893,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2926 57),(R Z7661 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4465 u32 32) u63 63),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 Z1518 62),(R Z5602 u32 32),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2240,(R Z7075 u80 80),Z2240,Z2240⟩,Z3339⟩,⟨⟨Z882,(R (R Z4939 u15 15) u32 32),Z882,Z882⟩,⟨Z1765,(R Z6246 u88 88),Z1765,Z1765⟩,⟨Z2443,(R Z7231 u88 88),Z2443,Z2443⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,(R Z4944 u15 15),Z894,Z894⟩,⟨Z1789,(R Z6306 u80 80),Z1789,Z1789⟩,⟨Z2453,Z7240,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z180 1),Z3789,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z5091,Z1093,Z1093⟩,⟨Z1961,Z6676,Z1961,Z1961⟩,⟨(R u120 Z2705 120),(R Z7468 u80 80),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4170,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1347,Z5358,Z1347,Z1347⟩,⟨(R u121 Z2123 121),Z6903,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7670 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z637,Z4490,Z637,Z637⟩,⟨(R u78 Z1532 78),(R Z5612 u32 32),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u60 Z2252 60),(R Z7080 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z4968 u15 15),Z940,Z940⟩,⟨(R u4 Z1828 4),Z6409,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7323,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3839,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1138,Z5157,Z1138,Z1138⟩,⟨Z1990,(R Z6752 u88 88),Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R Z7509 u88 88),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4252 u63 63) u87 87),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1387,(R Z5430 u63 63),Z1387,Z1387⟩,⟨Z2163,(R Z6939 u80 80),Z2163,Z2163⟩,⟨Z2999,Z7712,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z698 78),(R Z4587 u63 63),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1592,(R Z5679 u63 63),Z1592,Z1592⟩,⟨(R Z2320 u61 61),(R Z7109 u88 88),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3696,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z4992 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),(R Z6480 u88 88),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,(R Z7403 u80 80),Z2608,Z2608⟩⟩,⟨⟨(R Z328 u87 87),Z3877,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u121 Z1271 121),(R (R Z5238 u32 32) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,Z6796,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7568 u88 88),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z544,Z4334,Z544,Z544⟩,⟨Z1426,(R Z5498 u63 63),Z1426,Z1426⟩,⟨Z2188,Z6983,Z2188,Z2188⟩,(R u60 Z3060 60)⟩,⟨⟨Z751,(R (R Z4904 u15 15) u87 87),Z751,Z751⟩,⟨Z1680,(R Z5827 u63 63),Z1680,Z1680⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7173 u80 80),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z5021 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6549,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2648,(R (R Z7430 u80 80) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z361 68),(R Z4092 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1317,(R Z5326 u63 63),Z1317,Z1317⟩,⟨(R u120 Z2072 120),Z6851,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2891 120),Z7627,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4428 u32 32),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,(R Z5558 u63 63),Z1487,Z1487⟩,⟨Z2223,Z7048,Z2223,Z2223⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4924 u15 15) u32 32) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,⟨(R u112 Z2431 112),Z7206,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,(R Z4952 u15 15),Z903,Z903⟩,⟨Z1802,(R Z6330 u80 80),Z1802,Z1802⟩,⟨(R u112 Z2491 112),Z7260,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3800,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,(R Z5102 u32 32),Z1110,Z1110⟩,⟨Z1971,Z6713,Z1971,Z1971⟩,⟨(R u53 Z2725 53),(R Z7484 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z440,(R Z4188 u63 63),Z440,Z440⟩,⟨Z1364,(R Z5389 u63 63),Z1364,Z1364⟩,⟨Z2131,Z6910,Z2131,Z2131⟩,⟨(R u121 Z2937 121),(R Z7679 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z644,(R Z4511 u63 63),Z644,Z644⟩,⟨(R u78 Z1540 78),(R Z5620 u32 32),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u112 Z2273 112),Z7088,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,(R Z4973 u15 15),Z947,Z947⟩,⟨(R u4 Z1836 4),Z6430,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,(R Z7335 u88 88),Z2560,Z2560⟩⟩,⟨⟨(R u78 Z262 78),Z3858,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1155,(R Z5182 u63 63),Z1155,Z1155⟩,⟨Z2004,Z6759,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z7516,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4264 u32 32),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1391,(R Z5435 u32 32),Z1391,Z1391⟩,⟨Z2171,(R Z6947 u88 88),Z2171,Z2171⟩,⟨(R u57 Z3013 57),Z7728,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4604,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1601 u87 87),(R Z5716 u63 63),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2334,(R Z7114 u88 88),Z2334,Z2334⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z4997 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1883 53),Z6502,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2613,(R Z7408 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R Z333 u87 87),(R Z4052 u15 15),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5257 u63 63) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),Z6812,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2786 117),(R Z7574 u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4366 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1443 u124 124),(R Z5512 u32 32),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2198,Z6997,Z2198,Z2198⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z755 u80 80),(R (R Z4908 u15 15) u32 32),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1698 65),(R Z5982 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2379,Z7182,Z2379,Z2379⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3753,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z5030 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6570,Z1931,Z1931⟩,⟨Z2662,(R Z7437 u80 80),Z2662,Z2662⟩⟩,⟨⟨Z387,(R (R Z4118 u15 15) u63 63),Z387,Z387⟩,⟨Z1328,Z5331,Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6861,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z7637 u88 88),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨Z618,(R Z4438 u32 32),Z618,Z618⟩,⟨Z1497,(R Z5587 u32 32),Z1497,Z1497⟩,⟨Z2230,Z7061,Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u65 Z851 65),(R (R Z4928 u15 15) u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z6162,Z1752,Z1752⟩,⟨(R u112 Z2435 112),Z7220,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,(R Z4956 u15 15),Z913,Z913⟩,⟨Z1813,(R Z6354 u88 88),Z1813,Z1813⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7279,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1124 u88 88),(R Z5121 u32 32),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1975,Z6731,Z1975,Z1975⟩,⟨(R u53 Z2732 53),Z7495,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4202 u32 32) u87 87),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,(R Z5418 u32 32),Z1373,Z1373⟩,⟨Z2147,(R Z6920 u88 88),Z2147,Z2147⟩,⟨(R u121 Z2942 121),Z7698,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4552 u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1564,(R (R Z5631 u32 32) u63 63),Z1564,Z1564⟩,⟨(R Z2292 u124 124),Z7096,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3675,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z966 u87 87),(R (R Z4980 u15 15) u32 32),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1851 68),(R Z6450 u88 88),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2582 u58 58),(R Z7340 u88 88),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u78 Z274 78),Z3862,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5207 u63 63) u87 87),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2010,(R (R Z6781 u80 80) u88 88),Z2010,Z2010⟩,⟨(R u117 Z2752 117),Z7527,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z526,(R Z4309 u63 63),Z526,Z526⟩,⟨Z1396,Z5444,Z1396,Z1396⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,⟨(R u121 Z3037 121),Z7799,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z743,(R Z4646 u63 63),Z743,Z743⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5746 u63 63),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2345,Z7121,Z2345,Z2345⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3722,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1004 68),(R Z5004 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6520,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2622,(R Z7419 u80 80),Z2622,Z2622⟩⟩,⟨⟨(R u4 Z340 4),(R Z4062 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z5291 u63 63) u87 87),Z1299,Z1299⟩,⟨(R u112 Z2058 112),(R Z6824 u88 88),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2819 53),Z7582,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4382,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨Z2210,Z7023,Z2210,Z2210⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4912 u15 15),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R u112 (R u78 Z2387 78) 112),(R (R Z7190 u80 80) u88 88),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R (R Z5046 u15 15) u63 63),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z6614,Z1939,Z1939⟩,⟨(R u60 Z2668 60),(R Z7449 u80 80),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z396 1),Z4130,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1336,(R Z5341 u32 32),Z1336,Z1336⟩,⟨(R u57 Z2099 57),Z6887,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2920 57),(R Z7655 u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4449 u32 32),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1505,(R Z5593 u32 32),Z1505,Z1505⟩,⟨Z2237,(R Z7071 u80 80),Z2237,Z2237⟩,Z3331⟩,⟨⟨Z873,(R (R (R Z4936 u15 15) u63 63) u87 87),Z873,Z873⟩,⟨Z1762,Z6218,Z1762,Z1762⟩,⟨Z2439,(R Z7228 u88 88),Z2439,Z2439⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4961 u15 15),Z917,Z917⟩,⟨Z1818,Z6370,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7296 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3830,Z225,Z225⟩,⟨(R Z1128 u88 88),(R Z5137 u63 63),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1982,Z6741,Z1982,Z1982⟩,⟨(R u117 Z2738 117),(R Z7504 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4222 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1379,Z5422,Z1379,Z1379⟩,⟨(R Z2157 u58 58),(R Z6933 u80 80),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2980 121),Z7705,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4570,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1585,(R Z5662 u63 63),Z1585,Z1585⟩,⟨Z2302,Z7103,Z2302,Z2302⟩,Z3388⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R (R Z4985 u15 15) u32 32),Z970,Z970⟩,⟨(R u68 Z1859 68),(R Z6470 u88 88),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2601,Z7379,Z2601,Z2601⟩⟩,⟨⟨Z304,Z3873,Z304,Z304⟩,⟨(R u57 Z1248 57),(R Z5225 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,(R Z6787 u80 80),Z2024,Z2024⟩,⟨(R u53 Z2760 53),Z7542,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z538,Z4314,Z538,Z538⟩,⟨Z1421,Z5464,Z1421,Z1421⟩,⟨Z2183,(R Z6975 u88 88),Z2183,Z2183⟩,⟨(R u121 Z3041 121),Z7819,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z747,(R Z4692 u63 63),Z747,Z747⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5782 u63 63),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2353,Z7148,Z2353,Z2353⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R Z5013 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),Z6537,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2639,(R (R Z7426 u80 80) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4070 u15 15) u32 32),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u58 58),(R Z5314 u32 32),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u112 Z2065 112),Z6831,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7601,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4418 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u61 61),(R Z5541 u63 63),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2219,Z7040,Z2219,Z2219⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u1 Z814 1),(R (R Z4920 u15 15) u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),(R Z7196 u80 80),(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3783,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1082,(R Z5075 u32 32),Z1082,Z1082⟩,⟨Z1948,Z6638,Z1948,Z1948⟩,⟨(R u120 Z2693 120),(R Z7462 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4150,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z5346 u32 32),Z1340,Z1340⟩,⟨(R u121 Z2115 121),Z6894,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2927 57),(R Z7663 u88 88),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4466 u32 32) u63 63),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1527,(R (R Z5607 u32 32) u63 63),Z1527,Z1527⟩,⟨Z2241,(R Z7076 u80 80),Z2241,Z2241⟩,Z3341⟩,⟨⟨Z885,(R Z4940 u15 15),Z885,Z885⟩,⟨Z1766,Z6253,Z1766,Z1766⟩,⟨Z2444,(R Z7232 u88 88),Z2444,Z2444⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29143 ok29143)
