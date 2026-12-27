import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22322 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 95668115193886) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 7969669057857863204878) (lf 11611234467) (lf 11611234467)) (lf 121510062301325) (lf 15906480301)) (node (node (lf 5435957261) (lf 136351119769646) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849705) (lf 7969849205141493235732) (lf 132503030849705) (lf 132503030849705)) (lf 14430134467) (lf 7852564533)) (node (node (lf 14564139161) (lf 123159664394326) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 12616957978) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 69825498701903) (lf 140204310388927)) (node (node (lf 1008894837821472912) (lf 124809066037336) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026932878649893058) (lf 108863462883376) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1908841) (lf 3375437))) (node (node (node (lf 1188989886728962064) (lf 139648580960286) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 97318390292621) (lf 6936768483318561112078) (lf 97318390292621) (lf 97318390292621)) (lf 52232104501263) (lf 17114718439)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 990874387567820822) (lf 12550824099) (lf 12550824099)) (lf 135804250415303) (lf 974951)) (node (node (lf 4093911053) (lf 136354877866086) (lf 4093911053) (lf 4093911053)) (node (lf 68723570860077) (lf 7674593220167616217120) (lf 68723570860077) (lf 68723570860077)) (lf 53332555800657) (lf 3326217)) (node (node (lf 99517145063587) (lf 666609716973174796) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575865450695) (lf 7231979464182001549372) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136904835899593) (lf 3342681))) (node (node (node (lf 909820592747806859) (lf 138549069316126) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8707709976289488437388) (lf 6936651393026784149524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1071970524325265550) (lf 1085498367919587504)) (node (node (lf 12080840853) (lf 113262180548666) (lf 12080840853) (lf 12080840853)) (node (lf 134702591025317) (lf 101165136543766) (lf 134702591025317) (lf 134702591025317)) (lf 12691900407449987383320) (lf 136905641238745)) (node (node (lf 52231030448159) (lf 8412724216084984234060) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341883) (lf 7969876233336327274528) (lf 8523341883) (lf 8523341883)) (lf 123709555343520) (lf 3408159)) (node (node (lf 1035923583082487970) (lf 7010483400919983849484) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638012103) (lf 114361960628286) (lf 15638012103) (lf 15638012103)) (lf 811051) (lf 3375473))) (node (node (node (lf 96217938911371) (lf 112161729380396) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 7674566191972782178324) (lf 131403519221903) (lf 131403519221903)) (lf 132505178595473) (lf 2007267)) (node (node (lf 5972893719) (lf 1687630) (lf 5972893719) (lf 5972893719)) (node (lf 11437512784544167936022) (lf 846764694902669338) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1802442) (lf 14020088513050675216444)) (node (node (lf 87971601760398) (lf 139653010145376) (lf 87971601760398) (lf 87971601760398)) (node (lf 139650795946142) (lf 6936768496512700645414) (lf 139650795946142) (lf 139650795946142)) (lf 9003056068993060733092) (lf 3522871)) (node (node (lf 11879653543) (lf 855760901323079692) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 127557308317776) (lf 13893197963) (lf 13893197963)) (lf 7584194637) (lf 3375485)))) (node (node (node (node (lf 1161964990027153418) (lf 98966650126366) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550791339) (lf 882783596853805070) (lf 12550791339) (lf 12550791339)) (lf 130306960629901) (lf 7584211023)) (node (node (lf 9731956877) (lf 8486430111093989425198) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 107762072190996) (lf 797232803100295312) (lf 797232803100295312)) (lf 1761367) (lf 16980549861)) (node (node (lf 2214813709) (lf 136353804124246) (lf 2214813709) (lf 2214813709)) (node (lf 103916399648939) (lf 104459913379866) (lf 103916399648939) (lf 103916399648939)) (lf 52232641437727) (lf 17114710206)) (node (node (lf 11208532131) (lf 5903597691702104670220) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 11811930160) (lf 1630279) (lf 1630279)) (lf 62129454243913) (lf 3359055))) (node (node (node (lf 1384601) (lf 9298077834343338311710) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 103363622961166) (lf 97318390243469) (lf 97318390243469)) (lf 100949364644899552838074382) (lf 17114718383)) (node (node (lf 12013707411) (lf 9150548929844295155764) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 7231844335302459260950) (lf 33538930286629) (lf 33538930286629)) (lf 1108004270019068102) (lf 16712130775)) (node (node (lf 6241296397) (lf 138554572243056) (lf 6241296397) (lf 6241296397)) (node (lf 8389107757) (lf 828750298675085344) (lf 8389107757) (lf 8389107757)) (lf 12986944728738600517712) (lf 3211535)) (node (node (lf 125905692598437) (lf 82472767504396) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 107764756545596) (lf 5436416071) (lf 5436416071)) (lf 9150666052579048063176) (lf 3375457))) (node (node (node (lf 112711552835723) (lf 7895990184446622285868) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 792714901499101204) (lf 26941189316623) (lf 26941189316623)) (lf 62128917192783) (lf 1085497268139327664)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 846759199626461206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 136903762043081) (lf 1121531563521933528)) (node (node (lf 34636696870927) (lf 136353267253326) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 114359947362336) (lf 4228243487) (lf 4228243487)) (lf 1876195) (lf 3309861)) (node (node (lf 1384489) (lf 87970325725196) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 120959030493246) (lf 14564335817) (lf 14564335817)) (lf 1941731) (lf 3539313))) (node (node (node (lf 783713206245908618) (lf 6862999539014284247086) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 87970862596116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 123709085556881) (lf 2023635)) (node (node (lf 3825475609) (lf 131955220676686) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 972865486348091418) (lf 136901614280873) (lf 136901614280873)) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 104464276177038) (lf 139654620758136) (lf 104464276177038) (lf 104464276177038)) (node (lf 13624713411) (lf 7010609516003201613862) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918) (lf 3473723)) (node (node (lf 12416524453) (lf 936825694615896076) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 14764720220) (lf 44535388872717) (lf 44535388872717)) (lf 8389501005) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 7600896314765679738910) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7231844330904412749838) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 7449927727)) (node (node (lf 10805715085) (lf 102266661453876) (lf 10805715085) (lf 10805715085)) (node (lf 1080961228892078224) (lf 118757188632596) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 52232775720983) (lf 8523817079)) (node (node (lf 4093861909) (lf 131956428636256) (lf 4093861909) (lf 4093861909)) (node (lf 104466222637226) (lf 114355518177306) (lf 104466222637226) (lf 104466222637226)) (lf 12913288357932668928030) (lf 3482023)) (node (node (lf 12013854883) (lf 666609712409772044) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512367419458) (lf 8560136028093227171896) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 66528037642281) (lf 3244369))) (node (node (node (lf 1006739467) (lf 9150512888952648220702) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 114358739402766) (lf 130304007577741) (lf 130304007577741)) (lf 114912858267791) (lf 13577312605488510992464)) (node (node (lf 945853788350218387) (lf 117660227125306) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 8117288050842128351254) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1108003719927611542) (lf 2039929)) (node (node (lf 18144022454295) (lf 113263388508236) (lf 18144022454295) (lf 18144022454295)) (node (lf 139100905971885) (lf 8117414157129253093408) (lf 139100905971885) (lf 139100905971885)) (lf 123709890961617) (lf 3178773)) (node (node (lf 1026919682362613922) (lf 846753699786342412) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5973286981) (lf 114361826410556) (lf 5973286981) (lf 5973286981)) (lf 9150666052579047833768) (lf 3408231))) (node (node (node (lf 112161729912970) (lf 113261241024556) (lf 112161729912970) (lf 112161729912970)) (node (lf 91277957943849737030778894) (lf 936830091722440724) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 62128917192721) (lf 958515)) (node (node (lf 963857191877664914) (lf 1671244) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002857885867424645268) (lf 108861718052886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1117015867454570696) (lf 1121531562716496056)) (node (node (lf 52228882882575) (lf 8412724217184495861838) (lf 52228882882575) (lf 52228882882575)) (node (lf 105015911243935) (lf 10738188320) (lf 105015911243935) (lf 105015911243935)) (lf 1876069) (lf 3457325)) (node (node (lf 7046766631) (lf 96766418878476) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 13154107460) (lf 1663051) (lf 1663051)) (lf 1958091) (lf 3539315))) (node (node (node (lf 927837191354310794) (lf 9297996778346138517550) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8781505959783715618958) (lf 96766955749396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 10805780631) (lf 1753174) (lf 10805780631) (lf 10805780631)) (node (lf 136351858458776) (lf 936839987327189018) (lf 136351858458776) (lf 136351858458776)) (lf 15101305037) (lf 139104060407996)) (node (node (lf 6509830161) (lf 9298276031209849946212) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 114360350015526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777063) (lf 3195205)) (node (node (lf 15637881001) (lf 120955675049996) (lf 15637881001) (lf 15637881001)) (lf 121510062301387) (lf 16980517101) (lf 3441023)))) (node (node (node (node (lf 204817) (lf 117658348077086) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 720654012013346830) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 52232238784583) (lf 16175194343)) (node (node (lf 14027071633) (lf 123157382692916) (lf 14027071633) (lf 14027071633)) (node (lf 483379) (lf 720658405899059222) (lf 483379) (lf 483379)) (lf 103367511432038939215151126) (lf 8523800679)) (node (node (lf 6241624091) (lf 131956697071716) (lf 6241624091) (lf 6241624091)) (node (lf 33539064504365) (lf 770074) (lf 33539064504365) (lf 33539064504365)) (lf 53332690051105) (lf 3211529)) (node (node (lf 55528894341157) (lf 6936642381429482881036) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 972878680890736696) (lf 127008023109831) (lf 127008023109831)) (lf 132506789404841) (lf 3473751))) (node (node (node (lf 11476770955) (lf 125354929586206) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 127552879132686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1071971074416656582) (lf 132507057856721)) (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995733) (lf 6936723451720333836310) (lf 103915996995733) (lf 103915996995733)) (lf 53332287348761) (lf 13872496543863466033208)) (node (node (lf 34636831121431) (lf 125358016593996) (lf 34636831121431) (lf 34636831121431)) (node (lf 138551150149804) (lf 7969849211738563002400) (lf 138551150149804) (lf 138551150149804)) (lf 123709823844560) (lf 3227927)) (node (node (lf 10847144907794660253730) (lf 990868890009681932) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7047159881) (lf 12617236540) (lf 7047159881) (lf 7047159881)) (lf 892971) (lf 3359083))) (node (node (node (lf 9961448981879765196810) (lf 125355869110316) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015240155303) (lf 6493974571253223391252) (lf 105015240155303) (lf 105015240155303)) (lf 101553901350691461164236816) (lf 811059)) (node (node (lf 1253401) (lf 131955086458956) (lf 1253401) (lf 1253401)) (node (lf 3825524759) (lf 120956346138646) (lf 3825524759) (lf 3825524759)) (lf 9150593986187843141784) (lf 1007675)) (node (node (lf 88521357582479) (lf 9372081009808703979598) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 108862657576996) (lf 105015844126878) (lf 105015844126878)) (lf 134705812644005) (lf 3309873)) (node (node (lf 3825606697) (lf 103363488743436) (lf 3825606697) (lf 3825606697)) (node (lf 1679563) (lf 127556637229126) (lf 1679563) (lf 1679563)) (lf 1663147) (lf 3424633))) (node (node (node (lf 3288473615) (lf 117659421818926) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 8117414150532183326740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8855446076609906933904) (lf 8121131109)) (node (node (lf 12416393365) (lf 1966192) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 12348489754) (lf 1531963) (lf 1531963)) (lf 138553499295948) (lf 14093884496544902529086)) (node (node (lf 88521290481808) (lf 972878681226281016) (lf 88521290481808) (lf 88521290481808)) (node (lf 1459221259681833026) (lf 101166881374256) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9076870068535266394310) (lf 3211591)) (node (node (lf 3959808043) (lf 81373390077966) (lf 3959808043) (lf 3959808043)) (lf 121510062301381) (lf 15906676941) (lf 94568603549726))))) (node (node (node (node (node (lf 548875) (lf 7527055295275178770462) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 675618015739559950) (lf 12550774955) (lf 12550774955)) (lf 130306155323533) (lf 1957999)) (node (node (lf 3288604689) (lf 138550143057966) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849681) (lf 8117423157731438084116) (lf 132503030849681) (lf 132503030849681)) (lf 14430134419) (lf 16980582645)) (node (node (lf 3959676955) (lf 125358687682646) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124557991190806554) (lf 936853181466918938) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 53332689936415) (lf 17114775790)) (node (node (lf 123156108083344) (lf 15235481688) (lf 123156108083344) (lf 123156108083344)) (node (lf 125357748953282) (lf 114361021104176) (lf 125357748953282) (lf 125357748953282)) (lf 62129454243941) (lf 3391821))) (node (node (node (lf 1253521) (lf 7600977379558972555294) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 96766553096206) (lf 95119232770189) (lf 95119232770189)) (lf 100949364644900102929465414) (lf 16040911055)) (node (node (lf 1812111379) (lf 113261777895476) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 10066542614) (lf 12550824083) (lf 12550824083)) (lf 119311441649815) (lf 974935)) (node (node (lf 6241394701) (lf 138553901154406) (lf 6241394701) (lf 6241394701)) (node (lf 8389107771) (lf 91270202834976) (lf 8389107771) (lf 8389107771)) (lf 53332555800609) (lf 3195149)) (node (node (lf 99517413499043) (lf 81373255860236) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442498) (lf 7674701321951836094524) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 136904835899561) (lf 3244383))) (node (node (node (lf 1155085) (lf 8486529181489698734110) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7305586274501646270484) (lf 1433647) (lf 1433647)) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 7896134307331279798330) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 7010609507207108591638) (lf 134702591025301) (lf 134702591025301)) (lf 123709622509769) (lf 136905641238713)) (node (node (lf 17044242358287) (lf 9372062994310682837068) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 107762877497376) (lf 34638576082975) (lf 34638576082975)) (lf 1013430876934635680) (lf 3244321)) (node (node (lf 126455112851618) (lf 7674566187574735667212) (lf 126455112851618) (lf 126455112851618)) (node (lf 14027399365) (lf 972881979425620030) (lf 14027399365) (lf 14027399365)) (lf 614443) (lf 3408241))) (node (node (node (lf 113810124955787) (lf 8855355984270085161004) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015105904783) (lf 7969714097152671875092) (lf 105015105904783) (lf 105015105904783)) (lf 123709085556937) (lf 2007251)) (node (node (lf 2214797333) (lf 117661569302606) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 855771894291628058) (lf 1515577) (lf 1515577)) (lf 14765670602) (lf 14020088513050138345532)) (node (node (lf 104464343359638) (lf 131956697071716) (lf 104464343359638) (lf 104464343359638)) (node (lf 1597507) (lf 96768163708966) (lf 1597507) (lf 1597507)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 12416524455) (lf 104463000387596) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 120960775323736) (lf 1663171) (lf 1663171)) (lf 7584194605) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 98966650126366) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 990869989521309710) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132676) (lf 7584210991)) (node (node (lf 10805715087) (lf 126455514972206) (lf 10805715087) (lf 10805715087)) (node (lf 1080961229026328744) (lf 108861583835156) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 48934106587207) (lf 16980549813)) (node (node (lf 4093911067) (lf 138552827412566) (lf 4093911067) (lf 4093911067)) (node (lf 105015911276715) (lf 12751192090) (lf 105015911276715) (lf 105015911276715)) (lf 69825364418591) (lf 140204243271870)) (node (node (lf 11476967587) (lf 6493893502061884063756) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 127555160834096) (lf 47834058006599) (lf 47834058006599)) (lf 62129454243881) (lf 3440975))) (node (node (node (lf 1646745) (lf 113260301500446) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 104463134605326) (lf 130304007577765) (lf 130304007577765)) (lf 114912858300615) (lf 16040714415)) (node (node (lf 14161191059) (lf 112162668904506) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 7305631311597431685142) (lf 31339638464533) (lf 31339638464533)) (lf 972895731106496662) (lf 17114783975)) (node (node (lf 6241624085) (lf 139654083887216) (lf 6241624085) (lf 6241624085)) (node (lf 103916399665325) (lf 101165807632416) (lf 103916399665325) (lf 103916399665325)) (lf 12986944728738600517664) (lf 3244303)) (node (node (lf 125906229502117) (lf 720652908340920332) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 7969885255928744820796) (lf 5973286983) (lf 5973286983)) (lf 9150666052579048063144) (lf 3408225))) (node (node (node (lf 112711552868493) (lf 98967589650476) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994319) (lf 828743699054936084) (lf 34637904994319) (lf 34637904994319)) (lf 62127843434513) (lf 974965)) (node (node (lf 118208171548823) (lf 136351925076026) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 103364159832086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 136903762043033) (lf 1121531563521933496)) (node (node (lf 52228882915343) (lf 8486466157483194499150) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 972865486751203360) (lf 8523341871) (lf 8523341871)) (lf 1892579) (lf 3309863)) (node (node (lf 2751782949) (lf 91268860657676) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 12751454270) (lf 15638077641) (lf 15638077641)) (lf 1941707) (lf 3359091))) (node (node (node (lf 927828394321764490) (lf 98967723868206) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8781505959783715651750) (lf 7674593213570546450452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 132505178579089) (lf 2023603)) (node (node (lf 5972959257) (lf 136353267253326) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 990879885126008858) (lf 136901614280857) (lf 136901614280857)) (lf 6510321741) (lf 139104597410012)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 103365233573926) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886) (lf 3522875)) (node (node (lf 15637749925) (lf 114358605185036) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 127558113624156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8389500973) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 102265185058846) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 7674566188674247294990) (lf 33538393350181) (lf 33538393350181)) (lf 8707854107422429315212) (lf 8523735119)) (node (node (lf 11879456909) (lf 113261777895476) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 120956211920916) (lf 1466419) (lf 1466419)) (lf 48934106488855) (lf 8121147495)) (node (node (lf 6241345557) (lf 136354475212896) (lf 6241345557) (lf 6241345557)) (node (lf 103366643826858) (lf 13959299098) (lf 103366643826858) (lf 103366643826858)) (lf 1843297) (lf 3514795)) (node (node (lf 12013887651) (lf 5903624713299868942348) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504451858498) (lf 103366441533496) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 132506789404901) (lf 3260753))) (node (node (node (lf 1812045835) (lf 9298086841542593069086) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 972855591146553358) (lf 103915460010125) (lf 103915460010125)) (lf 131405666967695) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 720658410059857942) (lf 103916265447603) (lf 103916265447603)) (lf 1777753) (lf 66527500640313)) (node (node (lf 18144022454287) (lf 8265069198701746569292) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916332548268) (lf 846764697184600096) (lf 103916332548268) (lf 103916332548268)) (lf 123709890961569) (lf 3195157)) (node (node (lf 1026919682631073957) (lf 855760899175301132) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047028805) (lf 972880879913992252) (lf 7047028805) (lf 7047028805)) (lf 9150666052578913616040) (lf 3424615))) (node (node (node (lf 112161729937549) (lf 1409068) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318524510375) (lf 972858889278275604) (lf 97318524510375) (lf 97318524510375)) (lf 101553310987325458780586000) (lf 974947)) (node (node (lf 117657945956498) (lf 117661435084876) (lf 117657945956498) (lf 117657945956498)) (node (lf 3825623079) (lf 114359276273686) (lf 3825623079) (lf 3825623079)) (lf 1008925627905540248) (lf 1121530463204868280)) (node (node (lf 52231030431767) (lf 9298167932724164952142) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866543) (lf 127554087092256) (lf 140200551866543) (lf 140200551866543)) (lf 64328477483045) (lf 3522861)) (node (node (lf 3288670245) (lf 101164465455116) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 114362497499206) (lf 5302231115) (lf 5302231115)) (lf 1958059) (lf 3252619))) (node (node (node (lf 1187857) (lf 112161863598126) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 101165002326036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8265082710607389065360) (lf 1108019663920054450)) (node (node (lf 12416393367) (lf 1835104) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424494424216) (lf 11140382746) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16980386013) (lf 1139544861982818492)) (node (node (lf 10625756950164884619280) (lf 9298276032309361573990) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 118758396592166) (lf 1613893) (lf 1613893)) (lf 135805324288167) (lf 3227973)) (node (node (lf 1400875) (lf 9396011020) (lf 1400875) (lf 1400875)) (lf 114912724082829) (lf 16175177933) (lf 3473791)))) (node (node (node (node (lf 335889) (lf 123155906297886) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 87970459942926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 44535523106831) (lf 17114734831)) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 855766396733440022) (lf 12550840499) (lf 12550840499)) (lf 103367511432038389123694614) (lf 8523800663)) (node (node (lf 2214764557) (lf 136354743648356) (lf 2214764557) (lf 2214764557)) (node (lf 4094124085) (lf 15570108442) (lf 4094124085) (lf 4094124085)) (lf 53332690018385) (lf 3227913)) (node (node (lf 10773132750418941878306) (lf 7010429357724455305228) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 963883583378350274) (lf 120958627840056) (lf 963883583378350274) (lf 963883583378350274)) (lf 136904835915945) (lf 3178841))) (node (node (node (lf 13624254603) (lf 126454441230366) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 675621309711040532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936862535504150670) (lf 132507057660081)) (node (node (lf 10201768082) (lf 138550948364346) (lf 10201768082) (lf 10201768082)) (node (lf 103916265447589) (lf 91269531746326) (lf 103916265447589) (lf 103916265447589)) (lf 12691792317210438467608) (lf 136905775456473)) (node (node (lf 52229017165847) (lf 126457528238156) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564735) (lf 8117423164328507850784) (lf 1564735) (lf 1564735)) (lf 1013430876934635680) (lf 3277079)) (node (node (lf 127005338443943) (lf 9395453964) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 127555966140476) (lf 13490512069) (lf 13490512069)) (lf 909411) (lf 3457387))) (node (node (node (lf 9961593097067841052682) (lf 136350985551916) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 97318524477583) (lf 6789122476433113088020) (lf 97318524477583) (lf 97318524477583)) (lf 123709085573325) (lf 679987)) (node (node (lf 1677910037) (lf 136353133035596) (lf 1677910037) (lf 1677910037)) (node (lf 4228177943) (lf 10067099670) (lf 4228177943) (lf 4228177943)) (lf 1117015867454455960) (lf 2072701)) (node (node (lf 105014166282391) (lf 131955757547606) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650796044462) (lf 114360215797796) (lf 139650796044462) (lf 139650796044462)) (lf 128108474179749) (lf 3424565)) (node (node (lf 7046832169) (lf 7674701295563557027852) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 118761215164496) (lf 13758980235) (lf 13758980235)) (lf 1071986468854513834) (lf 3449251))) (node (node (node (lf 5435957263) (lf 123156980039726) (lf 5435957263) (lf 5435957263)) (node (lf 97318524526761) (lf 846758100114833428) (lf 97318524526761) (lf 97318524526761)) (lf 8855446076609772716176) (lf 8121131061)) (node (node (lf 14563877013) (lf 2031736) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 855787287454646298) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 53332690001999) (lf 14093884496544902398014)) (node (node (lf 1008894837821472912) (lf 15235317828) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840311491) (lf 103365904662576) (lf 125907840311491) (lf 125907840311491)) (lf 9076870068535266394278) (lf 3227975)) (node (node (lf 3959775267) (lf 5903633721598635327502) (lf 3959775267) (lf 3959775267)) (lf 130306155323589) (lf 15906676909) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 548883) (lf 7600842271570151194654) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 82472901722126) (lf 11611234443) (lf 11611234443)) (lf 121509793800333) (lf 7584211047)) (node (node (lf 5436088337) (lf 139649654702126) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 855765299369590804) (lf 132503030833321) (lf 132503030833321)) (lf 1728707) (lf 16712114405)) (node (node (lf 3959644179) (lf 126458199326806) (lf 3959644179) (lf 3959644179)) (node (lf 105016045559987) (lf 972881979022753818) (lf 105016045559987) (lf 105016045559987)) (lf 69825498701855) (lf 140204243271870)) (node (node (lf 1335331) (lf 1859678) (lf 1335331) (lf 1335331)) (node (lf 125358017388738) (lf 118759067680816) (lf 125358017388738) (lf 125358017388738)) (lf 66527500755045) (lf 3457357))) (node (node (node (lf 1384593) (lf 112160789856286) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 101164599672846) (lf 103915460059277) (lf 103915460059277)) (lf 100949364644900102929465358) (lf 16040911023)) (node (node (lf 1812127763) (lf 131953475846196) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 6789122477532624715798) (lf 837768498751226002) (lf 837768498751226002)) (lf 135804250415255) (lf 17114800375)) (node (node (lf 6241624097) (lf 139653412798566) (lf 6241624097) (lf 6241624097)) (node (lf 4094074925) (lf 7674638256163890004000) (lf 4094074925) (lf 4094074925)) (lf 53332555735073) (lf 3244301)) (node (node (lf 125906229436579) (lf 5903633720499123699724) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 7969849227131725791292) (lf 1646665) (lf 1646665)) (lf 136905372803273) (lf 3277151))) (node (node (node (lf 5167751181) (lf 9150611968144450551838) (lf 5167751181) (lf 5167751181)) (node (lf 26941189349391) (lf 82473304375316) (lf 26941189349391) (lf 26941189349391)) (lf 53331750412365) (lf 1085498367919390896)) (node (node (lf 5838725143) (lf 117660227125306) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 7305757412386998288406) (lf 103915996881045) (lf 103915996881045)) (lf 136904298930391) (lf 136905641107641)) (node (node (lf 34636696870935) (lf 9372081008709192351820) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705583) (lf 108862389141536) (lf 69823216705583) (lf 69823216705583)) (lf 827491) (lf 3195173)) (node (node (lf 126455515512999) (lf 7969714092754625363980) (lf 126455515512999) (lf 126455515512999)) (node (lf 14564270277) (lf 118760007204926) (lf 14564270277) (lf 14564270277)) (lf 109412288176133264657432618) (lf 3457393))) (node (node (node (lf 113811198697611) (lf 7896134299634698403884) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105872015) (lf 8117288049742616723476) (lf 105015105872015) (lf 105015105872015)) (lf 132505178579145) (lf 2007219)) (node (node (lf 3825410069) (lf 123159127523406) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 882793492458504218) (lf 8120639541) (lf 8120639541)) (lf 1720522) (lf 114852565098911132447113276)) (node (node (lf 104464343359630) (lf 136354743648356) (lf 104464343359630) (lf 104464343359630)) (node (lf 4765294659) (lf 6936804525309719674918) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3391803)) (node (node (lf 15637749927) (lf 107761535320076) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 14496284760) (lf 1663115) (lf 1663115)) (lf 8389501029) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 102265185058846) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 9529671694) (lf 12550758563) (lf 12550758563)) (lf 8117504253868195217548) (lf 8523735143)) (node (node (lf 11879456911) (lf 131953073193006) (lf 11879456911) (lf 11879456911)) (node (lf 1080961229026328720) (lf 936830092662407188) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 48934106587159) (lf 16443547829)) (node (node (lf 6241394715) (lf 139652339056726) (lf 6241394715) (lf 6241394715)) (node (lf 855787295844221098) (lf 13153894426) (lf 855787295844221098) (lf 855787295844221098)) (lf 69825364353055) (lf 3195139)) (node (node (lf 12013838499) (lf 639588119208902668) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 7010609525898806263864) (lf 56630151012419) (lf 56630151012419)) (lf 66528037642341) (lf 3457359))) (node (node (node (lf 1646761) (lf 8412643126002923978782) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 107761669537806) (lf 103915728511117) (lf 103915728511117)) (lf 114912858300559) (lf 1974385)) (node (node (lf 12013723795) (lf 113262180548666) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 7674566193072293806102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1108004270019068054) (lf 17114783959)) (node (node (lf 6241624077) (lf 138555109113976) (lf 6241624077) (lf 6241624077)) (node (lf 139100906021045) (lf 7010609512704666730528) (lf 139100906021045) (lf 139100906021045)) (lf 12986944728738600452128) (lf 3260687)) (node (node (lf 810742502202319010) (lf 792710503452590092) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7047028807) (lf 891816086621175868) (lf 7047028807) (lf 7047028807)) (lf 8855486620552901755048) (lf 3490145))) (node (node (node (lf 94567664820362) (lf 102266124582956) (lf 94567664820362) (lf 94567664820362)) (node (lf 34637770711055) (lf 846758097832853524) (lf 34637770711055) (lf 34637770711055)) (lf 62128917192781) (lf 958563)) (node (node (lf 118208171532435) (lf 138550948364346) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 104463671476246) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 136904298930377) (lf 1121531563521802424)) (node (node (lf 52231030431771) (lf 9298122896727891165262) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 118757993938976) (lf 8523341855) (lf 8523341855)) (lf 1859779) (lf 3326247)) (node (node (lf 3288670247) (lf 6789194529629104635916) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 108864805060676) (lf 15638143177) (lf 15638143177)) (lf 1941675) (lf 3391859))) (node (node (node (lf 927837190414786698) (lf 9297969756748374245422) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8781442908838841073806) (lf 91269397528596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 132506252353737) (lf 1859795)) (node (node (lf 5973155865) (lf 138552290541646) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 87967238717466) (lf 101716906541208) (lf 101716906541208)) (lf 8389402717) (lf 139104597409980)) (node (node (lf 6509830175) (lf 9298167937122211463254) (lf 6509830175) (lf 6509830175)) (node (lf 13624729795) (lf 104464745218086) (lf 13624729795) (lf 13624729795)) (lf 108203214782563297027211302) (lf 3350935)) (node (node (lf 12416589993) (lf 972854491634925580) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 15570108510) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 113260301500446) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 7969714093854136991758) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898083468) (lf 8523735087)) (node (node (lf 14026940557) (lf 1474612) (lf 14026940557) (lf 14026940557)) (node (lf 434227) (lf 9932881940) (lf 434227) (lf 434227)) (lf 52232641372183) (lf 8121147479)) (node (node (lf 4093861901) (lf 138553498501216) (lf 4093861901) (lf 4093861901)) (node (lf 104466155454634) (lf 14496235546) (lf 104466155454634) (lf 104466155454634)) (lf 53332690051161) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 6493920523659648335884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854519879) (lf 104465953177656) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 136904835916005) (lf 3342673))) (node (node (node (lf 1812062219) (lf 9371873817837565493278) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 118756785979406) (lf 130303739076749) (lf 130303739076749)) (lf 113813078204559) (lf 13577312605488510795824)) (node (node (lf 3556974613) (lf 126456320278586) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 87970996813846) (lf 101716973740197) (lf 101716973740197)) (lf 53332287348809) (lf 13872496543863466164312)) (node (node (lf 52229017165851) (lf 8412643151291691417676) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551150198964) (lf 103364830920736) (lf 138551150198964) (lf 138551150198964)) (lf 123709890896033) (lf 3162391)) (node (node (lf 1368103) (lf 936825693675929612) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 118759872987196) (lf 5973352521) (lf 5973352521)) (lf 909421) (lf 3457383))) (node (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 990873288056193044) (lf 105015240155307) (lf 105015240155307)) (lf 101553901283135817486237712) (lf 974899)) (node (node (lf 117658348617879) (lf 123158993305676) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228325415) (lf 972859989193064470) (lf 4228325415) (lf 4228325415)) (lf 1117015867454570648) (lf 1024123)) (node (node (lf 52231030431759) (lf 9371981930616901648462) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551866527) (lf 96768029491236) (lf 140200551866527) (lf 140200551866527)) (lf 57731139018789) (lf 3408175)) (node (node (lf 3825541157) (lf 7010609501709550452748) (lf 3825541157) (lf 3825541157)) (node (lf 13893214411) (lf 118760544075846) (lf 13893214411) (lf 13893214411)) (lf 1859787) (lf 3375481))) (node (node (node (lf 1140973581) (lf 113261375242286) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 7010609506107596963860) (lf 1450033) (lf 1450033)) (lf 8855378520966094717072) (lf 2007157)) (node (node (lf 14563877015) (lf 1867876) (lf 14563877015) (lf 14563877015)) (node (lf 136351858360472) (lf 828759092217905178) (lf 136351858360472) (lf 136351858360472)) (lf 16980353229) (lf 2089087)) (node (node (lf 123705863954585) (lf 15235055652) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459208065542299714) (lf 11140841510) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 128108608413863) (lf 3342661)) (node (node (lf 3154485291) (lf 127552744914956) (lf 3154485291) (lf 3154485291)) (lf 112713566560397) (lf 16175177901) (lf 3506559)))) (node (node (node (node (lf 598033) (lf 136350046027806) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 6936723447322287325198) (lf 97318390292645) (lf 97318390292645)) (lf 52232238784527) (lf 16175194319)) (node (node (lf 7674638256168252850316) (lf 136351522422836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170915) (lf 882787994900316182) (lf 12148170915) (lf 12148170915)) (lf 119311441748167) (lf 1040503)) (node (node (lf 4093911061) (lf 138553766936676) (lf 4093911061) (lf 4093911061)) (node (lf 68723570860085) (lf 90170691190816) (lf 68723570860085) (lf 68723570860085)) (lf 53332690018337) (lf 3260681)) (node (node (lf 10773348923201055662114) (lf 7674512144379207122956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1035941177416278210) (lf 12348801080) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 136905372803301) (lf 3277145))) (node (node (node (lf 11476787339) (lf 131951999451166) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 5903633724897170210836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1071971074416656526) (lf 132506789224625)) (node (node (lf 98966248267922) (lf 139650460008506) (lf 98966248267922) (lf 98966248267922)) (node (lf 103916265447573) (lf 96767089967126) (lf 103916265447573) (lf 103916265447573)) (lf 12691900403601495359512) (lf 136905775456441)) (node (node (lf 34636831121423) (lf 136353133035596) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228341807) (lf 855771896439357472) (lf 4228341807) (lf 4228341807)) (lf 123709823844512) (lf 3293463)) (node (node (lf 127005338427555) (lf 6493974566855176880140) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 7969930293024530235454) (lf 14027399367) (lf 14027399367)) (lf 909387) (lf 3506539))) (node (node (node (lf 96217938927759) (lf 138550008840236) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 6936696429023057936404) (lf 131403519221927) (lf 131403519221927)) (lf 132505178595533) (lf 111830139851395718072385586)) (node (node (lf 2214797335) (lf 138552156323916) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544570687526) (lf 127553416003606) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 14765670602) (lf 14020088513050675347548)) (node (node (lf 105014166282383) (lf 136353804124246) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796044446) (lf 118758262374436) (lf 139650796044446) (lf 139650796044446)) (lf 9003074085041039229124) (lf 3424567)) (node (node (lf 7046897705) (lf 7969849200743446724620) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 120960238452816) (lf 13893198019) (lf 13893198019)) (lf 7584194661) (lf 3187075))) (node (node (node (lf 2214731789) (lf 126455514972206) (lf 2214731789) (lf 2214731789)) (node (lf 97318524526737) (lf 103364025614356) (lf 97318524526737) (lf 97318524526737)) (lf 1728595) (lf 8389566565)) (node (node (lf 12416458905) (lf 2064508) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 936852081955274778) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825498701911) (lf 14093884496544365527102)) (node (node (lf 123156108132504) (lf 15235334214) (lf 123156108132504) (lf 123156108132504)) (node (lf 125907840344261) (lf 104465416306736) (lf 125907840344261) (lf 125907840344261)) (lf 9076843046387410583718) (lf 3260743)) (node (node (lf 3959775243) (lf 6936651389728249266190) (lf 3959775243) (lf 3959775243)) (lf 114912724033677) (lf 16980484301) (lf 94568603549726))))) (node (node (node (node (node (lf 548899) (lf 95668115193886) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 720654007852548110) (lf 11745452195) (lf 11745452195)) (lf 130305886822541) (lf 8523751535)) (node (node (lf 5436219409) (lf 113261375242286) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 104463537258516) (lf 132503030833297) (lf 132503030833297)) (lf 1728659) (lf 16712114357)) (node (node (lf 2214813717) (lf 131955757547606) (lf 2214813717) (lf 2214813717)) (node (lf 105016045559979) (lf 990896377800671258) (lf 105016045559979) (lf 105016045559979)) (lf 69825364418639) (lf 17114775742)) (node (node (lf 2617548835) (lf 15571116136) (lf 2617548835) (lf 2617548835)) (node (lf 125358017413317) (lf 120958090969136) (lf 125358017413317) (lf 125358017413317)) (lf 66528037642343) (lf 3490125))) (node (node (node (lf 1646737) (lf 8486421095098641645598) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 846754801579950094) (lf 103915728511141) (lf 103915728511141)) (lf 100949364644900102929432590) (lf 17114718415)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 7010483406417541988374) (lf 1482805) (lf 1482805)) (lf 135804116066455) (lf 16712130791)) (node (node (lf 4093812749) (lf 136355548954736) (lf 4093812749) (lf 4093812749)) (node (lf 8389107765) (lf 96767761055776) (lf 8389107765) (lf 8389107765)) (lf 53332287299617) (lf 3162383)) (node (node (lf 99517413531813) (lf 6493929530858903093260) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 104466221613116) (lf 4899528773) (lf 4899528773)) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 9887797121270329483274) (lf 9150620975343705309214) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34637904994343) (lf 720657306387431444) (lf 34637904994343) (lf 34637904994343)) (lf 62127843434573) (lf 1085498367650955440)) (node (node (lf 10256777031044749778962) (lf 123157785346106) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 6936804533563976614036) (lf 7969840199041750106134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709622509721) (lf 136904835801273)) (node (node (lf 52228882915351) (lf 117661569302606) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705567) (lf 936836689732173856) (lf 69823216705567) (lf 69823216705567)) (lf 843875) (lf 3227941)) (node (node (lf 126455515504802) (lf 720652912501719052) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638012101) (lf 990896377935134782) (lf 15638012101) (lf 15638012101)) (lf 1958125) (lf 3482023))) (node (node (node (lf 113811198828687) (lf 136350985551916) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458745999) (lf 720657310548230164) (lf 131404458745999) (lf 131404458745999)) (lf 132506252353741) (lf 2023651)) (node (node (lf 5972893717) (lf 126457662455886) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 936836688792256538) (lf 66524279119913) (lf 66524279119913)) (lf 1810525) (lf 139104664395965)) (node (node (lf 855771900802154638) (lf 136354877866086) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13356277955) (lf 101166210285606) (lf 13356277955) (lf 13356277955)) (lf 57731273252903) (lf 3440955)) (node (node (lf 11879653541) (lf 108861046964236) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 127557845188696) (lf 1679437) (lf 1679437)) (lf 7315693613) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 7527109338470707314718) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 6493974567954688507918) (lf 12550758539) (lf 12550758539)) (lf 8707800064226900869260) (lf 7449927759)) (node (node (lf 14026940559) (lf 138550143057966) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026295952) (lf 114359142055956) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 52232775721031) (lf 2023543)) (node (node (lf 1812111373) (lf 126458870415456) (lf 1812111373) (lf 1812111373)) (node (lf 104466222637234) (lf 108857959956506) (lf 104466222637234) (lf 104466222637234)) (lf 12913153249393488019486) (lf 3416479)) (node (node (lf 11476983971) (lf 78074720927756) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 7969840217733447778360) (lf 56630687948871) (lf 56630687948871)) (lf 62129454227529) (lf 3178833))) (node (node (node (lf 109962438312080) (lf 8486430102297896402974) (lf 109962438312080) (lf 109962438312080)) (node (lf 130304812916909) (lf 108861181181966) (lf 130304812916909) (lf 130304812916909)) (lf 131405666967751) (lf 62129454063665)) (node (node (lf 14161207443) (lf 1523770) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 7969714098252183502870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1108004270018969750) (lf 16577781975)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 7674692299359418548256) (lf 139100906021037) (lf 139100906021037)) (lf 12986944728738332016672) (lf 3326223)) (node (node (lf 1026915284316102818) (lf 828739301008424972) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436416069) (lf 108864268189756) (lf 5436416069) (lf 5436416069)) (lf 9150634525732254580904) (lf 3359079))) (node (node (node (lf 112159850864778) (lf 112161729380396) (lf 112159850864778) (lf 112159850864778)) (node (lf 91277957943850287122169894) (lf 855765297221812244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 62128917192777) (lf 958547)) (node (node (lf 86871620378770) (lf 113263388508236) (lf 86871620378770) (lf 86871620378770)) (node (lf 9002857884217955877012) (lf 107762206408726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 136904298930329) (lf 9187586568371679461560)) (node (node (lf 34636696838159) (lf 9371909873022863589454) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216607263) (lf 120957017227296) (lf 69823216607263) (lf 69823216607263)) (lf 1859747) (lf 3375405)) (node (node (lf 3825541159) (lf 792710506539778060) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 118760409858116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1958115) (lf 3424627))) (node (node (node (lf 927837191354318991) (lf 102266258800686) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8781505959783715651726) (lf 6789194534027151147028) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 132506252353681) (lf 1859763)) (node (node (lf 10268893333) (lf 139651802185806) (lf 10268893333) (lf 10268893333)) (node (lf 136351858458792) (lf 10737680410) (lf 136351858458792) (lf 136351858458792)) (lf 8389369933) (lf 139104597278908)) (node (node (lf 6509830169) (lf 9298194966416557129828) (lf 6509830169) (lf 6509830169)) (node (lf 14161600707) (lf 108862791794726) (lf 14161600707) (lf 14161600707)) (lf 131407277777095) (lf 3547567)) (node (node (lf 15637815465) (lf 118756651761676) (lf 15637815465) (lf 15637815465)) (lf 114912724082885) (lf 16175177957) (lf 3408255)))) (node (node (node (node (lf 106663500726410) (lf 1294366) (lf 106663500726410) (lf 106663500726410)) (node (lf 90673421238059478307651620) (lf 8117288046444081840142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1695823) (lf 7449731119)) (node (node (lf 11879587985) (lf 117659824472116) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 127553281785876) (lf 3959857203) (lf 3959857203)) (lf 103367511432038939215151174) (lf 991351)) (node (node (lf 6241345549) (lf 126459138850916) (lf 6241345549) (lf 6241345549)) (node (lf 1548349) (lf 14764703770) (lf 1548349) (lf 1548349)) (lf 53332690051153) (lf 3178761)) (node (node (lf 1351717) (lf 6789068428839538032652) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 114361557975096) (lf 118211393151171) (lf 118211393151171)) (lf 136905372803303) (lf 3424599))) (node (node (node (lf 9597722763) (lf 117658348077086) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 9530228750) (lf 130304812884109) (lf 130304812884109)) (lf 131405532684431) (lf 132507191877809)) (node (node (lf 1243022086067363858) (lf 131953878499386) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 103915996995749) (lf 90170020102166) (lf 103915996995749) (lf 103915996995749)) (lf 66526963769431) (lf 13872496543863466164280)) (node (node (lf 18144022421519) (lf 117661435084876) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150198956) (lf 7674701306558673305632) (lf 138551150198956) (lf 138551150198956)) (lf 123709622460577) (lf 3211543)) (node (node (lf 6912598055) (lf 972854491231764492) (lf 6912598055) (lf 6912598055)) (node (lf 7047094345) (lf 120958896275516) (lf 7047094345) (lf 7047094345)) (lf 893027) (lf 3539303))) (node (node (node (lf 43433863667727) (lf 123156845821996) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 9932324884) (lf 97318524510351) (lf 97318524510351)) (lf 101553901350691461298454544) (lf 811091)) (node (node (lf 117658348609682) (lf 126457528238156) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228325399) (lf 118757322850326) (lf 4228325399) (lf 4228325399)) (lf 1117012018962432152) (lf 1040507)) (node (node (lf 86441664369572614550798350) (lf 9372062995410194464846) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140200551768223) (lf 103365099356196) (lf 140200551768223) (lf 140200551768223)) (lf 130307766132933) (lf 3457327)) (node (node (lf 7046766629) (lf 846753702068322316) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 13288325190) (lf 13758980291) (lf 13758980291)) (lf 1859755) (lf 3408249))) (node (node (node (lf 2214731791) (lf 1425454) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688749) (lf 7674692292762348781588) (lf 62125695688749) (lf 62125695688749)) (lf 8855446076609906966672) (lf 8389599349)) (node (node (lf 10805780629) (lf 1884262) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 11811553306) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 139103322218701) (lf 14093884496544902529118)) (node (node (lf 123705863954577) (lf 15235153968) (lf 123705863954577) (lf 123705863954577)) (node (lf 11953940561512800755778) (lf 127554489745446) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 135805189808295) (lf 3162439)) (node (node (lf 3959791659) (lf 666610811921399822) (lf 3959791659) (lf 3959791659)) (lf 121509793849485) (lf 16980484325) (lf 3539327)))) (node (node (node (node (lf 598041) (lf 138549069316126) (lf 598041) (lf 598041)) (node (lf 103915728511147) (lf 91268994875406) (lf 103915728511147) (lf 103915728511147)) (lf 43435743043599) (lf 16175194287)) (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 891795194289274902) (lf 12148170899) (lf 12148170899)) (lf 119311441748119) (lf 7986798679)) (node (node (lf 6241394709) (lf 131956831289446) (lf 6241394709) (lf 6241394709)) (node (lf 4094124077) (lf 6494001599448057430048) (lf 4094124077) (lf 4094124077)) (lf 53332689952801) (lf 3293449)) (node (node (lf 10773348927599370633253) (lf 7969660049559096819724) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1035945575462789314) (lf 127555697705016) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132506789388489) (lf 3293529))) (node (node (node (lf 13624270987) (lf 136350046027806) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 6789077440436839301140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1071971074416623758) (lf 1085498367919587536)) (node (node (lf 12080816274) (lf 9150503897146556252218) (lf 12080816274) (lf 12080816274)) (node (lf 101716973625493) (lf 6936804516513626652694) (lf 101716973625493) (lf 101716973625493)) (lf 103972048137830297584074776) (lf 136905775325369)) (node (node (lf 52229017165839) (lf 139651667968076) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 104464342564896) (lf 4228341791) (lf 4228341791)) (lf 123709823778976) (lf 3326231)) (node (node (lf 95668787273890) (lf 6936696424625011425292) (lf 95668787273890) (lf 95668787273890)) (node (lf 14564270279) (lf 936853182406590526) (lf 14564270279) (lf 14564270279)) (lf 909355) (lf 3285391))) (node (node (node (lf 113810124972175) (lf 139649520484396) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 7010483405318030360596) (lf 105015240155279) (lf 105015240155279)) (lf 132506252353743) (lf 2023669)) (node (node (lf 3825410071) (lf 139651667968076) (lf 3825410071) (lf 3825410071)) (node (lf 11437512784544570687510) (lf 792721498568917018) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1802450) (lf 14020088513050675347516)) (node (node (lf 105014031999119) (lf 139652339056726) (lf 105014031999119) (lf 105014031999119)) (node (lf 1144019321196232862) (lf 11006623780) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9003074085041039229092) (lf 3473719)) (node (node (lf 11342766245) (lf 8117423153333391573004) (lf 11342766245) (lf 11342766245)) (node (lf 1695947) (lf 13959413840) (lf 1695947) (lf 1695947)) (lf 8389533805) (lf 3219847))) (node (node (node (lf 3288473613) (lf 131953073193006) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 7674701299961603538964) (lf 132503030849709) (lf 132503030849709)) (lf 1761491) (lf 8389566517)) (node (node (lf 14563942553) (lf 2080894) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 990895278289027098) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332690001951) (lf 115457101795695841518534718)) (node (node (lf 123156108132496) (lf 15235416144) (lf 123156108132496) (lf 123156108132496)) (node (lf 112163609419970) (lf 107763951239216) (lf 112163609419970) (lf 112163609419970)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 11745468587) (lf 7231799294908138962958) (lf 11745468587) (lf 11745468587)) (lf 130306960662733) (lf 16980484269) (lf 7895981169550786134046))))))
set_option maxRecDepth 524288 in
private def p22322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4244e84d1f94e6041c57c4d1d8d5212b433186cc9a33032c2658d1899d7003c1f08cea9a371aa4369c4ab0da612b268cc6a9095612b41de86d386de0e72368c6d10cbe1b4a68bc0ff030526e6083811b1371345607a80f30d99344e36486cb02020bb2572c4cf0a812ac630e83d508792aa626584aa94232844554814315c9285e5758ab10286285a688c61d08ba19123f1c61d08c219123b1c5470c221a843b147ab8f561f8a3b1c1b70ad51be636a86f88e2b1c543b14d0f8cc6127c3664d0d8cfa179436fc6d50dbd34162a58d048e0b1a943824adf8d4a327a3a8c7c70ea10aae5ab8a7d05562e4a52ccadf14b2043c4de4d0b8c3a117c21f46e18daa1b82601c1f9180534263528cb89a0f29a408789c89a0b165c3538cf49a0729a4680c9c9021e2bba67fc59718f3186432046f98dbe31e437c478d8f8e1e324dfc9b1137e043c57049b1820e046c4d8449d893a19ca67ec6d903f20cf417d4cfb8ba6191267cc7570ed11c8e391802099ef187422f863e8e0b186c3824cf58c3215ea679c6a9098a1b223d9c54919e51e2e3d987db0f1533ce342859d0ab933c61a6880c99bb18342b4471b8fa61c6c010445788ae336e66d80208337008466e819a99c3338c3f286cc8fbb1e6c39ac7dd0e691f9607e8ce08f9b1f943e6865c8e671f7c39947238e461c62677c0a1018d33b607a80ce99d70e7c2204ce988de00ba3aec7db0eb91f3e3ed87cf0cb91c9e3ee872699cf0d0445d4ce58f6a1da2391c7df0e45338e07f8ce1812e00ba66fc099005d33763a287188e3b1304010871d0f39336e38d87d30f211d1e3e9874699b3023c0174cd7820200ba66ac47f06de0e6a669c66909b9333627084df0ba2333264fc629193d334635586210e09331636c834109a91a8e3518cc48f2f1f6c3cb476b8ede1daa63dc75f0f6b1f1c3da47eb8db20d0463d46f98fd61d8c32ac6d70df2195417d4ccf98521f82666c6690e15332e016829099931bb4332830c8f071e0c3d5c7e50f551e263f6878898fb151c63e4cc78d32183437b4cc5818a0b82661c38f0ad1330627585ed008a309a65fc10d023e293a5fcc3c7005d2fd65fa831317f232f615082a3193132ee38e802097eb1764106820f17e91d3e1a987088e2b1c543a747bb8c0e1bda2e2c7bb0b8932e630d87028ddf13cc60886ee996f1ab4381470f8e1e1f8a65ac4470c6932ce104828a9963019c21e4ca999521e5a37ec6d70df932be10783128f5b186c38447138c3a316a26ac69d0df5134638987ac895f134401584d4851b0d54385428b851a009414544ab895e19a42554cad8c2a1b5c34e834b0df132ae30e85da99531f6c3f84ca787c20f7400b4ca58dae1b743888ca38dae1a6430686f88adb151c2b64ca187aa321a64fc3530e0932760f281df0abd1ee638a87b90b89326e37285c50fc21fb43dc4c9987ca0f8c00b4c9787b60f5c00b4c9598fe1fc2649c54d0a9e005a648c69b0a0e1bda3c2c7c70f09323e1e9804507d932363198c8b8fc61f943e14c8997f61f02643c60118b532163038c838dae1be2640c5490d1217dc2af476580ce08241a8826e8eab0824137471198f21faa20fc5470eca1da438787110eaa1ec43dd82510ada107c2e24c7f8fb61eca63ec38f0ad931ee14c82fa848b16e42e18635048a1092181c1f905320c0a37bc6d70ded31e63f687e08eaf1f1c3ab4c7780e201bc63ac00b00460342639c1bf0c4a070a638c1bf0c4a30f238ec7bf0e3931be1b3839c8ae315c412e81c085a3077c0c481b0858f0b1c33282d098db025c0c14c6b83c209640df4c69845a0132055c47f09bd02a605580a90ce5319e14d830c98cb187c029804d0be600ec10585da98c71a1c060418b83fe062c148859d035d318607c802e98a315d41e08c5098bf06240d74c5d86da0f541cd4c5b8406176a626c1ff189931661ac862906b9315e0ff860118ab0f642ed4c53804e0094628c1c3002a0e7a627c0fd02f13136312826c98970f040174c4996a618bc5a44c47845a0a42622c54b0d5619ca621c2bb05d9310604881788e8b1f7c3a24c3d83be30f261fc0fd030130f60c481c29877096461cc1e1038930de001802107221c5c3bbc7dd0eed118e231802e8e831d943f2874082af0d0c02b8156986b17dc34486ec98671b5c34e834d0dfd1f2e1e5802e8b6f16dc37287e10e2a1d8c3e582fb0b8219722dbc5b70b72197417d87cf0fb61d9a618c0a7017d1ef601184d28f0f1e1c2e287130f7930be3158440985b11fc5ff84e518570f8c1ce4c298fda1d8a23bc7a90a5111c6238802708ed309e2228c2587a60fb2611c67109c92fce5f984e497470e5c00b4ba1974227541f48ba2984311142964c1f866e2e9a60ec29b059d306e0b1825f02c130662a4855c982f1ce43e9872a982b065c13a821698270f642714c118cc6138a607c3c50d911ea65fd87a8981b11fc605c3df09b9301628286d7020613b460287150fc21b8432586510df60bf4604c7ef180f1f943b24c058dae1d8c3f582fd0caa1bea601c29705f5300622285288f1f1c9c3ee878e97ff0f7c178c47f09c90bbe178802905dd2ff61b383bb0d0a0e0a5fdc7ed0fd52fe62718bf78ce20c4a5fac4e317e712140bfc487002d05f60be802302fd2fc61b683a297df13ec1e9838f084516ae0118029052116a62d4802d0b55) (q (ReplayFast.packedGroup 6 0xbb434386c89cb7026c23d4e598046136272bc40108f5376e0148dda9cab0a3c0f681ef0da1394e07e81829ca318b471d4e4f87820e82720c0ff1c82393601381829c9718a41ab87089c93171c2e884109c8f18046dc4e458a26060a721c49515ad390607f84d89c7f18bc5f64e3d805a009423c4e3b812e0a3c01481829c73024468b4e379be602ec26d8687015132362ef8c8c9c6b00b41474e338bfe1a2c379440387e6100c2ed4e3183e20f3436385b29c5f10c40364e2d831a06c2715c1df037d38a62ad85b29c4f128c0694e25898a034a711c55b070538861fc837e9c3f1cb43d24e1d8d5e12b270dc5fb0bb6088c2af4e19806e0224035465597f630a432a4e178ca6196470acc831c27302417d4e11807202540274e0f87be13925d1c4811c0212a40668ba2991b323436e4e0d826e037470380a50e561ce40634e0b86b6019c1ae4e0988fe12b2703c03500b5381630e843c9c0703e41674dfd804a37f2700c481095937fe3358671095937f601182f493630eec4d84dfb86360c94426474184be02341444157868607e40ab874105fd37e646c844511d137de19485eb0dc537d61018def1ba937ce07d80c09be3080c1884def8cca0c4a6f6c7110dc537ae04880529bd303c406a4de7811601ba6f2c7330e6d378e31185da9bc3022402947db8c2a1bfa3c4c68b065a0a6c37685cd06251e062228cc10fb61e243c04ddf83ae32ea6eec6770dc1376e011828e9bb3082418a4dd78d061b226eac5ff065e1bb26e9c69b0df537462f486e29b9f17fc3764d6f896635ba6e6c61510fd372e31186af073215e26e4c34d09a9371e14a87ce9b8b0c743e34dc38d161bb26e0c6930f9d36fe2dc86e49b7b07fc11f4dbb83fe09ba6dcc1ff0bb5218e2f488629b6f0a6c2eb8c669b6b329c2ed4db38dba1c4437d4db18bae0c4a186c7070e1219ac1864daf8d5e19ca6d6c3d51af3188c6bc457d8d0a15f26d5c6a50e0d36a601b80169ac319fc6b04da781de033a6d2c29b0625368e0d5855e90c717ac4314da18d4206dc3b18c7b98f60b726cfc29b061d3676193867f0dc1366e016802909b536662ec823e9b2f0a6417e4d9581ea03526c9c091081d36460f181c4861b174c1864d8f81fa0bd26c6c02308f52b5608182fc94672b5409b8a329b1703c40674d898e661c5a6c3c1ab0bf6158a3efc3470fbd336e14d867288ab336c22a4d858fde1c3c36e4d838bca19f436e4d81807a01c26bfc20318cd35f601c804c9af703f40174d2f87b234ba2bec6a70af935e61cc84389aef0dac1bf4ca98d5618843814499995212626bac76f0f2135be2c086c88afb16542be4c9d80ae28aa2bec5790afa171c3128c9d1ade06fa6b9c7110dbd35c60c681ac9adf06242af4d6d86ce0e6a6b5c6df199e0bf26b4c4f71aa1359e0f281be9acb03e41764d63832206fa6b0c3270dc91f560b68b508edb0dd43b680208b431e4c3ea455d8b4215721bec5f906fa30623e6c7cd0fdd357e10482728d1317dc3444d5d8d06343c1e686cc8faf1c3c3eb4c9b87a6326a6adc1f10b59356633c85850d6d355e1378271040e070a38cc74b0e313556104830c8e5300243944d538e6a1c32344c689183135462fe86ea9a9f172c3754d4d8c52352e35287029a9318a465b4d478c521c226a2c5e90db9350e2fe84f50dd5350622287da9a7f023c0374d3d8bfa1bb269dc627196d34ce04c817a9a5f13c426e4c9b8daa07e41918c9a9a1f1a0c3654cdd83de16b2661c47f09b9311e2f286e4988707bc2d84c058d4a300e313870297df0234037443b8ba210ea4d8c367073d107e30b841e848b185c12245b78daa16da3f6c27d1a5d062e0f3818a8abb15242ae47e58d3e330a3efc32318091f6e3078bee8fb3151c69947d38cd2343a3e8c11d13611f1e36c8c028f8b151c66e47bf83da1f923d7c0f305d90c0e19e830289ab1b5c26a47a783d2310a3d0c093188d0bfe36c82fe8ad3151c2b446fb8dae1bea2b5c5470ad51e4e3f687ae8e5b1efc396477d8f7e1e4a3bdc7bf0ef91dce3e987728e731f4c39c476f8fa61dea3b0c76f0ec11d4e3b787528b8b1f1c2e247958f8e1f123bac7db0fb11d6e3ed875a8edb1db43ba477f8eda1e823b8c76d0f291d663b6877e8e971e9c3ac47498f4e1d2a390c7a70e9100263ef80088e3f1f7c3b8465d8fa21972010c72100411c6638f80208e2f1c64010470d8e2e0082004c70d00110bee36c82fa85fb1b6417e43018db20c0236ec6d50db91b9636a86e48dc71b5437146ff8dae1bfa692c5f51a4933d62a58cf4956311745584d118be634423a7c6290e9d15c60f0857098e3077c6384c69812631a264ec54919391d9631587649923184c6484c5f83be317a628c1e518a106562a7819486e315341b8457f8a9615fa2afc5490abd15862a485608afb152c2be457b8a9615ea2bcc54b0af1158e2a485628f6717bc3d94d3980d200f469bc03f0bb526964d28a3d021e2a622ebc5d7041e083433984818902120c00b4d358bae17540208c929a6718342b54d31811e10b46964d2f83fe023c04a826d187a08f2215c42b185534b601f806a9a571a142a4855f0d9607a46894d298bce066410b4d2787a611142124d25850e1f8a607c15d0a8125b6515824916d9254e4a9850109fa25324a9c9530a0e25b22aec685181e1572691caf71a43) (ReplayFast.packedGroup 6 0x345a3e5c1ef0f9515be04c847a885f15bc217839c9f3b02547ce4fd3853a005a715c1891c553f4630e83d50be6176a7e7c0f119bd3c763148f1c9f9b0a7414f8ca69f97095c7e4c08d1a713f1e1e983ea9ad31a0c6b44fc58cc619a436647d389561aa43e984a89f8718a438186670bb5396607b817884e3009c72c426984e2174c1344fc18b9a1bca7dfc7f70df91036206840a8a5f1eec3d4852e9f7b12142714eb18ce23ac27ddc5f303de18f45fc840a9f7319dc3244fb780923ed61028040881b1804026840c9f672fec6484fb1875e0d9420c8f6e9e970e6c7a5839e9dab00a476a4faf8446176a7d6c00703393e161b28f849f5710647c2450f8a2e143a7d4c029004a05e27d3c403009d3e961d78cba9f470efc0174f45806a3d127d0c6bf0d8a02a27cfc3e708a53e761fe804e9e33025478c4f9b8a6603fc26d4241879a3e6a11cc2390b9a09027cdc0ff1e753e662ad85ae9f2f002c0264f958aea070a7c9c10105e90e0e1e383829f230f041cf4f8f880a013a7c6c091009d3e2e048804c9f130d9c1dd837e9f0f0ff42394e1f878a134a288c07b083a145c02d8e1f0a213e161d483909f0707c40174f8181fe3dfe04581809efb078c1764f7b806201d402d4f798b3a3dde2f786409eeb39d40684f73877e0e6a7b8c0370112013a7b7c49507213db670c83511e213dae0f58c4a982f305c7a04f698c4e1c2217bc1f105ed3d9e1e4853709b13d960c682a49ea73d4c05d4f63815202ea160c2c1056a19ca7b0c3a90832114a7afc0231ebb009c26d4f5b8046009415982ec9eb30f2404c84729eaf0da41c04f55817a3d4e63180a89ea310141bf4f4f8d521a9c1cf476d86ca1db20d8c2b503613d360f885ae9e97188c2bd4f4988b612ba7a3c0390076176a711c3c71c453b060ef8ec09e8b106c02d4f438286092402c4f418286381a79fc1591ce53bc62fa8ef09e7b02240264f3b812200ba216c42d0866176a3bcc3a706ca0e441ba871f0ef138ce313870a886f0cc47194261886a10dc2ed425784ae09842ed4f398926031a79bc215008d38a6014802b0aea16c22acc3c71c510b462ac82d09bbf03841dc8dde9e6b003c0364f3381f602ea3dec0270f793cc60f881e90abd05ce04181729e5f0ffc31c8474807b00f412b806c8f97026c3e54f2d876232ea710c3c31c413cae01a805893230b0c77447d18fa2264408589989c1b01dc7064cf199e222f419f882099e30d046784f298a92152c48d8919122f161c48b4069811200dc0344f27801602ea792c0fb09b539360158e4c9e470f141c14f2181de029c05d4f1f812e03dc0c14f1d86ae1c2a78dc0f70122060a6bac3651ae93c66200804e9c070bbc70182f48337061c0cd4f17811a097c1474f1583da0bd2789cef901753c4601b806c9e1f1cec0634f0d804a008c17b4f0b891e251a784c5350dd53c1e078815b02f13c1607b80c09e0703842488f01818e1f7425d4d75891e35d277fc58312413bf603a8cba9df70f0c7774ef98016013a77bc0dd018d3bd6027800b01793bce02f843c9de30a1c3224eef8a9215341c14eed87860e02775c28503e21902774c0f901813b9e1e1809507fa11ea772c7ef180e0bf272bc0951cad05ce38d81728e331c6413c4ee399ba344a770c09508e53b7e2ea866d09c93b7613f835a9db709fc3204ed983e20bb276bc02b005216b276ac02503053b4e1e5863d1da3026c23c47618d1a1d826bac3b50a3610641c88d7508a53b3e2e385cd04dd1e763bd879c9d9b06441524ecb8bf63062713c0f51c4d3b261df84d69d8f0d9c1c1474387be10f20b9c74302e53b160f181c29d87029c07780d28aef15d42bb86c89d8306240d64ebf812601325b0c24d16c1359e2bf8d670af13af62b181eb18313aee049809b081d364e04c8d929d7318ec31b85da9d6f32f47584eb59d5e0c4a759c3d909e21382758ceaf062932f63388cbc9d5f1764106820f17e53ab604b8d169d571a746414dd58d063752754c6190b2e18fa753c5f1065a370a324cd730ded191e32485c70c8d1f962a387e4851b189c14647d78dba1f5c35a4ea5802206fa751c6831a853a860628ab29d3f03cc06a4e9d8f261f8274dc7e90f2a18c265eccbd09c93a6623f84a8983b068c60e4e9787321abc2544e9585e2176418a4e9397f6331a748c76b0fee320a747c3d905e13a361ef84389d17320c2df82fa9d1305d426385409d0f186c65b4387878e0e1a742c38f1922141c3f9878d08453a0e30385e1089a18c260ec29b18392fd62738bf4983b307416480f901753a0633583128f932fec64147538ea61f226d1c67f063a1b7a3dbcc890ded1d862fd8da285c31d8c0db87b70ec20b826b1c59b1ac615fa73fc5a7005d39f605680af1c031b0435d86728193004400580c91c0139ee054874c9cf30e7c1cd8c5d1bc539de0698e75815e02b43394e73806e0224026804f1c3201a4002c3d50c56391a000c0050002106c02d8e7187221cbe3ac872e84d718941354e6f814202da20ac5c70ba2103a206c4150b961032736c40907ee176a735c2a1041a0c4a3a6c0f701750e562b381b9072a1d643a6455781021c321fdc55707f60e02734c0fd01162fe2733c5ef0b5d399629886449cc71a342b1443f8eb21cfa21dc43b087d39862938be49cbf00a426c4e5d87960f24016802b05ea))) (q (ReplayFast.packedGroup 6 0x7e4849509d8c5636e26d7c54b1b5d304660886eaa1370c4c3378fd0a1330f7c8138c02a12f02b406b50958bea1902849c2fb199e1b92848c5df0db936be23f8daea11f0c7c755508d83ee3a42775c1e904763baa804ce7501ad1e668048798a11311fc2729089015515e6357847f096212a42bc80cb1fd5422e7b8823c9b7f301c3878dbf05f542261ec84f89aaf09a40f28d568f7307e43dc4a278db207dc5134cc387b213d46614a2787a6289a843c1e5038942160db856a9d2b32f474a50839d1e13e2814c66b2051401e22e9006a103152c2d48986a0ff041c5484e15868a18540fc8e149dcb040c1a38ee5190509be033862b1962176413747b98c2e0f4c3dc507d8ba608fa1bdc37b06e141ee2fa823e8adb18342b650798bba1712359cbb517761acc5c95077996e174417850759fc6407c3225073856e19ca82fc47f01df417c17840d181de03426a2c70f1a89372e2c98dcaa0e3024472945bb8dae16ea3e7c61519051f2630385df1ae51d9e30a87c90fc1197630f8c568b831d9c2e045bb8b7619743e7876b0b831fc474545bb8b8216ea023c03100ea011a7fac61f1fe941be1e084aaa0db0784144506b8d5a1c1a71ac0271c6926e65a789b91525055e0818156a0d32ee451481511595416e82d8314a0cf0d54814500388ba400a6a9cd53018d38ce1ab8e329357049c4d550659bfa394a7aecd1701fe3d726aac3531aa936e62ff8edf1b7140c63568f1c8ee31dc48184dc1831208f260ac5471b81190e2f78643182a157a831c61f06c141867a38050a0bf0a7c82ec5d50ce5416e1018338853f0a7414f50599fa619ca82bc4c520ab1aa47045021862a0c4414d833886ef15541bb4e25899e389222dc45b2041414e10483510621414635385788d9f199433586ce993717a430b8c9aa09f176411e41b5836a11a22b5c6050b0e1a4c2b55037834a40da35bc5870d261ada826c0231df1412e05480bea0930f7c2704fc7888e3f1a823c3df1961017602e809ca08b11fc33941ad802a0dec0d650438c560f7c2ed47538ea618d2820c4470c6140fe790816288d30a74234503d8c421aac2bd503b878a0dfa234c20108d140e61b590329fdf07fc1b4860103fe15246c381ab1fdd0da62a485fb1b0e0da48195037840e06f40ca50319cc640c42af503586d640c2819cd870ec240c61e3837e98ab17cc62a4dc78d2e371a10cc0450bda0862817c02900460a22557ca5f021e2702513c5ed0b8928565578151142927f65138ac9027e27f2513c13b026e289a58fc2d9163d40b6101829b06560c4a6bfc32b1afd32d63048cb48b4306dc2d0502b9d5e32f418949738b1a25ca814c3150ba6176438590278cd21392203c3f5080e176a6ecc3531bb140966ed9014a0473d1c027502187aa32c21b4c3690bb5407e0498052a03b171c2e8840a870b0da41c24fc19f820c4a80dc60b0c653ff6353857a8ee3069400b457d86a23ff22b0c0210ee2114a1ddc6850b2a15f42af856107760d9c2fc837ea033009c0158178832f16040cb855ea02f174427247938f261f0280ac09702f1404e7c48c1907824032808c02300d9138e33884e2a01f0dfc806cebd0b6230622d0c6930c0a161c2b585a10d6d402e01481e301760b320d6c5631d7a06b2804c7b50ad9401e2f9861d07aa2ac421c8f3d1d8e103a658c62b1961401610483510629400e1ea85f315623cf420850018bea19127ffc1b705ba093c3abc7570ebd3ff61048c669ff7017c21d40d1814e034274fce9f01aa03bc1654ff987b2138214fc671053e32642724ff789be138424383e5002d380e70182c888d3068c0ca446388d2118a694c1f51a5131ee0db8c7b0ec716143b14ff583fe17d42ed4dc587820e6a389c5f507be1c4a378c47f1a5d1bbe37885cb0ddd33262ff8203199135ce6b98c8299d311b46744da39b46333c6e24ad5852e0c6c56a4fb985ca1a5c35b4e7f8b4a39fa6c2c5df1b091db61d3876c872b0eb41ca4d638cd6358a70dc5491c353a4634e8e908a2300d42884f438d223ee2742c0351e85000603d80009b4f029c6d34e178c263a12170c6a105c116ee2dd8e169d570a647554d678c42359a7a2c07b1e893cde03f8f369e73038479c4fbd87c63ef2797c3cb1e5d3bae2fa8eea9cd307c47344ff381c239ba6e4c5051b9135663498d589fe30f1426b4fe781263f9a7f2c0f51fc93e660f58f9887f70f2c1fd442f878210ba7b3c0ff1ecd3ede1ed8fb69edb02247b641b183d206c22acc1eb0ab13e560f28f949ea30f147a84f598a6e3d623f2c60f0fc937d61978df490c7177c43147d98d321f62677c0db19dd1f1634c87c486071b6418147a183da1e8279ec0371e793b1e1dd8ec69e2302247884eef878a3bba6c3c68d1b0d35b61dd8d6c88570ef42154c71831231c2637c3bb18dd3a461a08e910fd53aae0fb834105f5359e3558d669b0b36147554fd3853e3f4a7f7ce4707ea08f26e1c27f1b790df62cf837c8b730cc46e145b58b6a16e470a4fed880219127f5c3cd09b53fa62108f0a99af07b466b4fe783ce08a41484fe5894a034a161c0f901820b0c7b14fe3812a014a7f0c3c909ad3e661e38f989fbf1a142af4d378c3a0a3a01ec08d00da00f469b4fdd8b9610f23c7c78f08a53f6e2e985d908813f6604c81828477171c2e9823a9faf0da41bf4fd58132) (q (ReplayFast.packedGroup 6 0x428422386090c6232943e14d0d91c242ec34547c1995242f236cc5450db21f046864c0da182370c8648663181a13b427788f31a5e2342860c68b0cbe41b665c88f8981b430485c8675181a40b44294dc390ee1a2c32f8c9e9a1b182468647b98bea370a36cc6d90f7141062e384389fdb0fc431f4ebf8ba617cc01c8c691fd936ce1108ebe995b18fc320809b08e53236046825b20d91a2e34588fe981b1634305827719190f461e884e497eb0cec6b9468b97ea30342808505218e205c34590cd0cc6383c460468b8d1632b447e4c0da192303443b8cada172198c65687ef0e1e433c6c14ca58e1e13bc6c14c0d8d1623f485c85e517ea19d433286631b6623cc69790c711a222bc802881709de142c2868ca511e2238460688f6918f061c4634db3a18236cc0c388ae9b671994802834d102d34362c6904097eb430486490b9030e36cc33288af200a2fd43f08bfb195a21da5facd0d1b060c5c5fa50cf89ce137a866c6650cc64014707887499a70f7c66950cb84ea35626d9c68b11fa432c6d98816a19713bc468866309ce304a864c68b11f936ce8608691217219d42f2834d1b65431e0c390c0886b080c11f42738bb210d413950c58bea08ec32250c38cc6197c25847998f32126a860c68711f5211e2c18846a17f198c27250bd8b522fb237ec6070df942ee32f8c02993713bc64d45bf8d3a16fa85cc68d11e91b761ec84e48d271a4c2ef85870fad15ae2ef856b1d3a1b7285ac3550e0d428647c88f50b1a23ea4b8c5870b0625c2845c02b005242062d686d09fdf16743234fc9877e0e7a7ddc09705213e0e1e58f8280631c6c39580309f730f7c56a4f0189fa1a6c3dd45298892177c29487ab0db910a634886f6840f081c82141cb8f1a10a20cdc1cb033500c601880589a6f02347e48d3700dd3bae06a80cf0d5239d2772c6830dd5190e07380a30c8502f601180bc9db713c47244e9780a23cf47f1803b08793a160c388fe9c0b187c0ff827f211609b26acc5f31ab117062e086de9b970a147754db58a9242021bbc3b306ed06b62fc81ac99a7117c702451182961442664c0791d0900061d480008dff1a6c37f456d8d3215b20d8c32f199106360c681b08b6700942d94c1189e6334c3758c110cbe17443814cd38b8e172c66987029b2f187c13f8fee9b13002c0364d79879211ca6acc4670c8933f62f9863f1f76191220fc1b7083d331622e8438996b07ac1634c598e063164383476380561d8a62bc3d909ea1382612c25920d91e0e3c18528981b11fc1ef8c0d1d2e14c46bc4c2180a20f941784ad580ce30ba3b1c02308e91a260b68b3e8b83333c17d45b98c12112431845799b063a743b144dd86e6160434442fb853233f216fc1f905f506e62f08cb4830f0b7c0c38cc506821a5c64186130c06328c0dc86b111c223dc26e88f30a0a13f440b857911e1061e0c387ef180e423c429418785be06e42ff81870cea1bb20c3c2df0bfe08440c385b91129061e3f887750eba0d0434b829905ca061a16fc5c111f9061e7dc82df05ba07440c3493b8bea187c76d493589f241223f5c2770f3711342f086348e7b152c3128c568b77140461042af8c3a36d2156c0e11e01061e3f887750d721fbc603875b06362b5470a82ad0b760abc0c3848d0e7a33ba2e0c3230b81104e2e884128ed3112422689348e933dc40b0472186b60592377c5ff0b71137627986ee833b111426e4187830e067226ec4eb09ba309a2bcc3990af119e602285ed184906e60dc831711fa170634b85c08c87362405b45c18cee16fa2dec5870fc906e60dc831703ee3a4430388f90b8206e62de81b90cf622522e0c1b90cf219d434b83171d561dac3fb8cc50ed21d440fb8e910c2618343018299068216d42e084fd11ea23dc4708dcb11e1170647a88f311ee23842c9845f0c851376084852c83730c5c1a082990d2e17043ba875d0eb6385437a86b105f2137415382e51f720abc156879b05de1ae416f82dd03a2061c25b893b0fd62e541ae812f19de1cf40cec7490e4206e46ac819c92770c5c26e82e506820a6434b85c10eb61e6c2f882af054e0be41998edf1b2e180c49d4d9785320d042da8e151d22320c0f987f30fde1e146038d9710ee197482188e111a2044c0878c26927717c418b834105321a5c2e0877509ba3ee42c08e150c8209fc43b44dd89ba225419888530fd70c5c0fb8e910c0e23e226ec4dd112a16f6198885289bb17c418b869706820a642dd847d0b6a07dc7558e910ed616f4301860d0fee3314772868b09ba139c27a84f311e613f43f58937214224ea3f5ceab0ed21e143f5804504ea0fb4221864489bb0c5c748861309ba0f7c4704ee5842242d23cdc3170d2e0d0414c85bb0b821dd43ae875b1c2a0b947dc82af055a1ae416f82dd03a2028406d83b9091a061c25d879f0f361d2439a81b9018e18347724c018a02300285bc4f31a9d42d617c8332a16314042248528a15b07dc8584d4f89be13843318d4e8dff184c28386fe8fd707dc856908e8b7f0a641a085b50dbe16fc3f550b383fe09b2858c6071d2142be2e585d10c8121b618d886ca15b1c5410c422b8a7a3f8429f421d843a08ac2ed50ab822a2722854cfbd2065429e27c84dca14b080c14447718d1a1dc2851c6690e051fae2da8d728b7f1f842df8c290fd5428614f8daea13f) (ReplayFast.packedGroup 6 0x11847794cf583de078467a50cd879611ea2b9c5731879406e13b901a990f0f5c1b845f98bf2176c643820f035a005a6f6c5df1bda3c02692c6a50d9933de1aa87ac992b17d46928e7f19ed30ce0ba8177005d142e3f28c951921126628580c5093230ca6d0c2951b4142d61a590b49d331aa474c4c338a1630ca85ac1b72169066e10a819aa0c7186c8314c478cfa311a85ac659192a1bfa84fc1c51b22079436850098cda19a4331900895cb05d4572418181fa060213cc07904f10dde0eb83769c0b0a5c84f470b8bea38121a7c1030e15086e223821a868f0d3c1a34efb811643322bdc5d10af5371633f8dc484e718ac139456b8cee15aa1f0c3a71df501961f080648e2b0efc38a4fc78d4a42d2345c3550d15336e0818cda8593040c16442cf82060b3a165c103059531ee3508c7a9d3f040c74f4dc78cf6371a1cac1d107293c3e2f08fc687070f340f78ce282e707640b9436b86d60e0a168c10305a13bbe0428eee82ab054406d80a1092a000c787413d827a2cfc5a88155143504f68888bcb027a28da888c141027e28aa887d10f1042140c477510f8a0a140440a4f0d86520c9c4254e3784fe3cf263cc0fb1e4a31e435484d298f303ec71b42cd82060b320c0cf0d030116662cc8c78872304c406340038e5a1dec02d800307210de61b283a706f143e62158eb89af73f8c02782311e8d357e01380250b611e2e2b4875b8f16108a340c6690d923f140f88d7a8c131f2c31e85aa8bcf019c31583511abd0c667598f70856303ec87c421b87a6182421142178bc607d413b821683330c640fb829703321a042f387e90fce1f843a8875b1852086c158810f060138be0478e2e8093180410280490479443607080c680cb082c032804099af00bc66b81ef0d953f7e04d87cb19ae1b2a2f7c5ef0b3a3f7a38ac4a31c4e004c1cf421983ea0c7c10c871505f5427e33f831d213d34a613b8d289b470cf46d149ad8236041c4d646d98bba1b62127c1f9049d442e0db86589d1b187422f8e8ca213043c57b5107852e3852882c5f11fdb1a0c3764cad9fda32b2651c3451945424e27790929bdf18646f74ca383f2328a881c3210c9536163889090869b181c1a68d848c67181c3194ae98be23b92531c6a70b2e1b223d4cc010f5210a24e2ca63138a043c5744fad8bbe1b8a50cc14b02862aca4fdca19028e27ea750c4ff1d4126663528f1c8aab266452e810914990dde2aa8fad06ed44060f283c10aea16b287fc2a320093cd604783bd08623cd41ce4279849209e287ec885068f0d1c43750fb980632a41d04fa580f63e9287ccdf302063d8a87bc2211af91b7636e84f89e1714cc0c14da9845a0ce22a6c54f0a9a36a20bdc0f702f53bee1b283909ddf0ea465d4c61875a32ea4c1c0a5055925f60f88c6092f725ec77d8eef0cce173c2ea866d0a923b1c254843912fa25fc4c1898508323c2a77dcefb12f543d62e785d50879396631685ac930f024472c4977930e25dc4bf50f38a6e345a7eac5371fa943c671e85aca1df100427c50ed81f60f2426c4f279e4e0132875c4011fc543a607b8fd89eff05647bf50e78116313a872c2331e79438e1a0886ea1c305740bc50df8cde401286ec08b1cb1436e0f281c2a1b300ac01682eca1af03f417680251ca5435620b8c6ea1a703f463650d1857a3ba24bac98712f615544ba50cf917a0c8c49750cd82ba30fa864c33d1179430604b90c0927f13a449f50c781e205e24aac6050c122552860c15b030142f601380250b5925de3178976a17715242a782272173079c0d750a18a6605f283ccf5f20cf0f2423c4dd7898a375a82ec5cd0ba619026dbc1031b6d048e0918aef022e2722091c10d024626ea82dd05b14d2048c4d1505b823e416a66cc3c919b115b66638c950ad9416e09489c8a0b32d3c5ee851f17d1405e82d830e9fbb171c7ee4d419a821e2c3f2500b946210845e946938cee1a4a7fbcbdf17ae106c51b4e938c4e0f542204e8b93d62c4c0878a8e8853184c2144d518d06354256ac3bf079210e237cccb10df22b52709cfbd1fed37be2cb90509b8b0c9c67c4dc3877e389c2518013073535ae84e835a992740ac65e86e70ca5307664981030ce6121460e8016966f146c59b468ba0ce19ac338868a9ac3123c2498ada8eaf013c02985f51e8d0946351875704a1093e308824e9a1b0c840fb83451947185432546f38bfe0cbc1018def0de5320e2f583290dc92ef674987e093ab046c4ea47538bc2182c13b875304311f666518c950fb11fb63f684728df30ef41cf46598d3e2ef232bc1030baa0f9482c4653a0ba1392077c10308fe1ab407745458a8a41e2326c7e10dc516de32b864d0ca619642db464b8df2192c3288e128c97320c32586f899f3177c36f4cc58d3a3a2a2bdc57f0af60db46e2424f867a0bec0db8cf9049d32960818e2b037e078c1644c9f8542083418a4c7d82060b3c16581e91b1d303664f828a977b183c63e47c389de17a46b0470b83be402a346c51f17791a1e66782de8b0b0f54662433f8b1a161448f4103981a22bc86486872172179433a8299020607e419e833e8d17405c385410382061a2c32f8f1d10ed0cfe19184ed2125040e60688af219242e42f286750532205c19f8103064635aa343c8f31a1a42e486485e50d161a3434386630cbe34bc65c88d111f2)))) (q (q (ReplayFast.packedGroup 6 0x413a51ec5df0bba24724b9c8b50b0622ca4b8c87504ee21424b7c8b91242220419e82e0922f177c74d8916923725c44b9896e922f19fc67c4847844e0a2a422caa5147a037c52d4801953a245c48d47f9900209dc3fc43dd88760efc1ee484388921134467458d8b1a21142c388428b1b16344234a9d8b1a3bfa51cc089006e28e470c4a09941204dc54e48239046206a1eec627087a10ec1ee839e97a304c409c813b161128fe0718a3e96bf07840174b5d964e288c09b8abc96b72c9c0988abc94f7448c53d4aa581ca038c06d8aa4941f283c5f083ad17a5283e1db83a917b126f66538c2e9317262c50780751379208e2268449104506860d082cc93ef1c0c4fb4b59946204dc5694a3f81d2037451f4b25835e0b3257ac089005d2b3e0f381ed0599262e03e80771315213e88d884e956f09dc4404aaf95822be40a18a2494772c4c5a4813115a527de4fb8a47026e28ea544c44711c929be05281471e05262603c807f131128e678e806c946b2b7409b8a38859f3f4c00b8189059d21ee42b827710f528668718884940f17fc7c6823c940703fc70f49fb8116060a4f2c5c90baa103a397c41b1e8a1cbc1f049cd96ce07345bc49bf83c206fa24cc69b09311f462aa81210fa1264e0888115132515564df85548f3b1dcc557420b86e21d7c7e98563008242f42e9820b1ac51dce084810713451c0e10a8a190abb04c409a8a0282ab10840aa43c7964a2c6210ac215143227ea10aca0715320544576419f8f7a345a0cdc9cd14de043c57a40b58d4a1a0c35880b50a2630146b4819f1e3a1c0c65c817702ea171c2e786210e0e1bac3768f091cf605740ad85330d9a1b2484f8e550f4e07c476c8c4b054e1bbc15984ab1bd619cc81a8fe9145e158c2d683a5042a066c5e68a2d13ca2a245678f5717a108564f78a3515222b5c5ea8f5717c9066e10a8abd148a2adc4d48abb010e039c0cd421581c208542498f6f0f3a0f8210acb8113ce2d645b780870335067e05a8d690d4a1a0c3b985331972352c65486cd0d92171c2e780fd189e1bb40138f5b217a19cc6bb87a70ac502d62ae80fd0d4a1a0c05a87030b8e174430d86210dda08540c190bd004e154436440b582fa1574352868316b60dcc4bd8e7b0aba03f40c1809901221a9434186c91cd230146548c6f016a28bc74540b58aba03f40c180910d4a1a0c3648ca919720f1c6ad8c0518de025c04c80730aba39a460286a50d0602d40cf88e4945f3fdc20e8419145d2d6e60286a51e3a03f434183c5226641ac68b8d4b19523bec0ad80250122171c2e985d118de0bb46c886ed008212c415982bb032a12023b9c6830d4a3bcc375474783aa07645aa421397062d6c5cb82131761157634186a50d9a35746a585d10aa30bc48994379a212274210ac215183102d661a85f70d4a1a0c05a855b1a1e3cc415d8d12816b1a9461a817d1e3a17dc2ae86830bde320471d80b50d9a44cc8358d4b06aa056c2e984b1047a19c41668332816b168c0be812f1ca61b1c04c80b4842b03f42b182bb1db1067e09785490ab639ec0cf8b8313d62d6c5478bd31462074c07383ab0429067e28d8b8916be074c0cf42158e361cac7bd419f876a04bc54a80e70e361cac51b8f7b13e502d62a88bdb170a2f544f78a3507523dec39587270e8e1dcc1bc8bcf0ab62d740e982150e1a067c15380b51aca2a4289bc1ef1895072e0db8509071e072a89ac1b70ad5440e2d483c118de4032839cb4f022629a226ec4c50a810fae2f087950f0a0fac26e863086070c0c45d4fdf8d4e3f7a7c3c0fd01323e0a686c1f7220533166148bfb05320d04662475f820641ca351c6251b7109462f58d0c8397015c30b86a304a21d7c2e181ca9edf038424984be9eaf01d40aa4eed87523dba4c1c3b51305317e10f822f04c106a61fe8095078603dc7ce8fe3005e003c0d48eec8ae302541e18f86843b06242b883c70ab6317c10e8c971ead44ce07f84d2943304cc50c5131832a005a4d9ca4f15c6046c4d94b3b96762a0c0838b06942f06440e14a0b8186285c098813714152c96589851f15dd2c865098b2104922c92897c527162544b67fd802ea25702340174e6194d2295c08489a2966705a40b1808b005d2756279853c83cb079401746fd952a041c5a8415782da055a0b9c0e902e511de23b86fc9383049c0908a66843309dc10c499b93362704596812714bd266e4ea811d133529ee7308bde93af275c53d811b16653fa65e98bdb17be3fa45184753889a1d4a3eec4910fb944a62808bdea24f2bdc589862f163544960a98aa2a0df1aa483751238a3e14745ed506fa0de1b22890c02d0052134a88fc2631a62176a7e0c10305360cb47e051078c3a1d0a63fc31b220d27564ea8a74982b0a740d742ff83f20d1417f469587c6195a2b4c02305d9122e34a8c7f0eea30542b4848b0d691d4e19287529337297c090899a8d730b9434b86b88ea707d43a94d8d805636326c2c1eb03e20b32154cd851e01084e10982a910953e9e1fe837e9e8f3d1c7d3511d80fe32ea3eec0e1097e1f7488647a98a021ea2871c34b21c5446e46c827710e544662a486850ce50c361aa830ca22f058c70581608fb70d143ed51158d4e1654889c6850d953f7e341859719fe3aa468786c9079204047ef51118d4e165c67f8cf51a253bce2e3870288c3) (q (ReplayFast.packedGroup 6 0x1584042807b143539a60378e4b00923014788816080df012450880490122392c654862d1846282c5258f67051e01ba720c07b010e288a6b4c0491ee205843fcc0491422012404887f9009d09c613880950a7d28462998e3893ff3da4788406f942227fc0899126809301240378d2b9d6612ba608cd3109c11fe60068e1289b30eb488e406f809212bc608862d00921fe450589930e9e136462c806f0cd639a42aa4b979c3e351c5f74aa5a23e34e23fcc62d00921fe40d387d10c5a01243fc83c9154211d23fcc049195218b4525806f0ff1280e29f84ae8d2720cc4188693105d262e550817880df012403780491ece03fc26c8ca90c5a05e480a8d5f08c51366024862d154212bc26c83c90a6211d43e8cc030cd2302a26ccca91c9601243168a4b13261fe43168e4b0092264c6548a4b095e3d9c299846397ba284409489fe88270f740d3c3c90a6213620cdc7731d36295a037c5331c81012635280491a9601bc0cd8c590ba636920cdc04903360ba40808d4b180a18b40d38413078a134c2318eda834f01240cd82e90202352c08186a50b9e2a943e881a719b205820d3c19b0fa21b1c3168d4d034e0a2c3fcceff18911f460cd862d1a9a069c14586c7180a3d64314cbdd1422043c89341a78d4a352c2e7804902062a940378d4d03360ba408085c70ba618b411f86291c6a44ac04b8160833701bc6a58049172e0b2a037c98b1d661fe43168d4d034e0a2c6028d4b0d4a173c0248103154a262c20987d10f7a419c037813703351fe60d38dab13160d5462b8336834f18b46028d4b0d4a01244c58413078a174c2e38ca91a9a1fe40d3498b8092040c6a68dab0d4a18b44c58e351bb60a2c269832b06b23c0c0bb8f30936b1064776498b8092352c2e985c70d4a32a4316898b136a13340d38c11066d069e081823d0576069c0d585ad0d9526d63de8d171a01262e7848049065a13e46114049980a01244da862d1a96104c1e28d4d0ff3376c75984d28ab73c8c71191128093352c02489b50c5a30143e88554809318b46028d4b136a104c2e38d4d1b561fe40248ee51c9234fc1aa8334809335346028dab131601243de8d69066901266d58c051a9a262c6a585c70d4a01b40078f230ab60124199498b86aa01bc27887bc882717442e38413081e14c476b47f99a9626d42e887f907f213823fcca030c5a30146a589b50fa204dc3fc49899312262a2adc55b1a553b5e3de90668ff31fe4501c6a501ea034c00980af015a3bca3fcc62d180a352c4da87d11d66066e0b083c51a96174c2e38ca91a9a18b489084d3038a35940808ed70ab6066c11e87f88fa317442e38f570f7a280c3e84f578a6614dc7244f458a6211c2074c0e301d229ca518ca3102962f7a798c4cf0d4a3cc40468f02935f2a8c09d8b18932f26bc0848107132d3cc66a585cf0d4a39dc0b049b5936a3c2661185331a013c0e26784cd19ad270e58b8a93021e27c24dacc2309f202d4680499d933a29444da8ae6933b270c4da81091339270e4e18a609847352c2e884e0972f17446114b71863e0c8c42e4ad395a62dc416c8b9693fb27f459a4a35946a2d4a77fcbdd02362842779d1191e453b2e03b807d131d398600690da83970d240e54a979776047454b4a8f93d6046c5474b2396562ad416c8b2295c304ac526811315c1047e08f8e611526043452b4d71831e06fa52cc107023a2c024d6c9ad14b1359662491271aca041c6b849898106262208fce61020e047c58b4e61a0e62bba680ce611d963402766c10f02222762765ce61020e3a6e08d89ba9cd30cdc19a82271f260b3272fcadd157a18bc5694e558c02080411e44138b8e104a5acc2db05b22e52544cacd15760b545604a1396b2284a46aca8911a92f864008be0854b3b34152819304d9387e12f8bee9c372d3c5db810b162d3666029855497d73124893813114762d6c3178adc97bb27444fa862f13d52c7e33580b09423284453844d99b1a1362508ca970c5e2a3a504c103057a1b2a4ffcbdd170e18bc5f5413394222824099813113fd1576116901e826f08542ae8a0d026e2a8a556c3c908f51576099855c9373023466b49a5a0b626e20cdc9ad03362c7c4d24a13955a284c0a18ae69ae329c43178a9696b72d6c57b4d6796922a3c0838b129acb449c6248107151d358e81083369abb29c4689c10715ed31266248b26949b047c092810d14990ade15b8d70961f2c3c09d8a9e87b70f6c0204a49987a285c16649ad949226b408489948aff15fc6b38191188926d6083811b136930561658c15058d0fd676583f51c35343e1008bf295d704445754ca79fa60b2a11ac2cb058e19bc11a46298c520a3c55b4c81878a3f5a505c02d141530be14e82cc9543009c01184d694970f342d88a0b8052135a4d5c70314162a824c9ce351bb6135a3e8d067081d15563e88555132626ac5234a49935a29224d7c9af0236292a406c80d0646207a60cc02d1cbd2f662fd900c97a707bc8954b8d86360c9c45d4b65858a08f24a8c1e1142d250601d804e8ed31da44a88769088e250257ec40d009d29de53b810715f92afe2e58d98956f171c83e4a3f86aa059a422ca3f10892a9607a8e7687430efc1d049c3821e270a42dcab710b52556303895490f718a4136484f90f611344274a9d957e2e3416d8b64846b08d47d74a5b8b96) (ReplayFast.packedGroup 6 0x5140a48a04829f28340a78aa282e728ac56681431615027604e81731ebe0646747899282e702740cd83cd1e4a3402099c2f117fe0f9403640e9a1c6432450c409d833602744118133019a127c36086a90ce63a3c7b8816505e241dc14f85d1054902760998f211a0605cc411813309463c840cd84cb079a18b404e80e90322064c0f5912d0e91064e4ce862d0456019c13e884e832304cc79089ac81d3023c556409d82e6208c09980cd094602ac790849f025e066c36086c709960f343168489131205940c88f45013a00bc0e485a3070e03a44ff8a8f135e0ea438641918d5234ec0c8867282e704cc7908d031046064c0b28133094602ac790849f03361b0436383cd02e5082e1b283a7072505ce066812f0d5218b40b983ff07e20fe48418673056e158c1058d3b195243c2105c6a90ce6033431684411c7a082c23c419382663c84681819b0d8e208c09980cd094602ac790849f0d821aa431690830dd219cc4b083f107f21edc216837100c6064c00b4961825e05ca15bc1eb11aa37d415b41739a462a3c4d78997075205cc28f896091ab1d7c7b247498e9208ac5a4474984562a3a099c82302663a3c3a445ad94d6041c57841338d5204cc411862d1d1e25dc4ce8bff0455082e18286a90c5a158c2d6835b0c4a36e410583329047066c36084cb1dd627dc354862d026623545ff8823045628ea411c8231acd27de05584f5210525864f981091631066e4b0862d03362ffc83c49619d1e066c7af899312c1279e79e816892c33d7c68b828f851e2f720cdc19b1faa066c71c86a912c218a24dec12f02f91dde67780030e751c3638d8c370e1a1cac3bb805b07c228b24d7ca8b0236279a4c9c04f131700ec178419b81561aa44b084c9033618b46248e571a05066e05586a912c218b42648d651cae066a4bbcaad011e05824b0ca091be523565ff8470872302941c842719b2209c2230c61d08c1231e2f88fde8bc7178c80d439181ba0e422dcc5df0b7109e60e68278917b036c737432181220c821ebc3c31f4d0dee1eb837a8b0b18742c24843898a3a62414c6690561209e07890c0902b1aa46eb478b8c1e1e2a3bcc10320bd0d1e3848fcd08790d0e87e8347068622f22e7cb450ef22d0a220c15f032211042e78672901f3c840b04191860a064439042a5860a0a9439048039aee3e2425847fb813211e232bc4a10cad1fe648988c712c11ede04790668e2b281c1994709887643d424e47039cf2063c7a54693a09234b4270463397be38fc5c4427d84fa296c8204413950e044c58544099c3201a47b88f3d07aa42721facc85191218ca13eca5b047a174c21c427b84fa09ec01741918c563f6c4de819104d90f761ee83f5081229940858a548813293408c8a4687eb0f74570811d15d50f761ee8a5d149a29e21eecae11662041c57f42719c56071c14e82c88457210c46a406f8c0e1a743db86348093012407d806f180a189c26b83df15a904c60988aef156a051c5a84131935e04c409a8ada8247048c5a789f102122c5a037c04900de12bc07d83f504563f84761862d195209c41ee8b97026e139c5508a0b074212cc14886930dde03021fac06f04e218b41ee804901f6262a1eece4b132509c60378d2b00de2a8402480fb1e2609c2190cef90e9909c6037804901f63f843168ca914962f74138828f98920424893427180de012407d862d1952292c7f08977095e14cc158866909bd095680685a8842b1fec4018827101e20a4190824e826703ec7a9406f9a9601242e786a505610126654862d00de04cc0248c051ed2365438a815f1d26104a024c06f042a18b4138899304e2012412a862d026628e46548a4b1ac909c60378d4b01ea034c008800b0ba22fca12ac06f009204cc07a80911e1508567258d94834f28c4589413380de03d46118fe1184601bc0998d9502b6280a099c133184601bc07a87091fe24072099c06f01ea308c7f08c230ff2280a037c8150c5a01240998a97034e10241fb821519521004037806907ba0e841f38093147e0a3c0e481ef03da211489085131426283c74d4231879a310a0d3c0490266069c316809300a6013c118822100763f0c4c941a780de04cc3168049034e352c2e38049152e04cc2ae8fed09f108566a382551f85069e6a68093051608b41fa4133947e01243168a2f102a04cc0d38ca90c5a292c5f54133945e27dc0998f490266300c333862713ee0f240248a2f147e09c40378ca91ce61c0a099c9f7079201245178a3f04e220540378ca90c5a0e8470c847516ba0f9c52583fd146a08540ed8083026527de5178a3f14052056517806f009232a43168a97102a300c3338e7307ba069e20081a6902b18b40248a97147201bc70c8ca907422052349c9ff0d251c0e675804e826727dc38182150266038c3b68b0e945f3014024862d152e28e4517481593fe205251cc4011e8928be60280490d4a28e451f8ca9074201bc09b8a2f102935a66ae8b26945f28bc6b34a97823e28fe024809101fe01bc0bc49ff945e402c7fb43f58d4a352c78185d30cca0c4c62c406f80de04047348a0b05e901be4ff804900de18b46b48ca91cd2292c72581611e22300c313865f1e7a0fd44008a9716a527fe0248d691cd228fc03789ff18ae3b5e19b833504660b3251fc6711a5e12ba4ffce4b06aa27fc51f4e9b945e))) (q (ReplayFast.packedGroup 6 0xbfa4d7c66b0d9926b686f90ff06a23fd464f8c988e271c4c3368e0e8f1f01ec3c78e06932f0d4475b493b976a2b2c2488bb88f8b09fc76f8ff50c3e17c43418a6312761f142d547ed99ca19623e2c5a50fd91ad62ef86770c0e33e432487e90fce1ed43ba85870f8a123c35a440b8dba137a203c053009a208c73684070be600ec20549938b6e326a4c4c20921491dce3b98d0692ff0a6c166497b9be60cd41ee49778c3e09fc80047c794fa2cd40838b0084e70d1413987c692eb348c593426b837609aa3cec79d13651ebe3d7816092db0cd419b829d03460b324b5cf6d1dad1bf637e8b188cdf19b4333866e92d30cec75b47cf92d2275a17fc7cf18120bfa4b4c9c1138e04744d0466f8cde194a4b0c0151ee5257e2e585d10c7d175633586ca8a9f39dc069854f0baa002c5f949118cc619a436546c38456244209cc6c302722cf24a8c491091e2aaa0a9c84d15c6054c54c493f839e07645b1493d9d9601d450d4933845637e248cc3c11c5207921b9c97b06e6279219fc80112320cfc49348d5929212dc4a348cb91f23eb447e489383b2076c5c8488991f221c622488e09097212c49b486d8056008c23c4859919612dc462431d921622c418e8896909f213c42c485da25e2bba427ca7b109d216653d8b4c90af0f0c6bb482187863f5a31dce6b0616083c05880168c6f34c431d86371f95204e577851d16311b0e09c881286870d0c8718820839b073438c409b813618f486646738d861af4339484f96a2146c5a4484d828e0534553484b896e24f22f7c3df1a1e17ba386c70d121a13ec4774139979604e456d4847853e0b2a411c0951fc635f4201481395da0514559480b87b20f7c238480789da223a2d9c0270b6515ee353857a900724fc4b542318bd608c23f1c6f7198e184c30a88888fbf078c6b847db8b9a09b23e6c86d10e11ede3b488f0863f37ec18f884a8f5713ac468478b92be12dc4b44769896e23ea3a4c915064e22623a1c4ef12650636175818c864b3c3442e8325113d1c565b8884d065222ea375ce7f0d9111962358465005d146628c86ea8e1b140427e88e28e17080400b470983b632ea330c4ed11f9146628c86608dd72d3c5f1851d17d11a5648a832910ad19865a8852317c9146628a8519169917be2fa8caa8b930d4474a45ab8b96174432245a396122a1408789e083430a740d0452b9c3e34fc3224525963227cc0878a948a2f100c32244cb95062c1c08789de8527012c23582928963145c53389c7021e2bb2230c9e9151a043c588424993f209245364441940a092455d439385ca224a149c5f30525030e76f80c2856f1dac7df4283868e0ce2061c0c30d5242243419045060a3a52061c2b70186132c264834705061a0c354839320890a0e15b80c30996132420a428185020a0c0174415866e0d1e1428287005d055e1aa906a818741dc47984150d521a0c82280c3060a3ada061c2b7018610542f88bff09960c5c1ae8347102e22bc470910f02ae21da20ac0c3056e12cc22088f30d5211fc66d83390e26205c47e910f112a13b40b684150a55110647980c311fe205c45787df11f90d1e67f861f0c8219142d38cd91aad030e15b80c308fe0bc465e8346882b1eac6ce43998dae1a643e68cc6870f0fc432242e18bd2328a152c4610b961f8a149c4150c890636174802e81870adc26586a9099223fc84485f10d0633fc45788f308fe330c82288d1070e0a944708501088a0e4c198818d11a20f4c149847f11ee1a6435485810b4e1e2c71683890962285c06183410e160b8443b43878be218741ef8461070d0636323905d0d9635e404a818d04790e4e14f8332870f39fc32042a58d5217bc3d982a510050d1e70090ae856f027447c427b9026202c41288070bd23812139cc090fb508c62f28858813b18b404e82730a9642ec13d823112f60dcc3168db512ea3ca213dc09d04e60adc26484cb068e42ec13d434792f60dcc33385d50b92198475d8cd684f725fc4bd83730cce15242a586610c5a132426589b919ba43d44ba876884e7422404e862d1d5a0e1c2d590890d06132c35484c908820adc04e8393137218ac384843b068e10f41cc827b12a20ccc1828272872702748448683070e18b4145822f0dd50e1e2209089013a18b43748393070e149410f90428727027426586a90992422437389b90dd2110415b862d0b4610ec423828b07320e5c1988cd7004a0e4c1bf85631dc5168e31583df04ae1d0a220d089013a18b475684410b4616ae1c3822d066237cc4d245a38d520ac4220809d1d5a168c2ae89a48b473544844444188824224316809d070e0cc46f9822d1d5a0adc1c987488aa334b412b45259bb638d426d45178ee62c62220c6a9072602742ae82b11d5a0adc3a44393a1121b9c6a143878b563d7c66584da86f341641bc8b490a322f7a1bcc5170a4a2d4215bc62d013a0f245ff8ed0813b3b7c04e42a5819a23520cdc96d048e092c50f409d813a05f41bc819b013a03fc7f586c10d5202ac1e6862d21061ba40c190bd054a154423f8c2d208a32042588563019a0ada1bcc19b013a03fc7f586c10d8e1aa405583cd222a166c84482a50aa211fc6d785d90d2a0f946498e2d0e290a96844819b013a03fc7f586c11a8509f654389e3021e2c2a0c9c37914e1053e58189db021e29fa0a4c173029e) (q (ReplayFast.packedGroup 6 0xb6456d456f91fe126c32c86e10ade241c44b8855116237ec856456f8666144c27e86b50c563ee48238e97077a36342b780c10f9d1b8675b8351112a1b8442a88d3120e1d4c43c46e191f2181c78087f30f2a234443b87eb10a519661ef88ff0936195484e86590d6f23c435ac69b09fa19f628588ae8cb3080c707832f17ed195624d86518a2624d22f3c339177117962478495158d16de75783328b37225417288fa8b1709dc43b449b8b16126c479458b80de15b619e806708bf0d547b4406780ce23f220fc6691c1d0ca630e8f3d15623a5a033c58b11e60cf4037859b11fe0ca420f845f00cd0ca6037829b11e60cf42b686510d3a0ca443f88811d6e16dc2ef86070cee2fd2033c0670bce32c46858c5112bd166e037858b11e60cf447f859b0bca117c75b8e0f19a63a342428fc9181d166e19e806f0caa01bc479902d10ee0ca6429832911e23adc2cd869b0cb115b6816806e883f1a7414d88771d663adc20f85b70ada196619d87668ca30d4403387650ca2179a32ac35100ce1d942f38d7f0ca307847dd81648c97371c3f8458b91fa0cf403788ff0b161c4c19c902a8b17162c328889b0d3a2704325465191e223e434d867f0b16192e4b487c88c9329f430bcecd1601179622f8ea91a0a165c2fa8fdd191a191a2e0c6770cfe22a219ec06f0d160cf21a5c34b110516f61938896867b23f419e88fe8823119c2f98410867b23cc037833d11e20a6c75988e119221fbc38785b7083e15b22dbc3171d6915b66e888d0867b23fc03788f30b1615b47598eb7067616dc30988970cfe1a7419e45b799221fbc38785b70b7a13bc45045bd9ba222822dbc7c311a115b62c5856c8b1309fc30f8d588adb3acc75b88a306760d444438615128e16242b6459b9d66218c20f86e28b170c5c815433d867a35ca2c4c5e9119d15ee00590108adb1a6c6b9456181021582285c87704e62252260c27710f1126e279904880df01bc24bd0b711e50e662a3839880b31ca402c448b8782257a22dcb3513b20424580424f8206093a225cf211a0110a64f88bb7024e2a4a213cddb0f9501be03788fc87773e4421d41f99ed608f20ddc1bb0b363ff2037c06f213207e447f42799222383a0fcc8af00de23cc0fc845f208e0d6c19190e3084e3acc1dd8278884f117c5728c95183d107e27788d087770c8c65185e911a10cf62f488d283f307e447f424f831a1b32079c0f31ced07e647c806f11e622bc19185df0916116c2df83df064619fc33e8cc50fc21b8c27384ef18163ef470988a1127219c481b86f883e731fc45241bd8d361a7c492406f91e601bc0f988fd0f5a0cec65c868f1952392c684861b037a22c41918879120a07e419188e310f20cf41dd88d283f3432c12741bd997219a46548e4b1a1234bc0de88ad116a21bc45c88ab036e19dc27786591a8a1ec20deccb90cd234bc3d6833b0d1e32a47258d0903f20c8c19e8677037a151c20f8873036e1fb417d441f993621da0dec87d037a235a19ec6d511b617a419e41f99a5e0c8c43a88eb119e07e414c86770d6d07ce03788f303e623f2128d0b5124507ce45788f111fe09440f942e188521c446ee425186463acc46884ef11c2184c14c83410dfe16dc3f987ef144e1c3c6df8853188e27046cb88f483e707cc43c8eb303e6243419182e1126d07ce43b81f304a223fa1ddc6770379094630b81f906461a6c1a28ca304a2385463f86550bd2179432887e10dc23acc273893910c242a445041f391de0c8c65185e903e509e60c38880837b0c8c277899280df23f447888af00de23e40de827906460eec470433d91d6220449081f9067a107c17d43bb91ee23ec33b85bd1d3a33e213cc3230d563c7447d85c110ed06f647c8d4b0ba232a472586a50092238427084e706463eb43f487e10f6a30a40de87e50b0242fc36441bd86460bec445406f80de2434037890b00de23cc4588907064633143f08fad1d6613bc49b406f80de23fa0dacbad17561244562406f80de24a447981bd00de23b42838c910fe61e34491838f04363acc46e406f80de06f447981b5119222d4460850719220e3c28587f30b0e1e3410d8eb3117d06d60da8187124d06d619189550bbe06d42838c911e861fbc3878fad09ce3ef41d18967071e2f5a0dac3230d36239c35a88ea80df06d445b81bd036a22d430686b1115a141c1c78c910a1615b43f785810b1616243878dc500de1c544b98761112101be64887ef0e1e1fc43cb87f30f1a141c2ef869b0c923eb432784e7092e126c7de80e107461c742608bad08961e7c19b806f084e1d2c1088278836b06f447c83230d3625542ef88e10a0e324432487ef0e1e3eb42738c910fe61ed44e088f7211a384c32c81b510a507ce7598930837b07cc486890b12b623140de8369830e25720dec8b106821a740de41f391fe23f445788f3077615ec1a088f906461a6c2ef8607091635cc3258d0d0c4a3a1433e81f310ce259475983688af70c8c19a8bb90a0e23821ddc9c706820c8c34d8299198a16fc2da87e10cfa1b8c27381bd12c6384c0d283ba837b0c8c66287e1053216d437184e70916384c0de857b09c1271e19185bf138319fc44a48a38cfe228a35bc5e9212517062ef86770b81122e19185df194621da139c31b04e50b4e35b82d309151e4e3c986309367188c7fe42ff868a) (ReplayFast.packedGroup 6 0x297a1f6c4a109390aa604782a8864f24642ba8d5e8237046c4cf810914a5046e08d8107136d0c461888326875f0ed41d78b4087ab36ec6388268876712045d18b1f002d0e4e6d686a300d90e36540811116090aa621882a886fb22b474288ea869738ac6388754868b0d6c0b4433d965a2bec0838a74865f08f461d819486533c44390432794ee2cba125c24b14390c6e293898286230c44085811d14a10c46573811114c10c0649986c285fb0e4c47540c9818202fc6f980c885c30ed425f42dfa112010a154c3bd08f10a865d9849315910a5e5b08a20851b024c87b8e6c84e71a2c0374251a1d203dc636864483fb30c407b89fb02d107ee5398af9021e274a0f9c0250ad106f607b8f548363040426941ada05e31b20cbcd8d1fb1010e02188f080b3043c58a4043808609440fe8513037a06b402c80b51d463424238884f009223e202cc513095e13ec3b482ef0b362e62021c89500860164082c8fb1d0a22ba02cc059037a1a0c021825103fa13ec47f88af0d360a5c18d850b04e6041427a8d3d15d20ccc47c8c910e7a112429787ef0fea23dc60384d11c2e42c42e1810d06010416457825103fa13ec34d850b0a2606f40d688d1020a07cc3de8d7911f217c4882861f066609fc3224059837a1a0c021825103fa13ec0d6812f096622bc47f829706361a6c2858273020a13d469e8ae9066623e44448c910e7a1fcc3f788f70f1a1e546038058820b144c46881f311f244143e28332808709440fe8513037a010c35884af096e1ac408284f5182623fc177847d0b361b5c64889790c95041625b88ff03f62342021c8fb04a207f40de81ad00861a0c08285f11baa44440cb410598ae13ec2898933036213ec468885309d604120d8c6f30362139c19d88ff08ee23e2021c683096623fc0218dd514c6065e6a1885311ee1e0446840438c2623e44448f010fe61e143a88795008623442fe83d909ea34f4379831709c640140cb404389d60f4c66085e10f360fb44298275008617fc197843484a3125c0de42178b0e424464585b8837b225447888fd037a0cd40fe81ad067a0c9c27d8bb8837b1a2c0de41fd835a23820dec1bd112907ee27587a8820b11143c18cc080b3184c10b83411d2216d417e85c303fa07ec31a8105084610941c6807900b1085e1a282b705bd07ce78087f509a21fcc3ca878d0f0a184c27e84eb1d063c3c69381b9180233041d981db00f212e438c41bd837a06b419e870d11fe07cc471890b121213b42de82e083e706f447f81ad067a07cc476892d192219ec25b87f10eea1ae20f9c4ed0cfe36743f387e10eea2fec64888eb096e1ae20dec1bd171a06b419e82170cc207ca10bc90d121622c433f85be83e706b40de833d0e1a23fc47e869b1b3a1f845fd8c910df60d0445641bd835a0cf433081bd06a208240d6833d0e1a401418881f30cca19ac8108317042e26b412888fd0cfe367415487e11f6623a2128c8ef125e2494495867f0c1e11242948d6f122d07ce312835121fe082486f8513200a3ac415090211932391c85341bd835a0cf4386866103e606f410bc90d121624145de8d9c837b06b419e8661037a1c3412882171b3a1fa43f087b517f61f8c477888522162492128c70d051a13543f7870f1b3a23b41288882851b24bc6ce87e117f6374c47f4217869624ba0f9c1ad067a1c3428986a70a96102c331904b0dfa149471c90710d9906b644a81ad1ed20a340d681f3063a0d546fd8333042d0a360d6828d1dbe17fc31383df0bb60bee1028d0e851b06b418e8329051a13b4453428d835a07cc194889d113e107c1468e33112221ac19182fb199e3772194c32903e606b418e8b8d066a0bbc28984af0f6e166c5c7432988be06b218ec45f00dd07ce60281ac808b23440228852835b0df430e81f3035a126c28983df06520c742f884af0f6e11741ea84f520050f5622684fd11a60f5442a445d9302176c757833317660c7e6fd831f1121113642f88df07ab01144f7437d863a06b424d851303e6315c25787b717ca23fc27e88d3120e2154226804517b63f8c4f7431d835a126c0f98339064a085e28984af0f6e2ed20f9c49b035a07cc47f831d0e26144c1ef909d095e1edc5f284fd1212085c44b437388ba18741018ca106e608b484d431d83e606b424d86551a2209fc47f87130d6a0c720f9c65918ae196447f81ad09360df40f9831d8a2612bc19a87b7063a2ed20f9c4fd03e62614002437d835a126c28984af11fe3adc3db833b0d3a2f9447e84fd11f216f42e087c8842f1a442f741ad8ade16dc10b85f308ba0f548838585200e018c2a4868506fa06b42ce8bf31e9e1c0a10bc56f0b6e23fc24d845d208e1c4c35b419790ee214c69482170bc6065c47a45b791e215bc62b85b7093623fc27e83250bcd16de2b78c570b6d07ce0f986150f9a0c9c19188688c2b201c4478ded111907ce34d867d0c2a19440f9467d89da229c63f88cc83e71854453869b1bda07cc46446158d3613f430a86f70fde1c3c63f8d9d119916de24d88ff09fa1a6c2b78985000a16dc3f08bfb1e02373437b45b789fa1a6c33e86611c1e080c3388313062e232a2b7c49b0b6e15ba337cb8d0ca32244191889e8bdf22c463f88788b6f0f7c30e86510d0617c4882866f0bb616dc30e83df0d0619bc2f885db040a17ba315cb75173a))))) (q (q (q (ReplayFast.packedGroup 6 0x7f42a0853d03d2023c06584f7102a07c41e58f83084a2aa42188d1908ea3cbc67f40cb83d207f402180bd02ae12740de8555066a0ce410190570196057c76c83150cca33ca0f4c1fd13aa010c05e8157093a06f42aa87af067207a452d82f083fb010c05e8157093a1aa40de864b0d061b240f884251c1106f60de80bd00860bbc354820103fa3cf43d781f10d921a0c19c865084031504240853c83fb02f402181bd03fa047c1778f710c0200dc35490d903e610041fb90830d060e4c364820101963b620fec043017a06f417786a90f5e07c436486830cf506f677480bc83670744630415785de02f2096c3350cde06f432440c98c3e0a0473240bd817a42dc0648bff008503260fe80bd0086032476a8e4d02ae1aa4341828519c21b3462b85f10bee3f5406181b30259055e02180c91e0a393476a81fd02ae41ac1258f3b0196279a0abc0c900863d74726815b090503260fe80430192093424e847d1a01032602186ad02ae03241098d00849b010c13382de83fb0a8c02180bd0bfe0a14170824d03fa41ac125831981220642170c043017a17fc142824d20d640fc16fc0430cb2198437e424d849a0a8e85b80bc849b02f46fa8043017a17fc142824d1a760f7c6b542858d521a0c7f680c30d99093602190770ff223fc1be85010499099e6188df3018200ac241424d8b362e7211bc2db16cd08be11790ab15dd08be08581211375084e199831f0a521f1a0fccb2b15f204244e941338c8e19141e08619073904b61808212817b04cc09681f9017a08bc19c822d025a30c4680422fa05604ce021812d026602f404b866f066a30c40c88648826704b461883350cf904b602180ab049a0cd405e8133046e0ce46d4812d0a66010c22682a3045e3adc1788cbd1b5e0cba096c0bd049a010c19a8133025a172471d424d826604b405e8043049a099c18c8533097e080c6594267a0a638ea126c237017a04cc337824d02ea010c244812f17262b2c53e847719de1cfc3bf82610a26025c24485330a6a12ac5da8bb105c244dc359424d817a04cc09680431c763ab46a48d1d0cd904b605e824d06720a140218133012e04b405581750a6614d42558c4b12be0bc2126c24d046e0982126c043025a04cc29984ab0a6a0bc42458482846f3c14099c043017a058460d808d026504b602180bd025a12742e08d1d1d5a1942096c0431d0e02f409682371b52092e02185250cc207ea11bc237017a3ab476a8097008615a40218e870cde19b211bc12d017a08dc19c822d1a0108de0218e8706e61552096c0bd1e3e010c05e812d0672058413f8df3019212ac3338c5f049504b602180bd1be6032425586670d5e04b433783250e92080c87c884e825b2cd432a8b92817b010c05580bd049a0cd409681f982b63ada096c12d017a0b7c29a8533049a0cd419c8203008605dc0ba84ab03f208dc255848311f20f0431442379e0a02f20fcc5f503f2191a096c04305be08dc05e412b8852099c096812b13450c66055804284c309842f381190256295a126d02b0499099e4ec812914f909865808a7d02262eda126c66f017a010c16f82371e0a192211bc177032102f602182df017a0cd41268237098a137429e84811a0108de02182df017a0cd412682371a02047c32c8481019a15047138bff05fa0c644ff423780860b7c05e8335067209341018161108a0a8c0b1830504ce35a4680811f046e25ac2408089006e3dc42a684e304c2105c6d68e891ace3e3c1f384c321862bd40438bd9039216a46b28a0f08a9099e1a8804305e204cc23785aa849b03243359005049902f681585890cde0b7c021867f0f8e30c40648df302c60584356854106b6382c0478267017919fe4bd853c817b30c406486671be6150425583bd017a0ffc23a45898b1230c433ec66f0f8d162616f804302c2162433e85548b133cf47b885891a223c4233ec0c91be61abc2a084ab08da30b233dd083023d19b65dc8b930086198624d88ff0a022ffc17e46599a3e2caa32acbb9176a147424d456f8ade2a7456182d916d1194684183dc8c97420c4d2445d94b20444577424d9862030422e8df301923a2412684aa8c6b3b2c49e89c88c2b2f2c5e2851b1781183e0858a568bfb1bb42e582f08bdf146c3178be68bcf2a4c58b8111176d16fe2df8b8287ab3b3c1ea411b823627122f1d0eb023d170e293907f162909363578f348337066c5be8b63049a288a2e0c0c31a3916fe5c08a2316fe1cbc57b45998b3206fa2dec5cd19f516e632286470c32421a2dbca43020e2a7a2ccc599038d16161d583b1179915ee58a810913dd080625584ad0da619b41004569931212fe74084be865f087c1138305065e32621b9cc1b02c605842b48f3d1ee20dcc1ad456f953a0b5c16a8ab88ad338dc7884549831e3702297c739221914a606080bf00463e5a285c0951e8d138e0b0816309560a8c2a682611ed912fe256844d0ce236c224ec6a90191126e48982e51131120e23f84ab095a1abc61640bd8d5e30ac1ce85db001e004c13180bd00d9092e05f857b0181091e123824a8903262c78c447781ca11da23ece8f184111de06f8a4088bb30c40b043b3844a08dc2ed439790b6249a151c483054602c2100c39700c6098410083b2889b197c33184ac886b107470343d583fe0f5411e442581960bb2211cae30226) (q (ReplayFast.packedGroup 6 0x15441cf404b81a2342426784cd098a14c436d805d0be603241ad804b082a0d1c38a816702ca058c0468d891c49059e1ad8343174d012e2f986470b7a3fbc2dc86c10d8e1aec73f854f02ce012c143823f047a0dac351833482cf0d6c19b87150add017606884c51a12133c26685310db6139c02e8199082a0a041a3816712be409c80f86db0e2a09d411886c501e626e40b185290aa20d0c10a903b174108c648884e482cf1b6c684859d0b4e1b0436386bb17a6153c31e852902ce30541a1827a8333034429884cd099e342402e84c50c8e169c36086bb0a9e18f45998fef0c8e1b1c2d385bd0db63424273819912ee0d0c1188335218a41ec71685e7077609ea118c6c71a12211c1a186c7053e3b5c3ce41998db60cdc38a8231182a27040cc86e480bb0d741ad861f12ee0a0432385bd1cfe0a3402e419991ea2254457819910a5099e0818e02848f17d42e041b5a05e42e422d411b897e0b2a068c4f301a100fe01f859881df186c123907481a30344014868b0a2601bc0778042805315040688ca909ce17a427890770aa20e8c13382a108de186c65c87ad0cfe19a41ac84e50bb234c401486d3101a20dc0da84e3023500a66d380d501ae15ac014801104fe070c43d42a189e2139c370876320ee32a462c80d50cd21b4c2bd42678aa232a483b83a30e9e3abc8158cbd062e0a84237846d0c36342465c837f0cfe197c33484e50b960f942f28819070e099c01481c50746046c86882a301720b148984267888633a475e88370236207c41f82670af1046e08d85b70961099e060902d095a1fa43c2882504ce1ff22f2d077070e1b4a150cd3f20ee32a43b180d5026e15ec65486a51a96171c2e884e50cc63f1442b86c91cba1e9c76c8e631ab506d60da85e505411b863528c588af715ec42044e3866a138c19b4579905e20142bc882c8b6f124424785b712a117a684c80d08897341461642678bd2323a068c4f101a2150423f844b04ce1b82225c10308fe0a7c2728daf0b9617642e8842b0a16112c255467d8d52040c36682b30cf91b8668084e5012a2502068c4f10a26019c40b851300ce034409846d389ca34c409b424d9dbe0932285cedf0a150c7e76f831e855f3b7c15742479dbe091a1f6cedf07d90ece76f83b281e73b7c07944079dbe101a339cedf0ce518de76f8636840f3b7c10346c39dbe208a35ccedf1ee91ade76f90228d6b3b7c55246b39dbe4182351cedf0ebd087676f821c8bf33b7c2fc469f9dbe35ea348cedf10511a0676f8c7885633b7c158467f9dbe1d5a33ecedf208919ee76f8eea8cdb3b7c69b46679dbe412a32ecedf0cb9001676f80048cc33b7c62a465b9dbe3fd201ecedf00790b0e76f82c28cb33b7c7e846579dbe336a216cedf0859095e76f82568cab3b7c79f46519dbe3d8a160cedf0581192e76f8fa08c7b3b7c7a946259dbe3ae2307cedf1ce9181676f8e728bff3b7c73d45fd9dbe39e22fbcedf1cf9179e76f8e0088073b7c20145db9dbe34e2054cedf0151172676f8c648b833b7c62d45999dbe176a2c5c323117116261728da08af720dc41f883d05a620ea2b5c3371b3115a614b86588aa3003c00a83e317e502fe05f80c1002615422aec1b715751546015837e88ef196c23b40519ee201440298c75026d138e2fa81ff04fe2d943dc428d9dbe3dc414680510c8e398413642d38cee42443f387750daa18142c382d30ad5034606884e2859f0b3c234454d8a26019c7e3806e8a972fbc76f808d0aa101ae79080c1017e008c00584871c1e01ac09b413f8a96285409f813b1401152e5198b4a877711fc1dd4529866e1c544fe452183b61c6228bcd650402157468044f78b16214a260c4c110a90a4e4a1844712ad054e09c829302a62f4454d41bd87be383c21e8fdd090a174c0de41418282054a271c3bb1a0112fe33289ae87773dc425f41bd837a0eea25fc13701aa413406b44ad9072311c420449d937e1662245d0971d3d109e31e8426852704d44264287850e0a4a1b6c47f06d906ee31281ba87df0fbc41044818536307223ec5cb195911de34f879888eb198c340436d86da195a1bbc3770e2d11760ac8da688b73c5416440c3898a030a214c0c322410dde3a2871f06ed10960218178851b024c1468756830f061c418405993de016454843f79c5630bc0df439d8c3607a21c9c7b705c10e1e7618d0086e71cec886432f9bca22f210bc677042d08de54482d7046d061e408818710690c7e30d85f3070e176a170c57b169904060808c1905e90b7e49f89cc855f186c28b42a383f20a5e40482e510390a1642e8b14849b00340058205055d092e1de81fc848f17d430d9023012a3bc2065c58d019508be5b68b591599084e5db8bb50a422ec2100c7c708ba183c53441fd88023b820f4c6471cce19120dec54b07be378a0abc02500523bd2096c09d0091032e4fa8b5302122c6a05ec22f08b5010e02180bd019603f40ab812d03fa3b6440a412d8086055c35480bd019603f40f481fd098a05dc0de80cd02b6056476c8d3519e6199480b812c83fb02f486b80ca83d3010c18c80ca837b1aa422684ad20de1a020afc247052d032e05e80cb0086057c26282ee82bf010c05e80cb02be0bbc06186c50bf9057e0218157093a032c26280c30ca1032e02180bd019607b4212905505dd032e05e804302ae) (ReplayFast.packedGroup 6 0x421c5f340e39a763da41ab833b065e117c07184e70fa1038e14c8ca903262484071887c8327064c484913510f1064e2ef8299009232a416988811b4606dc44e819306ee0cfc2d4896f0f8212445f343778ec2361c2c09087136225bc5ba849516dd064e1cb8192869f18042fe432f88be22ba172c89705ca242218dc1c7038a00441a742a389c2137c2e890a2849b0e8472786c883cb0fa42b04199880a0c8209acb2b15f204d45ce41938516007a0c8c0c30cf905ae15184a51b29038e2ef867706461a1c36f4089865e36e2034cf5f01861ef202ac2bf1d81007e00f8b2700aa066200fcaf701122e1402a80e302d6007c034810b12ea35746f98b7b1e660b14868868100162d545bc8027074a0f141e6804f009a07545bf8b8b07ce08441bb406981122e1402a801f010a01f403b8b8313a2288c1e48d3109c210040348e56815339c47034089886a015400f8b890a3a206a02acaf701522c9c690819100aa288c7b881930e7e1dfc0448b8501522c9c0f28abd01ba04bc57b831b170609342008b7f170e0ec429184ba8327079455e80a9164e0e4457b419183ca2af404483ef1709022602a8a23032202245c18cd901f6064a044c19317122bdc07d80a9164e34840f28abd00aa288c0548b270322022457a8fa3078a2e045bf84951f6210fc1c842db8d7e3e4a02ac055015205840f2cf21032735a4054cb8903ca2af40c8812f003e064c5c280ff0932288c0458cd902ba3e8c0178b8316fa2e041e2849516fe3ec43ac873f05ae33bc5bc8a7105b61d344c88b630022192c0548ec50d5e12ba24cc193170a079455e801f0932122424a8b81077e44ca24cc05503262e14097849907920f141df85be8933079455e8af7014a064c5c280ff032204bc00f802f1faa01cc5c1841d1c0e1cac39c80c719de037c5388b790e9a192c792419395ee079455e812f08da2e0c00f8e4d21d2064a236c4910a36260a206c2a7047d0eee01b83f30552196c717439fa0920eea0c8c191073e2c9a0c8cd2309320094016801f03fa06445c188f30a4e44845c2424d803e15c4773861d04990fbe2488b88873f007c76a419395ee29c400f8113032607f45c3426b854e010a0f2c01f01e2060c0298091032506ee0788f7e8333007c0be4053814e1d3200fc01f157a014c7908a7081cf0f2c0f2405380a612b2051c1dd18c1014e0298b850a66007c55e8f211ad1014e00f8abd0966034429a8b83076a2e242898199012219545118e41083a2bdc01a814b0f1e016c1f3872b1f1a014c005874d14e2028c0738b7902222dec11987470e3506660c9846d003f007c2548199170614c406841998332007c06884a8833306ec5118199003e2c9c07d8b8915ee10747068489092a2e0479982b1077e3b240098f4e8377066400f84a90a2606ec79e860501a237cc816806f003e12a40dd819901a237cc0818f330152027c07d8089164e037421a848909861284063802f17021cec0e48eee8377007c4ba419994e2007c6898b26803f144c1f78b8315ee029400f853317122e140a38491076a0ab200fc3ef0a7212b453880f7170e2bdc1f78b830a262e2408b89d101220e7c5c083bf1f4609ac00f8489033206ec7b84199970e2bdc51185110dea06640bc41bb877e31747d180371e7a2bf430081ba84d702445c18417083a288c01b8f710c0a3cf4788815d03fe09ac6378c2b0819007e0a380a50a1e1e8c3d287390efa1cb4063801f00323d042298a2307ce3dc21cfc147014a0ea420c84950a1e1e8c3d287390efa000c0638a2300323e7c7b841bb86ce3b1c7c483c51d920e7c6b685fd17fa16547a786cb136606ec3ef44ad895a2e1a1f7c5130a6e2e245c283ef16fe0ec45378af687df14d41f784e0895b044c57b44a9964e12665c3810d15ed11b67908abc886b2e2409a8af681c703740718abd1b4e29c2126c09507fa19fa034c0691a62196c6f041fd9e3243ac72b81fd0bea0932051c0fd012229c457b80a302262e1c5c490710a2614d4299817917062e14097804301ce0ed415380b714de1cc455e872702b2288c720843488b707c4625444b93e6272428e89ee8837182c2c387932109105626286a9082a33cc331841b0da203f408184a921b23df4225441b898a0a1a20ac5a50b2e30b442143bb99aa137a1d1c0430a2614cc255806f04e61e240334387987a0624639905086ff09cc0cc436b879a00bc0f88cb4865f17446a542a38c1e33b2150c86d01a90a362628048850f034429e427b9a2a1ae211fc32f19dd08c633b84ef1905085630780d6840b0cb402141998332019a038c0d10a7500fe6c0803f00e106fe2da8cc50c9906660218fc100dd059e102870a800701ec20d800282a719dc3eb413981a204e440b4141973a2cac09d8ac082733654098404b81a2131436d854d01a21314025804911fe12cc273881711e2181c1a6864f0931012e02588f88193075c5ab404b809634146f785970d4e034429884c5099a133c75486470bea33d41408c8d037e3f744b0408d827205040a9404b811a3adc025408d81a2131426784cd011a0a040258d090a621b6c1b0902b0506040c0b3895f09ca19a44dc80c882cf1aec5e980c98a9e0582046c04b1d6e034426785310c8e1aec31e84c51a121b6c278854d0b7a418c1b09001051a3402025c0d1099a13140258e8d00bb))) (q (ReplayFast.packedGroup 6 0x1c5658b01014a006401683bf079213245d78bb11772051c7d887590e7e031c06f82f517250066158800b01022edc58080131752122407b8007159612841f78bb9175e14dc0a38365176226d420c876f0f46143a009c4890016001c5658077078a2c040528081176e004c289853717622ee40a3809f09422ebc20c850f0f461e943b787390efa3eac0638363003240ec1f38f60813f0ac403b4013801601dc1e280f70025020607b8533002501de0038acb176a2ee4255836700ee38845d88b0100fb051c236407780ee002c5db8f1b13b2045c5804077800e12ac1b3800b00ee27640cc83d70a7101de2898007089a12ac5dc8bb50912002c07b8acb1f122c041f380a5028e443439d877d022e2edc29a8bb10ca20ed404084530d5e435202ac1db03ae07445bd8b5716d608a402a400b966a2ee400585130a3e14745d88bb500b70f24340401387de0ac2005c8f300b603ec0038acb166a2ee409d800b091202ec1588013013e2c042508ef7021a2ebc39d8bb7017a1dec2988f5117622ea420c8f848017016c5dc80fb000e2b2c59a813b01760ac4009800b013e01dc5d7849505a202f477b8bb71e321cec7a88bb10ef63ec45d44077877e10ac7e4405b850e23ca029c07d00ee2762003cf210402014c0038a7d16020c64766402183fa3b32003cde91602001c5da8bb902b63b0c53e82610042016c5d88ecd0086100487581031b9e13e202dc51b11e5008628980431b3e01ba003c0070a2614cc010837f1b2a008600385330155001e07880a70042001c0668d32800f00841e48fcf1602029c251848901e22ee4067815902b628a45d3821d000e1d3453e4007945204bc04c83c9175e02cc02d801f00f2001c1d68bbb06d6010a02dc1ed16be2e4c16a8b6a800f28a401a81c900b602a439580070e3603945c981f103da078c5dd815f072a2daa010cb01014e128c5d7848917722ec41d48419004204bc0ac80cd1452000c3d2850f176e1d34508837a80432ee405384a3175e2ec420c83a9093e129424480f119da05ac6d38013015a040c53e80d3104e007c043814d17520f843ac81cf03022e4c0a28020839f17dc3628893172600860728020829b0f14791911909b5034e5dc8baf176210645808ba720d60c3c0a680d31f0210ea069c83506822042053c0f101a62c040e780a706f73b3453e421d9772105c2108dc3175d073e04880f1030505165c981cf03b207740ea80a316d62dec5dd8b57028a2ea2051cb9303aa08745ab4085813211ec7b889d908622ebc5dc8495086602940a380c70e7602145c983f30c6e007c16b807f174e028c1bd863917750fce0ae82d7174d02167c387bf1776007c0ed84d880ef0214041807717622dec5148f711e7a18041f98221085a095c788421d9726073c0ec81dd16d62dec10e8bba85a30434580425b877e44cc2518acb091203fc1f78bb91e763e8c4ec809901162ec45149069083a3dec395873919de0ac453e42599aea2ee204dc4270c12026c0028ed2828b062416881e7012e0e0c5da825914fa12745c980fd18d6116c5d38baf0ae6183c5808acb0926051420682ec84b30e0c5da809703ce03dc0538f6b0f962b2c5808ea5175e2ec412d8259092628a40a4872e893b0b8c0058013194e3b04114864886eb0d941d38374893318b471e443f87fa3dc210ece2300260872217c2bf1dd110ae35386af09ad082e79c843f04150fee29a90e887df134c35484da8417124c1054095812a00ba0c7c367085e0fec7ca8575031e10ac2cc429183c2338a054c421015105ee567829082e7206c0bd817d02e61e720bdc17d1036181409e41739b4e02340bd808b02e504761f7810b023a293a23bc05711c9072e0e580c50a120e3c23b448b814a1f72240ccaf090111ae29a80d088cb37cc782854080db05a40b1808b00d9117e817901488ab18b414584f7003d0c2e18585d6886b3a846ca8b4a849f093c01586ea88472f9c56e849117d90fc659d8cbf08450fbe571811114bd0f6e28287d486f7023c35a4333810e1152044c61f220a2b7c0448332865f0644882431f8b7a3e1c82e41ef88fe02ac27285310b5506d62e985cd011e176a0d2ceaf0cc104fe09f8bc30a4e2efa09fc51d0d1904063db813e817317cc30d80b90202119c0d28d4b0f5a3a1c183859907e212bc1f741a58202119c67b817c820302e4195861b0be6191431f81ef0202025c3a7828882033a1c08080b906561eb4684861b0be618fc1e6864506a640bc26b41018a82213c2f9861b0c8a18fc0f780b906561eb41aa881b1d0e0d4c3a0902f01aa04da05cc1b51d0e1eb430d8d591a2217cc3208645079611ac684829b1aaa040c1aa848b0a560cbc6228e4f020202e40f88d8f12fa3d341bd88f30a3218ec18f40b987960a6c16582c903d63e6423285af1b0e321c05c81a5002e1b0c10783da8203040487682ca865f19a465c41b59a120a6c6aa861b0be639ac8168313093a40bc0da85d91e2a0cbc16481e70512119475d8f990c7d0fbe28c88f281d73b5472685b081bb03740758ad6874b2f946b08bd687430b645bb42f78ce60bda1cbc47f0d5244621c8c58b12590dde6c1832311650cbe2c9903c863b1aac2bf42d3a072361a0c9c1031fa6194a071cc050c4e32dc18e8d3b009232a47b4835701c6220c496890b124606dc2c384b716e6) (q (ReplayFast.packedGroup 6 0x13847de84870ba20f9452d826d0312005a0abc043214204ac0aa8eb70669055602190a11a9d05362e387da8033010c00c414595ba0e845cf413f83d6090209dc5f3081d04e609f8b39166e2cf208ec4150a26153408e91048097012c26684cf1d6604e480a8347203e01dc4d241398096133c09c846f1cfe42bc2704139809616ac270404b89e6012a08ec20500dd012e299804b11f9044609c853e821b160c1fa40fb86820a6434e81be81cf0e3c3ad910a81c7194c35f82cc81c316145e783a717a9037e242837081b719942ea40a181fa0282069c103049d033e26089068193188418e40c797fe06f205fc11d067902ee0ef8386816f18b407140b38a6211aa054c3b30469029e64b85f88147174423e40a181fe422a04fc237045d02166be840681030e0c3e5853880f72c2c0888a8680eb278c0938a868013002402acff91ee1002658b81230012270c04580f721c100265e489c3024627c408a800900aa0af45cd845d05ae2b6202ac0f701161092029c6a901861b3201ac4df004319a42ff401d81160564863401983e605e2005c0190016014c59a400b80320204514807916f601d44ec807b176200740108bb5000e2b2c0058a7d0142036c5dc893b20d2443439f877f006a2edc87585350452434c155823e806b145425d401980422ed402a803500322ec201ac081145201542898021176a001c565800b14fa028406d8085013e2ebc5dc893b20d2147428a910d166a2edc39d873f0132092c3bf823f13b200d425e82a71dfa0b9c0218c3f1725027e0408a2900422ed40038acb001629f41d58155177102160408a2900422ed40038acb001629f420b8035010a2ebc24990690eed021620b8081145201542898021176a001c565800b14fa02841de8bb9127641a428a910d176e1cec3968f7b03fa2762040c021176a01545dc851b1762027c28a8bb70a3a2cd4003893b0a262b2c0058a7d01b6028c20b8431175e02041f08ba907860fe40428b0081030084003893b176a2b2c0058a7d01421d6439f80808147002c53e8e190c2d027e0108bb5000e24ec565800b14fa0284097910d0e6e1ccc1358ff280ab0084003893b00422ed40038acb001629f40508035055a001c02a8aca8103443402ac055177100d60108bb500160ed41d883b907562ec45d48bbb175e08047c38b93000e2b2c16c818f16d5008601a800715962ee40108055828e2c02010c0130a662ee40038acb001629f401087310e6a33bc24a8baf077e2ee40038acb001629f4398873519de12540404021800e2b2c0058a7d0142036c010805481030e7c5d74055802614cc07f800b188204aa010c26b016d004e0038acb004201540098b3480ab26f4010c021000e2b2c0058a7d00aa0f141df8baf010233bc24a8bb881032ea45d8800715961cec3bd8fb1177101560108bb1000e2b2c0058a7d0142036c01a80ff2266136c24480c70e7601545c982d916d60a4400f808703b232ec1d48baf1daa096a02ac0071596002c53e80db0f7e1b1c00f8bbb010e0edc38440038752000a01acb01166a002c0838a7c80430f24580800b14fa0084130401382762ee2005cb010013001c5658009028e2ee2004c0071596029400580131762026400490f3000e2b2c02a8bb4801300245da800b00263f545d840098016004c5d8800907f62eda004c737000e2b2c0708009145200d45d483b10102001c565851314de2ee2040c71f00262ec408b89d91e7a3dc41dd83e706ea2eba01ac013176210fc4ec8035022e2eda01ac01317620f0c0058099000e2b2c29a83f9010a11ca004c0071596029400580131762026407b8035010201d403c89d916f61f2c0048ba907860ff47ce802f1bd6055c0078761070100260098bb1001603dc3e58bbb0e6e001c565800916d6027c5d783bd0f7e0b645c9409f8ace082a004c00b00262ec404c80f7000e2b2c5af81e1077a2ebc1b2820b001215940c281c104ba094c201869e810300d40038acb01c21cec3968737014a002c0098bb1013203dc795824301022dec3e58bbb1bbe2d5c0f3802f07860ef45d48baf06ca082c0d980090aca2dac0c281c08103001c56580e10e5a002c0098bb1013203dc6648b6b01ce2eec1dc81db1bbe3cb477e8b57175206a44ec40138016004c5808073011628a40408bb5000e2b2c0a180a5177224ec20e8c17221902060058013012227640138b01022e02045db40138026002c00dc01b00ef1a4426f401b81ee3c2a009c00715962c040528bb501c20ed400d801313b2155c39a8bb91276051c88640138036002c03b8bb5000e2b2c0708b01014a06645d480131452050c7d2873b00ab24ec8864013976a004c00586051e7a05746f88bb90a3601ba00dc077176a002c07b81c90036027c4ec81991752028c1f380551776312c12c8bae80ab077402a8b9281470c84005409f8392002c07b809f07ce0fa45d480bf01462fe415f80c91775027e00d8bb5076a001c5658b01014a027c0538459177224ec3c881470a5d029e00580f71c89027e00580f71c8a006c5da83b5000e2b2c58080a5001603dc5dc893b028e122c88685910e761d345dd877d028a116c7b08bae80ef110c109853911e5006628d8bb88027004c5d48019176a0ec40038acb16022ee45378019176a2ee400585130a3643a45d8401980262ea4244800b01ee) (ReplayFast.packedGroup 6 0x284a044c70501120d62035c2a704d6032c35290771806375475190b702fa205c6848051060211c4035899c819723ec056c2a7008642dc47988170d620a9c17780cb09fe140c0b686b1054e02b407282e51a760bf2072d0b702fa2caa066c8e11a7623c2065c2a702da42dc0be86b105de166c59440ad91fe205c85b817d07b502063228e6508d501f6021881680f314fc29c85ab12be03fc040404f826e205a00cc01901c900f680c8fa90b61001e003802b816602aa003c019000e005e356906c800f00f4003801700e23a2429f84f30056130c23f84e503de257c1408bd30e4100ae261847f2056383c17881ef0b96174401582830097129432b403d803223e2014c71500f9005e00b801908fe02ac272803d0a6612ac1e0895f11f1005e00380291d12006423f80cd02b63adc2a884e5216e3c841f2801711f216ac78a896d005b211c0214029800e3a2435484dd0ef2012a003c029003211fc27285cb0ba2001c07890150c8a23e2003c47f005213941f290b700e212946768079015a00b480b83350cde001a016c019009e23e2014c01911f200b4014804f9d0e0d8403884c3098e0a040f7403d815614cc241402d831e00a605585332032120a00cc01920ae18b4378847f1c1e02ac2a884e520ee02cc2e585d107ca00a406884c3098e3204016803d0a2e37cc158810306da1abc806804f051e152c09b80ca809f18143598137205a27fc0c3403d8c5a00f468086050d66013c09b80250b6640cc1798568807b37cc15881030d5e0952016c47f09ca1bc4055862d0052034464084c30ba2172c0598e0f0032415c0b08f7100560a3c0218103053e36bc12a402b82c2306c01e402988fe13941f285cb0c5a02ac0598e0f0032415c37885331c3a113425584832026440c015802d0052120c016802b05ea009c23f84e50b9618b42268e1d0956440c8098dff07ca3e342a88043020e005c3a68629149211a40bd4107805a00ac17a847f1c3a00440e18801028900a67c680b3202a18a43198e5f224e2f74232874d028e0454008858d0016070c15e8144803318b4378847f0342369c05584f3016613941f280291b1603c47c69015015a18a40838019020636146d790190b61006605584f3005203c400c410781e211fc27283e50d5201e400c4029820e1bc40d080ab09ce13cc23f8e0f20ee02cc6d3802909ba145c2598581030225144a186970bbe054a0c0c5e11ace0a4c223818112b1041e37881a1015613cc23f8e0f09ca0f940598da7037e070401484dd0a2e131c67684a5015a01e417b81071ace111c41541079b4e07242868447020d072617e8134838306fc37881a10156139c23f8e0f09ca0f940598da701e23e340e08e8b088e20ac1a686750cee19ec4a441c1834202ac378847f09ca0f947c68da709e6383c05981bf038220cc2238e8a838306846d380ab09e602cc23f8e0f0de206fc27283e51f1a23b4286844708c106fe37888d0834302ac2a880cd05e20f9400b85cb1e4218b405986f10086008c3bc87710d5e3f9425383850b5203441e78f8d186618a40f681a0837b0f2c66f41b393c2276c28d89dc83532a0453f851b1509033e067801e83330a7423481a30592078c133418f811a205a0c4c2bb1b2206520c2c29b18f9060634b815282bf1a4436e41598c5a38d20aac1030566194a083ca8d168e041c5884127813a12ba080c55508020c42032c20700ca2fca07ec04300de3a9c2b640e580920a1a052c2db0ca5028e080881681370a1c42788f2810f024435b407d866e002a03cc5510325008e3548778800b001407b8ecd1345001607889a901fe27bc4f98005024e14d44f580050a260ed4537400580f2039407880f7010e00144d3899502fa273c2488156800b03c44d4808700fa026c4fa80fd000a0b644e940058b02001401189ca800b049c015821f000a18941ef80a2800b21b46c680051bb5008e0be80f100463094646816880fb27ac03e89f2810f03fc4f7407981fe27bc06c80fd01e2039403c8087076a26a44e989f3014a07642488d5280f327ac07e812713a603c44d480f7134603fc4f7853501ca05f40ab82d703b2124447989a102aa12d403c8043054e190a0abc26b047d05564c6815d13c1049e4f880f7024d039607889a9028e27ca06ac7411e2e097c2fa866c80e7010c0be90b700330304025804302f240647d48f3b0032405404581fb01aa01cc072814b0a49050e08b81278226268a072c9f9021e263a039c01f03b20264745808b00e6010c0be851314ae28344dd812701ca04a400589c3066a0ce485082030a4a2c5420e83b508ae07943168629161a16cc2ac85fb047904ae0a18a3681ab010c14b404b808605e400c804b01aa428415140d59a4a1b443428d09195242f2025c0c10096010c0bc801901aa1b44005812b0d0630d488286cd0d4e42f2095d02b0cdd035600c804b008605f409586d1097e05e4045901509e60cd419c80d50fa610541cb9101217a405c626836081ab010c0be812b09e60064025817920323ea479d901501aa0cd419c820300863f1425f808b02aa08f40ab83610162154427285d107ca09b42a4801682af0d2c04f41558b961392095c04b008605e404c853902f9012e02181790132022c80c8fa91e7605f480a90a1018205540ab835d06c20824095833900960c1447c86290bce)))) (q (q (ReplayFast.packedGroup 6 0x1a9401f817d103a13fc3ea40898d16205a01fc74f0d5a21e4356808906aa426438086ab02be21540f085f5007e091c5f881e503e2287c5b78b750842238a0f8c1b7120907be0db894a83cb421c61c90ae83c31ab435286ab02be21540f08139120a242448386770b4240b417241e18d5a21e2044c15f0d5a19ac7b4808903ca07840f788490ffe327443241ef8d4a1ab46bf82ef05ca2e52044c6ad19ee02246bf804283cb20641a4887883c307ac18a415f8d5a1a94108874f0112186c355890510f207d467b81e1102e0d240af41e18d561ab4482874f10f218440fa8547027217ac36a86a5121219a405c88d304621fa41e885c482bf24241728897052a16240af8c7b0b0209d47bb89028383039c0e0800a839706dc30881ca820b0784082800a80ef00240f289a48037006c3de853300ed04ae58c812b15b5070e0e188f283db144c299837e82a32a8c0a88a0c81a7034c4e14095847608e48628dcb212a0f2c04a41eb841236020f3c22701cd07960978da71355064e3668f870d9105fe14d848080c30d6c131826500c206540bf81928023003400882ce82bf18443508ffe808b01140af41e3808a1d2205bc045016d0786022866e83bf01141c841dd808a15320edc04521dd0766022908280cf011403341d7808a24d20e8c04512d9073e022840a8393011434a41c3808a200a0e0c045064906fe0228ed6837b01146b141b9808a246a0d0c045147906760228302832f0114867418f808a42220c3c04512a506060228ce682f7011448e416f808a0cda0aac0451299054e0228922828b011445d4143808a23b209cc045121504a6022892e8243011427c4107808a23f2082c04506690006249800080730114634822d0072358a080c0450e2903be0228914811b31dc04640038b7a00e46d94001800600041b940e7808a0ce2072cd3f1bce150a069c14314ae04a44dd4029808a00a2067c04511620c8c48540cd808a1b72064c90d068222c205ac6a90186034a044c28b019d01f6227858f0c6101960b1818e80bf04041ee405d8d52194a022c06511e2017c0218497008a02d437a805d216e330c23883010f1201f4894837c80fb017c011804280cb019405a88f880cb033434180891a7a019402f812f00fa22ba044c05d11c2125c2248065008a13f434d87bb0fea13443f987950f1a1e1430386d701120f4c27580c91982086c0dc8e8307d605c40b7838b0a4209142a288f48113017c021878911550196022849709fa1a6c3dd87ef180e423c02e88e1016a019402e90b70602011424b84fd0d361eec3fa84d10fe61e543c287ab216214b446884b9096a05c42f081b91d060674613852102420bfa032c4f50112019421b88528113125c06686831a7a0c5c02284fd0111033606690b7008a125c27e848900ba12bc46a8be4819b02d402290b700ba315c238849709fa03342228bde819b42dc02e80b518ae11c424b8489095e212c1808bda816b039c57484f511a2017402286f5092e039c02f8ae900860cbc386910506620c5c27388c7016a03340728850819b11141e980cd1c2e23da073c0b505f2011437a810481cb239c3068341056e3aaa066c3d30c261b5c48288550cf2151c0fb85ed0f0d02d605a88ae819313ac2dd4045a16e011447940b5820e017a051c55f0ac6167c7eb406b856612fa022cc5700be010c47f804500d642dc02e84710602017c4cc80b51952352c42785c70c063fb4096819111b223a4483887f123e0f4c27d80e680d7017485b80450602017c34588f911a223842f088fb00d623dc2c3841b1a8221dc81888f080d722bc47d88d10086040c3558f1d10ee1b6410c88f510a60b4c6c38f890191011602f804300ba42dc2f88d0901de3a1c37784af0f6e23c447084fb008a27b2032c06b1129017e85b88f300be05f43ea881680bf42dc479881700ba443c27f850301990176824805f1c1e019402e8bff0dce19a413d90b702fa04c40724065a16e41245ff84af11e6017c37386e900ba05f484c84f507be383c427866900ca1664216861d1b1a1ae40514065909e3abc708806506be0d0c0a9406587be0192072c05d102d017e07290b71e4201740be909900be205a072d0b700ba05f4100405fa0560d74046405d87be2ffc09c802700be03947fd843d0c460172072c13900be009c824804301ca05545ff8145220a041c081909909ea42dc0cb8e5b02ca0d6c7dc8fed029a15dc6294139a09242dc072815511e605148828107213213d409c819708f60ef47dc80e906b6054a09cd0b7008605544798145020e42641ef8cb101d20d6c09c818301ee42dc09c8e53108d05560728145220a412427a90b702aa2ab45ff87bc82ab0f7c07281451fda171c56a904909ea010c3778e97020e426485b8cb11fba03a41ad805f1a2e063413c86bb0562266a0a2c41f0289054e5e28bcb0a3a2cfa0a2c0e5216e010c0c88107020642640a286cd0d920ba4175815501e6445c7268475037a022c0634145a16e03940218191020e040c84c80691a2e445c086c0f50a9d039607281078f12010a072d099020901f6196807c81971a6408640898682022475540ad89ee23e2044c76b0fee1352035c06b11fe0a9c85b804302fa205c1ed849680d702b4153806b11f642dc34180b51d461a9460186670086205c83b827b01120c04238899d0812) (q (ReplayFast.packedGroup 6 0x1940b4802b007a07745848bc70116060c07b8113150900f60158b09178e019400e881702d2022c08b811313c22a144f380f7009e01bc0c1402b803a205c0158513011a02ac033402b815633340158ff92092070c0c3803d11a613a4479403d89fa141c3a1402b803a205c0048168803b04bc002c03d102e00fc0a3802b01a2181400e90dd011605e4002810f1489034640b803d007e051c0a580d1140900fe057802b007e0354095881681ab00ac30290dd0a4900f658c803d102e0544068c02b015e00fe0038de8807b00ac057801d21ce0394059803d102e2a8c0688af905b20d841328af2807b00ac86e86051f524064057808d007e32a406a86e1040600f431440e58056022c34940d1a24a2c2a015c0af01ca00ac40b80d1026e137c055900881cb205c015813701ca041440b802b026e365440b802b026e02bc07284c501af013c0e0402b815e0a1c0158105102e0394098402b815e035c01581b481af06d405784dd009e035c03880e502d6128c0738135062506d606b81b5015e365403841b5815e02cc608416b8cca05aa06bc131102d02be0be88170262035c05781ce81af063c06b41418242269209ac5d30bb207ac10481b50871013e81682ef0b3604d4618804f102e07ec86e814083f7013c40b902d026a30c4177859b155d04d68168043102e0bbc2cd813503f6085c3028aae84332afc7da4083a05636f41ad407f80fe020c4e4421781e201ca10ac455102e0d4401442138712358472183a480af015c47c40198c5a006204ac09511f1000e00188f8816b02d447c403d8c5a00f203cc07911f1020604088f884170c7c47c411d823a23e207ec0fd11f104ee09d88f8840f091c47c40eb8c5a03aa102c41111f1080e1ce88f880eb01d447c41fd9dba23e2099c13311f107de2de88f883eb094447c41f38c5a0aa20f8c62d0ff5021604288f883db298c47c41e98c5a0c9a0f3c62d101507962d588f883c30a9447c41dba0c623e20ebcebf11f1072e67e88f8838b197447c41a78cc223e20d2c65b11f1067e32c88f8833318b47f341959ef223e205dc62d0175064e3d988f882ff344447c415f8b9223e20abc62d0f41052631685b0827b187c47c41298c3623e2062c61911f102b62fa88f8814f17cc47c40a38c5a11e2050c27f11f1022623388f880ef191c47c403f807e32e400c40578c3a06940eb404fa05a010a00cc74f003221da024c7ab11e500660278049180a090c6d5835511f20a34003881700ae238c0628019195237a484f855d11cd015e0278dab06aa0124602824311f20a340518007007e32a414380a1032609344ff4049809e36ac1aa8c051952205c83b804911ca243c0e589008093013c6d5907706aa205c6028048809f1a2c027807700ae41dc40b804991f201240be81310542213a027c077009e015c053881b05de126c09e8134809f015c121902d009e02b400f4057a0ee1a2c01f81570206085432b8089180623e402482430146052400f827702be015c2438a370252142442a415f91f20a6c12188e312e20cac0cc80c5194a11020abc24311f241dc024868b007e300c04482870292007c051901905de300c47c82a30a6a32a487d81a7007a27fc31782fd173d052647c80490d164094143413d9036090c6f38477144904e60d18e54819717740654129865605fa053c0a711e503f628980fc823309cc03340ff825e055a06fc0b303b502ee0598e56814b0f8c06f40758be60aba027c15f1819009e0b0804e804b0a6c1644013804a001c0094025802600946fe81ed189d009600985370d8e133400d853301fe1efc323807305d23cec23188f8802703fc012819f20ca1afc06184c90026435c3df906b05d206346db8f3b011600a41ea823901d20afc03a4025804a419400980c30f7a394a012ce5321ae040c18b80ff004e009405d829b014a0c4c334830b09a502ee0be81190122025c04c90d7062e3bec0808239156e2afc0d58ef1087a38c486b8317012e02440808239056a2adc01381031df637f41ad86bf216602ec160836f07da0e6a08cc091012e0c5c18681011bfa2adc6a54107844e0b3207dc4ed064603ea06dc4291b3502e625f83cd01b502863428103050e02847d4901905da420203bc03f180501464798119020e063c097817d205a13b40e7866900a223fc14d902d020604bc6ec80b9051608540568b5a80a304bc090805100ed0466083816d0206063c097817d025204e401f82151d41041e083902d09da214c6fb87e117f63722088c21711690396081816a814f0d54046cd4720d60234383902900df144c037408d902e33348358f69014e14cc046813c8163386c08c812515dd029e7b4812f014641ac0a440a381ca379c068403f807e40a4380815f014e119c237867f01460a1c2988122807f029c356815f2052028c143804906aa14c41a9803f0d5619a440b8c0b03c1029e81483550d5a057c08880a383ca40a41aa86ad06a61c040af86ab0d4a19a4335865f014614d415140a39f5240640e28de903d2117c80a8203048e17d481680f70626257c05881e70b5e065405380a283cb40a41aa86ad1bd2057c01f86ab0d4a19a432f8d2f09ca15441519019007a172c8078533067e108a0f0c87f123e072c4744149827a37a40a4415f91e600fc0af86ad0d1612dc0be881709fe05b421a415f8d16) (ReplayFast.packedGroup 6 0x94074826f06fa11245ef850111fd0096009801111e63d7430a401b804604bc008804f0035008e0be801391e6008c0098019102e0f6c47f40238022004c027812f0037085475b4013802223cc009884f009a049c1004013800a04bc00888f3020a004c0f3812107ce0fe41ff8401017a34041628051057a112c17081f9102603b4084803316a22d0c58e83b103aa006c01181f3011e2d1424785cf0eda105c03f80a302b2007a011c12f143618d40b2871b042a1c9410880468037090c00d8a1b0c6a00c200dc257003e01fc3918f36802b124407f4013802602c40054013823e0044479837900a21462008c00511e6005402182a70022008c090801b057a0aec01290711ca6004c04c80591d16146c29240259a02101420081571aca359c00f86c708a2170c1d78285163a2d3453481d30c85006e0028043002a006c33889111f8a0f3434882cd2266009468040238ce2008c4888fc50d22047c069813f0599008e15e811f20e2034a00dc47f002b005400280430206017400d8023019a0014016c043020600d2011ce0f005a008c0088005008623cc00d80150206194c353804d057a0b141fc83ff0932398c01b805b0da100de1e58e58805b0484011c00500363b0c0b0812318263dc200dc01b1a02006c00a80231d5a3f542f386288047006c00a80050086008c17590d3030602643398628804700540028043059a040c36886cd1b0a1a9c01181ab1c9a3962011c005025e08540088eb702dd006e00a8005008604bc008801b012241c4011401b802a001402181030036038c012c005025e004411990e5042a059200dc01b01be047a011c2cd046608546be81bc8037004400d86d102ae359200dc015000a010c008801b21ca19cc166401b802a00140218d85020604bc00886530ce61a9c1668a49046608540cc810e802b00140218011057219ac0358015023e38e40694015800a010c00882b30cd601ac05c82b9002a340405d8d67005e383c1154015800a010c08180110566014c05c91328023004400d801501f2030401b8d9e802b002c00d8011005a005400d8011032e0b0c303812502160404108810505c61a3c35486a70d7e1af44798ec3019e03743b081711e0206843f987f10fde1e543ae8c070e1e0ddc0a2819d0302054c0bd829905ba032c03e81cc802b040400d8011020a10bc00a8b1d05861a9435486a70d7e1af40cb8ec3019e2d343b08b53156a1234011832312e5008e0a280ef0532054c27e83990aa605ea00dc0630036002c012819700be010c00a802311e6033c27e8b5080c7006c005810b004a065c02f8043004623cc06784fd1631009602f8043025e0044790857d004a38ac04f902d0429017e008801b1e42002c00a881700be018c55a8b2b16460b5c59f836104ca04da031c81702da072481681e280bf205c678835d0d1205ca00dc0110032041408186a50562349200ac011002a017c00d801101ee060c0458e4d1daa3cec0be812f00e631b4790809f042a020c816814d06b5017e00d801101ee060c0458e4d1daa3cec0be812f18da10bc11c8215021d006e726801101ee3b5479d817d025e01cc636801b085e08e410a800b0202319c2be87de805b1a94161401b802203dc0398c63005a006c354863c805b12fc36686d10ae60b2200ac0f718c61a942ff401180be05f4005812f00860054021801100be393476a802d030631b479d808b04322afc5f9402d80860bac01640618032040202fc3dd02420f74017805e802b08546cf8100802300540084051813a43b2026c84f008a0de2016c02d000900de8168037025e085201bc051102d00be01b84430136110c07e8037015e00bc1df80450192010c0ec829f0aa2073c3de81b11ee6244403082cb018e018c026402f808a00dc1008045088600dc05780c9008601a401783c5031a0334030c6710cd212142ad82cc805f02bc22180fd006e0324021819111e6036c03480450206029406686710cd20f1c06b80610d960b341e6802f01ea0584872877281af010c081812f07b23adc4cb902d0512043410a817f02c23db409d404d8cd219c40648043025e0f645f980d71d6e40b402682150275035e021819103a2018608180f30576058c0308160819323cc427818f095d015e0d2835a806f3a3c726913302fa010c09780fd088600dc19d815d02b615440e780c91d5e265c8168877042a06b405380570266069c062807701ae27fc4a58581129e07bc3ec40c9890e15440148167069e035c21d89ff128d00de07e8e8f02fa3adc0148e4d22663b542a881cf090e059c1a781130376035c06480368227010c1ec81691f6e03c45f98c6d1e7604e2087c269033621da07dc8c302aa03ec4a7410786d22162035c10300d6194a07ed099002e21c447940e5a24e04545ee40d784260e94568849117a903565678d8500ed03460838c7c800f001c002808d8a260462037c5810ec206e200bc06f002e03f4002407b8cd2073a037c1292146073a032c669019900fe06b8104807b01ec005401d803a048401bc005003a019475b83d9020a033408186690bfe00dc5e080df04f900de75b8105053e23cc03281690116110c0d480370a362c141c6810f1ca62e940df81b2806f3adc082829f00ca05a404585a31ca600dc4f382cd03462fca015c02b000e23ca015c51303b20076055801d102e))) (q (ReplayFast.packedGroup 5 0x4e0048d010012178c00940218012047a009cf3d0016039c0b7800502c203240468071093e012a005c003002636940054019800202440ed80848027010c00240038026174c00080030032008a009c0190bb2174c0008207034a004c1128017003700241ad80e90f39004e00085d90ba6081c0828019002600242aa8221044602a417580948033176417d80010026001408e80430012006c00c816e8037002400980050086000408e801b21a606b404b8ead05960b1c0c586ce803700040fb820b1faa046a00cc5d300020834104829b1daa06b40ca820b1649004e2ec80010032004c00d8021004a009c014c00901a5009e013816f0412083c18480e7004200642e985cd00120004014802b010200b65678288805700040028183035a0484078817f00d900a60108001012e02640fb4027800a00640218d9f001704040054025812235f2010c0210ba6000401180038d86000a011c0091a01008600c80130bb2000400dc04f034a005c07440198002005c004803f0032006c10081850051006e2ec8001009e015a00cc30706b607fc0b74013801200f400380110012000409081d704f90046004841317910026003800500220b0c0328008802301ec021829f0022002402281030ef2194c7e288f30192037c1c9401181ee31b48748043020600040f2802109c90026004801301ee02440c180090026000400880890641004600980090642004c00c85130002005c03380430012024407b8079039604f47908f27205a004200cc013130e0022009c0ab1d86009c02a8009824600040048013040a022403c40138012000405390e91c9207d2004c005005a203c0048007009100461ad80e900550006003801100260004479801b025a0064082817d1c9a3b540b780b71c9632a40f88e510292007c31987610bde2f8200dc0110002006447981050026006c0be90651c9a3b5405b815b06ae002c0f88ca91ca209c40a4801f0c562b4c0728e390bdd006e00080190022006c0ef800a8037002c0008013004a008c479801b028600c427d8001003241ac067403180020064082801119a201bc00980eb17d9006e0008019064622b40008cd10035009605b817c80470184000401b8002006447984ed06460442000c011003623cc00080230086040c00981e709c20bc409084e508023d9c33485ff0a4a01643c584fd020d0006008801b0046010c009802920ca000463680f7053e0342000c01300223d740118013004a057400d835b002200cc0ad8e4d20ca23cc0978001006223fa019d047004500065ef8adb146e2f943158633000207a45eb403189fa140424180fa804b004400d88f30046) (q (ReplayFast.packedGroup 4 0xc0028599001a142c0f240058026002c0028043205a000409e8121001d0056009800b000a010c81680030002067c00a813d0652006a00ac0010006069a009c001002d00360058005008640b400080a1002e0032007c00901d20d6c1f8400d8016002400081fd003603a401c80be801700240068d01000a010c005816f0536401400181bd02060004007811d1c9a056c0d68013018602d40f681e11a35004e0028001001e04747269133000a010c005816f05364014000800f023a06b400181bd02ba040c00681ed0026394c0c4809903ca01045f940138002003c002811d1f8a073a006c005001a004c7c5803b09c1004e010800d8012002c007800d21d6000408e80431e7a000c0b7829b200a21dc090802f034e031418d80131642024c0164013801216b40db88f6801b000408e80431bd63e2c8388405001a064c0b78ed5035e25fa007c00b00060024000801301ce05bc0de829b002a3cf46f580911f160064042815f07ce029c0cf8f07005a003c006803b018a071c27090eb0046101409990711c72060c0708ad3003e0b7c4ff80d9066500560038014804705d40bb800900020e8c05980d5189601da00ac00b02de039c14d8003037a004c0048005005241947268ed5200a056c0ae852507ee06b443b801f0492110400a8f9b00b1) (ReplayFast.packedGroup 3 0x1c000800f001600140be8043205a393400680ad002e3a3c1ec835b01d244cc0018d930026060a001c00b000a05f4021902d001a000400b80e906b6000c007802f001210141fc814e800700a400a800f001600140be8043205a0034001800100ea0d6c0748010802b0024130800b001208b4069401381e20072007c121001e002c002817d008640b400680090002005c1ad80e90092132a007c00b000a05f4021902d1daa39340068001015a3cec0438f7101e204a41a2400d801600040e2800502fa010c0018001027a002c05080ad010e08f40d181211c25001600480150282002c00a8001015a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22322 : (runProg 6 (evenMask 217) (s22322,get4 s22322 0) p22322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  intro h32 h42 h64 h77 h78 h91 h96 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u2 := (R (R (R (R Z4429 u32 32) u42 42) u96 96) u106 106)
  have u66 := (R (R (R (R Z4430 u32 32) u42 42) u96 96) u106 106)
  have u3 := (R (R (R (R Z4431 u32 32) u42 42) u96 96) u106 106)
  have u67 := (R (R (R (R Z4432 u32 32) u42 42) u96 96) u106 106)
  have u14 := (R (R (R (R (R Z4828 u32 32) u42 42) u78 78) u96 96) u106 106)
  have u27 := (R (R (R (R (R Z5433 u32 32) u42 42) u91 91) u96 96) u106 106)
  have good : Claims4 f s22322 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4924 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),Z6912,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1965,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z347 4),(R (R Z5244 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1215,Z7140,Z1215,Z1215⟩,(R u121 Z2123 121),(R u57 Z2955 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z5618 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R (R (R Z7361 u64 64) u77 77) u128 128),Z1472,Z1472⟩,Z2409,Z3255⟩,⟨⟨(R Z809 u96 96),(R Z6678 u111 111),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1761 u66 66),(R (R Z7672 u64 64) u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2666,Z3671⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4990 u32 32) u96 96),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1105,Z6972,Z1105,Z1105⟩,Z1995,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z5353 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z7184 u77 77),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2223,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u14 Z666 14),(R (R Z5644 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1509,Z7417,Z1509,Z1509⟩,Z2465,Z3359⟩,⟨⟨Z892,(R Z6745 u111 111),Z892,Z892⟩,⟨(R Z1816 u67 67),Z7733,(R Z1816 u67 67),(R Z1816 u67 67)⟩,Z2706,Z3732⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R Z5019 u42 42) u106 106),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1128,Z7043,Z1128,Z1128⟩,(R Z2029 u111 111),(R Z2907 u128 128)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5532 u42 42) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1329,(R (R Z7247 u64 64) u128 128),Z1329,Z1329⟩,(R Z2268 u42 42),Z3092⟩,⟨⟨Z715,Z5687,Z715,Z715⟩,⟨(R u27 Z1566 27),Z7463,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2505 u111 111) u128 128),Z3462⟩,⟨⟨(R Z966 u67 67),Z6784,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u68 Z1854 68),(R (R Z7786 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2732 53),Z3826⟩⟩,⟨⟨⟨Z321,(R (R Z5128 u42 42) u106 106),Z321,Z321⟩,⟨Z1165,Z7076,Z1165,Z1165⟩,Z2066,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z5598 u32 32) u42 42) u96 96) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u27 Z1367 27),(R Z7297 u77 77),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z3181 u64 64)⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z5773 u42 42) u106 106),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7568,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2610,Z3579⟩,⟨⟨(R u68 Z1002 68),(R Z6853 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R (R Z7842 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2756 53),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4939 u32 32) u96 96),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1064 117),(R Z6924 u77 77),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1970,(R u53 Z2809 53)⟩,⟨⟨(R u68 Z361 68),Z5263,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R (R Z7151 u64 64) u128 128),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2189,(R u121 Z2977 121)⟩,⟨⟨(R u14 Z654 14),(R (R Z5622 u32 32) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1478,(R (R Z7367 u77 77) u111 111),Z1478,Z1478⟩,Z2419,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u65 Z840 65),Z6716,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R (R Z7686 u64 64) u111 111) u128 128),Z1765,Z1765⟩,Z2672,Z3680⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5000,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z7000 u64 64) u128 128),Z1114,Z1114⟩,Z2003,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z421 65),Z5387,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z7194,Z1299,Z1299⟩,(R Z2236 u111 111),(R u121 Z3028 121)⟩,⟨⟨(R u14 Z670 14),(R (R Z5648 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1520 14),(R Z7441 u111 111),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R Z2475 u64 64),Z3384⟩,⟨⟨Z903,(R (R Z6763 u64 64) u128 128),Z903,Z903⟩,⟨(R u4 Z1825 4),(R (R Z7747 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2713,Z3758⟩⟩,⟨⟨⟨Z264,Z5064,Z264,Z264⟩,⟨Z1135,(R Z7056 u77 77),Z1135,Z1135⟩,Z2038,(R Z2911 u128 128)⟩,⟨⟨Z523,(R (R Z5547 u42 42) u106 106),Z523,Z523⟩,⟨Z1336,(R Z7254 u111 111),Z1336,Z1336⟩,Z2276,(R Z3099 u128 128)⟩,⟨⟨Z719,(R (R Z5714 u42 42) u106 106),Z719,Z719⟩,⟨(R u27 Z1570 27),(R (R Z7478 u64 64) u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3495⟩,⟨⟨Z970,(R (R Z6792 u64 64) u128 128),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R Z7793 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2738 117),Z3832⟩⟩,⟨⟨⟨(R Z328 u67 67),Z5194,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1176,(R (R Z7081 u64 64) u128 128),Z1176,Z1176⟩,Z2071,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z5604 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,(R Z7302 u77 77),Z1435,Z1435⟩,Z2362,Z3204⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z5787 u42 42) u106 106),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u65 Z1692 65),Z7588,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634,Z3594⟩,⟨⟨(R u68 Z1010 68),(R Z6871 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R (R (R Z7850 u64 64) u111 111) u128 128),Z1937,Z1937⟩,(R u53 Z2761 53),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4968,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z6938,Z1076,Z1076⟩,Z1974,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z5327 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1234 u96 96),(R (R Z7166 u64 64) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2196,(R u57 Z3000 57)⟩,⟨⟨(R u14 Z658 14),(R (R Z5634 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1497 u77 77) u125 125),(R (R Z7385 u77 77) u111 111),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,(R Z2425 u45 45),Z3335⟩,⟨⟨(R u65 Z851 65),(R Z6732 u77 77),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u3 3),Z7695,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2684,Z3691⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5009,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,(R (R Z7026 u64 64) u128 128),Z1118,Z1118⟩,Z2010,(R Z2880 u64 64)⟩,⟨⟨(R Z436 u77 77),(R (R Z5512 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1313,Z7198,Z1313,Z1313⟩,(R Z2241 u111 111),Z3052⟩,⟨⟨Z706,(R (R Z5653 u42 42) u106 106),Z706,Z706⟩,⟨Z1544,Z7449,Z1544,Z1544⟩,Z2491,Z3412⟩,⟨⟨(R Z914 u66 66),(R Z6769 u77 77),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1833 4),(R (R Z7758 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2717,Z3786⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z5116 u32 32) u96 96),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1155,(R Z7062 u77 77),Z1155,Z1155⟩,Z2050,(R u57 Z2918 57)⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z5588 u32 32) u42 42) u96 96) u106 106),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1340,(R (R Z7277 u64 64) u128 128),Z1340,Z1340⟩,(R Z2289 u106 106),(R Z3103 u128 128)⟩,⟨⟨Z723,Z5732,Z723,Z723⟩,⟨Z1593,(R (R (R Z7487 u64 64) u111 111) u128 128),Z1593,Z1593⟩,Z2560,Z3531⟩,⟨⟨(R u4 Z980 4),(R (R Z6828 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R (R (R Z7816 u64 64) u111 111) u128 128),Z1871,Z1871⟩,(R u117 Z2744 117),Z3841⟩⟩,⟨⟨⟨(R Z333 u67 67),Z5233,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1180,(R (R Z7117 u64 64) u128 128),Z1180,Z1180⟩,Z2077,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z5608 u32 32) u42 42) u96 96) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z7326 u77 77),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u109 Z2376 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u14 Z773 14),Z5860,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1706,(R (R Z7622 u64 64) u128 128),Z1706,Z1706⟩,Z2646,Z3633⟩,⟨⟨(R u68 Z1016 68),(R (R Z6880 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1952,(R u117 Z2781 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z4982 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R Z6943 u111 111),Z1100,Z1100⟩,Z1982,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z378 68),(R (R Z5345 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z7173 u77 77),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2212,(R u57 Z3010 57)⟩,⟨⟨(R u14 Z662 14),(R (R Z5639 u32 32) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1505,(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128),Z1505,Z1505⟩,Z2458,Z3352⟩,⟨⟨Z882,Z6738,Z882,Z882⟩,⟨Z1808,(R Z7724 u111 111),Z1808,Z1808⟩,Z2699,Z3721⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5015 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,(R (R Z7036 u64 64) u128 128),Z1123,Z1123⟩,(R Z2024 u111 111),Z2897⟩,⟨⟨Z469,(R (R Z5518 u32 32) u96 96),Z469,Z469⟩,⟨Z1320,Z7217,Z1320,Z1320⟩,Z2249,(R Z3075 u64 64)⟩,⟨⟨Z711,(R (R Z5666 u42 42) u106 106),Z711,Z711⟩,⟨(R (R Z1552 u78 78) u96 96),Z7456,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R (R Z2501 u111 111) u128 128),Z3425⟩,⟨⟨(R Z940 u3 3),(R Z6775 u77 77),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1838 4),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2725 53),Z3801⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z5121 u32 32) u96 96),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1160,Z7070,Z1160,Z1160⟩,Z2056,(R u57 Z2927 57)⟩,⟨⟨Z546,(R (R Z5594 u32 32) u96 96),Z546,Z546⟩,⟨(R u27 Z1349 27),(R (R Z7289 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2293,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z736,Z5752,Z736,Z736⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z7551 u64 64) u128 128),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2601,Z3550⟩,⟨⟨(R u4 Z987 4),(R (R Z6847 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z7832 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2751 117),Z3860⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5238 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z7133,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2081,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z5613 u32 32) u42 42) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R (R Z7352 u64 64) u77 77) u128 128),Z1447,Z1447⟩,(R (R Z2400 u78 78) u106 106),(R Z3233 u64 64)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6513,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z7642 u64 64) u128 128),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,Z2660,Z3644⟩,⟨⟨(R u53 Z1038 53),(R (R Z6900 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1961,(R u117 Z2785 117),(R (R Z4908 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4925,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),(R Z6914 u111 111),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1966,Z2806⟩,⟨⟨(R u4 Z351 4),(R (R Z5245 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1218,Z7141,Z1218,Z1218⟩,(R u121 Z2125 121),(R u121 Z2973 121)⟩,⟨⟨(R u14 Z602 14),(R (R Z5619 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1473,(R Z7364 u77 77),Z1473,Z1473⟩,Z2410,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z6686 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z7677 u64 64) u128 128),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2667,Z3672⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4991,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R Z6981 u64 64) u128 128),Z1108,Z1108⟩,Z1998,(R u117 Z2844 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z5363 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z7187 u64 64) u77 77) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2224,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u14 Z667 14),(R (R Z5645 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u14 Z1510 14),(R (R Z7422 u64 64) u128 128),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2467,Z3373⟩,⟨⟨Z895,(R (R Z6747 u64 64) u128 128),Z895,Z895⟩,⟨(R Z1817 u67 67),Z7735,(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2707,Z3753⟩⟩,⟨⟨⟨Z228,Z5042,Z228,Z228⟩,⟨Z1129,Z7046,Z1129,Z1129⟩,Z2030,Z2908⟩,⟨⟨Z493,Z5533,Z493,Z493⟩,⟨Z1330,Z7248,Z1330,Z1330⟩,Z2273,Z3093⟩,⟨⟨Z716,Z5706,Z716,Z716⟩,⟨Z1567,(R (R Z7467 u64 64) u128 128),Z1567,Z1567⟩,(R Z2506 u128 128),Z3471⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6787,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u68 Z1857 68),(R Z7788 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2735 53),Z3827⟩⟩,⟨⟨⟨Z322,Z5134,Z322,Z322⟩,⟨Z1169,Z7077,Z1169,Z1169⟩,Z2067,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z5599 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z7298 u77 77),Z1394,Z1394⟩,(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z3182 u64 64)⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z5775 u42 42) u106 106),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1659,(R (R Z7577 u64 64) u128 128),Z1659,Z1659⟩,Z2611,Z3589⟩,⟨⟨(R u68 Z1004 68),(R (R Z6855 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7845 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2757 53),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4942 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z6928 u77 77),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1971,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z5272 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1230 u96 96),(R (R Z7157 u64 64) u128 128),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2191,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z655 14),(R (R Z5623 u32 32) u96 96),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1484,(R (R (R Z7369 u64 64) u77 77) u128 128),Z1484,Z1484⟩,Z2420,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u65 Z843 65),Z6719,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R (R Z7687 u64 64) u128 128),Z1770,Z1770⟩,Z2673,Z3683⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5002 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R (R Z7008 u64 64) u128 128),Z1115,Z1115⟩,Z2004,(R u117 Z2848 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z5509 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z7195,Z1302,Z1302⟩,(R Z2237 u111 111),(R u121 Z3036 121)⟩,⟨⟨(R u14 Z671 14),(R (R Z5649 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1531,(R (R Z7443 u64 64) u128 128),Z1531,Z1531⟩,(R Z2477 u64 64),Z3385⟩,⟨⟨Z908,(R Z6764 u77 77),Z908,Z908⟩,⟨(R u4 Z1827 4),Z7749,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2714,Z3759⟩⟩,⟨⟨⟨Z270,(R (R Z5075 u32 32) u96 96),Z270,Z270⟩,⟨Z1137,(R Z7057 u77 77),Z1137,Z1137⟩,Z2040,(R u57 Z2914 57)⟩,⟨⟨Z526,(R (R Z5548 u42 42) u106 106),Z526,Z526⟩,⟨Z1337,(R (R Z7256 u64 64) u128 128),Z1337,Z1337⟩,Z2278,(R Z3100 u128 128)⟩,⟨⟨Z720,Z5720,Z720,Z720⟩,⟨(R u27 Z1571 27),(R Z7480 u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3505⟩,⟨⟨(R u4 Z973 4),(R (R Z6817 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2740 117),Z3833⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z5195 u32 32) u96 96),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1177,Z7101,Z1177,Z1177⟩,Z2072,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5605 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,(R Z7303 u77 77),Z1436,Z1436⟩,(R u14 Z2363 14),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z758,(R (R Z5788 u42 42) u106 106),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z7596 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635,Z3596⟩,⟨⟨(R u68 Z1012 68),(R (R Z6873 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1945,(R (R Z7851 u64 64) u128 128),Z1945,Z1945⟩,(R u53 Z2762 53),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4969 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,Z6940,Z1087,Z1087⟩,Z1975,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z5341 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R (R Z7169 u64 64) u128 128),Z1235,Z1235⟩,Z2198,(R u57 Z3001 57)⟩,⟨⟨(R u14 Z659 14),(R (R Z5635 u32 32) u96 96),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R (R Z7387 u64 64) u77 77) u128 128),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,Z2454,Z3337⟩,⟨⟨(R u65 Z854 65),Z6733,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u3 3),(R (R Z7696 u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2693,Z3692⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5010,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R Z7028 u111 111),Z1119,Z1119⟩,Z2013,(R Z2881 u64 64)⟩,⟨⟨Z440,(R (R Z5515 u32 32) u96 96),Z440,Z440⟩,⟨Z1315,(R Z7199 u111 111),Z1315,Z1315⟩,Z2242,Z3072⟩,⟨⟨Z707,Z5656,Z707,Z707⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7450 u111 111),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2493,Z3413⟩,⟨⟨(R Z916 u66 66),(R Z6770 u77 77),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u4 Z1834 4),(R Z7760 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2718,Z3787⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R (R (R Z5117 u32 32) u42 42) u96 96) u106 106),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1156,(R Z7063 u77 77),Z1156,Z1156⟩,Z2052,(R u57 Z2920 57)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z5589 u32 32) u96 96),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u27 Z1343 27),(R (R Z7282 u64 64) u128 128),(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R Z2290 u106 106),(R Z3104 u128 128)⟩,⟨⟨Z724,Z5736,Z724,Z724⟩,⟨Z1594,(R (R Z7488 u64 64) u128 128),Z1594,Z1594⟩,Z2575,Z3534⟩,⟨⟨(R u4 Z982 4),(R (R Z6838 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R (R Z7822 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2745 117),Z3854⟩⟩,⟨⟨⟨Z334,(R (R Z5235 u32 32) u96 96),Z334,Z334⟩,⟨Z1181,(R (R Z7127 u64 64) u128 128),Z1181,Z1181⟩,Z2078,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z5610 u32 32) u42 42) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1444 u91 91),(R (R (R Z7331 u64 64) u77 77) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u109 Z2377 109),(R Z3209 u125 125)⟩,⟨⟨(R Z783 u32 32),Z5866,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1712,(R (R Z7626 u64 64) u128 128),Z1712,Z1712⟩,Z2648,Z3635⟩,⟨⟨Z1023,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1023,Z1023⟩,Z1954,(R u117 Z2782 117),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4984 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z6945 u64 64) u128 128),Z1101,Z1101⟩,Z1984,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z5348 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1268 121),(R Z7179 u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2215,(R u57 Z3011 57)⟩,⟨⟨(R u14 Z663 14),(R (R Z5640 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1506 14),(R (R (R Z7397 u64 64) u77 77) u128 128),(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2459,Z3353⟩,⟨⟨(R Z885 u2 2),Z6739,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1813 u67 67),(R (R Z7729 u64 64) u128 128),(R Z1813 u67 67),(R Z1813 u67 67)⟩,Z2701,Z3725⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5016 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,(R Z7037 u77 77),Z1124,Z1124⟩,(R Z2025 u111 111),Z2901⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5519 u32 32) u96 96),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1325,(R (R Z7226 u64 64) u128 128),Z1325,Z1325⟩,(R Z2264 u42 42),Z3086⟩,⟨⟨Z712,(R (R Z5667 u42 42) u106 106),Z712,Z712⟩,⟨Z1553,Z7457,Z1553,Z1553⟩,(R Z2502 u111 111),Z3427⟩,⟨⟨Z950,(R (R (R Z6778 u64 64) u77 77) u128 128),Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z7768 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2726 53),Z3806⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R Z5124 u32 32) u96 96),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1161,Z7071,Z1161,Z1161⟩,Z2058,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5595 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1358 27),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2294 u106 106),Z3158⟩,⟨⟨Z737,(R (R Z5757 u42 42) u106 106),Z737,Z737⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z7556 u64 64) u128 128),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2602,Z3566⟩,⟨⟨(R u4 Z989 4),Z6850,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R (R Z7836 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R (R u117 Z2752 117) u125 125),Z3861⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5240 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1209,(R Z7134 u111 111),Z1209,Z1209⟩,Z2082,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z5614 u32 32) u42 42) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z7353 u77 77),Z1469,Z1469⟩,Z2406,(R Z3234 u64 64)⟩,⟨⟨(R Z806 u78 78),(R (R Z6626 u64 64) u128 128),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1744,(R (R Z7651 u64 64) u128 128),Z1744,Z1744⟩,Z2661,Z3645⟩,⟨⟨(R u53 Z1041 53),Z6902,(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z1962,(R u117 Z2786 117),Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4926,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R (R Z6916 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1968,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z5246 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1221,(R Z7142 u111 111),Z1221,Z1221⟩,(R u121 (R u109 Z2126 109) 121),(R u121 Z2974 121)⟩,⟨⟨(R u14 Z605 14),(R (R Z5620 u32 32) u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1474,(R Z7365 u77 77),Z1474,Z1474⟩,Z2411,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z811,(R (R (R Z6706 u64 64) u111 111) u128 128),Z811,Z811⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7681 u64 64) u128 128),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2668,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4992 u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R (R Z6991 u64 64) u128 128),Z1110,Z1110⟩,Z2001,(R u117 Z2845 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z5378 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z7191,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2225,(R u121 Z3026 121)⟩,⟨⟨(R u14 Z668 14),(R (R Z5646 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u14 Z1517 14),Z7428,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2469,Z3375⟩,⟨⟨Z899,Z6749,Z899,Z899⟩,⟨Z1818,Z7736,Z1818,Z1818⟩,Z2709,Z3754⟩⟩,⟨⟨⟨(R u14 Z248 14),Z5044,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1132,(R (R Z7052 u64 64) u128 128),Z1132,Z1132⟩,Z2032,(R Z2909 u128 128)⟩,⟨⟨(R u27 Z512 27),(R (R Z5542 u42 42) u106 106),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1331,Z7250,Z1331,Z1331⟩,Z2274,Z3094⟩,⟨⟨Z717,Z5707,Z717,Z717⟩,⟨Z1568,(R (R Z7473 u64 64) u128 128),Z1568,Z1568⟩,(R u57 (R u53 Z2512 53) 57),Z3489⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z6788,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z7790 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2736 53),Z3829⟩⟩,⟨⟨⟨Z323,Z5139,Z323,Z323⟩,⟨Z1172,Z7078,Z1172,Z1172⟩,Z2068,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z5601 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u27 Z1398 27),(R Z7299 u77 77),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),Z3183⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z5776 u42 42) u106 106),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u1 Z1663 1),Z7578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3591⟩,⟨⟨(R u68 Z1006 68),(R (R Z6862 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2758 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4966 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z6931 u64 64) u77 77) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1972,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z5273 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u96 96),(R Z7160 u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2193,(R u121 Z2981 121)⟩,⟨⟨(R u14 Z656 14),(R (R Z5624 u32 32) u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1495 u125 125),(R (R (R Z7376 u64 64) u77 77) u128 128),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2421,Z3319⟩,⟨⟨(R u65 Z845 65),(R Z6728 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z7688,Z1777,Z1777⟩,Z2677,Z3684⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5006,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R (R Z7015 u64 64) u128 128),Z1116,Z1116⟩,Z2007,Z2859⟩,⟨⟨(R u65 Z427 65),(R (R Z5510 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,Z7196,Z1310,Z1310⟩,(R Z2238 u111 111),(R u121 Z3037 121)⟩,⟨⟨(R u14 Z672 14),(R (R Z5650 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1533,Z7444,Z1533,Z1533⟩,(R Z2478 u64 64),Z3386⟩,⟨⟨(R Z911 u66 66),(R Z6767 u77 77),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1828 4),(R Z7751 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2715,Z3762⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z5102 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1146,(R Z7058 u77 77),Z1146,Z1146⟩,Z2044,(R u57 Z2916 57)⟩,⟨⟨Z532,(R (R Z5549 u42 42) u106 106),Z532,Z532⟩,⟨Z1338,(R (R Z7264 u64 64) u128 128),Z1338,Z1338⟩,Z2285,(R Z3101 u128 128)⟩,⟨⟨Z721,Z5723,Z721,Z721⟩,⟨(R u27 Z1572 27),(R (R Z7482 u64 64) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3506⟩,⟨⟨(R u4 Z976 4),Z6818,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z7802 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2741 117),Z3835⟩⟩,⟨⟨⟨(R Z330 u67 67),Z5206,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1178,(R (R Z7106 u64 64) u128 128),Z1178,Z1178⟩,Z2073,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z5606 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z7304 u77 77) u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u14 Z2364 14),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u14 Z762 14),Z5800,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u65 Z1698 65),(R (R Z7604 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2639,Z3613⟩,⟨⟨(R u68 Z1013 68),(R Z6875 u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,(R (R (R Z7852 u64 64) u111 111) u128 128),Z1948,Z1948⟩,(R u53 Z2763 53),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4980 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z6941,Z1088,Z1088⟩,Z1976,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z5342 u32 32) u42 42) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2207,(R u57 Z3002 57)⟩,⟨⟨(R u14 Z660 14),(R (R Z5636 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R (R Z7391 u64 64) u77 77) u128 128),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,Z2455,Z3341⟩,⟨⟨Z859,Z6736,Z859,Z859⟩,⟨(R Z1790 u3 3),(R (R Z7704 u64 64) u128 128),(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2694,Z3696⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5011,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R (R Z7030 u64 64) u128 128),Z1121,Z1121⟩,Z2016,(R Z2883 u64 64)⟩,⟨⟨(R u14 Z452 14),(R (R Z5516 u32 32) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1316,(R (R Z7201 u64 64) u128 128),Z1316,Z1316⟩,Z2247,(R Z3073 u64 64)⟩,⟨⟨Z709,Z5657,Z709,Z709⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z7452 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2495,Z3422⟩,⟨⟨Z917,(R Z6773 u77 77),Z917,Z917⟩,⟨(R u4 Z1836 4),(R (R Z7762 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2721 53),Z3789⟩⟩,⟨⟨⟨Z281,(R (R Z5118 u32 32) u96 96),Z281,Z281⟩,⟨Z1157,(R Z7064 u77 77),Z1157,Z1157⟩,Z2053,(R u57 Z2922 57)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z5591 u32 32) u96 96),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u27 Z1346 27),(R Z7284 u111 111),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R Z2291 u106 106),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z725,Z5746,Z725,Z725⟩,⟨Z1595,(R (R Z7511 u64 64) u128 128),Z1595,Z1595⟩,Z2576,Z3538⟩,⟨⟨(R u4 Z984 4),Z6839,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1900 117),(R (R Z7826 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2747 117),Z3858⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5236 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z7128,Z1182,Z1182⟩,Z2079,Z2946⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5611 u32 32) u42 42) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z7332 u77 77),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u109 Z2382 109),Z3211⟩,⟨⟨Z791,(R (R Z6398 u64 64) u128 128),Z791,Z791⟩,⟨(R (R Z1734 u2 2) u42 42),(R (R (R Z7631 u64 64) u111 111) u128 128),(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,Z2649,Z3641⟩,⟨⟨(R u53 Z1027 53),(R (R Z6883 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1957,(R u117 Z2783 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z4988 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,Z6961,Z1103,Z1103⟩,Z1986,(R u117 Z2835 117)⟩,⟨⟨Z384,(R (R Z5349 u32 32) u96 96),Z384,Z384⟩,⟨(R u121 Z1270 121),(R Z7180 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2217,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u14 Z664 14),(R (R Z5641 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1507,(R (R Z7410 u64 64) u128 128),Z1507,Z1507⟩,Z2461,Z3355⟩,⟨⟨(R Z887 u2 2),Z6742,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1814 u67 67),(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2703,Z3729⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5017 u42 42) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,Z7038,Z1125,Z1125⟩,(R Z2027 u111 111),Z2904⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5520 u32 32) u96 96),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1326,(R (R Z7237 u64 64) u128 128),Z1326,Z1326⟩,(R Z2266 u42 42),Z3087⟩,⟨⟨Z713,(R (R Z5669 u42 42) u106 106),Z713,Z713⟩,⟨(R u27 Z1564 27),(R Z7458 u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2503 u111 111) u128 128),Z3428⟩,⟨⟨Z956,Z6781,Z956,Z956⟩,⟨(R u68 Z1851 68),Z7782,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2728 53),Z3808⟩⟩,⟨⟨⟨Z315,(R (R Z5125 u32 32) u96 96),Z315,Z315⟩,⟨Z1162,Z7072,Z1162,Z1162⟩,Z2059,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5596 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1363 27),(R (R Z7292 u64 64) u128 128),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z3179 u64 64)⟩,⟨⟨Z739,(R (R Z5758 u42 42) u106 106),Z739,Z739⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7560 u64 64) u128 128),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2607,Z3575⟩,⟨⟨(R u4 Z990 4),Z6851,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R (R Z7839 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2754 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5242 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1211,(R (R Z7136 u64 64) u128 128),Z1211,Z1211⟩,Z2083,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z5615 u32 32) u42 42) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R Z7356 u77 77),Z1470,Z1470⟩,Z2407,(R Z3235 u64 64)⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z6650 u64 64) u128 128),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1750,(R (R Z7659 u64 64) u128 128),Z1750,Z1750⟩,Z2663,Z3647⟩,⟨⟨(R u53 Z1043 53),Z6907,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1963,(R u117 Z2787 117),(R (R Z4911 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4927 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),(R Z6917 u77 77),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1969,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z5258 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1224,(R (R Z7144 u64 64) u128 128),Z1224,Z1224⟩,(R u121 (R u109 Z2128 109) 121),(R u121 Z2976 121)⟩,⟨⟨(R u14 Z653 14),(R (R Z5621 u32 32) u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1475,(R Z7366 u77 77),Z1475,Z1475⟩,Z2418,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z6710 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7684 u64 64) u128 128),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2671,Z3677⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4997,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R Z6998 u111 111),Z1113,Z1113⟩,Z2002,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z5380 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z7193,Z1288,Z1288⟩,Z2235,(R u121 Z3027 121)⟩,⟨⟨(R u14 Z669 14),(R (R Z5647 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1519 14),(R (R Z7433 u64 64) u128 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2472,Z3382⟩,⟨⟨Z901,Z6752,Z901,Z901⟩,⟨(R u4 Z1822 4),(R (R Z7740 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2710,Z3756⟩⟩,⟨⟨⟨(R Z251 u2 2),Z5048,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1134,(R Z7053 u77 77),Z1134,Z1134⟩,Z2033,(R Z2910 u128 128)⟩,⟨⟨(R Z515 u3 3),(R (R Z5544 u42 42) u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1335,Z7252,Z1335,Z1335⟩,Z2275,Z3098⟩,⟨⟨Z718,(R (R Z5708 u42 42) u106 106),Z718,Z718⟩,⟨Z1569,(R Z7476 u111 111),Z1569,Z1569⟩,(R u57 (R u53 Z2518 53) 57),Z3491⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6790 u111 111),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u68 Z1860 68),(R Z7791 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2737 117),Z3830⟩⟩,⟨⟨⟨Z327,(R (R Z5154 u42 42) u106 106),Z327,Z327⟩,⟨Z1175,(R Z7079 u111 111),Z1175,Z1175⟩,Z2070,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5603 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,(R Z7301 u77 77),Z1409,Z1409⟩,Z2348,Z3203⟩,⟨⟨(R Z756 u111 111),(R (R Z5780 u42 42) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1689 65),(R (R Z7587 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2623,Z3593⟩,⟨⟨(R u68 Z1008 68),(R (R Z6868 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1924,(R (R Z7848 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2760 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4967,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z6934,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1973,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z5275 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u96 96),(R (R Z7162 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2194,Z2999⟩,⟨⟨(R u14 Z657 14),(R (R Z5633 u32 32) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1496 u77 77) u125 125),(R (R Z7380 u77 77) u111 111),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,(R Z2423 u45 45),Z3331⟩,⟨⟨(R u65 Z849 65),(R (R Z6730 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z7692,Z1782,Z1782⟩,Z2678,Z3689⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5007,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1117,(R (R Z7021 u64 64) u128 128),Z1117,Z1117⟩,Z2009,Z2878⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5511 u32 32) u42 42) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z7197,Z1311,Z1311⟩,(R Z2240 u111 111),(R u121 Z3039 121)⟩,⟨⟨Z705,(R (R Z5652 u32 32) u96 96),Z705,Z705⟩,⟨Z1535,Z7447,Z1535,Z1535⟩,(R Z2479 u64 64),Z3390⟩,⟨⟨(R Z913 u66 66),(R Z6768 u77 77),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1831 4),(R (R Z7753 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2716,Z3784⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R (R Z5115 u32 32) u96 96),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1151,(R Z7059 u77 77),Z1151,Z1151⟩,Z2047,(R u57 Z2917 57)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5587 u32 32) u96 96),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1339,(R (R Z7271 u64 64) u128 128),Z1339,Z1339⟩,Z2287,Z3102⟩,⟨⟨Z722,Z5724,Z722,Z722⟩,⟨Z1573,(R (R Z7485 u64 64) u128 128),Z1573,Z1573⟩,(R u121 (R u117 Z2551 117) 121),Z3527⟩,⟨⟨(R u4 Z978 4),(R Z6826 u111 111),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R (R Z7811 u64 64) u128 128),Z1865,Z1865⟩,(R u117 Z2742 117),Z3837⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z5222 u32 32) u96 96),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1179,Z7107,Z1179,Z1179⟩,Z2076,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5607 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z7306 u64 64) u77 77) u128 128),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u14 Z2368 14),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u14 Z771 14),Z5855,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1700 65),(R (R Z7617 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2645,Z3620⟩,⟨⟨(R u68 Z1015 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z1951,(R u117 Z2780 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R (R Z4981 u32 32) u42 42) u96 96) u106 106),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1098,Z6942,Z1098,Z1098⟩,Z1977,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z5343 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R (R Z7172 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2210,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u14 Z661 14),(R (R Z5638 u32 32) u96 96),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1500,(R (R (R Z7394 u64 64) u77 77) u128 128),Z1500,Z1500⟩,Z2456,Z3351⟩,⟨⟨Z864,Z6737,Z864,Z864⟩,⟨Z1802,(R (R Z7722 u64 64) u128 128),Z1802,Z1802⟩,Z2697,Z3719⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5012 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1122,Z1122⟩,Z2022,Z2895⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5517 u32 32) u96 96),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1319,(R (R Z7214 u64 64) u128 128),Z1319,Z1319⟩,Z2248,(R Z3074 u64 64)⟩,⟨⟨Z710,(R (R Z5663 u42 42) u106 106),Z710,Z710⟩,⟨(R (R Z1550 u78 78) u96 96),Z7455,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2498,Z3424⟩,⟨⟨(R u27 Z935 27),(R Z6774 u77 77),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u4 Z1837 4),(R (R Z7765 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2722 53),Z3792⟩⟩,⟨⟨⟨Z301,(R (R Z5120 u32 32) u96 96),Z301,Z301⟩,⟨Z1158,(R (R (R Z7067 u64 64) u77 77) u128 128),Z1158,Z1158⟩,Z2055,(R u57 Z2926 57)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z5593 u32 32) u96 96),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u27 Z1347 27),(R (R Z7286 u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R Z2292 u106 106),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z729,Z5751,Z729,Z729⟩,⟨Z1599,(R (R Z7530 u64 64) u128 128),Z1599,Z1599⟩,Z2598,Z3540⟩,⟨⟨(R u4 Z986 4),(R Z6845 u111 111),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2748 117),Z3859⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R (R (R Z5237 u32 32) u42 42) u96 96) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1186,Z7131,Z1186,Z1186⟩,Z2080,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z5612 u32 32) u42 42) u96 96) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1446 u96 96),(R (R (R Z7342 u64 64) u77 77) u128 128),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2388,(R Z3232 u64 64)⟩,⟨⟨Z793,(R (R Z6490 u64 64) u128 128),Z793,Z793⟩,⟨(R Z1735 u2 2),(R (R Z7632 u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2659,Z3642⟩,⟨⟨(R u53 Z1032 53),(R Z6885 u77 77),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1959,(R u117 Z2784 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z4989 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1104,(R (R Z6970 u64 64) u128 128),Z1104,Z1104⟩,Z1990,(R u117 Z2836 117)⟩,⟨⟨Z387,(R (R Z5350 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z7181 u77 77),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2219,(R u57 Z3013 57)⟩,⟨⟨(R u14 Z665 14),(R (R Z5643 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u14 Z1508 14),Z7411,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2463,Z3357⟩,⟨⟨(R Z890 u2 2),Z6743,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R Z1815 u67 67),(R (R Z7732 u64 64) u128 128),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2704,Z3730⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5018 u42 42) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,Z7042,Z1126,Z1126⟩,(R Z2028 u111 111),(R Z2906 u128 128)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z5529,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1328,Z7238,Z1328,Z1328⟩,Z2267,Z3088⟩,⟨⟨Z714,(R (R Z5671 u42 42) u106 106),Z714,Z714⟩,⟨(R u27 Z1565 27),(R (R Z7460 u64 64) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2504 u111 111) u128 128),Z3430⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z6783,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R u68 Z1853 68),(R Z7784 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2729 53),Z3823⟩⟩,⟨⟨⟨Z316,(R (R Z5126 u32 32) u96 96),Z316,Z316⟩,⟨Z1163,Z7073,Z1163,Z1163⟩,Z2064,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5597 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u27 Z1364 27),(R Z7295 u77 77),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z3180 u64 64)⟩,⟨⟨Z748,(R (R Z5760 u42 42) u106 106),Z748,Z748⟩,⟨(R Z1603 u96 96),(R (R (R Z7565 u64 64) u111 111) u128 128),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2608,Z3577⟩,⟨⟨(R u68 Z999 68),Z6852,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u53 Z2755 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5243 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1212,Z7139,Z1212,Z1212⟩,(R u121 (R u109 Z2121 109) 121),(R u57 Z2953 57)⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z5616 u32 32) u42 42) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R Z7358 u77 77),Z1471,Z1471⟩,Z2408,Z3237⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z6670 u64 64) u128 128),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z7666 u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2665,Z3651⟩,⟨⟨(R u117 Z1053 117),Z6909,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1964,(R u117 Z2788 117),Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22322 ok22322)
