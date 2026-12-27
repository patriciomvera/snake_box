import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s36103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 936849884207251512) (lf 90117)) (node (lf 56628540203047) (lf 95666437734446) (lf 990899681167441956) (lf 56628540203047)) (node (lf 6107521035) (lf 15033172046) (lf 6107521035) (lf 6107521035)) (node (lf 61029808136231) (lf 1008926169741606970) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1384581) (lf 3342661) (lf 7674539165976971395084) (lf 1384581)) (node (lf 34637770711055) (lf 5234966533) (lf 1044956072177893432) (lf 34637770711055)) (node (lf 132506252353741) (lf 139646432919596) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941707) (lf 1144040757645852750) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3375473) (lf 999920073085534222) (lf 1204243)) (node (lf 101717107957927) (lf 131950321729620) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 9371927869829187059758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 1022418279878557708) (lf 974965) (lf 974965))) (node (node (lf 14698111123) (lf 638981) (lf 7674701301061115166742) (lf 14698111123)) (node (lf 1597507) (lf 17046683692) (lf 1597507) (lf 1597507)) (node (lf 12913288357932669026390) (lf 8265060179407863906358) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 13872496543863466164312) (lf 16845586458) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204359) (lf 3211553) (lf 1022425980218163268) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1144009971790233646) (lf 7674674288259443916838) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 125358687682646) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 1144026463994495052) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885902347) (lf 3244369) (lf 7674728317161321299980) (lf 2885902347)) (node (lf 8781505959783715651750) (lf 139646432919559) (lf 990900782826569796) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 131948912214060) (lf 6107619411) (lf 6107619411)) (node (lf 7584194605) (lf 1144039658134208596) (lf 7584194605) (lf 7584194605))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 990879888884105236) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1144031962022789206) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 131948912001076) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056439) (lf 1022413881966198798) (lf 2056439) (lf 2056439))) (node (node (lf 14832377997) (lf 15301640197) (lf 7674638252865355120666) (lf 14832377997)) (node (lf 97926681115941660810297348) (lf 475188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1080963973643927606) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1121531562716496056) (lf 124809335013408) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1220741) (lf 3440941) (lf 13959454800) (lf 1220741)) (node (lf 11879653541) (lf 125353251864628) (lf 7674674293757002055728) (lf 11879653541)) (node (lf 8707854109071898132620) (lf 126459138850916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 8855464088253328293964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758505101) (lf 3342681) (lf 82472901722126) (lf 13758505101)) (node (lf 11879702673) (lf 1144026464464650316) (lf 999920076843630662) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 981880382318608430) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523735143) (lf 8855473100950141190230) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 1105925) (lf 104463537258516) (lf 118209782145171)) (node (lf 136901614297241) (lf 1144037459580928096) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033349713947) (lf 126450682986548) (lf 50033349713947) (lf 50033349713947)) (node (lf 958565) (lf 936830092997951508) (lf 958565) (lf 958565))) (node (node (lf 1319057) (lf 17046741118) (lf 7674638256163890004000) (lf 1319057)) (node (lf 127008023060679) (lf 117659958689846) (lf 127008023060679) (lf 127008023060679)) (node (lf 8302034753247350751392) (lf 8855464076158700388406) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 140204310257855) (lf 1022439172210409508) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 139269) (lf 3227961) (lf 16846143582) (lf 139269)) (node (lf 11745452171) (lf 963870381587218437) (lf 118759067680816) (lf 11745452171)) (node (lf 53331750412365) (lf 1080959575597105196) (lf 53331750412365) (lf 53331750412365)) (node (lf 9150666052579047833768) (lf 981902372551442510) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473613) (lf 3391845) (lf 8560117990604973473806) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 136348368306254) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110882003) (lf 95663149400110) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312605488510992464) (lf 9371972933313251541088) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 11677319175) (lf 6789122477532624715798) (lf 5973155865)) (node (lf 12819292335) (lf 1144046255673950320) (lf 12819292335) (lf 12819292335)) (node (lf 15101305051) (lf 1080989262411497524) (lf 15101305051) (lf 15101305051)) (node (lf 7986798679) (lf 1022431474689376278) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078338083) (lf 123154362794028) (lf 108862389141536) (lf 29140078338083)) (node (lf 7047094345) (lf 16107044922) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 119852807864378) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 16845684774) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 1022439173552586808) (lf 155659)) (node (lf 88859811120685952419553286) (lf 95663149137927) (lf 114360215797796) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 16643981390) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 1144034160575987770) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3260743) (lf 990879888347234316) (lf 1646737)) (node (lf 105015240155307) (lf 8926167098) (lf 990899682912272446) (lf 105015240155307)) (node (lf 132506252353681) (lf 1008918473160097836) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958091) (lf 1144031961552699476) (lf 1958091) (lf 1958091))) (node (node (lf 5570207763) (lf 3482023) (lf 5903633724897170210836) (lf 5570207763)) (node (lf 135802102669463) (lf 136348502523988) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 9371972905825460846638) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 1022435872064864268) (lf 974947) (lf 974947))) (node (node (lf 10805797005) (lf 688133) (lf 7969885235038023893014) (lf 10805797005)) (node (lf 14161584323) (lf 112161863598126) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612375) (lf 100061195911222) (lf 140202699612375) (lf 140202699612375)) (node (lf 13872496542763149099064) (lf 1022413883174158368) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335435) (lf 3326241) (lf 1022431477910601798) (lf 1335435)) (node (lf 3825541159) (lf 3892740101) (lf 7674701309857208188966) (lf 3825541159)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454227529) (lf 1117004865827668044) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3424597) (lf 108861046964236) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 112159112200268) (lf 990906280384790596) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1008926169741606956) (lf 14430134419) (lf 14430134419)) (node (lf 893005) (lf 1117024657037197396) (lf 893005) (lf 893005))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 990882087907393556) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 1008926172358901850) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 1008918473160097844) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056419) (lf 1022431474152505358) (lf 2056419) (lf 2056419))) (node (node (lf 1810581) (lf 15436128358) (lf 108861986488346) (lf 1810581)) (node (lf 8412634141899923931268) (lf 14362001460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401054597152) (lf 8486466144289054965814) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 25502318700) (lf 15235022880) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 122887) (lf 3408175) (lf 124809335472216) (lf 122887)) (node (lf 15637815465) (lf 136348368306228) (lf 8560145030894435418160) (lf 15637815465)) (node (lf 52232238784583) (lf 131956831289446) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835915945) (lf 9150621000632472748108) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3473755) (lf 7674566188674247294990) (lf 9961593089371192508422)) (node (lf 16174686353) (lf 117656670355534) (lf 990910679236673616) (lf 16174686353)) (node (lf 52232775721031) (lf 8043600166933097791534) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523735087) (lf 9372062999808240975958) (lf 8523735087) (lf 8523735087))) (node (node (lf 963870386017198214) (lf 100064484048903) (lf 107762072190996) (lf 963870386017198214)) (node (lf 34638576050203) (lf 1080989263820882020) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 1035945568885194804) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 7852564533) (lf 1022439171136667668) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813457) (lf 3490021381) (lf 101165807632416) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 126456051843126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 9150620988537844842550) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1148555360443547838) (lf 1022418281623388198) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 335889) (lf 3391803) (lf 6493893502061884063756) (lf 335889)) (node (lf 26941055082509) (lf 1008906381149601846) (lf 127555160834096) (lf 26941055082509)) (node (lf 53331750412305) (lf 119852807651372) (lf 53331750412305) (lf 53331750412305)) (node (lf 893003) (lf 1144031961552699470) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3359079) (lf 104463134605326) (lf 5436219409)) (node (lf 31339772796967) (lf 139647037456462) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 1116988373153202222) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312604388730732592) (lf 9372063005305799114848) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877015) (lf 425991) (lf 7305658333195195957270) (lf 14563877015)) (node (lf 139650796011694) (lf 12214255660) (lf 139650796011694) (lf 139650796011694)) (node (lf 1826911) (lf 1117019159478976564) (lf 1826911) (lf 1826911)) (node (lf 16712130791) (lf 1044959918186889238) (lf 16712130791) (lf 16712130791))) (node (node (lf 55528894341157) (lf 136348368306220) (lf 990910676015448096) (lf 55528894341157)) (node (lf 14564270279) (lf 13690896460) (lf 14564270279) (lf 14564270279)) (node (lf 134705812644037) (lf 136347495546938) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326217) (lf 124809335144496) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 15235219512) (lf 548883)) (node (lf 100617059360931) (lf 1026916381478387758) (lf 14765293604) (lf 100617059360931)) (node (lf 44535388921869) (lf 15033172052) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 1144037459110920250) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 7674638245168773726220) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 125353251864634) (lf 114361960628286) (lf 105015240155279)) (node (lf 1080987069898653840) (lf 123151745400876) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056395) (lf 1144034160575987796) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 3473779) (lf 990874391325884436) (lf 10403094675)) (node (lf 105015642742935) (lf 981902375571374166) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 918834384642424884) (lf 53332287332425) (lf 53332287332425)) (node (lf 811059) (lf 15234859020) (lf 811059) (lf 811059))) (node (node (lf 1269909) (lf 14362386518) (lf 118757322850326) (lf 1269909)) (node (lf 1613893) (lf 119858445107246) (lf 1613893) (lf 1613893)) (node (lf 139653010940122) (lf 1026920777310126134) (lf 139653010940122) (lf 139653010940122)) (node (lf 136905641238745) (lf 1022424878290599968) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597603) (lf 3260709) (lf 1044959921408114758) (lf 1597603)) (node (lf 7046766629) (lf 8926117940) (lf 7969885243834116915238) (lf 7046766629)) (node (lf 121510062301325) (lf 131956025983066) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 8855401037858544992332) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3424599) (lf 999920072951316492) (lf 13624369291)) (node (lf 62125695672361) (lf 1008918475643289676) (lf 999920076709412932) (lf 62125695672361)) (node (lf 48933972369477) (lf 1035951066443415596) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177933) (lf 8412697199984778100822) (lf 16175177933) (lf 16175177933))) (node (node (lf 83572884127876) (lf 3506557) (lf 7674638249566820237332) (lf 83572884127876)) (node (lf 11511308765289750364184) (lf 1035947770123173978) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136904298930329) (lf 117653516173364) (lf 136904298930329) (lf 136904298930329)) (node (lf 1859763) (lf 16845488142) (lf 1859763) (lf 1859763))) (node (node (lf 158331889188880) (lf 16107217008) (lf 122056126218266) (lf 158331889188880)) (node (lf 1630279) (lf 15435874356) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 8486484158687564480566) (lf 123710025179345) (lf 123710025179345)) (node (lf 25502318700) (lf 1022418281489170468) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1171591) (lf 3309873) (lf 15235481688) (lf 1171591)) (node (lf 3154485291) (lf 139647037456436) (lf 107763951239216) (lf 3154485291)) (node (lf 52232104501263) (lf 139654083887216) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899593) (lf 9372062994310682837068) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95667176464518) (lf 3277151) (lf 90169483231246) (lf 95667176464518)) (node (lf 3959857203) (lf 123154228576334) (lf 14765654096) (lf 3959857203)) (node (lf 52232641470487) (lf 1144009971319914542) (lf 52232641470487) (lf 52232641470487)) (node (lf 16175194287) (lf 8486529214475047567450) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 119855827861509) (lf 118757188632596) (lf 2214797335)) (node (lf 1414162721943142426) (lf 1144039658604183652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1035947767908483124) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023543) (lf 1022405086409916438) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 8925954092) (lf 7305793446681575456800) (lf 11208532131)) (node (lf 4899528773) (lf 13690830906) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 112155421147194) (lf 811075) (lf 811075)) (node (lf 3195139) (lf 1130512369261789222) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 5903624713299868942348) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 1080963975053443126) (lf 990899682509619256) (lf 11068532857727317475340)) (node (lf 53331750395921) (lf 1008906378532012076) (lf 53331750395921) (lf 53331750395921)) (node (lf 909355) (lf 1080983764853276750) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3178857) (lf 8191237152325639897102) (lf 14026940559)) (node (lf 31339772698647) (lf 119855827861588) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1035923578652622894) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507057660081) (lf 9372063007504822370404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942553) (lf 12214255623) (lf 6789194535126662774806) (lf 14563942553)) (node (lf 12819308721) (lf 688172) (lf 12819308721) (lf 12819308721)) (node (lf 53332690001999) (lf 1144050653250650164) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783959) (lf 1022407285701640218) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274414894044227608580) (lf 139647037456428) (lf 127554087092256) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 125358016593996) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 123151745450042) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 15235153968) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1130525565012131902) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1080959577006932014) (lf 7674638259462424887334) (lf 6715398561535624495238)) (node (lf 12249124497688531386436) (lf 16643981396) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454243941) (lf 981896874993238092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2885787659) (lf 3457359) (lf 101164465455116) (lf 2885787659)) (node (lf 105015105872015) (lf 131950455947322) (lf 14765506622) (lf 105015105872015)) (node (lf 5839167571) (lf 139646433083436) (lf 5839167571) (lf 5839167571)) (node (lf 1941613) (lf 1144037459110920276) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3375481) (lf 6493974571253223391252) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1035945568885194759) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 1144014369366392884) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 1022405085873045518) (lf 2056437) (lf 2056437))) (node (node (lf 1810587) (lf 14630838362) (lf 127553416003606) (lf 1810587)) (node (lf 55531042054213) (lf 131953073193006) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 1144014369366589494) (lf 53332690018385) (lf 53332690018385)) (node (lf 1121531563521933528) (lf 1022431475360464928) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 172037) (lf 3227943) (lf 1022435876628267088) (lf 172037)) (node (lf 11342766245) (lf 117653515960325) (lf 118758396592166) (lf 11342766245)) (node (lf 130305886822541) (lf 126458870415456) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 9371927886321861476428) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797105876965343236) (lf 3211609) (lf 990873291411587086) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 1035940073407561804) (lf 8560226107782356140102) (lf 11216124826914795094032)) (node (lf 64327403610133) (lf 1144039658134208556) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211047) (lf 8486511197877514797142) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 990893083023835156) (lf 10256777027746147745798)) (node (lf 12416639145) (lf 1144034161180262490) (lf 12416639145) (lf 12416639145)) (node (lf 1117012018962432152) (lf 139646433083444) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 991349) (lf 1022407285298987028) (lf 991349) (lf 991349))) (node (node (lf 1297089471455625232) (lf 16644087928) (lf 90170691190816) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 12214288438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961569) (lf 8412724203990356328502) (lf 123709890961569) (lf 123709890961569)) (node (lf 1720444884563640382) (lf 936838889090973732) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 139271) (lf 3522869) (lf 1802339) (lf 139271)) (node (lf 3959808043) (lf 100064484245558) (lf 990906279042613296) (lf 3959808043)) (node (lf 100949364644900102929465358) (lf 918829986595848236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579048063176) (lf 125351037141070) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2214731791) (lf 3473761) (lf 91268994875406) (lf 2214731791)) (node (lf 100067571941522) (lf 126452763508814) (lf 122060286967896) (lf 100067571941522)) (node (lf 103367511432038939215151174) (lf 8265060175009817395246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788341934) (lf 9372026973210245202010) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3825410069) (lf 1089580) (lf 127553281785876) (lf 3825410069)) (node (lf 69823216705591) (lf 1144040758115811430) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 1026943867054456884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147447) (lf 1130500273559961622) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 8926167084) (lf 107762877497376) (lf 12013854883)) (node (lf 5436416069) (lf 14630469690) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1080976068271767610) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 1022439172344627238) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384583) (lf 3547567) (lf 81373255860236) (lf 1384583)) (node (lf 34637904994343) (lf 1144014369836744758) (lf 990906279579484216) (lf 34637904994343)) (node (lf 101553310987325458780586000) (lf 5637619756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13355938164704931299370) (lf 1144037459110920270) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11879587985) (lf 3391851) (lf 8191291195521168441358) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 125351037140999) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 8265123225404600696878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8892402629997261095088) (lf 1022405085738827788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738707987) (lf 1105978) (lf 7674674279463350894614) (lf 50031738707987)) (node (lf 1515681) (lf 15301640236) (lf 1515681) (lf 1515681)) (node (lf 69825364451415) (lf 1116992771199549494) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577650871) (lf 1022435873004388378) (lf 16577650871) (lf 16577650871))) (node (node (lf 125355399856260) (lf 819750798618968110) (lf 990893084097576996) (lf 125355399856260)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 139646433132602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 882806688678707256) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 1022431476971077688) (lf 90119)) (node (lf 88858040197222780681601030) (lf 95666571952174) (lf 8560172045895129923620) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 15301640270) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 1026940568519524410) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646725) (lf 3162439) (lf 84671790792716) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 8926117946) (lf 14765457464) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 112155421147180) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941675) (lf 1144046255204073550) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3408241) (lf 14765113358) (lf 1543675923)) (node (lf 101717107957911) (lf 131950455947348) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 8412724199592309817390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958563) (lf 1022425976460066828) (lf 958563) (lf 958563))) (node (node (lf 14698111115) (lf 1089614) (lf 990896381692985366) (lf 14698111115)) (node (lf 4765294659) (lf 11677368366) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 8855355989767643299894) (lf 123710025195735) (lf 123710025195735)) (node (lf 13872496543863466164280) (lf 1022407286104293408) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335431) (lf 3244321) (lf 1022439174357893188) (lf 1335431)) (node (lf 1384489) (lf 1144009971319816199) (lf 990893084231794726) (lf 1384489)) (node (lf 121510062301387) (lf 126458199326806) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243881) (lf 1008918473160163404) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722763) (lf 3260753) (lf 990899679556829196) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 139647037456442) (lf 8191246189211708604484) (lf 8781442908838841073806)) (node (lf 5839151171) (lf 136347495596076) (lf 5839151171) (lf 5839151171)) (node (lf 893029) (lf 1080990361923141716) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 3187075) (lf 87970862596116) (lf 1220629)) (node (lf 31339772813353) (lf 1144031961552699399) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297449857048) (lf 139646432919604) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023651) (lf 1022425976594284558) (lf 2023651) (lf 2023651))) (node (node (lf 1810593) (lf 15301910628) (lf 96767358402586) (lf 1810593)) (node (lf 125907840311491) (lf 13690830900) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315872) (lf 1116992771199762486) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1121530463204868280) (lf 1022439171941974048) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1351813) (lf 3457325) (lf 15235416144) (lf 1351813)) (node (lf 12416524453) (lf 125351036878855) (lf 990893084902883376) (lf 12416524453)) (node (lf 8707854107422429315212) (lf 131956697071716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 9150611993433217990732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918813498284261508) (lf 3359067) (lf 990876589946519566) (lf 918813498284261508)) (node (lf 16174686383) (lf 1144026463994478599) (lf 14765572166) (lf 16174686383)) (node (lf 12544308436063486509076) (lf 1144009971319865390) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7449927759) (lf 9150621006130030886998) (lf 7449927759) (lf 7449927759))) (node (node (lf 819738705199775878) (lf 95666571689989) (lf 7305793440084505690132) (lf 819738705199775878)) (node (lf 16711622825) (lf 1144037459715145824) (lf 16711622825) (lf 16711622825)) (node (lf 1558297154224275530) (lf 131948912214068) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 958549) (lf 1022431474555158548) (lf 958549) (lf 958549))) (node (node (lf 15100813457) (lf 17046683655) (lf 990888685782564896) (lf 15100813457)) (node (lf 127008023044291) (lf 119858981978166) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764448) (lf 9150611981338590085174) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 140203773386943) (lf 1044959919126413348) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 335877) (lf 3277113) (lf 15570108515) (lf 335877)) (node (lf 95668988559498) (lf 963870384741597238) (lf 999920075367235632) (lf 95668988559498)) (node (lf 62127843434573) (lf 1144009971319816236) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052578913616040) (lf 1008923970718318670) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957261) (lf 3424613) (lf 101164599672846) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 136348502523982) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748119) (lf 981880382318821422) (lf 119311441748119) (lf 119311441748119)) (node (lf 13577312605488510992432) (lf 8855473106447699329120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 11678048302) (lf 7969714098252183502870) (lf 10268893333)) (node (lf 17114325175) (lf 1144050653720461432) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1117018059967332404) (lf 14832853197) (lf 14832853197)) (node (lf 7986798647) (lf 120956346195990) (lf 7986798647) (lf 7986798647))) (node (node (lf 29140078370853) (lf 125353251864620) (lf 990906277968871456) (lf 29140078370853)) (node (lf 7047159881) (lf 16643981370) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 123151745400890) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 1022418282294476848) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 1130525564609478712) (lf 286731)) (node (lf 100616656707747) (lf 963865986829303854) (lf 990910676283883556) (lf 100616656707747)) (node (lf 14698504331) (lf 17046683726) (lf 14698504331) (lf 14698504331)) (node (lf 131407143297191) (lf 1026943867054456890) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384601) (lf 3293511) (lf 87970325725196) (lf 1384601)) (node (lf 97318524510351) (lf 117653516009477) (lf 7969885257028256448574) (lf 97318524510351)) (node (lf 1080987069898653896) (lf 1080976068271767596) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1958059) (lf 1035947767908483156) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3359091) (lf 6789077440436839301140) (lf 1812127763)) (node (lf 105015642841255) (lf 139646903238740) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 9371981913024715604014) (lf 48934106603545) (lf 48934106603545)) (node (lf 974931) (lf 124809334849548) (lf 974931) (lf 974931))) (node (node (lf 1319067) (lf 1089620) (lf 108861718052886) (lf 1319067)) (node (lf 13624729795) (lf 11677581358) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621479638) (lf 963870381587415094) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905775456473) (lf 1130500274231050272) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1597579) (lf 3359011) (lf 1022435875957178438) (lf 1597579)) (node (lf 7046766631) (lf 8925954100) (lf 990896382766727206) (lf 7046766631)) (node (lf 121510062301381) (lf 123159932829786) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 1144026463994544204) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3473749) (lf 990906276626694156) (lf 11476787339)) (node (lf 1450033) (lf 963882479369502796) (lf 8191291225207982391364) (lf 1450033)) (node (lf 14698569923) (lf 1026940568519524396) (lf 14698569923) (lf 14698569923)) (node (lf 892973) (lf 1144046255204073556) (lf 892973) (lf 892973))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 90169885884436) (lf 10182981044251920580612)) (node (lf 66524279119913) (lf 1026940570734198874) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762043081) (lf 1035940071326974004) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056403) (lf 1022435872199081998) (lf 2056403) (lf 2056403))) (node (node (lf 1810573) (lf 15435874311) (lf 114359544709146) (lf 1810573)) (node (lf 1026930679425286276) (lf 14630469684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212121) (lf 9150548930943806783542) (lf 123710025212121) (lf 123710025212121)) (node (lf 25502318700) (lf 16845635616) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 188423) (lf 3457327) (lf 1022439175700070488) (lf 188423)) (node (lf 15637881001) (lf 136347495333895) (lf 104465416306736) (lf 15637881001)) (node (lf 44535523106831) (lf 136354877866086) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905372803301) (lf 9371981929517390020684) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96216999387275) (lf 3490139) (lf 990879888481452046) (lf 96216999387275)) (node (lf 1080961229026295952) (lf 117656804573262) (lf 8560262142076933308496) (lf 1080961229026295952)) (node (lf 52232775720983) (lf 9371765740242601426990) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449731119) (lf 8412724223781565628506) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870385950048390) (lf 9060384773) (lf 108861583835156) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 1117018060839911524) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610379350227) (lf 1144031961552699444) (lf 122610379350227) (lf 122610379350227)) (node (lf 7852433461) (lf 1044959918052671508) (lf 7852433461) (lf 7852433461))) (node (node (lf 1335331) (lf 8925904940) (lf 990896382364074016) (lf 1335331)) (node (lf 1035945575462789254) (lf 131953610063926) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859683) (lf 9371981917422762115126) (lf 1859683) (lf 1859683)) (node (lf 1148555359906676926) (lf 1022421580158320678) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 598033) (lf 3440955) (lf 7674485122781442850828) (lf 598033)) (node (lf 11068532859376786292772) (lf 1026920779524898870) (lf 7674701319752812838968) (lf 11068532859376786292772)) (node (lf 62127843434513) (lf 123151745187884) (lf 62127843434513) (lf 62127843434513)) (node (lf 892971) (lf 1008926169741606990) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3408231) (lf 7305793436785970806798) (lf 9731956877)) (node (lf 34638441930791) (lf 117656670355540) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 1144009971320078382) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192074449) (lf 8855473108646722584676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393365) (lf 1105972) (lf 7674593214670058078230) (lf 12416393365)) (node (lf 1564857) (lf 475180) (lf 1564857) (lf 1564857)) (node (lf 53332690034775) (lf 1144040757645852724) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712130775) (lf 15234940950) (lf 16712130775) (lf 16712130775))) (node (node (lf 88253503491431971867082756) (lf 139646432804869) (lf 118757993938976) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 117661435084876) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 139646433083450) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178765) (lf 1022439173015715888) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 16845832248) (lf 548899)) (node (lf 127005338427555) (lf 1026916381612605486) (lf 122056797306916) (lf 127005338427555)) (node (lf 42336231399437) (lf 15301640276) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 1080989262411497530) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1138699) (lf 3490125) (lf 990888684440387596) (lf 1138699)) (node (lf 131403519221903) (lf 125353386082362) (lf 990910678028714046) (lf 131403519221903)) (node (lf 1080987069898621072) (lf 126450682937388) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2056363) (lf 1026943867054456916) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 3506547) (lf 82473304375316) (lf 12013707411)) (node (lf 135801968320663) (lf 1026938371710943318) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 981884780365135924) (lf 66526963769429) (lf 66526963769429)) (node (lf 679987) (lf 16845471756) (lf 679987) (lf 679987))) (node (node (lf 14832328853) (lf 14362402902) (lf 1044956069896192022) (lf 14832328853)) (node (lf 46734412128323) (lf 123156980039726) (lf 46734412128323) (lf 46734412128323)) (node (lf 139653010940118) (lf 1035927976699084854) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905641238713) (lf 1130511269347491872) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 13288366150) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 5637570565) (lf 108862791794726) (lf 3825606697)) (node (lf 130306155323533) (lf 136354072559706) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487820840) (lf 8412697194487219961932) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 14765096972) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1008918475777507404) (lf 14765555780) (lf 62125695672337)) (node (lf 48933972369429) (lf 1080987063388209196) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906676941) (lf 8855419057754612645974) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 3539325) (lf 990888684977258516) (lf 1237015)) (node (lf 94300641405253634983526424) (lf 1080983766262743130) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117015867454570696) (lf 119852807864372) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1728691) (lf 1022401787740766228) (lf 1728691) (lf 1728691))) (node (node (lf 1297089471455625232) (lf 16107044871) (lf 127553684439066) (lf 1297089471455625232)) (node (lf 47834058006599) (lf 16107044916) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179297) (lf 8855419040162426601526) (lf 123710025179297) (lf 123710025179297)) (node (lf 25502318700) (lf 1130507971080994852) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 1237127) (lf 3375413) (lf 16846094424) (lf 1237127)) (node (lf 3020251171) (lf 100064484081718) (lf 990900781484392496) (lf 3020251171)) (node (lf 61028197523471) (lf 139654620758136) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899561) (lf 117653516222542) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95667109314694) (lf 3318163) (lf 7305658328797149446158) (lf 95667109314694)) (node (lf 3959873587) (lf 123154362794062) (lf 122059750096976) (lf 3959873587)) (node (lf 47834326425623) (lf 918829986730311726) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718439) (lf 8855464095949909688410) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 126452763508743) (lf 1044956069761974292) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 1144039658738401380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 1080983764853276724) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523817079) (lf 1022407285433204758) (lf 8523817079) (lf 8523817079))) (node (node (lf 11476967587) (lf 112159112134700) (lf 7674728328156437577760) (lf 11476967587)) (node (lf 5436416071) (lf 639034) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 112155823800378) (lf 811043) (lf 811043)) (node (lf 3227907) (lf 936839988602601510) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1106053) (lf 3244351) (lf 6051198665889813790732) (lf 1106053)) (node (lf 1433647) (lf 1080963975187660854) (lf 107764488110136) (lf 1433647)) (node (lf 62127843418129) (lf 1080963973643681836) (lf 62127843418129) (lf 62127843418129)) (node (lf 811083) (lf 1144034160575987790) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3228009) (lf 107761669537806) (lf 10805715085)) (node (lf 30239992635415) (lf 123154228576340) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1080959575597416494) (lf 122609976533143) (lf 122609976533143)) (node (lf 132506789224625) (lf 9372026979807314968678) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14564139161) (lf 12214919222) (lf 7674638250666331865110) (lf 14564139161)) (node (lf 12819308705) (lf 14362001452) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701911) (lf 918834384642457654) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783927) (lf 1022413882771505178) (lf 17114783927) (lf 17114783927))) (node (node (lf 92370051022980) (lf 95661001654277) (lf 7674593222366639472676) (lf 92370051022980)) (node (lf 14564335817) (lf 126457528238156) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 125351037141050) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326221) (lf 16845766704) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 12751495230) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1080959577141149742) (lf 990888686185218086) (lf 8486285992611741450374)) (node (lf 100344827885064449117683724) (lf 17046683732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755045) (lf 1026932871938031692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5033271307) (lf 3490127) (lf 990896381021896716) (lf 5033271307)) (node (lf 131403384938639) (lf 136348368306234) (lf 122058542137406) (lf 131403384938639)) (node (lf 6107603027) (lf 119852807913516) (lf 6107603027) (lf 6107603027)) (node (lf 7584194661) (lf 1035953265466703956) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 3408249) (lf 6789122476433113088020) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 1035945571099918422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 5637619764) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007267) (lf 1130491476929937422) (lf 2007267) (lf 2007267))) (node (node (lf 10805747853) (lf 15033475168) (lf 6493974574551758274586) (lf 10805747853)) (node (lf 55531042086981) (lf 136351119769646) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 981884780365381686) (lf 53332690018337) (lf 53332690018337)) (node (lf 1121531563521933496) (lf 972865487086747680) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 303109) (lf 3260711) (lf 124809335406672) (lf 303109)) (node (lf 11879653543) (lf 117653515960327) (lf 14765309990) (lf 11879653543)) (node (lf 8707854109071898132676) (lf 131956428636256) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205353373736) (lf 8412724216084984234060) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3227993) (lf 8559955861018387841038) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 1080976069681348684) (lf 114362497499206) (lf 11216124826914660876304)) (node (lf 12544308436063486623812) (lf 1080990361923141676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523751535) (lf 9371954913417183887446) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517546404981246148614) (lf 3441023) (lf 101165002326036) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 1026943869269082208) (lf 12416639129) (lf 12416639129)) (node (lf 9150593986187843141784) (lf 117653516222516) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131109) (lf 1022413882368851988) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297089471455625232) (lf 16643981319) (lf 6789149504627947126816) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 112162400469046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 8486511180285328752694) (lf 123709890896033) (lf 123709890896033)) (node (lf 1720444884563509310) (lf 1022431475628900388) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 204807) (lf 3408183) (lf 1859804) (lf 204807)) (node (lf 3959775267) (lf 100064618463286) (lf 8560226095687728234544) (lf 3959775267)) (node (lf 100949364644900102929432590) (lf 95663149137964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579048063144) (lf 126450682986574) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288473615) (lf 3490145) (lf 7674638246268285353998) (lf 3288473615)) (node (lf 31339638579221) (lf 126452897726542) (lf 14899970142) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 8412634127599762243630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 9372063002007264231514) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 1105964) (lf 7674539171474529533974) (lf 5972893717)) (node (lf 69823216705583) (lf 1144040757645852679) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224362949183415074970) (lf 1080987063388209204) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800679) (lf 1022418280549646358) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013887651) (lf 9060384812) (lf 7674737335355692335136) (lf 12013887651)) (node (lf 5973286981) (lf 15033172026) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1117004865827602490) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 1130525563401519142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 3195205) (lf 7674521151578461880332) (lf 1646727)) (node (lf 26941189316623) (lf 1144014369366392839) (lf 114361557975096) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 119852807700524) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958125) (lf 1035953265466703950) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3457387) (lf 114358739402766) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 125353386082388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 8412697177994545545262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919390896) (lf 1022407284762116108) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50031738707979) (lf 13690830853) (lf 990893083158052886) (lf 50031738707979)) (node (lf 1450145) (lf 15435874348) (lf 1450145) (lf 1450145)) (node (lf 69825364451407) (lf 1144014369366425654) (lf 69825364451407) (lf 69825364451407)) (node (lf 2039929) (lf 124809334964250) (lf 2039929) (lf 2039929))) (node (node (lf 125355601207428) (lf 819750798753185838) (lf 101166076067876) (lf 125355601207428)) (node (lf 5302231115) (lf 688206) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1008923970718318650) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1022424879901212728) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 1022435875017654328) (lf 155655)) (node (lf 88859811084653856798556166) (lf 95663149137925) (lf 108862657576996) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 15435874382) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798886) (lf 1080983764853276730) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253521) (lf 3211591) (lf 6493974566855176880140) (lf 1253521)) (node (lf 91277957943849737030778894) (lf 9060335674) (lf 122058139484216) (lf 91277957943849737030778894)) (node (lf 132505178579089) (lf 112155823800364) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958115) (lf 1080981565829988436) (lf 1958115) (lf 1958115))) (node (node (lf 1812111379) (lf 3441009) (lf 122055320911886) (lf 1812111379)) (node (lf 105015777091751) (lf 136348368306260) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 8855446057362144362542) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 1022431474018287628) (lf 958547) (lf 958547))) (node (node (lf 119857170497674) (lf 638983) (lf 104463671476246) (lf 119857170497674)) (node (lf 13356277955) (lf 100067235512366) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 9150503894947532996662) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872496543863466033208) (lf 1022408385615937568) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597575) (lf 3277089) (lf 15235317828) (lf 1597575)) (node (lf 2751782949) (lf 1144009971924451374) (lf 8560118003799113007142) (lf 2751782949)) (node (lf 114912724082829) (lf 131955757547606) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755017) (lf 1026932871938080844) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3342673) (lf 8560172032700990390284) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 112159112151116) (lf 8560181070686570725444) (lf 8781505959783715651726)) (node (lf 14698602707) (lf 1008923970718318636) (lf 14698602707) (lf 14698602707)) (node (lf 7315693645) (lf 1117019159478976596) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801122323) (lf 3219847) (lf 7231862348601457147924) (lf 46732801122323)) (node (lf 66524279136309) (lf 1144031962157006934) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509769) (lf 112155421147188) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023635) (lf 1130512367651176462) (lf 2023635) (lf 2023635))) (node (node (lf 1220749) (lf 15301927012) (lf 107762474844186) (lf 1220749)) (node (lf 125907840344261) (lf 639028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457250336) (lf 1144014369366638646) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2089211) (lf 1044959918857977888) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1613957) (lf 3522861) (lf 16846028880) (lf 1613957)) (node (lf 15637749925) (lf 126452763508788) (lf 8560118009296671146032) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 136354743648356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789404841) (lf 9371972922318135263308) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863553039) (lf 3391835) (lf 84671925010446) (lf 43433863553039)) (node (lf 132503030849681) (lf 5637783557) (lf 122059079008326) (lf 132503030849681)) (node (lf 1761367) (lf 7527091332868290822190) (lf 1761367) (lf 1761367)) (node (lf 7449927727) (lf 9371981935014948159574) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 9060122629) (lf 7674728321559367811092) (lf 963853893275631750)) (node (lf 16711622809) (lf 1035953267547095140) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224209946) (lf 136347495596084) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 958517) (lf 1022435872601735188) (lf 958517) (lf 958517))) (node (node (lf 1843361) (lf 17046757502) (lf 96767761055776) (lf 1843361)) (node (lf 963880284776317062) (lf 123157516910646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714698912) (lf 9371972910223507357750) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443678942) (lf 15235055652) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598021) (lf 3309881) (lf 15571116136) (lf 598021)) (node (lf 26941055131685) (lf 981884783251111990) (lf 14765391920) (lf 26941055131685)) (node (lf 62127843434569) (lf 112155286732844) (lf 62127843434569) (lf 62127843434569)) (node (lf 909421) (lf 1026938369496236110) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3457381) (lf 8191210130727875624974) (lf 3288604689)) (node (lf 1499191) (lf 139646433083397) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1008901980485697582) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510795824) (lf 9371981940512506298464) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 425989) (lf 990879889018322966) (lf 10805780631)) (node (lf 17114325167) (lf 11677319212) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1144039658134208564) (lf 15101305037) (lf 15101305037)) (node (lf 7986667575) (lf 124809334931478) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528357437477) (lf 126452763508780) (lf 8191291205416773091360) (lf 55528357437477)) (node (lf 13490512069) (lf 17046683706) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 125351037091898) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 1130512369932877872) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 1044959920468590648) (lf 548875)) (node (lf 100617059377319) (lf 981880385204600878) (lf 118758262374436) (lf 100617059377319)) (node (lf 981896882577490058) (lf 14362001492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 135805189808295) (lf 1035951066443415610) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646745) (lf 3342663) (lf 990882087370522636) (lf 1646745)) (node (lf 105015240155303) (lf 117656670355514) (lf 108864402407486) (lf 105015240155303)) (node (lf 1008921229187940496) (lf 1144026463994478636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859787) (lf 1080983764853276756) (lf 1859787) (lf 1859787))) (node (node (lf 5570224147) (lf 3391859) (lf 7674521155976508391444) (lf 5570224147)) (node (lf 105015642841239) (lf 139647037456468) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 9372026949020989390894) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 1022439170599796748) (lf 974899) (lf 974899))) (node (node (lf 14832378011) (lf 1106004) (lf 990906277297782806) (lf 14832378011)) (node (lf 14161600707) (lf 11677630510) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373654) (lf 981884780365332534) (lf 123160269373654) (lf 123160269373654)) (node (lf 136905775456441) (lf 1022418281220735008) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3522851) (lf 124809335324742) (lf 1335443)) (node (lf 3288670245) (lf 112159112134708) (lf 104464745218086) (lf 3288670245)) (node (lf 114912724033677) (lf 125358956118106) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500738633) (lf 8043744298613848326220) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3490133) (lf 114358605185036) (lf 13624270987)) (node (lf 62125695688749) (lf 963882479503720524) (lf 8560226106682844512324) (lf 62125695688749)) (node (lf 14698569875) (lf 1080983764853276716) (lf 14698569875) (lf 14698569875)) (node (lf 7315497005) (lf 1144050653250650196) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 7305658332095684329492) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 1026940570868416602) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043033) (lf 1144026463994478644) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056371) (lf 1130525561790906382) (lf 2056371) (lf 2056371))) (node (node (lf 990879889287708812) (lf 15436144742) (lf 118757591285786) (lf 990879889287708812)) (node (lf 1026932878448541828) (lf 15033172020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025212113) (lf 9371909859828724056118) (lf 123710025212113) (lf 123710025212113)) (node (lf 3113076) (lf 1022408385884373028) (lf 3113076) (lf 3113076)))) (node (node (node (lf 319495) (lf 3211569) (lf 1044959922616074328) (lf 319495)) (node (lf 8560118009301034123428) (lf 139646903238708) (lf 7969876242132420296752) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 139653412798566) (lf 52232238784527) (lf 52232238784527)) (node (lf 132506789388489) (lf 9150666036628746534988) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783705509597364358) (lf 3162463) (lf 87970459942926) (lf 783705509597364358)) (node (lf 1466419) (lf 119855693643854) (lf 118761215164496) (lf 1466419)) (node (lf 65426915254343) (lf 95662746583086) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194343) (lf 8855446081551400173658) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 8926167047) (lf 990906277163565076) (lf 1253401)) (node (lf 1414164371814629402) (lf 1117018059967332359) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350171) (lf 1008926169741606964) (lf 122610379350171) (lf 122610379350171)) (node (lf 16712114405) (lf 15234924564) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 100064484048940) (lf 8191210140623480274976) (lf 2617548835)) (node (lf 1035945575395639430) (lf 136351656640566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 827491) (lf 9372026953419035902006) (lf 827491) (lf 827491)) (node (lf 9408965512754617893054) (lf 1022424878693253158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335897) (lf 3473723) (lf 990869992742436876) (lf 335897)) (node (lf 90673421184014633310388236) (lf 1035927978779656246) (lf 990896383974686776) (lf 90673421184014633310388236)) (node (lf 53331750395977) (lf 139646432870444) (lf 53331750395977) (lf 53331750395977)) (node (lf 909411) (lf 1026940568519524430) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3424615) (lf 7674728318260832927758) (lf 10805715087)) (node (lf 34638441930775) (lf 117656804573268) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1008901980485746734) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507191877809) (lf 9371981942711529554020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877013) (lf 12214255621) (lf 990883187553255446) (lf 14563877013)) (node (lf 1564849) (lf 13690830892) (lf 1564849) (lf 1564849)) (node (lf 53332690034767) (lf 1117024657037197364) (lf 53332690034767) (lf 53332690034767)) (node (lf 16712130743) (lf 16845553686) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414891845003001860) (lf 139646903238700) (lf 14765260832) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 119860458373196) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 117653516222522) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 1130525564072607792) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 936853182742134846) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1035923580733145134) (lf 127554355527716) (lf 127005875298467)) (node (lf 44535388872717) (lf 15435874388) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 1144039658134208570) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1006739467) (lf 3408207) (lf 96766418878476) (lf 1006739467)) (node (lf 105015105904807) (lf 126452763508794) (lf 118760007204926) (lf 105015105904807)) (node (lf 8855446076609772716176) (lf 131948912164908) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1663147) (lf 1035951066443415636) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3539315) (lf 7674539170375017906196) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1026938369496236039) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 1008906378532012084) (lf 53332287332377) (lf 53332287332377)) (node (lf 13651122103079349665842) (lf 1022398488803180558) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1269901) (lf 14630469637) (lf 14765178902) (lf 1269901)) (node (lf 55531042021443) (lf 125356003328046) (lf 55531042021443) (lf 55531042021443)) (node (lf 139652943790294) (lf 1080963973643878454) (lf 139652943790294) (lf 139652943790294)) (node (lf 136905641107641) (lf 1022425977802244128) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1089541) (lf 3162407) (lf 15235334214) (lf 1089541)) (node (lf 7046832169) (lf 8926167092) (lf 990906278371524646) (lf 7046832169)) (node (lf 130306960629957) (lf 139652607492186) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 8486484170782192386124) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3490135) (lf 122055186694156) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1026932874152804428) (lf 127556503011396) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1144037459110920236) (lf 46734814781461) (lf 46734814781461)) (node (lf 131957302001868) (lf 9371927891819419615318) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 47832446984211) (lf 3359103) (lf 96766955749396) (lf 47832446984211)) (node (lf 11511308765289750265880) (lf 1117012563281772634) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1008925627905540248) (lf 123151745400884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9224480056518695862450) (lf 1022405086275698708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 158336117121048) (lf 16107233392) (lf 7674584212968361459744) (lf 158336117121048)) (node (lf 56630151028807) (lf 16643981364) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025113761) (lf 9150566945342316298294) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 1022424878559035428) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3424565) (lf 124809469722718) (lf 1368199)) (node (lf 3959791659) (lf 918834388467810358) (lf 8560181059691454447664) (lf 3959791659)) (node (lf 100949364644900102929465414) (lf 819750793317302316) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 119852807913550) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1187857) (lf 3375457) (lf 7674593210272011567118) (lf 1187857)) (node (lf 12282388643) (lf 125353251864654) (lf 127557308317776) (lf 12282388643)) (node (lf 52232641372183) (lf 918829987132964910) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040911023) (lf 9371972930014716657754) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 136348368306183) (lf 14765162516) (lf 5972893719)) (node (lf 1564735) (lf 1080990363332509798) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1117012562409111604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147495) (lf 1022408384944848918) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013838499) (lf 8926117932) (lf 990899680899006496) (lf 12013838499)) (node (lf 5973286983) (lf 688186) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 981896874993221690) (lf 1876195) (lf 1876195)) (node (lf 3260675) (lf 1022431475763118118) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3277119) (lf 7231790286609372577804) (lf 1187975)) (node (lf 26941189349415) (lf 1116992772072472630) (lf 7674737348549831868472) (lf 26941189349415)) (node (lf 62128917192777) (lf 1116992771199516716) (lf 62128917192777) (lf 62128917192777)) (node (lf 811051) (lf 1026943867054456910) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3309929) (lf 108861181181966) (lf 11879456909)) (node (lf 34638307581975) (lf 123154362794068) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 1144009971320127534) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085498367919587536) (lf 9372063008604333998182) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969822190145161576596) (lf 1089594) (lf 990888685111476246) (lf 7969822190145161576596)) (node (lf 12819243169) (lf 14630469676) (lf 12819243169) (lf 12819243169)) (node (lf 69825498701903) (lf 981884780365168694) (lf 69825498701903) (lf 69825498701903)) (node (lf 16577781975) (lf 1022425977399590938) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026913085091496068) (lf 95666437521454) (lf 91270471270436) (lf 1026913085091496068)) (node (lf 15638077641) (lf 131955086458956) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 131948912214074) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162383) (lf 1022421581366280248) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 15235268670) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1116988374025961518) (lf 8560081975002093977638) (lf 8486322021408760414342)) (node (lf 12249124497688531386380) (lf 119861129461846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 57731273498697) (lf 1080976068271784012) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812062219) (lf 3178833) (lf 8191210129628363997196) (lf 1812062219)) (node (lf 131404458745999) (lf 139646432919557) (lf 127556100358206) (lf 131404458745999)) (node (lf 5704933443) (lf 123151745450028) (lf 5704933443) (lf 5704933443)) (node (lf 925805) (lf 1080989262411497556) (lf 925805) (lf 925805))) (node (node (lf 12013756563) (lf 3424633) (lf 7674566191972782178324) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1117010364258517078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 119852807700532) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007251) (lf 1022407284896333838) (lf 2007251) (lf 2007251))) (node (node (lf 1319061) (lf 15033171975) (lf 7674566195271317061658) (lf 1319061)) (node (lf 97926090784102505085681668) (lf 139649654702126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 1008906378532257846) (lf 53332689952801) (lf 53332689952801)) (node (lf 1121531563521802424) (lf 1022435873407041568) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 565253) (lf 3309863) (lf 1022439175163199568) (lf 565253)) (node (lf 12416524455) (lf 119855693643828) (lf 122056931524646) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 136354475212896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404901) (lf 8855446073854818779212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887797121270329483268) (lf 3277145) (lf 81373390077966) (lf 9887797121270329483268)) (node (lf 11879702697) (lf 1117004866700378188) (lf 8560262136579375169606) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 1144046255204073516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7584211023) (lf 8486529212276024311894) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777044238889312262) (lf 3473791) (lf 990896381558767636) (lf 10256777044238889312262)) (node (lf 16711622839) (lf 1026943869403299936) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454455960) (lf 123151745450036) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121131093) (lf 1130507970007253012) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319065) (lf 16644104312) (lf 990883188224344096) (lf 1319065)) (node (lf 98531217821732469624815622) (lf 12214452278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 8855446061760190873654) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884026638398) (lf 1022435873675477028) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 335879) (lf 3424567) (lf 2056412) (lf 335879)) (node (lf 3959775243) (lf 100061195714565) (lf 114361021104176) (lf 3959775243)) (node (lf 100949364644899552838074382) (lf 981880382318559276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 131948912214094) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957263) (lf 3514795) (lf 8560081961807954444302) (lf 5435957263)) (node (lf 31339638464533) (lf 131950321729614) (lf 15571058792) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 9150503890549486485550) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722499121) (lf 8486529217773582450784) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825475609) (lf 11677319173) (lf 84672461881366) (lf 3825475609)) (node (lf 69823216672815) (lf 1144040758250029158) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956382669815962) (lf 1144037459110920244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800663) (lf 1022425977131155478) (lf 8523800663) (lf 8523800663))) (node (node (lf 8338730055520019054755) (lf 119855693643820) (lf 990900780410650656) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 15301640250) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1144026463994478650) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 1044959919260631078) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3227973) (lf 990874390789013516) (lf 1187973)) (node (lf 34637904994319) (lf 1144014369970962486) (lf 990910677626060856) (lf 34637904994319)) (node (lf 123709085556937) (lf 123151745237036) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941731) (lf 1144039658134208590) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3506539) (lf 990910674807488526) (lf 14027202705)) (node (lf 93696104703966975552176150) (lf 126452763508820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 8486484154289517969454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367650955440) (lf 1022408384273760268) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1270046982567772170) (lf 13691297868) (lf 8560117995003019984918) (lf 1270046982567772170)) (node (lf 12416589985) (lf 16107044908) (lf 12416589985) (lf 12416589985)) (node (lf 69825364418639) (lf 918834384776822838) (lf 69825364418639) (lf 69825364418639)) (node (lf 66528440295481) (lf 1044959918455324698) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 95666437570606) (lf 104464611000356) (lf 1368103)) (node (lf 6107537483) (lf 14362001486) (lf 6107537483) (lf 6107537483)) (node (lf 65427989127207) (lf 1117010363385823290) (lf 65427989127207) (lf 65427989127207)) (node (lf 3326223) (lf 1022425979412856888) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548871) (lf 3293461) (lf 124809335210040) (lf 548871)) (node (lf 88859811120682653817520134) (lf 95666437783598) (lf 990906278237306916) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 16107044942) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563297027211302) (lf 1117012562409111610) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384593) (lf 3227975) (lf 7674566187574735667212) (lf 1384593)) (node (lf 97318524510375) (lf 5637619717) (lf 127555697705016) (lf 97318524510375)) (node (lf 132506252353737) (lf 981896874993221676) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056431) (lf 1117010363385823316) (lf 2056431) (lf 2056431))) (node (node (lf 3422724115) (lf 3457393) (lf 127552879132686) (lf 3422724115)) (node (lf 101717107859607) (lf 136347495596039) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 9371954891426951331886) (lf 53332287348821) (lf 53332287348821)) (node (lf 958515) (lf 972854491970469900) (lf 958515) (lf 958515))) (node (node (lf 10805797013) (lf 1105998) (lf 7674737329858134196246) (lf 10805797013)) (node (lf 13624713411) (lf 11677417518) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 9371864823832450269238) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543862660726840) (lf 1130494776672829472) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1204363) (lf 3293473) (lf 16845930564) (lf 1204363)) (node (lf 3288670247) (lf 100064484048948) (lf 101166210285606) (lf 3288670247)) (node (lf 121509793849541) (lf 136353804124246) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642341) (lf 1080976068271833164) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3375445) (lf 990900779068473356) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 112155823800325) (lf 108864805060676) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 1035945568885194796) (lf 14430134467) (lf 14430134467)) (node (lf 7315693613) (lf 1144040757645852756) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 3375485) (lf 7305649324896429572116) (lf 46732801155093)) (node (lf 66524279136297) (lf 1008926172224684122) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930391) (lf 981896874993221684) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 936826794463068174) (lf 2023603) (lf 2023603))) (node (node (lf 14832279693) (lf 15435874309) (lf 7674737332057157451802) (lf 14832279693)) (node (lf 918844288368394372) (lf 688180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738332016672) (lf 8265105215404137693238) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2056411) (lf 10738229280) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1105927) (lf 3359023) (lf 120960775381080) (lf 1105927)) (node (lf 12416589993) (lf 131950321729588) (lf 101166881374256) (lf 12416589993)) (node (lf 44535523139655) (lf 139653278580836) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835915977) (lf 8855473095452583051340) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 6493974567954688507918) (lf 9961448974183116652550)) (node (lf 16174686377) (lf 9060384846) (lf 127556637229126) (lf 16174686377)) (node (lf 48934106587207) (lf 819750794927980590) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523735119) (lf 9150666042126304673878) (lf 8523735119) (lf 8523735119))) (node (node (lf 7896026202252887867526) (lf 100064618266629) (lf 990899680093700116) (lf 7896026202252887867526)) (node (lf 1116994424628641944) (lf 1035953267681312868) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1558295504352788506) (lf 139646433132596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 7852564565) (lf 124809334915092) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813465) (lf 95666437472300) (lf 990893083829141536) (lf 15100813465)) (node (lf 1035937878814244998) (lf 125356540198966) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1013431976446263456) (lf 8855473083357955145782) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678910) (lf 16845668388) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 204817) (lf 3359035) (lf 5903597691702104670220) (lf 204817)) (node (lf 26941055131661) (lf 981884783385329718) (lf 122057602613296) (lf 26941055131661)) (node (lf 62128917192783) (lf 5637570604) (lf 62128917192783) (lf 62128917192783)) (node (lf 893027) (lf 1080981565829988430) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3506533) (lf 8560145012202737745934) (lf 5436088337)) (node (lf 34638441930803) (lf 139646903238734) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804653084887) (lf 1035923578652573742) (lf 135804653084887) (lf 135804653084887)) (node (lf 13577312605488242360368) (lf 9372026976508780085344) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12416393367) (lf 1089588) (lf 87970996813846) (lf 12416393367)) (node (lf 140200551833775) (lf 426028) (lf 140200551833775) (lf 140200551833775)) (node (lf 123160135155916) (lf 1080990361923141684) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114800375) (lf 1130525562327777302) (lf 17114800375) (lf 17114800375))) (node (node (lf 55528894308389) (lf 131950321729580) (lf 114359947362336) (lf 55528894308389)) (node (lf 14027399367) (lf 13690847308) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132901) (lf 131948912164922) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 1022435874480783408) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 12348842040) (lf 286739)) (node (lf 127005875314855) (lf 1008901983103090734) (lf 1044956070835716132) (lf 127005875314855)) (node (lf 1679437) (lf 14630469716) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394310) (lf 1080987063388209210) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3375437) (lf 7231916387398939181068) (lf 1646761)) (node (lf 97318524477583) (lf 119855693643834) (lf 990906279982137406) (lf 97318524477583)) (node (lf 1080978823225868432) (lf 5637783596) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859755) (lf 1117012562409111636) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3424627) (lf 7969669061156398088212) (lf 10134659219)) (node (lf 100617327796375) (lf 981902375437156438) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 9372062977818008420398) (lf 53332287348761) (lf 53332287348761)) (node (lf 811091) (lf 1044959917515800588) (lf 811091) (lf 811091))) (node (node (lf 10403094669) (lf 14362001413) (lf 114359276273686) (lf 10403094669)) (node (lf 8338874188302428700867) (lf 117659421818926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465621479638) (lf 1008906378532208694) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905775325369) (lf 1130504672277626912) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597587) (lf 3195173) (lf 1022439174492110918) (lf 1597587)) (node (lf 3825541157) (lf 5234917381) (lf 7674737338654227218470) (lf 3825541157)) (node (lf 130306960662733) (lf 126458467762266) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642313) (lf 8486466156383682871372) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3408215) (lf 118756651761676) (lf 11476885643)) (node (lf 62125695688745) (lf 981896877879017548) (lf 118760409858116) (lf 62125695688745)) (node (lf 981902380672499858) (lf 1144034160575987756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175177957) (lf 8265123247394833252438) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645284720644) (lf 3473789) (lf 91269397528596) (lf 10182981059645284720644)) (node (lf 11511025036863824265240) (lf 1035947769988956250) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930377) (lf 5637783604) (lf 136904298930377) (lf 136904298930377)) (node (lf 1859795) (lf 15234875406) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 16107044869) (lf 14765211674) (lf 1318945)) (node (lf 1026932878649892996) (lf 15301640244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025212065) (lf 8265123229802647207990) (lf 123710025212065) (lf 123710025212065)) (node (lf 3113068) (lf 1022413883442593828) (lf 3113068) (lf 3113068)))) (node (node (node (lf 581639) (lf 3260721) (lf 14496325720) (lf 581639)) (node (lf 1400875) (lf 139646432870407) (lf 990899681972748336) (lf 1400875)) (node (lf 43435743043599) (lf 136355548954736) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789388457) (lf 9372026965513663807564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79174434898054) (lf 3244383) (lf 8560027918612425900046) (lf 79174434898054)) (node (lf 3691421747) (lf 119855827861582) (lf 999920077514719312) (lf 3691421747)) (node (lf 48934106488855) (lf 95663149236270) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114734831) (lf 9371954915616207143002) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 117656804573189) (lf 114359142055956) (lf 1677910037)) (node (lf 1414164371814563866) (lf 1144039658134208517) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733373595) (lf 1026940568519524404) (lf 121510733373595) (lf 121510733373595)) (node (lf 16645005540) (lf 16845537300) (lf 16645005540) (lf 16645005540))) (node (node (lf 87650737709102135901454371) (lf 3892674565) (lf 104464342564896) (lf 87650737709102135901454371)) (node (lf 1646665) (lf 139650191573046) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 9372062982216054931510) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 1022425978204897318) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598057) (lf 3506491) (lf 78074720927756) (lf 598057)) (node (lf 11068532859376786292748) (lf 1035927978913873974) (lf 104465953177656) (lf 11068532859376786292748)) (node (lf 62128917192781) (lf 100059450884140) (lf 62128917192781) (lf 62128917192781)) (node (lf 909387) (lf 1035947767908483150) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3457383) (lf 990899679691046926) (lf 11879456911)) (node (lf 65425170178103) (lf 119855693643860) (lf 65425170178103) (lf 65425170178103)) (node (lf 122609976631447) (lf 1026916379263664174) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507057856721) (lf 9372026978707803340900) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416458905) (lf 12214902838) (lf 91269531746326) (lf 12416458905)) (node (lf 1564833) (lf 639020) (lf 1564833) (lf 1564833)) (node (lf 69825498701915) (lf 1144046255204073524) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114783975) (lf 1022405086678351898) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274414894044026257412) (lf 139646432804871) (lf 122056528871456) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 123158993305676) (lf 14564270277) (lf 14564270277)) (node (lf 134705543946405) (lf 119852807913530) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 11811971120) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 138003474792510) (lf 1138821)) (node (lf 127005875364007) (lf 1035923580867362862) (lf 6789194543922755797030) (lf 127005875364007)) (node (lf 59928820162573) (lf 16107044948) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 1144046255204073530) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3440975) (lf 990893082486964236) (lf 1812045835)) (node (lf 105015105904783) (lf 131950321729594) (lf 1044956072580546622) (lf 105015105904783)) (node (lf 1728595) (lf 136347495546924) (lf 1728595) (lf 1728595)) (node (lf 9224444023323630321834) (lf 1080987063388209236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 3252619) (lf 84672327663636) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1026938371845161046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1080963973643681844) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023669) (lf 1130485979371716622) (lf 2023669) (lf 2023669))) (node (node (lf 14832328845) (lf 14630821978) (lf 122055857782806) (lf 14832328845)) (node (lf 46734412161093) (lf 126455514972206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 1116992771199713334) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 1130512368859136032) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 106501) (lf 3211559) (lf 16845946950) (lf 106501)) (node (lf 7046897705) (lf 5637570567) (lf 114360350015526) (lf 7046897705)) (node (lf 121509793800333) (lf 125359358771296) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 8855419052257054507084) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 3178841) (lf 127552744914956) (lf 9887652990688889487364)) (node (lf 91882494582086001678942224) (lf 1026932874287022156) (lf 7969930297422576746566) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 1080989262411497516) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 8412724221582542372950) (lf 1957999) (lf 1957999))) (node (node (lf 10256632912558071889926) (lf 3383707) (lf 7674674278363839266836) (lf 10256632912558071889926)) (node (lf 11511308765289616048152) (lf 1144034161046044762) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 131948912164916) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007157) (lf 1130491477332590612) (lf 2007157) (lf 2007157))) (node (node (lf 158336117121040) (lf 16643981317) (lf 990882088712699936) (lf 158336117121040)) (node (lf 56630687948871) (lf 17046683700) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961617) (lf 9371927874227233570870) (lf 123709890961617) (lf 123709890961617)) (node (lf 1720444884563640414) (lf 1022425978070679588) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1630343) (lf 3473717) (lf 127558113624163) (lf 1630343)) (node (lf 3154468899) (lf 100060793061381) (lf 108863462883376) (lf 3154468899)) (node (lf 100949364581849158054887438) (lf 95661404307500) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905372803241) (lf 123151745450062) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973581) (lf 3408225) (lf 8560036925811680657422) (lf 1140973581)) (node (lf 12282388627) (lf 125353386082382) (lf 14765719640) (lf 12282388627)) (node (lf 65427317907479) (lf 8043699246124900122670) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114718383) (lf 9371981937213971415130) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 139647037456389) (lf 122055723565076) (lf 2214797333)) (node (lf 34638576148527) (lf 1117019160351539302) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 1144034160575987764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147479) (lf 1130494776001740822) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476983971) (lf 9060335660) (lf 8560172043696106668064) (lf 11476983971)) (node (lf 7047028807) (lf 14362001466) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1008918473160097850) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 1022435873809694758) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3350935) (lf 990873291277369356) (lf 1253511)) (node (lf 26941189349391) (lf 1144014369366392837) (lf 108863999754296) (lf 26941189349391)) (node (lf 62128917192721) (lf 1144014369366392876) (lf 62128917192721) (lf 62128917192721)) (node (lf 614443) (lf 1080987063388209230) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3359083) (lf 990906276760911886) (lf 14026940557)) (node (lf 65425170161703) (lf 125353251864660) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 8043744282121173909550) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587504) (lf 1022395190134030348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 475143) (lf 96767089967126) (lf 1269787)) (node (lf 1515697) (lf 15033172012) (lf 1515697) (lf 1515697)) (node (lf 52232909938767) (lf 1080963973643714614) (lf 52232909938767) (lf 52232909938767)) (node (lf 16577781943) (lf 1022431474957811738) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026913085091496068) (lf 819750793317302277) (lf 96768029491236) (lf 1026913085091496068)) (node (lf 15638143177) (lf 136353133035596) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 136347495596090) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 1130507972423172152) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 16845881406) (lf 1138823)) (node (lf 8486322024707362447494) (lf 1144009971319816197) (lf 96768163708966) (lf 8486322024707362447494)) (node (lf 12249124496039062568972) (lf 123159664394326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642343) (lf 1117004865827618892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3211601) (lf 104463000387596) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 139646903238714) (lf 7674737355146901635140) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 126450682986540) (lf 5704933395) (lf 5704933395)) (node (lf 7584194637) (lf 1117018059967332436) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 3449251) (lf 7969714097152671875092) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1117010364392734806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103972048106303450790821912) (lf 123151745237044) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007219) (lf 1130494775464869902) (lf 2007219) (lf 2007219))) (node (node (lf 1319053) (lf 15033491552) (lf 87971265249306) (lf 1319053)) (node (lf 97926681079912863791333380) (lf 12214255668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1026920777310175286) (lf 53332287299617) (lf 53332287299617)) (node (lf 9187586568371679461560) (lf 120957017284640) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1155205) (lf 3375405) (lf 1044959922079203408) (lf 1155205)) (node (lf 15637749927) (lf 119855827861556) (lf 127554489745446) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 139653010145376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835916005) (lf 8486529206778466173004) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758472331) (lf 3293529) (lf 7305586271203111387150) (lf 13758472331)) (node (lf 132503030849705) (lf 1144026463994478597) (lf 118760544075846) (lf 132503030849705)) (node (lf 102762974708232082422267924) (lf 95662746533934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584210991) (lf 9371972927815693402198) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 3506559) (lf 8191210134026410508308) (lf 118209782161559)) (node (lf 136901614297257) (lf 1035951068658057312) (lf 136901614297257) (lf 136901614297257)) (node (lf 1794139) (lf 125351037141044) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 1022425976996937748) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813465) (lf 17046683653) (lf 91270202834976) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 12214501430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714764496) (lf 9371954895824997842998) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884494345342271550) (lf 124809335046180) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 598023) (lf 3473719) (lf 15235530846) (lf 598023)) (node (lf 11745452195) (lf 100064484294710) (lf 990910677089189936) (lf 11745452195)) (node (lf 1712209) (lf 1035923578652311596) (lf 1712209) (lf 1712209)) (node (lf 9150634525732254580904) (lf 136347495596110) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731789) (lf 3375461) (lf 96766553096206) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 131950455947342) (lf 127558247841886) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 9371864819434403758126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129454063665) (lf 8855464099248444571744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 11678031918) (lf 6125039690877872898070) (lf 5972959257)) (node (lf 1432213954964668462) (lf 1144046255204073477) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123709890977997) (lf 1035953265466703924) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523800631) (lf 1130512368188047382) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 119855827861548) (lf 8560181050895361425440) (lf 1351717)) (node (lf 5973352521) (lf 15435874362) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 5637783610) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 15235072038) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3260741) (lf 82472767504396) (lf 1253509)) (node (lf 34637770743823) (lf 112159112134714) (lf 118759604551736) (lf 34637770743823)) (node (lf 132505178579145) (lf 131948912001068) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056429) (lf 1117019159478976590) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 118756785979406) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 126452897726548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 9150566940944269787182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085497268139327664) (lf 1022413881831981068) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1270064574753816586) (lf 13691314252) (lf 101165136543766) (lf 1270064574753816586)) (node (lf 104465954111648) (lf 16643981356) (lf 104465954111648) (lf 104465954111648)) (node (lf 12913153249393756520526) (lf 918834385179476022) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 66527500640313) (lf 15234973722) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540153895) (lf 918829990421299246) (lf 7674728330355460833316) (lf 56628540153895)) (node (lf 6107553867) (lf 14630469710) (lf 6107553867) (lf 6107553867)) (node (lf 57731273252903) (lf 1144031961552699450) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178773) (lf 1130512370469748792) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p36103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x203409c4a939d962a4a758cb530e321c846cf879b0c8219543ce940300ee14c429681691eda1e9c3d2858b0796418481b8e6509aa3ac25a9c7210e32367c3ce94030f4e1e9476a8b530a6214b47708ebf0ad6405a5a9c7a528061c643908d9f0f36195c32a94050f4e2d4c5a8879d0d0e3adc9fc86fb2817121480cc56720b9405e2c590609d6f1e945a98b510d0e14c4a0293f909121bea595cb2d16560242732c5790af6399259dc8a70979284e396872106da0b0c50985310a5a05a47058edd1a063adc18c8e930eb60d6c24c8db90e862c4e169932a94270b245098a9396762cf40484a138f4e40645498a1306b6149c80b8579162e2c4c9fc5019965a2cac9fc4a138586284c50893f895272a4c54893f8a02f40642d59016a8134c1442d4d9fa8121e5c32a940306d60ddc19e901f1b3e4172765c7a70f4a12142448e751dc238ec9d38eca9b3f1a1c37d81a920a63d3ca0587a51be63a841ac8d9ea81712dc813804508560eba3f2c7e5025623fc40254098d0e501e1bb86f6a80b2d445a98090a8071c8434387190c961bdca00c3770f354ffe0788090a7fb05cc04853fb85860dfa9fcc2c9058e02421a7c255069d1ea697687430cd21ea29fbc4a5071a0f129fac18b0332472a9f9c7a50ede1b4c3e348b1923e22c244dc8dd11354fc60b9824727df03f4048487190f221c242fc85f11df242447753858cf24e14436538386b24e0a49ac93510ce4fb63dc93eb8e1a0d2a9f4c8d70b454f9e98f8926a7cb1b8c15582a0a7c724ac46b538b8b9e4e2a9f0c75b0d821eda9efc68d0e5e156a9eec3b70c054f6e07780cea7b30fc404853d788be185c37a53d5903e205e4918816a7a720949b8d37100e1218648b886090cb234c43253d18d621bd29e7c6bb0f6d4f3636886fa91f723ec33c53cb8d9e1f129e4c7710f8935163a18d448faf1f5c49453c788c61b929c9c3fd0d524e4a9d0d3a10d2d4f1649b88c2a787235c2d253c18d8e1ef246dc6cf0f951f6e3ed88daa77f045c0a553bd8d761d7c3db53bb8a0e136a29bc6ab27621eda299c533011a14da280c6a9276d13ee280872509f54ee6364875f06ba1ee29dbc7a910924ed63ad86c10f71181e2e78606a7671aa43d9c7430f654ec642487aea75f0d9c3e353ad847e08e42f948f78bae176c10d47dd8fba23dc33c47b18f624eae33c8927126e23da9d4c23f0ded232e3ed88caa74f1aa49d2c57b27461ea449387dd118624d498853a38af60ffc36387010e0a1edc2488542918b24ac46253a1880e100c0194491892223129cfd38f12754e762ec85db00654e6e3ae857d0f6d4e664978891921222429cbc6e3272b24a44958902a71b4ba448048478d424e343718847126e24029c9c9390fae231449a87dd124e1ea43828542a7231aec3dc4869855a1b92424d37b12691f662e7886910da1f5c3ec884911d623ec1428607089e19e29c7c91f11d94e3612882ad050523e647c8678a7170edc303538991de242445953878cf223249c2c90911f54e0e169834a8cef19ac33b86e504ee11621a9c25905a60d4a9c0c49909b14dfe22f86e0a6fb230c9bdc937124d212e484884aa6f3086436a821ca6ef043c098537580aa086436a9344a6e70cd4038886326e323fc3f2536f85ae1cd408d8318a6db0e141e341f5808608e40fa536b82ae041409481b526d320049b3c92510414d962528556a6c7037c0d85361822a044c39a535f82861de40a252e58eee4b929aec3e7091d4d6e27084e70e694d66020816b01214d3e30483eb269d4d5e2eb860b0d2d07d60e881f4a3a7015c9ab51d1a3a20f4c1e891d2a3a3476c1ec91d0a3bf1acc358865ca3af4d648ef83d123ad4d661eb83dd23a14d5e1c583c4a5c74b8c1e583e507ce10ea9a7c055269d4d5602a823d01214d4e2028696a6a302240438075269f087401883c8a69b0f9c249534b80ae0fac0485349a3e21b7c8f353478bae1e943b78734905f2494417534180aa4d029a2c23900aa074410e5343851a4cfa9a0c21d0036024299fc0550476087a99ec00d0006000403883b90fbe220e4918882a6771e943b39332a67311f404853378fba4cd649387b0a6671b5c1b287c6a6630d0c1a28090a65f0fd4048532d8e861d7424c932ba6521ec449387dd10ce242c1a586750e294ca6333866b0e2a0d2c993c90f123e21aa992c0850a694c8e44986790fb623f2990c4990a0e136298fc93710cd082e16a833904160c5a98ed3070f714c3698685a089231f5c49c448b8916022424852e7a5ce157297fc5cd0e921a9c97f44c38b9a1a941cd84c305ba179298dc5070b414c662ea85f0a62f203c48b87f8a62b1de439a53138f4e10142ad53118d8e0ffc3db870b0a854c3e1f78798a61b4ba446a530b8e8a4c0e35587aaa5f74c0c3ee892725f621a43eb893926131eec3de87010cca1eaa97dc34d0e0e4bea983c939260b24ac434530390ce24d41a6870d0f754c06168834aa5ff07a42f252fd88c2168297dc34f0cd61eaa97cc3f10cc14bde46188c50fba1f5c493893925eb1ea433287b6913b1fd4491889ca5e71b2412887b90cf224e447cc92b11f14bc639c92ef8d521eaa976c49b0a854bae1c283e50e9a0eaa974c93712694b9e25584ad00654b962eb86d5042e1852971c38b07994b863b987cc8cb715c41fd83b708a9196632c808f0cb5) (ReplayFast.packedGroup 6 0x1e8aa21c7930f2205d2a20ca670b9150fe1f483ef071d299e2978a66a87b05a40b3879c9cf314b427d433f867e0242039c95900e63f1c30b80451426268c35585cd0e82259c0f48e78a8770d6c1ab8a78a64f27344e3835713a11f662e786c50ec65102039c693008a284c03994310fb227d45208a2b149a1a8c3a0825927c51f663498073286201145098745264e1aac3ec8a1115222d4412893e386b651123ecc69300e64c9c4af869328624f8c3ec8974a7c7010c0f491fca64f4c9c4e34929a7c624a2993d431287627443ecc35b138101ce0228a1300e6006c0408355287e0b9410c9433264e27d45208a2b148a1a8c12c82d3069608043b186c50fb228c2993c0730102006ca1f82e5043250cc1aa8045142650f4355932714222a445a28251260208043b186c50fb22b52993d43f287a0b3c1aa9327288627f2993d43f287a006c355874500e60204172821906aa4c9c99b9300a64f07a4a198043264e2a52a20c2010c0950fe1aa8045142650fc355944113ea29045138a2b04a21d041b18a4d288b1b2449a537382b24dcaa20c355008a284ca208a111522219e9808867126e249c985544186aa51044fe82d1288709541a58867126e4cd2a20c1e9002e01f403980cd00360204a20821b06da508aa20c04321a20db48fa827b23ed50fe4e5943d86aa50ee3a280451426271c4e889e326021a8c99b54398e3a138c3ce54378b9a237c42985e305be185c190879aa66b1d043519334a86b1d0435187aaa867175ca1254318ece402a42ec91f10ba0beaa17c2df04d650b642b88439212210a8fdc1e923f550ae01f804509021112a14c3ff25d9509e1db9232a603096498054258c821da47ff54238c824dee36686f6926b1eac9bd89349133242444c54218af21eda99bd33710cd3d5e25b8f56a81709641ab834aa803068c221538985be2396472890910ad4c9e10091f4a0a7238c48f8840a08b1a2c37d5037909621b280cd3270e293f761128fdc9e3f3c7c038500b8d9e1f1a7ffc6cd0c21230e461893711aa16827f6c76b0a4e1e627e3c6d105861bda758c33d0eda1e6a509c5d5142523b6476891f112d284e3a6864b0be11ec69d289d48d271a4c7588a130f4a1ec43798fed1f8e27b27f6c6a30f4e3f1c4ea93a513b93f1e01f80431f8d3f9648488e49f8f3fcc7e382691e251ec6349803f008a3ac43208617142617343d387a50d221a1c37d843f0d461d041618fe50f612bbe2b785368f632a244ec8aa916162bf457782550d820ff43d84fe58e821e9c3d28fe115822ae453f8aaf13fe1d6c24d835b26560b445164fe18e821a8c7edc5cd0736367c2f04fd1904a06e27b3c6c10c051f8e48b87e300e120a645281b310ee20a273cc5e31b3f1eac4fdc8e3123e24b2390c16701211a4e5098eb10d2627ec34386fb1b3e1e9c3d287210e320b249fc93310f3a14b42988e78851b0a3410d4f5f837250042904eaf916e202e491880a94cf14c404849fb8d46014402b89fb0f2e299c7af8eae921b24ac48687149ebf411481b844b1e613abe395805300ae1c8427f8acb20a6133c81b4a6780a63db24fdc05500a61e9c3d2872d0e420c6c4fd8f6d14ce0bc48094a6780aa3f824fdca6714b64e9453e46939d62367c75787210e3227ec3ce86f30d264cc23f2c7e500e13d660d98a0ba712203a349d0531fe61cac39086930d0e014c028805500ae3db47988fe1054640dc27f827b099e282a7abc52302563cb645c8801924a2002757c489090a3aba291c3db0a453c9603880b71e3f3adc3f04f17904606ea757c7a7203127ee3d389fb0912502a4fdc7970de6195c34986871d5e14c42d88527282e4d2c029805100aa0a8c78f89fb1eb23d9c78b8f5f04f6114450149fb80a227ec7928f571e5927ee78f80530e421cb402a831b0d0e1a4c02882a31fa23d5c80589fb1fd93d5e26a8f569fa3014c390872d00aa0c6c343869300a20a8c7f289fb1ffd3d5e3d387a515962c942bd8b109e3f015402880531e3e3d5c7e88fdb09aa11445654eaf9d5e1a1c028869300aa0a8c02987210e5a0c6c8098ff31eda3cc47f089fb85e209ec4fd541f820604e2757c7a70f4a02442968e798b1641843d28eaf1cd339e42b5856d0ade39a273cd41f1cf215dc75d541f8af215ec7314eaf8f4e1e94a0f8ecf1cd739ac2be8eaea83f1e9c3d28e61283b3ad42b88e729cc315cc2ba8e60a83709cc15c541982d2050a9b3c1b10fdb4d9c3f654178a6250562448090a82703ec1bf5411923e2172a07c749121f247c48787149177245c45d540d903e1fd649187f4a80706cca00c8bb2713245c411501791de21b2770c76109b24e243014ecb913e3ade49287ec81f305c407c80909d631a1c37b87190e4250026cfc7210d0e1c6432a86f516a70fcc3cc4a9382e61e6a509ca131f56068c82e4a138e321c846cf879b0f3a500c343901316a63ac454986fb1d6e284a75fc3b715ad284e39087190f3a1e6c32b86550c82284a75bd04501ce404c0ae87190e421e6c32a879d0b2e167482e90610f4e159c29a840f035606a40cc84c509d23c4c7a78f811eda00dc04b8105009602e409c8b2b8fda24944064a9382ba195432b87a70de63fcc072905d0b6e2a4c2b38535081e121421881a9033213145958f131e9e3e042b78037012e041483080b909d21fb47b689250096)) (q (ReplayFast.packedGroup 6 0x150c49c94e0a5eb235c46a87d725d24bd2a71d2e90a86538633787b6a9af185c1d8860ea75b18fc30786130cf61b549d694d70431537e42487aaa9bb1b5430754db83aa07caa6cc8ad1261535e0e885f2a9ab0e141e254d3a5de1184a35d46b12615346369876f07d20fdc30754cf8da61dbc30a860f047e198aa66c1c30b91191e29786470f31532e35193a4a9930d949f954c7a3ce478422590cca98b08fc10c54c383b20862a60c1c50b8d52fe1ce887700e152f628484d8a97724443c088dd123152e647186170f0152de8f591e1099e459a2f8c6510be152d60e285c8874b1acc1d29318a967232c41654b181520332a57c7d7123552b608b94ab82ce050aa54c1c92661529e125865ca94b092c33053e98f524fa2a51c7390a261ea448d8784a9430a94153825f0439527e250850925da527626c88b1118d526e42887e0a93302a40695497a3e247ac3bf91c885731f8442882b8a7bb1a949ee5495a8be248aa49c939118a248a770cee125bd52468c284cf2529523e11b8229120d1ea646287d70f51523640587d4a91702a49ed54898152033aa43c6d7290b1d9c3e2548385820af404854818dae4f22a3fc36528fb1b5c3e5547b8bc251e625d9477915a239aa3ac7712665196e230865aa8e71ce4a34c6a928d251c69be87aaa8df03c4068546d8a261682a35c7db0b4151a625083fd0a85519e2af8554a8cb09040fd546384921972a30c3ff0a85517e25d945d9152231aa2dc02f0285514646592eca873045c0a154378e7a144c3c042bb8fc2214415d44a989f613e42548142a83f160c2528554a82f09243a6865ca7bb0e6c2f053af8a1a1e02988c2490cc14b9e44b88b109b14b8e07780d09ecf094447d4ee1a50a1dfc96c4937870a0f2247cc8f911d524ae3e787d4924b14243c0492387fa4bb248fc749286d19de365867689871d24261491d80a2516a48bc5cf1dc124562439416908f0ab442349138f4e4b9a2f8c5d50be124463b093dc9217015c97149098af64c4232dc6c30cb5241e2e7945091ff1c94a1c48fd8f4a4eba479c04b283d23a62e78f66851b0154146435386ae0d4a2f0c5cd0bc104a601c81288c07173c30141ef807607ba0f6c03b03d907ae01d81ea873f00f41cf439d807a0e721d0c03d074102ee01b80ba816f00dc05b40b9806e02e205ec037017904ee025813a8273012c09c413d809604f209bc04b026d04b601c812c818f012406340c980920322102c04d0409081e026820684070134101412f807204ba0f8c03b03e108260268208825700e409543bb809e0eea1dec04f07790ee602783b8877f013c1df46058b9e1812470c92b11c11fa649b87e88fcf24dc3f348dd926e23a200ac8ff002921fe47f887e907723fc41d483191fe20c23f8c8ff0fe1213e47f884e8ff723fc3fd48a391fe228a444c8ff11111f4e48b87d2910f245c479487d922e21f241cc9171071203e48b880e9007245c4014879922e221a0e7c879039d216643c8858908b21e442248b591ba22d2456c8dd1159224e46e889291f7242447d48f59212241a471c91f1239215648f88549153247c4544881923e238a43bc8771101230643b88c0914b21dc452488d90ee2232469c8d311e921464698850907b234c41e483391a620ca3e8c9250fa121ee492887a9033249440c47cf92461f3a466c923119920d649188348e2b245438a482d92261c52415c9110e291fa648587148cf323f433c41cf905a073a3f3c82b039d01c63f480708fc31f9c03847df8fc201c23eac7df00e100563ea80148fa71f4c00a47d18fa200522f1c5cd0bc517962e685e4a89b015ca26544980a25122a1fc5d9287d50660299418a8631e94a18500b8f4a402a9edc05127b53ffe2eb8ffea8571ac4a1553f780ae4fda46dc7a511b54f2e3d293caa7931e949e4535f80a64d7a9bac23926e94de602a9378a75b17549d6537780824dda9b6c05726d94efe02993bea7371b1c9cd53658f4e4d929a7c23f269d4cce3d293328433015410c421b80aa086a10ec0550439088602a82208793015c1e443cd80ae0f321e3c057078d0f1602b83c48797015c1e547c98f4a1f223e3c7a50f8d1f2e3d287ca8f8b1e943e247cd8f4a1f32970c7a525c1087e02a821e8ab31e9c2ac45578f4e155a2aec7a70ab915563d385548ab71e9c2ad41dd8bb607721c7c5d9071d034e02880d28c2b175c30a414580a605120a3c053028d052e029814a8293014c0a440d180a20342066c0510199033e02880ce818700fc0614131808204c20a1c053028517ce2ea85f28bef17542fb46138bae184a308c5d70c21183e2eb860e83e7010c0f941fb808607ea0fbc04303ed07e602181f8875301141d443a7808a0e9a1d6c04507590eae02283aa875f01141d745f58baa17d22fcc5d50bf1513e028944e94271abc50953df8f4e4f7a47bc05511ed4bae02292ea8f9f1f3c00a545b819a02ac056c0ad0d2d516691f86df246d515e1e485d9071a1cd2059c735024202caa2ac4a7095200ca059c68f01653d5e0ad803d1ead02ce34680b32739514e2468585081951463608604a89f03c4a24544d87160f1aa25c71b0e461e62a24c0ad019d50962eb82172849511e3a6864b0f31511635381e904d539e602b84fa868343a413d922c867f0d0419f45f18e9a4c3c2f847a3827e39e23d0c7a10e2e) (q (ReplayFast.packedGroup 6 0x1bdc1439674ab7b4d7cade8142a6ef058c9bb567d83a207cab3dc1f703ea091430854c58c2a531430756798bf2091498c567788de119c669561b8e76586ab3ac6f10dda1a5ab39c8d3100d15262508548ace3171c0e381c92cda1954b37c6fd06fa1e82b36d3310122195c3d054e1893615eca7056158ebe1ee248cd615123159ae2028554acd31b3432086f4a7d3144c9f456678eda0c6297bc75d09424bdab32c6ab29cd598eb3187a10a5e14c437fd3f90dfb1bfc33d86fcacc712242d8848726621e82b30c6b109021bd2488c5cf1221597e0b28144acbb4df42a3565b8f564df4a30565991865182b2bc7ab2cab52bc3c05653859e1d943f447cd8b121f32a5dc6bd0b9e187ca5d48dd91ba249ab28c92f11ea1b82b27c4a509f150863ae9420ac9b1f8c78b564b8c4e1e02b24c8492781591e3208eb0ac8b160c9b2564384360c5aa33c58328cd213607082b5016e3adc4265619ac321e02b20c7b90ce20d2ab1fc85511c6243c17084b30f0958f63ba860eac7718f436686f4ac731b3c9e4563786aa0d2ab1ac8fb105558ce293879c91cf3f9446448938bc2106444988e6a61f0ebc1f8930eac6316143e2562f848a07eab16c3f1075d58ae44c8454ac530edc48b562784aa0d2ab12c61705561b8ab11c7770e6958860e88218ac3f05dc2b492faac3b160c27c559bab3624eab0dc6270bc15866470891aac2f1acc21d8443263203dc32986510121585697487b6ac271d143d5538da71a1edab08c5ff25b9530e25294f88c931924a618614ac1b58340b481452832138c186878aa0471764811560f8cae01cc0485023879e175481783ab07a2408ab06c11902361e2e3c8878b0e69582e16e81eaac13051cb03c11b02321cd23fec3b9111a1ff2b02c6d5054156fe0b495beac0719ec344843eaa5b1974a968662888b1114340843c9053039c4148478ac0304a419795ff90ca201a102c5ff040957f60b3823d060e0d1aafdc80b026d54ae299853d011654ac33055f98d061a5422055f78dde1bac34b55f58f2e5754af9c6af0cbd57c62db86fa902b223440a48518da61f3215bc7e110a20adaaf7c59f25b11fce1ce88770fe557b6330808b0a7557ae92b845121bd57a607e8494abcf021429d55e588621252af1c0f70925578609b800f0405577e1f583caabbb19ec3448440abb705c429d54018d1219ec0cf9400a5bf1b7c96f55d9811e021c24955d78c320e7aaeac7970cc1574e34e95a2aba3499c2ce925cab9f0f5c3f155cd8eee1b5410b8610863b10942198696862b0c743938314ab97009404855c9855a2ddaae3c8ef1055567e075959eab8b17b41d555c3823a1cd2ae0c103025556fe275814486130c241818734ab7b0c3c39a55bb820a04aaadcc4f3078956de400812aab6b002405c48339066201aad8c0952b611fde75b87f6aacb04a4ab28138ab630324ad887f6ab672e4c5c585751739206e085817f0272203c40d55b19d6e02e23f5c097016e05fc40b87eaab5f028c07580cea7db4ba498f93ecab5b1cc4391831aab571c2438895a98f72569e983834aab4b09040fb55a3a72e1eaaad0c76d062d4f6602293d8ab3f028c061559d894a13f2acdc8e30f0556662bc94f4ab2f12bc39a55958cca1ee2ac9c7e9123156464fd85e0ab1f042c09b558d81b603648e0558b813a0322ac4c0e701ba431a926c3df07b24932ac3c039007a00ec8925585844e0822ac1c3df207d560606e957f8fc2234c31d4d71aafe35c43a58eacaaff1cf439f8d46aafb52bc3d65455a8aa13f2abdc75b276a4e7c47455798e6613f249bc3e5126d55de1d5843aaaeb4c641d28936aae7011401f843eaae321243d6556f8762116aab6c499097955ae0b28148aad303b4068556782525596400880caac71b243df556190aa0b82aafc2cf2a39557639c87acaab71d0c98155598d4a54daaabc3fd083d3b1e9b88ec6aaab356c76f81e91965554e3a987ba9d8f22f428f4e85aaa63a142898ec6aaa714342838ea8aaa3085c18f554f8d521ebaaa6c1170289552e385866f0a850bee16782faaa6b1d4ca9a554987ee198aaa3c1e90e92178aaa2c53f0b21550e38687beaa831d0c3d648fd8ee61b5c47e553f8eaa243aa9ec2d5043554ee06f80bcaa7307a416f55238d52548a65bc6a30d5632daa9bc39b0bc911761ff86cb08b954d63d588490f7554ce24d94f4a75b1d349d655318ce6150aa97c7670f91541636b9504aa5b1da430a552b8eea185226dc50909b554461699510aa53142425d55278d5251c2a92c7630eca3b02a91c6ab191554863b1885f84021f6442f82f8aa3f1d7ca78551d8b9e1d8c4874f678d963d9a21ac4350d2d546e3a287acaa33199c3d555178e721d0c75455158fd2249a9e9d3d30361544e047808b0a79528e3ac94a2a77712649dd5511859e3482a87c2d3069954360b48148aa1708f410f5509810a1252a83c165028554161b287cca97b1264a5e550390021f7aa80c0850a7953fe35983aaa9fb1d0c977937d124553ee24c84baa9f310142b1855aa9ef1d0c28387ad1252168a16dc8a911c6243c25e82db0f0953d63a9873925ed53ce05580d2a9e3126ca705467880a519aa77c6490f354eb63b493aca9db1cd4a75c389074d53a63b786d30f894bde97b85430cd219bca73c7ab10921edaa72c74b121d53863a187a925ee) (ReplayFast.packedGroup 6 0x3dc21280a701855b3608282dd02515b2e0b484e902895b2602687e18fc220f6432832e840f20f41034f2d82a2042c7ac8136825704ac796851c89df13bc08d8144ad8f045ca0c56c587960f34044802b01994c960449324ad870394b2656c189261234b5fc6b108855af6055828b01995aee0d99369025553561f294d4a65f03f499756b987da10ac1d356b7813a031ab5ac4cf1ed1238647088eaad6702a49ce56b19ef2167c7bb56af80a60154ad6565989365962b54c59f20093a9679a815b1f393a6e30f8e9a817b105407180bc9c9b053c08181369c8f175c7238ea507363934724c6191c91391e313861b1c8e0e6c7514d638baa175c6af8d630c3e35827eed6a91fba3f0ab56c15f02ae3d12b50c0eb2d415aae06f8097016d56962ea85db2b4935b60b6853c9ad335b46b456a9846208ac7d656a781be039c78256a5886e0eb2b51d03f0b3e4132b50c0a30199412e82590390b3640f2825c59f0b3a412ab4fcf450b3e3d0ab4ec17307d214f2b4dc81102715a6637994a6ad2f04147ab4ea58baa175c7548e9f9d3e18647524eaf82723abc28e4d6d8c3235b2b4ac0df012e02dcb49c7ed036557eeafd881e9dc717542ed860c9dbb5a4c76e86271dc55a4e30d861f1dbd5a4698f88529ff7400c7fd84151e013e462ef8f90ad1f054409c4f5d809e012c7ae568d81ca0aeab45c7230e5e175c2ec83c709fd5a2683290510efe4042b42cfa12d0340ec2cf9048acff17542ed824503ed51ee352839b28f559ee81284b720a157967c884b71f3956f62ea85d9075555ae75b80b6a9374144821859f1f514d4621583ed07514d3e1788f50a5d73f0c7a582dd20193d7e1f995e709253c5e1f683aa9cd70b747df4b538baa175c03d80790cb92d3610e82a0960f03dcaf24af9a9360ad2525c0f70919290e32a86f492ab1c8c38d83f516a525362be8c008c1b090c0fb460b8e92177c16f45eb8f6a39a473544f79f1a3e0c16e8f3489e317542eb808d011619721e0c3f50de60e8607e84928627060c0c08032861f1aec3a987b880b3012c02c90c080bf19ec34182a480bb0f541c184b7077a147c44488bc80b705a427583e90a71016602690d900b60c1c8718059009e43d49bb90bd00be43fc0b484eb07d214e4975874d0f2243cc0fa805d220d017e9bb90bd009a436402d830721c6016402790f5061e12dc87983e500bd0c3e02690d9146e0b7486881f50bd61d34883877f160d017e9bb90bd00b2013c18990f480b7016402790f5061e13ac87f805f26ee42f402d90f306274bac1c283110bd20c4c883405ba6ee42f402f804f21ea0c3c27590ff09e644142628059009a436425b894d146e0e8402d85dd03ea43442ef82dd220e438c3c995fc8743014c2cd8599219a43ec0b280fb01224d5411c90e305ba43421c6c0fb09190c461c283aa80bf013c87a830f09d643fc2799105098a013486c83c107d60f9c1f29345220e43ec87990d10b32177c02d84b726ee42f202dc00700b6017c28e83a110fe22f2187c30f011a0522187c30f21fe013c87a804d21b24d3c8838311028e058c0b390bd21c61e843bf8b07096e5354879431180b2013c87a802f005a043c1e490bd06220c4e02c804d21b257f4871877f160e292c25b82dd21e643442f783aa8623013c87a804d21b2182c38b92eb0e9a59ec87990d1096e177c57c430f809e43d402690d9269e441c02c816907d2051c29c810f25d61e543a690bd21e6438c0fa805da1a20b742ef8a4280b3013486c804f21ea3cc4797805902d213ac1f4853900ba051c01796070c1a0f2202ec05306260c3c183879b0c12515a02cc04d21b2013c87a80531e623cbc188808f00b20c4c187820f00ba515a02ccf2f1e62013c87a8059219a059427b80592ad64332188cf2f1e62013c87a804d21b20164866831102ca0e34871830709e2051c01696070c1a0872278c04d21b20c1c0b2804f21ea3cc479784f68623059418884f702910e3602c90cd02ca013486c804f21ea3cc479784f101120e344aa84f789ee581c0a14955828e4d443069606871b0c4c187805d0e6a0e341e244f1864201648668165009a436402790f51e623cbc2788313061e4dbc02e814489e3013486c804f21ea3cc479784f1043a00b40ec805d028d13c687f804d21b2013c87a80531e623cbc304860d2d02441cb03877f028e25541e0809080bb13c427b873480b3013486c804f21ea3cc4797805d09e213dc39a9607061e076402c821d011656f202cc04f21ea131487f967f009a43643049681220e01643bf95fd21c52c560dc88210c6f2004094405980b2016c02f8f5e80bb43fcb3f804d21b2013c87a805900b6017458a85fb0c121834b4091070c6e0b9418390e30efe0cd44308f168c6f3cbc79896072cfe013486c804f21ea016402d805f00ba57f4871877f160e051c0468163217a06e425b882321e6221c1c286370bba0eaa58ad0ff009a436402790f51e623cbc49b90f32d0a5a249a2934f21a217dc88385df15f22c542848b4cad130c4c18787352d0f0e341e65685ad0e4d3cb4281670f415a1e18983070f395a160a3934f005a1e84b41c23d04395a06304860d0f3159fe02690d9009e43d47988f2f0b2e167c2cd90fb220a0f9cadc84f323a60f2c0178031071a1824305860d0e6a0c3c0a3808b010a08649a6848d0d62)))) (q (q (ReplayFast.packedGroup 6 0x5e5e2e7876304025e5abffc49b07fa151abfec67b2ff71a2421d57f987de0eaabfbc6bf0dc55fd631f87690c215f8eb3c97e3074d0e1e1c383a6afe71584b2243e58e9a18fc9d685f30bee0f941c286b3074d5fc63ab85090f095fbe0b68130afdb015c1e18032afd708f410d57e982d20512b02c2172c0955463bb9550afcf187c776527da4fa44e425b92709d8b126c2a34e819dae3b142bb8e80afcb0a849ed82a8afc759e404783f103e617cabf0c02b095d5f7e24d890ca5f317cc97c85f8ae9b1cf4ba648b5916a137ab3cc5f92cf207cabeec8ef0c0d497e92f9133096e493abedc2172f860c7c18b802f2fb3059c0a257d7842e1ddcae683170c2e0c843c156258daa0a84b128610afab161ca4057d384be08440ee53f7ab9a4b941f593f723a6156abe8c2ab0df9178e35187410bc55f3e2b097cda6720c4c2ab8559095a5f2e2058032a67312ac20485548907120c99c57c984a25112be3c7670f8d5f1630d87d8a7cb1b54ae682170c2e4f92be1d2e52e2a5732a33c4a528cd5f0633d87170f8d5efe12882ad26165114bdec84512655eeea6f87b8a82b121ca0a57b9ac264f9c980562785a2589a74dc6271d355ede19287590f0523ae2e788eaaa570fdca95560f8caa583ab0bc74d2c2d572e02295ca913f038c44f48b982b622e2b5dc1572d7558060ac96008c931c9c32454bb8ec252eaa4fc757293d515e02b9456a63b1d7c98e54fb8e8653eab83c10b2e0d56de47b95b6ae8f1d4cba357b582a206ca02ec15b00b957b61fb95ecaaeb1accaba55ab8cda56aaa4ac49b2929211e35f8846a6d700e49b557ab85a65eaabd4c6d32f51585635d9614825f0564097577d87da5df2b66c1592d995b6606e96d8adbb0374b6e56d182aa5b42ad8c0d72b6108161158204ac1708bcb0555f587ee57d2aeac24b2ba9191e3b486468fcf174c3f341cf8ba6073abd9c3ef0a715bce0b896f2adf7058cb7d572584965c921c6c5bd0719586e34d961aaf6305ac09849118d862442b1dc6af2c7556e61f395b8ab1b0374ac6558981d25622a47c75b291d548e34e9522996f1a7465b49078eb6241a479c14f11e523a63ad88e8851b08ec146562184725882b5ec0ef2d790166024805886230f9418857af87de56f2428c76f10a15eb61f3944c8d2719fc349537583a24dd29b6c3e526d94c761ac931d27055eae12a835906955ea63b794c48257056c09557a790e224cc3d657a58ece4f2abd1c64d07495e8620285630ab15e7e332866b2b515e76325874d1d615e6e1fb853ca7fb091c9fe5799848207cabcbc90d10b60be2b9dc3a72e760eaabcac3f30a715e4e1f383caaf231dd4309578f8e9a17ca14dc261053602b2bc6c055006608540a1578b81e25222bc4c52709f5572e24084892b960e9abc3c03d10fa1f8c003839caf0b03bca58489d81ae0254226859d2dba227423c5693ad265cf2097c2dd025d5e0e75b973caf03103c24654cfa99e1962bbfc02507555df602280f7085a024401283a8aef7213c41257798ed6140a997c249265d02be05880af0d2d5dde207970eaeeb03f412486f305955dce078848caee31ac434b576f8d520ff420c540985a60bfca04834aaedb1dc4805491d851603bc48e576b87f61062bb4d3950dc95d9e38e87250f3923fe27d876b11fe13e2bb2c3e7078d5d8e6148c0b0aee30d2b11c7a50dae1f143918696abcf562c0859622854f0224af3429f854e1a2c14f57618dae1b4c673575f8b9e1ae43ee575d8c7e5732badcc010b0e2ff2ba5c76d2e955d662ac855b094a164ababc6410f415d56a7f8440887b10f422086b306215d4e0769488aea312942c48554ae9f1c7c18c574d8ec21424a5d574b867a0c62ba4c69d2c255d1e39c94e6add31b3430755c1829e570244fd6e90892227aba2d371117a1482ba1c0e72c995d0675b88a0ae7f1abc2f955c390ca04da08fc11f2b855cf604a80d701715cee35985f2ae131124b845739807a0f649b85737ad2602e2b9ac3e901215b6604e96d8ae6700dc07396e782a25b9ab98c78f0f2a4d82b97c04f2c995cb64468070877f220c1df572b881e02e2b94c0f1019d3c7e04b80e31e3e5bc2b93c1710a7903ce1fb80f2902b04ec40a83bcac474c5c09b40f382e203caadbc02d0432086c16b96229173147cadb88b8ae4b05cc3cb8346ae4708749bc860e8c131824b90c3eb078d5c7e1f883aaae3b0fac1e4571b87ce0f12b8cc1730f2e5c5e1fb8538ae2b0fac1e255fbabf606c2b89d6ff02515c4607680ceae1f0e141f283a6ae1b10b4246570b87de14d2b78c0e3082a02e2450c0970171227e450889f10f23adcb78970987a60ee2b83c1511eb204e2432c86510255c1604a80d701915c0e32586af0ded5c06b038144adff200441081b0adfb0fa41e256fb821e0512b7cc24526955bde3b987c8adeb27144e08090ade70fcc2de853aade3003405c55cf809e573ab77c01900420242b76c1d505b15bae00b801f01215ba61e9844908f157feaff812eadcf012c9e956e5ac0e5b2a1c6c3f3071923ae48688eb0c0d5b8e0ab95baadc302940538696adbf13a4b6a56dd889a0322ae2c3f12b8959f611c967cadb7208c0d856d988960322b6bc087011e030c01583a68fcb00e43f256d582d25532079c03f01e60242b69c7390f550a2e14582930d2d5b462678138ad9f) (ReplayFast.packedGroup 6 0x238cc3e82e72fe163fe36387b6b1fb1d4c9e758fb8d765082ac9c73d0932564ac7cc5d70cb24192c7bc69b055a551c829d0532889619624c9864b1eb0b4417158f385560c841bf48e583d2551c47282e2b1e305dc2ae569185a209540f483512d220b8abe8c45f2fa14f3616193cc96771d5c59d58ef85a21d4cad4c35b0d920964ad44b3b8e7a126428487e9167563b648788c70a85517625e945d0a8563ae98f88de8373207c0dc58e98c7a1bdac73c6cb07f61f72c72c1af06fd0d3e1a7955ab1c70cec0de837eafc30ffcbf058e18ee662a62c687c8af970b0c14f4447941604f216bc2d7088e0d5461f875306c25f2a75cc5632cd50e8e108831685af3ae416b98a90745637e399982908121572c54cc1f09321cf45ed8bad06b60b445c98b772ab624b4471953f124a615461c582f8d565d1ac0bc92d115212f2acad5950f555f2e5ed8b93175a5ee4168979e87470b5c3bd8533183e142494a438f87460e3ab20c73d0a320cb43c24e63a6725f2c2aa42d79cc63ae439e8bdb175a1eb449689270ea60b44974931f2c820d6c5c9899f1336129460086c70f6e15a4c0b856317de1aa41fd98b318021d4c16892e9263e59041ad8b9311c6266c39e98a9305e0b5416b8c392fda4b92c59c18308161572c54cc010ea65f5c61c982fad3a09545bb5817894a4d942aa97cd03065f4abafc2112fc95a762e7982ea9af186caa346078d82181a9f1c2550d564f8a75cc447187d398e22398af088e62ca706c6d310a215a426c4dfb89fa5a742814ca585a209641a8444786c6111a26cc7570a12126445888e309b2535c49244479c1a629c3b9900b088e21442b48c3b0d3a329449688b111c6307c24c85090eae249426c86173151111e3b9900b18761a746fd8ca5125e24b449388ef11ea1cf45d682d1088e1264c0b8c38994b584caad8c6a888f398c6528eb90d7a09543aa861f2ebe1b842238602a93f0edca4f58db85a25454b094e0d86c63832c6bd53f1259383647e98db31b21dcc39e98d70e7a30ec34e8c2b09361eacc70892d124e0c8418b8b93059a54fcc6f8e0cb1c31a7439e87ab125a238cc1d8c38b1bf4c7c12c834b185630041a48c38b1b707f4c6c873d31b6635e4288c3b0d3a1eac49393c531ad636e39e8c3b0d3a1eac49788ef31b5637611d82cab1b730ecc238c38b1af15a4c6b8c2ab1b31dcc1b1900ab1af50a460058d58b120d9ac14c2d53051634eba88689313d634634498cab19f1624b1c434fa7ce0d3ac66c55503321572c65c4a50b121572c64c6d70f99631e98f96268f9b1dc43e658c5b14a248ac61d15525ae12dc95958c18402181ac5fc57b285162f62bc94f0b1771b243dc58b98eee3ffa4a6c94d183d62de35d869d2f7512462489460ab5756ac38a890f10e224ecb2055ab8cea56aac5ad7a7260162ce61f9533185562c60cc8195088155c6ab887b8b15f30fc615857b180102ee04a80d7017562b61f7853cb15713f427d84a7078d62a61d898949bf737ec6f1974d1c19629e3b885890f9162962b494e8b14758fc49658a188fe0eaac4fc589279162763b987c6b13718f437c55738106011401f807d2d8255cac4cc3ed075d625e3548e3ab083040c0a79840a91b523409c5821af360fdcc1058958da6183aac9c7572b262492c49c3ef075d4c8e991976ab123011402185f8b11f15b4a1444ad895a53e2c08c4993021623624c84dab117157cc44c4050881607ec0f892eb10f173c36183ff11f5621631e95ccaa7f173ca9f58658a122494c3284bab1071eb442cc8591265620628284ba88fb110423e8442b0ff1a3439a585785a61d0cc2b4123824606b2c3ec74330f71264c0b58578932615ac3cc5270ed65672c3bc08d091d61d601497d385aa5f4c10881d30d125f92c39c577285161c61099624b0df177c1cf586d807e01040d6586b87c25932c34c74d2cf1619e1cd976ab0cb185c1c89318b0c71da430758618e3e1c9c3cf585f8c2e6176359978eb0b70fec47d57e18d9623ea1a4d3c50d3a5f841ff83492ebd61662248602b0af1d94995561b8f0212c4b0d58558c2e5732c29c05500ae1852c28c20310762042589c7591625612ec25984f925a1eb2bf0c49b2fc1612e3ac984ab09b0ff420e584b859e58fac24cecb08f1611e35c861f0eaa1812239c47301be1b94337841cb08b50340d95737812e037cb9b58438d664c62c20d567026d60fe0828128962b04140ab8b14b07b00e401e84c0b077187c3aa8782b0731af437148b58ec2173c1ff8577076e22d433c58178b9e605ac1bc4632ed551dea3b85e4a3d312dc8f448ad8d4e1782416c4bb115a20b2c1ac5cf0d8623eac19c4a50e6960c62c1964eb05f1b0c3ee582d8a5205d2c15c031074659e2c14c2d70065249639e8924afe31cf4bf85529893254a2c0ec6bd3039609e10b8316b04b10548a649258eae2492c11c0e72e0d60860458662b03f210c137581d88c61b82c0dc3b108ad606606f892ab02f1d84487581583fa0c8418b58138da61dbc30858118a1212f2c07c111026158fe39e963eb01b0fbc1d357e187fe151a970d7e103090d9e36b836725c1602e0fe8610b0130e24c0444db8eae136a23ec47d075560261f883a6b00f00bc0c25805823e06129a9c6b126a5600e3ba8ffeb00303d406153c78d5a23ea21cc6bd278d10a621484390d2d)) (q (ReplayFast.packedGroup 6 0x5504289892d1262238c3ed943727ae1682490cc2d0e7a1d6430d943712423f9447793dd2f8a335a17fc05b16261dc4262873d0eb20b4c81981b70a2621dcbef869d0f5624bc496892710965044471931f286e1e1430b861f065264046a886d30c2207f45c8835704b21afc1a9828505fe027440d59018d3a1eac49887db0ee254142b485a108ce2ffabefc05b162630c2b39d4af286d55f6a1a88dd2f8940ce02d8b130ee21cf416985872a0a53a43e48355321230c434e87ab125e23bc617990118b92c4e3b8873d09362c4ccaf81b70a26402c1aa96390ad255f4339904f0a86139446393c5206622a447188d5009e6512abec7590e7a126c28982d32fbe1fa442d88d71236229cca699449627126c3b8873d0eb20b4c58981b70a2621dcabe86670ce617442e987ab125a249c63888a92822238c9e285690ada60f425e87851d8a5414194817b02f22e2c09483570ffe65343e7557d921e24b43d5869d17652c4e39e849b0ee2161c3e48355162521de3ac83252afa1e1202dc05b10ee1b6c39e875905a6126ccb581b70a2636eccb485cf0cce19cc3d5892d124e22a447193c5097a12eca1b87851d8a0f741948327064a05e431a9673025165b64969540b2d7165c24d873d2a0665a433386730ba2174c3d5892d124e22a49e2983d1d8a05ec0bc81c51f4e06d440f89c30f9d65a639e875909366586169984f921e613a527c41908be171a43bd5031869016ea818c35098a1cf43ac82d30936293c0db851332c2016c2b3840f32d2199c33985d10f6624b449388a911c64f1425e84bb286e1e142a383dd073e0ca4192817910ee2024094596985a61d64a81851309361cf4bef87e91236249c3c283250f661a746b7405b836e144c24d873d0eb21dec169905925ae5f7c3f4890f1236229c46394370f0a60f425e84bb311e0ca419383252aca0f748ca816900b614f496183f3009e0e0c96883b9110a220c43d87d508e20e7a527c49b0e7a540c3ac82d3322a1594cb1892d124e22a4a08890f278a60f43398ec502f605e40d1994b0eb201340258a4f064a0bf2ca5c5973295659e0da81c51f4d502e169940ab22b126c39e875905a664543d65965a63e0d42cb1c7ab25de1a74727596189361cf46dd595f8b0e58e2ab2c1032ac9657612c834a88731a7c21c595b8b8e1dc427d83e731553a36746856f1d2d656630b943690d3119c4345945b07a6512cabc4670dc96556237869f0dc9654e35d86e0b2a3037c9e953c78d8e4f1ac4dc6cd313565163ac87810f0a1dfc2d185a101ce0f84ca2594fa5ea1682bbdd77b03613abe0aa8eaeb29b013402582feb297174c2e887d1104206d47d3585b8d52616aca4c6890885651e364825911f55ede39f97b6b28b0ca419393d28a831c3c2a0994384aa1a8447d564b8e76592a70dc46708de386aca0c5750b4164fe2ba93c0b27b03949e9593b8a725fee358848107ee0fbcbfd9660a927524c3df4491af7615ec24855f5849657d2c97c481325d540e3ac993a825b540c096593b8e724e0ac9cc80b2d1d4bf62ba92fcb26f15d423385a09a6f1b1c69b57bb8d8e15ec3df579f8d8e15f43df538385a60d64bcf87ab27065eeac9ad92d02e6170ac99c6810d121bdac98c7750daa1842c97c6b1279964b62e197950b8964ae24086fcab8f173cae387d8b2531594c93c4810b8964961618368905b17341cd882cb2471aec3638c06b2432f64a708bd2b23f02fc2038440b23b1dd427e416382c6051ac32c73d30c90b5e16b81b717890bee19282fab1a36344c4f561b91c61cf42e6961aaf775e7cbdd5595893656529c1c9270ce24c7c9c1591b8d46645ab0dd61b121d58f636a963cb2331b343ba863d0c1d527e20285632eb10086010949eb22f4cdc1a558e98d9a63a2c8ac92d320f41644875595ab2a199c33697bab20b07f417c580b8d3a1cf43d58dbb125e24b47f288e32c3512b6369876f3015052e0a593bf095963c642a82de836f06dc1aa8bdb31e22ddaab9c6b12ae563c61699908b0235fb430a57dd8e7a6042a8ac67b2a2954c634e87aaaa2b577422183ed0925527e03b8130a6b3091c9ac4ebb810a0b2a6ddc5cd1b5f5454a1a4da784d242ca6c7d561125934561fc98f08693186c35388e485cf0804435941105f106de16b873d1a2a2f6c17381b71d7636bc6d38dbd0d3a1eac49393c5320a36ec1a48d8e9b4f0b5c6d788db27e65db42b48dbb1b4e363c1ff949e9d7734545ed8ebb036e0b9c169873d185630ec24d869d0f5624b4493951d278a641461c4ebb836e0b9c46d976d0b1931c64968927121e4f14a9841b785ce0b5cbee99071b5d06d60da8067036d0b9e16b8bc518e2645460f84991d7624b445888e305ce5fc461c82ed10a215a426d4ebbaab62dda638d91505ae3aec6d38dbf18e2249c974939b1b1d31c6aad8c709d771decc8a85330e7a1d6416983591d761264284904f121e24b4aad8cb4b22b629c16b8bc52fbb0d6461f48b3afba22cac89d2ef10924e6ac38c25f30e164461a990170fb1643e2c48850b21b1b447e3829f047e528268acd1517b563a635798e89a2b3454c85d90916ed345616b82d305a23452b0dc73d0c4e586ac84c2552ab64f9c1a559079b7e1d4ca708d8eb20b126c428856928c23002c81c255278f0fec9e359018402611aacac90d121e24e4496959485cf) (q (ReplayFast.packedGroup 6 0x65ae2b1858cb2d3119c3d989292635659e07e848eb2c71734bf0892f28696166c2c86e0ae2704140ab9712b2c31d7c9c15815925a238c49788ef0eaa1cdc38f87170c0a60543c1595b8d3a1ecabffc9290f594df6bff937d2765609e38f8717304d6566a5793b2b29b1b3cb18594b8dae1f1aca2c6ab16f164ee36882c30df164a62748532b08f1d5434e861f2cad607e34e984711bb23743d5559b87e60e82754c6c70af61eda751c7532b3663f274fd81f2ab53a7674e8ea90c363a8a74dce9b1d3d64563b3833d06c61e742d5952e8be31d342f859098c961bf22f8c6cf0ece17c2c82c3e9079164063b5879eb1c30ae411982350f054fc61b198e08be31abc3259703288e17c437a93f10f3563e60579804b1e3112c8c758c586c65bda31bd3250c6d626e2b998958eba4f3ac3cc4670d3a168449487aab0df0cf43b6879cb0971d4c3db582b8c2e3e9ac05c56f29e15f76167874b12195f163de87a912715e7e293995aaed71c143d542878476075c1438218abc3203c41c95e0aea3025406357438292050c3b59606ad9306cc5058e4cace71e542718734abab0364bda940d2d6d293e9309135096e4942096c15b020a04b247cc505096e293a40ec8f90fb1005600a881d02f955f698581e931e224b2ab9c4a10aee5182aacc5e313f650d2aa3c57728d1136e35884daaa6f0ff447d54d78d4e535aa5ac5d531f150de3a39536a7bb0f74c3753d78d6660aa9a9c7a726a54bde2b792f6a7131abcc4d53858eba5e7a9b5d42b2ae54d0e3a395588c0f1d6c30352ed8b0661e2831c74727b93e9e35395469d830fdcaea460d83aa183216dc73f05b538c601d96c89b771a9caa381e92711352635886f698bf186c7774b238d4a5daa173c2d305ce502a58cc5850cf61a04589d6310e4a155251dc259270a502a463c587279121de1aa88da904f1a242aa4807820a025c0ab817f27aa4d8a31bc3f3091918d624d8c710f56199c334890f118e4bb228cc76f312913762408441088a5774201971f2cc1136e24086fa88e70d5c5ce432789021594c9485bf037e64ea09ac6672c25016e09a8499064e016c5d44329811a2c4a193c1350e1e1cf4192984a826b016c39e87590ef611cc26e86670f5624b445488b111c660f425d87850f020f741948327026a3d8c82790590a6616e42db859709b504d639e87590cce1eac49688e30f0a0c9c194878107ba173c09a805b0ef6413c82c85330b5616e42db859729d23e9c8208b192e85137639e875932c1136e7d39743208111ce39e875905a636ec09a805b0a26142416b984f0b9e199c3d5892d11c611cc82c84db0d5e1374192877f1a9218f483144dd8d9e1e0c80786170dee1bd41b885ad11b5136e02d8c2088e71cf4169875900b604d4284851305ae613c33387ab125a22a4c1e8927278a19b42e785190a2e071482c8fa70aca158426d8473064e0c943bf8a3b2d86574a239c73d0f5624b44719411026a1d6416987830c2e18c423986d30ede4fcc3088355320911ce39e87ab125e23d4448805b1c5e2c6423944db9d8238c4c628eb2826b540c02d8637026a1b6c02d873d2a061d641698dbb18be21dc6a58b230b9e199c2e887ab125a22a445888e3097a12ec3c2878107ba0c9c31a88d30652222c41388070252040c26d84dd077615c4cb382d696471d64591873d05a6317c487892d25de4f5a62fc50918bd2c8e09a873d2a0655f4282851305ae06de2408565296904d6a81805b1646126409a81b70a261cf443b8d4a96471dec02d81350a6606dc39e875905a6613c289904e826b2c8c02d873d2a0604d4cb1892d0c6e158439e875905a6641a7b1c04f0096137262fc05b2a0630a209ac1c5164615842cb805b2a060b940a581350c6f1264614413580b61cf4a81875905a61eb449688a9121e3e7c7b18151185206d428497dd026a208443b86369647540c02d87cf0e7a317c9a182d30e7a1d64a819963125a243c33988a9307a249c9e281c50b2e3b1459185092fba21dc9b58fa69647540c39e9963124e4f143398ec502f205ec0e2805b1646652a62fc73d2a06016c62f93439d6a142443b8d5698bf1594c8a47cf8936126475a4473a7a65b0c23943538aca416202dc05b2ce6633c1a94471a68650d21a9d67300b61624a74873d2ea206dc28988772ce6016c3ac82d32f8a1a74c0587b3125a238ca1b87850c6218bc30f83290b121dc4a8284a531663ae41a98357172d0d4e34e87b3124e4c7c496941111520b4cc84994d18be096435f835302ee632c069848b07f21f7438785d10ba612f425d983d020a04a43ff88050f9e21fc9b8809d073e11c479357c5aea25f140db57df86ae2e62be2c73d0a2621dc5d95751ace6016cc4f86890ac25d42b39d7c500b6160c0e285610b861414b3957c5836e144cb39576b87363542b39c73d2a0655f643b8bb6aa0318f42fa53d7aa0621dc69653a9810a12329a1c61b2ce54c8e0449500a0670fec9914d5188c25daa655c8f505fd2c4e042848e92434f9ca0542ff8d7a119c370405b8e7a0b4c172805b0ee22c4c17f86cf32be06dc289887720160d541b29639321215a46608d510ace4b5c272903319564f5c100892124761abc10f9343275132aec8c8caaa7af38d4a698e6ea0671d64a1a957d125a30bc471995931293546caf81b72c7215a436787590d62) (ReplayFast.packedGroup 6 0x1beaccdc5d50bb256f41d68565345d38ae346867d087e410c78890251c5659eeb3d8f4c9c57105471556afb3361e0a975d6af0e461cc49754cb9ad5e39ac3918731197269241b792eb86320c5c0b292eab4931c8c3989a4106ea0c5a975c6850baa19f42eb86fb0dee0fd407d823f2c1e197a65cd2eb19722edc2ea930b125e3f947d38c46b48708bc1198faeb483175c2ed9a40997331b473587230e62175c2ed8cb906aa0c5c1bf9a41858e0b0c10d4cb99cd6175465c8c810d464fecbdc8c62a7f70d849fd5a338e461c6c3ce420d841a09329bfc5d70bb213ac1e44fcd9f5a177c7e652eba6fe4bac73587230e620b1c16188f706da0c5ab8ec6850cfa1bdaad6cb590c362d8a9bfc37725d7185c33e8e6b0d0a1bda753cea70c363ab27ecc7230e62175c2ed8319051a56b27c8cf911f0539ae735833d0bae175432c9a329cd769247358fd926fe4bac5db537f8baa176c0fc4fd998a239ac38d8eb11de139ae2ea85d71cd6020c040865c9cd76924b3f9a41346e13c42eb85d50cb2185c62882e50e46176438d879d344e0fdc32e946304465c7cd218e6b2e3a14d40a296d5038a009c06181ad0b561584bb18fd89cd75abc397852709d205049ce98b326fe159c7a38e6b200d690e2ec85d534925c7c2eb8c510e621c8cd13831706c2690c32c871b0f3a0fdc32e82232cfe690427886172d5e1a74172868d0cfa693c0a0939d017e10fc22f937f20471d14b2887aa9fb3408c7a490091f823fac7ec8f0d02b20b740708e30b49f1cbc0a296d5020253e42ca97631e9240247e09a4d85ba58029bfc69d0d1a175433e85d71aca35ac6a38fe10d721ecc696892f017e10fc47a937eb467314438d9a32b49700ec117964cb493314438d9377348268ce7589a32adf30914b7c9a4787ee54b2bf3c5db0bb25f9ad22c2dd1f79690e35f86b91a1569063918731063256b41b09a38b47f0b4416f5a3d9f8a3fc41348f10b4773f1480882dd1e9968e611f88f6b46f17542eb9a358112021c32e57218bae1764b905a33a96a3bc62eb8ef0afcf0c4c9ef4ef19de2189c30c8ef49de317542eb97e71de168c636f8ff0916b128445a5a2f8d1a175433e85d907da68b622083acb457186ca5a5a298f3a0fdca3156b3822e5acad13c7230baa175c38d8659047e68963ce9a2387ee1972d10c36106fd687e9919a1d87e6124a74cce99187963de12898f6b4370fd4ce45a198d061a2c37b5a178b0e1f22d0ac61f1899684e06f9a1182ae06c274cc2d71d314ffe1f993feb41f1a749d25a0da7c24e7c3035a0ba372422c13491c4b4130b5c61e5a07a3da4b442ce92dab40b47b496b859f25a1680e92e920904d242b2d00c79526b52bce16b8af2b3ff00fc0218da7a422369c93259fdb31a1e12cfdcd8f0f554c56c1493148cb7196c4768910ab331284acc59f98d521ce430f965125dd4b0632a865701214406967910108964b02cfbd0fb08a24aeacfac739308d67ce96992c508964412b35c4a52cd567c603b807b0a6967be3b884a533cd612e363984a99571a8c9f08619195624f2cf6c07700f614e2cf5c6d30ede614acf4c64130c5216642c82e2adf3010cb7c59e780a6015c28159e5859e0c94b1f59e38ef20b5439a58cb8992133c8cb573580ae5cd23e6d8cb0d121f32141c6c50505678612a835b33bf1b24383545190de19a4a2859dd848e0b2acedc35930ad048e05a8122b3b30f9c1e459d786ca4feaceac2d10e8a645a9c5c761271561fe3d3987f0ab9674e3ad87be85cf1d8c17359d1a60e4e12a72c49b29c9673e1568438b39b173435193ab2869672e99b83508e231c3c38187090e224caace4c5d70baa197ac26c6a93099569e9d989fb268524d67f28fa68e0f24d4ce487072b4d67263dc870112695c561ac9614a06f4fcc10d46798b9a1a941fd867887171854308838b2e290a0e1ab940b040240dc14159c78d3a5ee2ce2c24b068d4e2e361938ab3871d6ca73426584ca23eace0c23f062960ce3d398329dd30d841509483027e0cec18a46718e261c143388665322d3b26cc68ee90a0e3b22a0ece69283966fe5de805b17a566f69f38350b3771b4c5ef59b997ae016c5e059b797b2016c5e1462d873218b42f053d18d9e4f42cdacddf2ae637b2cd9c61b12214ebe3ab93ae88e31d5423859abb35610eacd8c6a332e166be3588481335b10142af843aad1b09a4b4659ab835610facd4c6b93029669e34a843ab34b249c9e299a3b11e3a0acd0d2510bbe47da87ed0cb0b6643f2a5ec7572979667e22f946cb33b1584a0f599ba95e5b4acccc36310a1665e1b193f2b0070854c014d8d9b1a540c6f059958a125362a7dc617330953661cd93b329b253eacc9c57b17f536766f895031b3966466078579181920f613880e104d5204e41e8812b31f4b4c2de91eea9c74f14a714d93aa06364acc6c51305ad662e1b886fcb3134f8449c99878fae50d2cc2c6cd2cc1333636386c91999587638e87172c391f8615982b10fc1660e2ba8c08b3031a8c3d9556d8a0e55b2cbfc35b0f794fae3de87bb0ce24faa819c39b206565f612c97e0b2f71264cbd44c189360e6c26055678206053cab3597b8a0e12eaaa1c6c707f623ec436893d2a860d2a459c8b309bd65e62b09977838a1712cbac619189562f63ae98bcb2e71d7c24859718936596acb7c4a12cb5))))) (q (q (q (ReplayFast.packedGroup 6 0x8dcb5440a981725cf404b8f2b01523de27dbc5d70bb63b8c7ee8fb7043a133c1838f52ad033bec7718f00abf708dc11890031dc63eea197d0250baa1764b8f90252bf60cba77fc0e501be3bfa197d37f035e17249bf96810d0a19f41974fcf809e01347e7544bb4123042197d44b187a1bd419790649feb057c0ae90049f936114b5b4f7d889620a26b4cf7d207e3da46b198229acf1c8c39885d70bb6086c10e82990631358e82696b5206129de7e48a771fe91cee2eb8d631ad21cec3138d66ae435cac1d64d698bae35a46b14fb58d0a175433e85d70cb23ed437d5565829e5592b8ec575315d5a669b69028a6ff40949bf95fb2085583e2ea85d9075a40ec20784372e7a3c12afdc3ed2b7957962ea85d70de6518aac1c3071ee54dfe9bf8fa8a9af17542ec971ea6ff409422f819f03461a342ea867d0bb268b29a7c5d50bb20eb2975c5d726d940b68329a312085398682a902d09aa3d922f5ce610bd540763fb80b69ddb0fa49bf4eddaf0620826e2c0df2e0d36b6029805709fd23de0a8810b2bf5237e4058eec90770fcc29a482f87e614ea197c5d50bae3b720f6c15305e236b419a883b10c502a602880a883d7175c2ec99d8825f1474cc68520820f08ec14788f6800b208c4308821105e20040ac8039045e0b740978129066e0cbc002800f0212041c3ac873d0fc607ac0f687e90d4e237c31648938d4a224a102c1051b89004e10285ff00260ef27adc5b10a6938c606b97509b9b002c05b4dc582ae04a26d6c22905e2080a6ccc2a91d420a92661c0e52ef60ad265cc0d901ca3c8262fc6850cfa690462f9a390ded317e62f867d1f8e4f34655c23f3435317e16187230e362c943cd934f06c24bac1bf4b25867a3dca46ec7230e36689c3cd473b8c36186462745e38aea32aa239c5d50e76178c6238355164a32e45db8be508e6330c5c081e918be2372661c6850d1e175c9a295a5054129de17a8f5a91bb3ec47e182eb269e3eb22f1ccb91a3232e46618ccb11ba31dc12882ab0bae372c2ea8dc5164a1c8c38d81e9288a210444085e329ae185c53b4cc391ba0b0c46e8b251f1a579253bc79b1b9d237665c873b06aa175c2ed88dd04423bd466548dd964a1cec1aa8cb90e461a14347867d0e360a849a7879b0dee579239dccc32b061cec59287230e361e743cd8cb90bae372c2ea8dc50d0a19f4351874114ee1bec6d68d8711ba36626d6ccb90e461c6c592879b0baa37143a086a30c2e3f6c6d24d998c2e29f42428d992c1e24442968dac94ef32e42ea8cc31b8a1d04351873b0e461c6c592879b0c2e1a3433e85d91b9a29dc6d2971f1fb666ac6c34a779972175c6e586b90baa3714351861708be5944a1a473b9972175c6618dcb0baa37146e7861b296a40741b78cb91986373cac186850cfa1b6cb8e86fb269e686c11182452d3232e42ea8dc50e76175c6e5861b14ee29ec5928ff120223f147ef8fa920a203940ae86a3286a24bc7f285e107b638c40f482baad3332e42eb8cc31b961d542ea8dc50e76186c2828781330e246aaf2ccb90bae372c2ea8dc53456373a661ccc32b070db480e4f8d8e4617542eb871b34521e6a750c5d70bb608ec10e4d9f9d423e32661cbb71986560c2ea8e1519021d143518c5f1b3e3e9a054c0410bb6176405481110065560e6618c5f0baa2e04c758c4698bf2c94391867d0e36185c7e3879b18bd343e1698d0b84aa645a661cd0f18c6175468486850cfa334466198eb0c2e1bdc685534f8bae176c11f821ca04303647ebc0c71f971fd4776c81f03613a869a78f849a1f343c2eb85db197209cc1108fcb1fbd343e68782d30bae1754cae886d10e223bc49987d9286a3bb2687c5d70bb632e413982211fbe1c8c38d8b250c2e1e6c1398cb90bae343c02d8ea09f972f7c1008cd0964b2c948328cb91ee63f5c1b58377164a501c6858ef59fbe3f2c80e4d0b8baa175c6858d0d0c323422687cef51b9e08046874fd78d0a1a3c1bb96989de740848144ef19fae3e5262fcef10baa175c6278c5f1de54f669ec83e307c240e29ecd58320994d462ea85d926a1408681f85ff1fa93f5e7c285ff1f493b9677290649ee7175c2ed96829eab175c2ec83c69d4f40842ef8fb69d4317542eb8ea71d413b967ef85ff206938aeaf28f349b7f419481285df1f892c96d2887970baa175c59294a707ea36fc1bc8b53346e092c27893d90b9206a40d58e2a96bb5a5c7b94b25964a3b94d274b25b4a219543cb85d71972176c125821d2e42695cd2c8cb90bae014c53e8b5d144a5a2c1008b251fae3d542678fceb4b369441a28dbf0d0a19f437d84892c1d695e34285d71972176c125821d0d1e5a661b582a09b7f0dac3428dbf0d1e175c65c85db049608741bb82a09dcb17542eb83f52d3136fe2eb8cb90bb6092c10e836b2cfe36fcd2c8ee534ae696c80e5a578baa3424d2b8fc4b4b717542eb83f5294e1bcc7e5c2791fe13b962eb8cb90bb6092c10e8fde9b7f32e42eb8ee51a0e36fc1008fcb06ae3842d2cda510f2e0de4a4d5a57998607a46315a518bae175432c824b34a163ae7d398eb2c4d69564f689f12581694e1fb8fb4b493092cd0d4fb584926722735cfbb1df610547da4cb9997269241258e6b067a6946d0d9a4f8d0a19f41bb86faaa773adca9d5a49997239aca03c6850cfa501ad17c6850cfa) (ReplayFast.packedGroup 6 0x25406b901d2ea13bfe2e687dd107e5112757ceaf164e15d45664efb8e8e51ea77bc3c70a053bce518857b14793bc6ae686810d2a17e4b0282c30cc53abe2b7857b15a13a865b0861916b1367e8298fa6869b367c048856906ce5bac750834d2de938becac892493236634c23434d819e260c4c58575133615f44c8946712fa1aa471789752fe605dccce86950d12259c1a687ab06aa24bc15288f505560b0c21c89b0869b0b443a586a906993a9e19e837e869b4cdc1a64ea18ad20d9c6cf8091132e5bd42bd89829c5f1d2c4b34d9f8ad20d9c6cf96f49b87015402886950d120aa26cfcd9f1b57264c2be89869b3f015c02985690ef2140c2528d63930e15ec4cc4a77932e15e44c8488bae7a112cc24483381de637240ad60b10665b323cfc7632b8d147619294a2840f15eccd841eb86c6685a033c0672556112c951406788a2113494f400f801e019c0d58cb91f41019e0cf800f99723c44070800f1f12068c7f4400f9c5e147475781eb197201b41c885d50bae3bcc3cf800f05ca3a841be8f511f3a3e947788f95099e3af4ad28f90801f1e7c78880d71972003c083837d1e31003e3cf8e2f1de6147475781eb1972019c035806900da29dc1be8f9d1f0a3bc47ca8383099e0ef440a888b001e081a53bc79f19720df47a8479f9c5e147465c8a771fb23a843918ef30e361e7c75781eb2b4a5a242ea85d71b8637246d58ea71ac529de7ec8ea11b3e29dc7b582f11fbd29de7ec8ea106ea29da757c7230e5e3bec27f4e2f9c5e3c4228ecf1101c6410c28e8f1101c2035c06a83f31d5e05c477b8f2100a2124cb938efd002e033a77ec6850cfa4b0437b4ef786f63abe65c8fa88a3b3c4465c851d1c5e16f42db8fa09c5f038c821451d9e22038c391872f0a3a13fc78290428a3b3c4465c8ef71d5e38bc77e851d1ea216ec7b24efd9f3a16ec8244e2f80da0e44346867d088616ec7d4451d8b2e038406b8cb900ce01ac03685d50bae3bf478c8f891f2a3bcc0838383099e3bc41de8e2f1d7a220c1cd88b70a393bf62dd905a9d5f165c78880d701c632e403683910d1a19f421f8f991ec23ca481c903b0b5e40f403580d51d5e52247bb4eaf899601b42ea810b1d5e30841cd8bea9df70f9cb454ef78bae17641e64cb99dfe037c65c80d91dee041c77e96a71de63c3c7828f030bfe01b4ad28efb0bbe17542eb8c409dff036477f8f2e9d4f01b41c88ea70bfe3f32782c5d70bb25d9277fc0a327b632e2779c3f52bc935a6c28813699733bfcad78cb89acf08d411b82311e0a3f8a1d6c3d326e10cbe1eb9370815320840da406da04a5ebc81294d7204a0cbc2ea85d92d4a0eb40548d691ace0eb403682310152088c11a8f0500d2560c7794f059dc63eba779c5d70bb6086c1398f7305ca041c7618f391df63d4c78e9751262e3932761c5d50bb607da6b4cee31fb901b66b383ad01524094197935126fe5a8c7a58ee300da01a49bf8fdd1ee60b9418396c91ed1359e1d680a9204a0cbc9a8937f0baa3b8c1888fdd03263dcc1838d671d865a8c6b44ec39dc63f747b9830700d2088c11895fb1f6e3d4c7b8859f2e0d359e82682311f790eb68289025065e4d449bf81af29360eb223cd7410fbd0eb681283ad081e4d3a1d6d025065e4d449bf85d50bb23bcc197902526a24f640548ec32d320eb4780937f02be0c8423c8d671e123c443ef80711d6e22944508f051e7e064c7ba4f05a6a23c140c98f7e9e0b3d0c799847b08961b7c78a948b1e75359e6b3902488f30cbc812935127b202a4b4c8f0126fe057c01c87e3104606ec9bf43ad9e024dfc0af8321204a4d4402285d50bb256f41d6807b086e5a9c78487df00e23adc452847920523c144508f7701725cf499e8f29099e5acc7b04f09807600dcb404f019f9e560c7ae4ef3ad4a5a9a761d0250bae4db49bf9025065e4d4481f80e72d46057c9ec9031009e3b0c78780372c993b0e812832f1acf17542ec96a48153409419785d50bb2359c0548ec32d4a3c3a3f2c1050fc93b0e812832f1ace02a4391871b0f3e4dfc9a885d50bb20eb421b8f091e0a3c043bf859f0aca30f26b3c5d50bb6088c6b38237046207dc7d84d67844617542ed900d045e07dc7e140a99ace4dfc7fa9025065e4d449ec80a926fe037c01b90250baa0c44b9790308153409419793510152359c9bf80df006e3fd49ec92eb2e5e3ff2054cd6726fe037c01b87230e361e7c7fa9025065e17542ec8ec31de63d141d68311081e40acae787ef01513bce3bf8c3d204a17542ec856507593b0e6b3937f016a1c8c38d879f1fea4094197935127b24bac761877f333630f2761cec32055359e9bf8ff5204a0cbc9a893d90baa5a8c795969f1ace4014761831120553b0e11b937f01be00dc812804f2b9e1fbc01b87df100217542ed85d92b7a0eb4047840f0172002409481f73489359e9bf9025065e4d44b51904b0b2e037c01b87230e361e7c7fa93d9008a1cbc2eb859f20061dfc11b8f790a9a5a64814804f2b9e01c43f788c12d62141cb0795bd1e5201ec04796b31ace13fc7798ec2ad63147cb54c4c50b195a6697590249ef34dfc812832f26a2037c2eb96b12d32025c01b85d50bb2573c3f797209e574dfc06f80371fea409419793510baa17641d68311081e064cb58809701721fbc79595cf2056167c8144f2babf6)) (q (ReplayFast.packedGroup 6 0x26c40b0807d002e006c00e808101061b4416180730d021a0c067999d00be0a8c1e2836133d20872579c39b09612aee0b08af314e32d2455d874d14e12bce0b08045142601cc3588ab493532bcc4ac89a393161d0c35587ab124e25d4974801902c2262c3a1807f00fa0204041996112de259c1a681e927c2268cbae89a89507262c3a1801913aa2a0c3f08a5895e7010c020912a95d71ac40394a7180860114522c6b30bf1279e35d86e28fc30d64687462d85a6645a258d30b13f64bfa170c16100321aec3608b33284a2cba0b0c019160a05841708a5f2a062a22170c16105c2006403f807d0102020c1a68b61125e249c7f292e927c22c8457e416185c20064582807f00fa02040418161069a2d84cc4892725d2612c25886172b9a2b62258c019160a020403f807d010605841a6875316c2249c97487bb06aa24b4471892f1fca0b8439c99890b9a279c45687810962243c16697d71489058617089e70d56006458287390ea609cc01a8aeb1292294c12a955b125e24b44938fe51086238c974862d16022d6452a8af314e21aec313964b0f06574c0b087e096b317349e38a5895e71ce40228a59040e293453299af15e52c0631688e304aa1d4c16881e9288a5904b0d883d31c12bae17085cd13ce0064582875305fa259a520c03f008a28d620285632d7d0bf69858325059e628a170c019160a1ce43a9807f008a02045ac8b61125a238c1a382fd15ee29ac520832505c21e1217ecb5900322c1417e950312dd0bf65b0892725d224b4471941116c62d6400c8b050e72010c0228f290bee17d438b871d0cf61abc17e896716c224b44718b5900322c1439c8753146a3a843c24a3596b2020403f834716c224b400c8b050e721d4c0228a5305c3215419282cf2c7e0b8425b8ff885fb1d4c52f8afd146a2c043088325059e63f40fe87850ad20bf42828133099613f45754f2996c224b44718b050e7200643a986170f062d644b38ea1864a294a5b1c9e70d562c1439c94df13ce1aac58287390f5600645828b590ea624b47508b631de32bdc535805b15213a8649688e3125e23bc00c8b05276a2d6439c87530f06241c175896e96c7173c02180450c2e187c2fa86af14e22c04cf28a4696b3006403f807d0102020c1a68b61124e4ba49f0808100fe01f4041834d160a00645b0892725d2612c5ac8b63310a2b625b1cb050032020403f807d01060d345b0892725d2612c56a4b6193ce1aacb698b0496b3020403f807d01060d3400c8b0531fa612c56e4b418d5e17d24f3c9d913a200645829503139a006458287390ea601fc03e808101060d345a089e716a31aec34e94e693cf0064582875329e21ce401f804513a627744f384050d6264bc21f8af3331a117cca74b41810201fc03e8083069a006458286a92e8e1b1c4ea4b0593d22c143a1801900fe01f4040808316820d3453a875f27062a6a5a0c6ab168229d400c875f160a1d0ca7386c715c12d063558b050e86006401f804506c21eac49789271fca23d497493e116ae573430b8a491f4e2d2cc428c4f0d764f3c9f286e10e12093c341869508be1f7421f8ae107f62af2590d5cd0c2e27647d38a34963b010401f804520ee60948a34a958af251a2522c9e5148a2a360f495588c17182c97f4a4d8aea612a4dcc5750d8e539a472c61f16891f1639c82dd2d5d198e2e6940e8cbf1a743d743498b561f1200cc01926760d22307c7430d3a65c226cc69d1e3912d68ea91e922410d265858a4d003227b41a48b51096a2cdc26c85610c1e0714c36460f82ee2a7c168825532ca4cd226cc1e90d562c2c3a5807d007e011404187ab125e3f94a1b8ac10ac61014b608444896b27b40f486ab0e961eac49789271fca4f1497f8fa7286e2b0425a8b41311e2b9a25ac6170082007402180830aca50ac8948ea1096e1b543b4860f2416149c1e24349949a27b4355874b0036010c0228a130e9a61a42fb8b610d66185c31f8ac116b21ae43d5892f11ea1aac370846315cd006600c89ed00322c2c5b18f09149a0d84040807f00fa020c1a6873d0d560d2425a8b590daa085c3bb95cd310a185c5b09531125e24b447a84d916422b9c35e997105fe589459b8b410d2a667225acb630086011425a86170c3e17d43578b60896b2d8c39e8081010617ec1b084b50cc21abcc488b63137260543618ae6896b010c02285f70bea1abc5b099a92a610d2600c8b0b16c63c2454f8a4d05a21aac39e8043008a02040418b510e9e17340f493350692198c5ac865f2b5a1d5425a92028cc72d44355836116c61cf402180450102020cae68ef10c2e198c6dd8fdb05860c84560837f03464daa1a4c34911ca61545ac49b9a61627b200cc98b13722a3447e807f01060b5cbea853912ea016c03f8019028e01040228a6309321d5c28491512322413cc61856514aa4ecc49682db30812a3647e807f003a020c2cb853d163a2a3426283c5152a016c52c8f29299229b2794c5131e412a56041801d098a0f142898a8306ca4fcc54a8f21876e4afa546cf2128ea2a32790c8fd00b625ba58ec8fd14ea01fc03e8019003a0204041836526664fcc3b8934116ae0f240a38b1d0a0e2b841db923123120bd49454f1d8ae265a278cc3b727013c562498444896b12d43f44f0f8d461aac4f14f0994f22c2c5b1805b153d342e3558d0a9e07) (q (ReplayFast.packedGroup 6 0x745358a7514f2294c53286af056a62443a282d114be29b438b849b0eaa402c1aa932a8f6317744f289f531b2273452f87b114aa29044e949f593ca27d44b3801d153e09644f68b0b003a1a8c5798ac114822cdccb18ae693eb007400c8a2131b227e24f2c01913ca27f450e805b140d2796040807f05ca0d1c4b389e515361a8c4f4c25906ae67524f2c325008647ec351801905ca4c9cbdc89d093c72b045798b0a93bb09444eac6c5040d274e00c89f914ca296453586ab04a2658a4e0c01d138123963b983630f8d0a0e12c82828c37186c47249cb8e9254e24d4c01904b209544e3499b84024e2a033c06721da43c422490ea8c37189c30d8b54932f1a9c77f498b85a256a24a9c2dd2269252630b95d2882700644af401d8032257c00e869d12ea05861ad8160840f1aa42e681e908264bfc985892f1086081c47d4413910224b49854207882609c20f2c6cd33d1058612c99de803b262c00c8743003a26c410380730d6207940b089ff27c629fa0f2c207008a284c02087b1067a07944e589e32b4e0e6c8a482dd24e50796103804514261ec419e87430032079450893e3152107969d9892d11521d0c02080452b4e0e6c7f08af303ca452493986172c021e8408498808f6329ac4e68af3144d0d4e3a1857b32e1081e00c87b106a61d4c3ad8a1d14922d5c1038abd2766249c98f834d15350ad635782b4840f1d0c35882b515c22d2c1038a4116691ec649c87d72a810d4e00c835331761ee43638a0086a700644af835b12e90d361ad9300803b00741a68c4f2a062a5a1a6c019003a28649dc89390fae4ecca1a8a7085c309643a180730d32645a01ac043008a1abc2fa82b50c2e1f645ab401d803a00d215ac043008a540201ac0190e8665844fe401d803a4ee449c87d7276600d415a80730d6228b215ac01d006a4ee449c87d7276624fc3ed803f008a28b452484050d6266bc21f9a09331a28c422f9940806b4ee449c87d70ebe0b9403f808126160ad41a3803513d10ad69dc89390fae4ecc985807302c31ac44e940359276238c3a18041008a0c943c28505331a158493e401d803a00d40b08b352a062a3a0b0c75f00325384500875f29e21d0c1ae9595059e3bca00ec75f0e86006450c8b33003a291a01ac77b0102006400d82e504321d0ca1980730d32058424d87ab124e4ba49dc89f5059e00d20b0c74300322834597835d276d00d6040801900360b9410c875f125a31c4a8e86630af62b745708045142650cc5a2401d86ba0b3caca4019803a262c00c803502c22774a7089d482c300d400c875f0eb627344f282b500320584bae8f0f0f610ad600e89dc806b00d400e816100321aac4a982b50ea21d743af875b05c22c9c5328b0f12922cba170c0190eb61d7c3ae875113164c2c49393c5317e29644c58019317e00d45688161067a0d845648b0515b10ad6355895305c20ad4207801d13160d345998abb09364c2c496866305a22a5a1a6c6ab12a600744cb80190d76262c3a186ab29ce007475780191316538424d930b010201fc03e80830d761d0c35594e7069a24b41708a59059e0d4c4874953803a006451e93a514610b864c5801912a60b84a8f899a93470b3c331499b85c2254c01a898b02c20064a7898bd0ea21d6ca7e8ab114aa2aac55c894986c20cf458242e192a60074557894914ca00741708161067a0d843b68035164e262c00c93b3124e4ba49f087b7165e1d74c139633161d25264c5801d12a61d0c00c82e50ebe25245a88b3292b32124a98495392a60074757801892a700644a986db0ad200740b0807d010629dc24785272981254e00e801912a62ccc2bd8adc92a7020403f807d01060d344c58161003201145098f0f1292126c2bd89d514b200643af898b0e861f8451582cf261624b43318ad4929301140b08a131e1e00744c58743003229944ee87e1151d00d600e80190b2e00d44a4856f1666254c15a856692a700d400e8b33058667fc4ee49498b2e007403e80831292159c4ac848d12a64b424acc949003a262c56694fd1549254e01a801d13161d0c2308aaf33622aea4a4c035003a262c3a1840f15761a8c15a8b3332e22b7215acaeb02c100d64c580190b2e007403e803f008a020c36d86bb0d3a656c497892711ea4f149748eaf09264f3c9f087bd0e160d5415a803508ce2b345418ad90a864f941fc8683087d00d600c8597003a3abc01a42b580fa020c36d85970926007400c8eaf1316656c49887db0d3a01142b382b5163a11bc95484b70b410ad600e898b0e862abccb88aa4806b006434e898b32b624bc47a99530c2e1aec372823512621f6c49392e9006a4f849de85a10b4a0f8c28a80e527a62524ae68952803b01f401f80450106007436d82b512b2158c78a497d8c2e654a4acc9590032262c3a1801d2a620ad44cd807d01061b6c24a892f10861a7435d8043008a268c4be897508de095413891ff1f72104c47d42b582c226a44c58273008200fc02180450b2e07142b092113186416485991ed01be055c0dd8825000a213c941833d06ee5c94cff926525ba08d415a4b058a4e609c3ce401d93620b0c00e8959034667fa00ec16113620074580c2c306c23a9a00ec01d13622c040b080730d060b0c368807f00fa005c04080832682033c1514b0182c22904161807d0106190424686fc803b) (ReplayFast.packedGroup 6 0x2ce00b80b29593005ca20433f802e0cfa533c01714cd245600b89149583005c9fc4abd802e4e72489c01712252aee00b93549573005c9a54033802e00ca048c01701212ad61008ab4881b089c1199220816302c42064ab5a7164e7c9c24ab1843e542c11f87a0955f1b5c369821a955723f481b4aa9802e0fcc9f74aa58ed659ca45ac6c311690eb602783ac941b0bd450647e18d561f820f6c22903d92a7e35298669537165ca0e4a978e8e66c2548c2d71b392a3e2c3979e95131d14abe4a838e8665c248fc463123d07ae3b881ea94ff09546cf4a798e8a68fa53bc7b52e390e2e344838a94eb176ccf14a718e7a54a2260c747098120ce39c981e85cf0d5c1734041829e0102147c28f106529b63b89a1694d7012c8cb4a658b1267ba0b5c16b02da1e82416c7471059137635884dc94c71a24a8a4a5f8eee5f6a52cc7491b7529563a4969094a71d14c5a4a49890e572a523ce4700d9290634f983681f3005c1fb824901f128f6b6e859d308904a611996c28083040c0944003882a5e1c3f780b9000600340204a31860e52aa1d6c0e7075928b620a896e9113053c08184d511125a6a515c7d7260a0b44b09866b0695286618f831702365f62508c77530a50ea64e28a11133e009403d8987134a28644bf83a908c226341cd92a8943328444d28987133e28643518a2b136a178c4d68a2d13263c744c64a2d880a015c02a802500f201ecbc8952d0cf655da515ca1114321014012807b0d6255da508c987142228644bf84050d6662240ca97589423267c2ba8a191422164c4b5874529a64bbc282892714424ba452689bc9443015c02984a51441289e3bc897294431dac27f4a1d80ae014c25297789433164450c8b4316722ba42b68a109433164450acd6325b5284602b80512201239e5bd8b6f076e2dca40ac92311ce418a186c30d0e6907360e68814941b09e411395e0940f500c0974a019402663461e8507184d28066088c0d0a1a306227ac16709de0c240a1814909ea581a143c01726de4e82022c6b103ca50cc2eb8693284659a4022828723a659d24ffc64526f527f600b933093f3513c06880cf0926123405586d12ee127d6b8e98af0ada30d24f6c4d52e0d11e601b847893cb03647e449e382b2037c002936293b3426485b877f215d22263fd8889019200341dc49d587b200f4073815d0fbd274e01b80d70fa9274606f80e72159273604480870cc1271e3ab86bd076e187c476c60311da11524e0c3152a7a0c624d8c7390e863a3a4d4c73913071d146a249758afa30724b7c0df1141259e1ec83e12549257e01c803720e112b647194110eb20c94bdb82f90c2e12b248fc3fb0d7a1152432c22905e20cd4432813c92031a8412882ad04d5217e12a82d103d21d24353892f125a249c7f2884310aa4c7c97f826b107a68fc171835107ba08cc0ac87e48f8b0d6c6264721802e02449fe82490f35190e00b80fd265e4ff43cd461b8daa5d74bfa967d07c9104e357864b2f1d0a3618c828d06350c1600b80530e4103361768e4c810743dc140923481031d0ca388ec480fb00ac203991f1e2e110a022c6b10d9a11fc021c6430de9010601e841507b252fa01fd40b27ce4bc200ec44b258d006e86e92490502487200cc0cd220d005e18289c112ce0064020804310be104c9f9801d003601f400b89ff142a1a7401f8a1d0eaa45643e292148037010c02285f72f8217d200bc01d0036020400c89c108264fcc10d80cd002d00764e0841327e6007400d80450102020c32e86612f8e19ecc3440cda53a0a0491f407d9382104c9f9885f060a007430d807d007e2d5c30c8b4a807f104c4e0801d007d01f655c86191569005e209801700fa006406690e70036020400c89c108264fcc10d801700fa03344b380410086435c86790bb04f20b7486e837721c1104e4ba885f0d3a104c48089e912cd24064e0836312dd00fe03e803f008a020ca9797c70cf61a24b0184430b5a124a182c9830032257c182885f803a26c213fc69f04fa09fc21c98e712010c1634f89670e8a1eac231869f0d960fec03e8083003a103c24789c1002e00640668967003602044978927113223d437286e10c2e0c1422b8f270762639c28c827504364352182c4630d3e0064020801b0086020413e827704f6639c7e990151e823ee410c830505ba40023d8c2ad2f910b8695985df24210ad60cc926480ff1a744f4407386aa5f1a01ad62703d24c7c48f401d803a01fc03e80450102020c4b38035142601cc35882b531b227b44f19404856b00d44b38019056a271c4e6932713b2274416782e0856b020400c801b043250cc03986b1008a284c15a8a89140e2bf457b8aa91352275215ac2b528620d5403986b10d32011450987b1135267523d8ca9115e629fa15ac01d0032288453c8a9f059e50ec1704035806a63644e040358f62259c00e807f00860114040834713a600d45358a7514f2294c35782b50bea633c1688a5f14da185c53185cf2b2500d64e982cf006a0c947788759003a01fc04186af31223c2442f8717329a14f4cc6927e93a7274c16780350e7e279201ac019143a2a6c5a5940b202e00d24f2c3250eb2279442fc0190086011457b8a89140e1abc15a85f506ae2bf430b885e93cb1d6400c8043008a016c77889fd151e1abc15a85f517be126c30b95c693a7)))) (q (q (ReplayFast.packedGroup 6 0x5dd4a094f4186b62e3279fc05300aa0c5279cc02705b13cce1aa98e49e57015411f80909e530b3c3cf4ecf9d425f8c1d38ece825305740944f2783f658bc1a187a09e3b07540fc403585a200d253bc59714ed3b4e6568ed331d6381278bc6bf0d7a1ae46734f158e8e1d2c6b24d21abde4b4a682cd0508c6339268bcd2106b2345a787c089011e0b2a784d1a323561b7c8d94a9b953615cc2b78c1c9b3f43ec71890ac98df16742cd92cc98af315c1ae8c6e98ab31546cf4eff86b22e7277ec35b06ae2f3a76ecedd34253bceb3e81fb057a0a82778c1af0b453ba630c98ea9d9f07542fc4acd8c2e2b32305c2d131d6589c30b886d10d61e847f288550642182a762c94d181630fc2b88c28929b25342ba857317f939a611b97328bd739a42f54eaf84f60ae2750c02f00620b62731c56f0af6324253bca770ade2ffa257c4af0f15391e047808b0a6917ae2f58a9b1d9d36ee2ef83dd2afd35d668e82cf1ae935ee6bd82cf1a45367e63b835718c531561ad835918a936763a2996095c30d6c52941c98392071c5708b450a5e16f437f4ae18392071c5708b45090e59ba6b4c489090e27f43d086f306fd23262d289290f5d180eb1588c8898f1d5c9c788e32a7e180c26387809a8b1b14c604b638e7a67f25b0c3250eb21e125afc219047a08fc3cd4b598ece402c9f99a250f352d3e046950892b32564c4d466385a2198a1f8c15103610e261f8838907552b962ad811502612b1606f88f6954f0414d264a0d941a5b6a545c03701c24dc2543c0e3114119be337866d31d91fceb7884150fe52a0602a81d1160928ce2ea874d0e691eee2b78a330f761ef4465954a8ff300e40ab80e50fa9002e11395e10ff2031c004800b1ad129860b6970a94bb035cc228e3094af0d6cab14a49afba24e23b4c7690c7e28e63a6879a946724fc498856f261128be36099d2945327dc2bd8c4c93ef27dc5148c39180a15dc0f58c22945315a4ccc4a1f87fa597497749f78ad227dcccc856d18092816b7080c28c8b083c32298b893f70fd424a49f78ada15bc60549f3855a5fda4e7c02d03e5272617888f6932b00dc01d803d007244a48398437224906f60e081bd168912fe25f89c9132a273a25fc03700761aac4f984bf145127ce3a2930b125a215431d8989150d26563a298831311263e34e93b1313512fe12a84bf0f5d26263a28d4492db192c37a495d8ed6149ca234957807600f43518b5892a31d9c3ce494b81ee123a48bc3ed091d23c619485c091c31224a66463b807600e45b044bfaf7a09c220dd3990f550bce47088e884db00dc01e83fb0d3e118c20d406592224e7c9cd4001936e27ec0008065137e269c01e806d0f4a4cec3b389a10e9a3ac43cc879b0a0a14bc293950b07960e944c7803904da2b145028a5d076e0804896426d8ec2173c01e80390e86126425f88a70fd209b452b82cf145d09b601c83b72295019603289a1137e19443a689a70d7200f4036826d07960bcc4c085850ece4cec3a6863b0f3a0cf44c7896d12ba26544b28761076e08042508745111f0b3c475463b8ad2185c282898f13120edc24c891685e71d9c99d87a50e9a185c34e952f06c60bcc4ae803d00da00ec01c83a50c76223c1db91270bda450a447ca57145e01fc540463b94c228e403f8a8a874b4d84bf742f3aa5e0d8c1aa876726761e7419083a512da0bcc4b243a5807227dc4f98745059e67ea179c2cf2a4109b63b387a505e501964d385cf00ca09b44d0864b135d0bce29381eb0b0e62aca1e974284db26843b3874d0f321e6c2988343135e284c35786cf14921bd2032c037007600f45a7895716be192c3578fc700ca27ac5728a1f157e1aac12883fb31ce20fc447826d2fa2106a000c001130105ae2f691b880cb1d34325992b2f462b042988b6280c715942e2400193f600044d04061893652cca144001934e1b043ad89b70e9a28cc1db939b127a23bc30186171d62000452e893b11521d0c24c983c8003269c4db8a33076e1b043ad939b127a23bc3018617127622642be9a0d12a21d3401b8039156a00044d7891f00c22a9c4a586b3074a55d498c90a9229610b40b592bb0dbe495c5688a0480c322c424c82f330f900064db89a7076e1b043ad939b127a23bc301861713f60004030806500c600dc36d8a130d5e3f1c31d893711e242a43fa96a1018e43d2566c3210f41137e3a28a9485e70bcc26f4ab586ba2ad2519c98f12a31d6c2938a3312962884a7089509467149c3b594470e9a1e743cc89af0ca20d141a18091159a36744ac87430e8a28ca6cec03700724f842b485c70b8603dc0d490789ac71dacc184d45807600e4c7a4d0f85c650b41384b6191522154c1e871305c527ee351943513f62d825b1c3450f4122ae3a1849b307a22ac4488037007a1aa4aab4b61807600f45acc7410bc92d5e178984096ab1d841db86c30aee0ffc25092e708a9005e00b8efc9697005c9ff4b49802e5f9a5a2c01725812cde00b9734966b005c98a4b33802e3ba22f8c0170be11bfe00b86fe965f005cc084b27802e60a2590c0171cc52c7600b98de961f005cbe74b0b802e5fb2241c01709052c1600b97cc95fb005ca0a4af7802e5e32189c01706252bae00b967095cf005c9974ae1802e59b256ec0172cc52b6600b961695ab005ca2a4ad1802e520a566c0172951) (q (ReplayFast.packedGroup 6 0x40f28f2c96723ca593292ac08f24a949ce04480850a71423e01e8037211d49ae1fb866124ab022c29c524987a60f8492a5245a672482a80bc169202d0f16a68851930260f140188218955f07445575235b43a10fa918c46508ea3002914c173068d439e0b490e69ceb09247b0486589aa219270dce1b1cea386c2318e3aa44b15dca3950e78f4a0514a8687732c0d38fe313861f1c7d1e26a688788a17f42fc873522387d20f2a3c4c7a5302614648e993568f0f1e1c380878883a7074c0fc4185adde5bac0c24b4d819e00a40558b4ca4431b5ca50521d9e3a5bb451952178072055c9e951e587ba0f5c94f513782ae057489b40c7818e09ec13e9228a3b768449b496e2a1934794864845123b548563f7973ca0471a7481150d3809e013402490d2a313569412094db0e6945f60149188a0eb00e401e803720e941a68349214a2374ae41e892aca07b013c81e50e7a1ce44240a9911a97df43545f75171809e012c8c351638446087c7fa50a1a2c605440ae91710dbe45f2847d0a1211d457e026804b22bd41a60729068a42b41a407480e1210d41ce01c803b006e41ca905c02b300d480e0ec830b05b101a616e8068a3d347a4622861f18814406880822f046e483a8ffcb9f17922ee45b48bc70c3229fa8c0cff527a545e623a846713024f4a8b5d16b24d646041789228a2d747fc8bc82eb22d547fe17682f5244147ee17682f5244546ee17682f5237547e65bc8baf172a2f1c5ee86a113d147ce6048bd318062e945b7862714fd23de17688f6a3d3189ccba51b384c646260168184a28b00e401e9144a2d31a0ccd3516382a205748bc497b8ee62702136c97b04da260255ec233044e46ea090c1211579458668290d52b913f46073804b02a25ce47e8514381ce61aa4b3c0e70366208c41287e3075a259a892c03d01ce4492885c04b221541c60729070a097412c838512d91be5a3a85fc157217d111e0a884470361412e074904aa14b07cc01883c49faf02549b18fd710420ab4ab550a1a14a1b7c8505127815e00ca78ecf1d03f2176c39a512587b2593219bc22f05ba0cda887cc5703092d5e16e8b56a217013c0269168a20347e411892809a43015411d809098df31bc69050f1846208ac8f950ed81c6039c84550eba6664b8a84cc0e72131439e0ac8157029e4582870cff31fe21cd286ec0e724b93d860288f60945b468c84a8a2d24a1436eb7580c2a1af07042494ccb9dfe332a199c2f10665431e86392d507ae4aea863c3e107a64b1a835d0df2b624252834d06901be039c8485069a10a038c8e05067a0d2431c06b90849f7b3ef4833906aa1ab11bc2338be6a0cf038c06e9066a0d7421c06b90c89f7b037c07380d920d5004e1eb80129ea73ef47a950cfa2ba463c86096d9231529760a88a5ca17f05740a8910a81d701440758090a1775414b50509981b243ea838d58d2b12436a834c0df01b241a2374c2ed308106fe0df81c301211b9e37486650dcd414e34e87392b45414633f869108814136a1a87412b213f2e0ab8fca866f0564aff8336815b098405682a29a0b1b6cb3b8d0519b1412e06d90c8a07f0f4c95e4a0d82a2283281ec049217d40de06d80e120cd40c601380c28277040c09d502587c64afa7e5c15b029e458a064cfcb019140760a8815f221d0cbe027832ea02f045c0a349d59042684a43fc80113a920163a693188fcb3f1c161805e873b055cb7187e5100a001c43f839ca02b012c01c87d5101614d426288f2a01b0fa4275900582d214ea801c04f27a540060b8970a99930d641ad8cc89ffb165c53b89f518153c7e1ec8f1e8b1f1e943d3858e9ff319f4346843e861b0c340a14ff59fea3fe411a822724493fe67fa9217045649127fac229046e08cc90e4fdba44e089c9234fd982ba692a7b9c169166d3d5e11d8218819b053c1768813019938f65dd835d171138de018967894b30b4453f98f314b1002e13d800a861b138c186488988a2222214bc29729e51fce7b991b08023054c43240099eae12dc00480110fe5387670e8e271c7a623c71b4fd3b0121cd20f8c45103e13f3696890b3082a4aca7e4d0af082a4aba7e1d9f3089a112487a4fbda17a112c8a54fb9845e08cc8fb400387b2000a7dbd0bd2296455c2288f53a27642f488b9113225e054c7a948c38ada143446195729f5f07945ef4905920a0bfa7d2c6c32c513e862ba86c70d52095429b87af0e124f1c4974dcd89425274ab94d6981ea67725a5cd69090e122448a89fd058e0dfa280c7450a012c4e12a870690f31aaccf0483184aa4c723f8c6950d16161458943bb80a22d2a0f8c0d7111107be1c1887910fa575c1dd4069808220143f8883103e207bc0348dcc9f2b074c0f94835846e00e40ac95ce802720d444180129f2303dc1f6970c9ef3040cb474f39878214a45734ebb82e214d2630cc6118fd32ee5e58325189d31ce0458eba83ab17542fc9869005a0754acb4c6198c231cc1738cba915f0edc48688af2701315e0148f3898ab315462b4f7783b208727bacbad17b62ddcc758c368793515c75083c89ee746ac2ce919e9ee3465c17692849a330b441698d189b531d7c3ad875d1b513da62cf91aa9ecb0d5c1ad8d8698af315c6404f6181de02427a9c2f12bcd3d468e4927f0b3e49ea7a5c5ed2c5d34de35d8d369e8b03b4077837e9e87) (ReplayFast.packedGroup 6 0x27f455d94591f73258c4d6820112e52d5e82591c522ee468c86f925724ba5ed4a0696d888535ebc214421981e616ac2d981ac81e71b6c9929a1d01e5075e0eb8218908f207c41087f51d6e562c4b7906e81e714cc3b3932533e2024c07989fd07de65acbfe836b0f8d12ae36f910681e71b6c299933b264a391c8bf809305961d9cb5080f3034a0dfc1b187c316ae464c2c6853f29f21c74255879b2dfa0fdc30b83550ece1b6c7e992311f7218fc30a8f7503fa119c5c5884716dd3ee681e90bf2096477c32e821f335617b488e8f53104600e47dc87e281e7391ccf8853301e606843cd871d262616328c9c4050b1945fe04984af0b1945ce83492eb1e1234143f6c1b10fda25ba257c56326261114c4484ab07de53fa0edc263006200b40ed84aea28b0684bfe4fb99f723f6a31ac7430c6944c68d09219238249044e49172a25f476484591c5233e2af478f43c980ae2cdc1e489fd29dd2d4e38d87310e5e02ca090cb53024140de0729036a23b42fc0d880a6a21b05440ae917ea1fb46648bb86df231d41c633d9948a09741c482550e7a4ba48dc93d918f21ce43ea878d1f5225e48b4913916f019b0b7406650e781b6054c00550db85ea0bc493750cba30a45bc175917ea1434a8c9f9509197de3f4e8f391ab231e43ec84c8151021602747e981b0a11f2fbc9555087867a0d8c4bd4b578ece5b2ca86802d02320cf41b18b569d9f1e6c9b097b095270fbc1d785350e9a2a4a753cebb07ee2d7e2b380c88e430d94165429185224b8a054c0f50e41029612194da81271b6c049854b014a05b405482ab0a66495493985390b5653441fb83ef2df6069416588fd06da0ddc99997ef0e2e00b40f9821d0bee47fc5af919323f64a5a5afcfcd17ee187c5f940a9814a05b436d80930a962d7c2cb85b30b565c5c05444958d3a3f3424a40a982da14e41f781a525d63c247538eb701513a9e6828fcd12dd341684a90b70dbe42b25afc0930a6525ee47e897a814b029404985ab0a652d5e5558316900f1e949f9876f268e185414c95b72405044e0899134814b1b6c04988070a66495493985b3035a6004acf82cb005202941b688fd0dae0aa49f9821c900f1b6c049854b0a6616cc403876f169f49ac0644807a4e61b6c0d680c924d64fcc99983631a0a030a3f5c5b32bb5152e1f985b1051b2d3c29d4115a7e652941bf4113a2b21b7c8a740a7a2ce448c8e491bf16ae46e2049c0930352045405396fb0b6216142b4836d0f4a05b4098876702261a7401393db005a06942a597c727e61a1436b9731051a0f1699f80839f9a0f145c48083251d029e3b380930352045436d8e47264a029a08ac6db022a16c424546dd82a242cc7eb9102892b2e8c5e897b9171107b68e19165219646f48e3827b03d9045604985690f4a12542c286dd02da04c408a8113019240ec3c546dd834a152c7e6869d078b0f145f38a8317d9152e0b6980d005e04c224ac0932df605b43b387a514c2391c9928535166e0f3c1fb819d034a2fbc8b892eb24ba423c8348b5f074a1e54850927904664f4a064d2d124ca1b7c96e4093812614c429785ab0b6216cc2cb876701920aac0d6959f01ea0ddcc0090db1a4200ac014801f004e088c12482412dae5bf439097e93026561c81e871f0e9a42fc146836d23fe45ac4b391652376472a13bcfbd0b2e422487e91dd23aa474420a888a8193024c2d585b10b66032496887a504ee499436f905b2c1a4b7213bd7c70d0a439c3ca837e819306b4ad7859725a256241e292650dba47b488191af20b245548ca809d02ae2c540828f2d2f6a5c1caea874b059e207c3b2849904ee205c41580c92fc205fa1e2cbfb08c62fa2063c3f30929024e9928e470ece1b6c0538093034616342a586db09164c943b381ab17de031c06888fd0dae54343e3829920d20dac98e40c79d4e163429f8e4720d24c94cf887a50fd6201c06387971d9d031e3b3933320d22d7c3d28f0921f6012404e90870f2a0cf41b589fd0e6a0f141e784bf1eee031a843d0691d9f42fc7674807a12244c440391a09fa74f540bf47eba0d22d7c97591c1223a4674843878b020a1faca6d91b49d4f54341b18ea696bf1b6c2eb85d5344640b2049c6db264a391c3b38093014f4ccc16540938b1a3f4c36d848b264a391ccf88767266603445f781ad018600ac01480270126029cb7e980d03e65fa42ad91450e3a43c43cb837f06c62d7c8f39071263143c681e876725d643ec28c8eb10f3641c410e836b13fa0f3c87880c7a8b2031c11387f52dce1fe488650f1a4b645cc87896e69fa71d9c75d83f706de0de43cd87c70e3a1a242ad4ecfa15a3f5c87d4e1ba61e3b3c7e94d05805600a4b7e97a88037341470d99a10035273e90e8245139d4cc68628fd721054cbe0778720a64f0dacb17879aa63b479c98cd18f235648dc4e4927aa62f1854d1a53158e82534a32dcbbb177a2f245e2865b17814bae9a491c4a36b09a48da52e78d6617ccc218f95085149f60a9927ca5832fec5fe985717a510d6bd78434a57b5ebc94f52ad888a00ac2039754a55745ac5e28bbd178213645df52a5a8921572951c36307894a7e33e868d087545a633e868d088536663478d988f1314643c494d522d10486398872f0241058e0878162a5171ce4a5d4befa1aa2fbc2318c00a4fb0bc4005503d8096))) (q (ReplayFast.packedGroup 6 0x15743c8879529d2488ca978355290e0f142cb83632a1a42fc0d685b720d24bac8b980b108c645c48b18966878b1b6c2458b5e8223006ca42868900ce1c742ae87912a5e0dd41c68ea701e716e40644067803654bc1b6806681632f9c5c58ba517a61a7cbdc406781e606b405885b7003653a43bd80010a6214bc2cb94850d0a19ec911952f06aa521c3b387a50db641a41b1836b2c121e6c70d8111217e3cac068910b022a019c7e190c922621034b2683d1234e49d48c389c9245d04569608bbc8163006ca97836b0036391ca7494872a5e1d9c3cd861707ee14d40b48363043e02c2079c01b2a5e07143b38ebb07ee03ca088c0ff346a034c0149868803b0fcc222401b8036007408897ee81631b6c2458bef0cb6020e8c7923705e249ea00dc01d032a0074041801b24e65222041c0830036007436d82a9022a02c42d88532816349ac3b786d30bae1e94222830129aa02c2180c4450d6617a4c4498f8822b006c04182a90db604542d88f5e855315942994115803a006c041840f022a0aa41808597088a535428c8fbd218e47a496a90b7220e222c96342a98fd606341f78444822b020c00d801d2dbe1acc29992550b2e16142d985b10b561e24afc95dd088a242c1f7853902e60aa48be8115043a23f410d411586da0452154c6db0f8e25ec38b92f9268a0aa46398115a5d634147fa80371dd102c61fb94ce81070074180858522fa482cb7e85ab0db6006c2a596df078a4954939980d01061f043e1836506c60db4a628b4e810741d40f985b30d3a16ac2c285690a0a1b6c9f9811501060aac1bb82cb217e25ec999821d0e2e17dc0584083a7e60f2410d8082878b5224a4c808711fa0d949148f448603006c2994115a7e60fdc9888114803700740ca801a84ef431c76740af94665fe200dc01b0a5e16ac2d885850ece00743d280af0f2a09dc95e92ad300909de00d801d0b0a482c2d580af0f2a16c4c06836b0b0a1d9c2b487a52f8e1a1436b811f29321a742558735221e0c0404140af803614bc2d585b10b6616143b3801d2dbe1e9436d80af0cf61b4c36b87c32bba5264905980d06fe09dc3c881d528c509de34e85690f361c7c18c83c4816340f47de859723fe44048b5896704ed02be2f3874d0e36006c2d585b10b0a00743d286db24165fe422280b126761ad405791b30d2d179e3b3879b003616cc00e96df217e14c429785ab0b6216142cb87a50db6482cb7e81f520e6179c2ea8f5d001e2374d23822323da01b4b26912507a240a22f3c01b2f8e00743b3879b0b0a1e9408f84ab0f160d8c88741f5848a0614d1b98f90bce07d4d23401b80361b6c2a9d3253439154606c80df20dd0b861708b788a9b0bc48c5443d96f22d945b38b6b16d21a6c4f442e185c24b7210cc18b06fd006e00e8195003a006c2a6858c8037006c3d286db07ee14d4278801d0ece1e4408f8ebb043212ac3c583630f864cec723910f0aa61544c44843d0c92477a2a8c6db003a1d9c00d879107ee3aec29a84f104320d8c3d2811f09561e2c99d83551d42603424a44ab8aa24b8210cd33b0f2e31cc1bf41d7a4f20cdc9034093a7e667044bd400ba38a43346cc9167001646fa00dc01b032a007200dd33b01261d9c00e96df0db6391c99294b11f7a4284843801b03ae086439087950955006e723933b21420074b6f9087264a52c40498fbd003608643ca836d095742fc8509223207a12aa10cc76706d61e6a00dc7671526391c99d858d21420074b6f9087043e4c94a5887a50f8e19ec342880500361e54847401b8a9a15443cd87350c1a0ddc00d8fcd34062db200dd1610035075ec5487c70a9a5772079c3730f35024e0c5801d812603cc2d885ab003a075c3e082190f4a4af44f287a5257a14bc30a81a51ad1259e4b3964d23ca446a774d03d218e4434767d0992c9936668e4916705e246fa6b4c44516af0eac01797ee93cb1e441d246158e9a3b3a0ebc0f3003a16ac2d8809303ae0862214d7b3088908660b6853907de069422241d78b5616c4be38121834a577200ec219012603cc2d585b3024256bc2d885970f4a1b6c02c801d0f821f0c1b2836306da0daca86904b217e495425583f724d6552435981d723a65354cd541d78c2a58840eb842923da06d440f88210fea20044f2927b229e46acb66920893cb01644f283d92b0e4994094928293cb469495396d921e512ae85092eb0226488c10f8039218e460200ec2190126030407981210b6212ac15593f3244656bc3d286db24aa49ac16588fd0dae4ccc6cc871725ce47a48f99107003a4b52255c0f327e6488c10c95af00b2024c2d885b30b2e103c36d904b06fe3b0486392eb022612ac01c81572c9a0abc86f925d1efa495a255cf0925d6044c0ab89e521f612ac86f43c9a7e623f49104121843203cc2d980930a5e14c4060812100a65b2ca8689fd02320d8c1bf8d212b41076e5ba8bab17b230b47748c2e824303cc10c95af00b2024c06085ab0b6602fc99d85310a5e1d9c2d885850b2e1e9436d8b570f860d8c1b6836b209642fc064879102423cac0ed83c9263a3d4c30a8429007235a4993865d014e44741118825224a0eb49534d698d664f5c0ea4b57a67614c429795af0b2e1b6cbe393f30cf6488c5ab82ab1a420b2c6b482230492090418a90f12f1e47fc86d90ca96af0dfc5ab9719067a) (q (ReplayFast.packedGroup 6 0x1854af187eb15b22d7c5494ce3ae8650643a6802f2ff12d7e274854a95b3417436d86150a56578c3f58b5f15b2152a5afc6db0c2a14acaf187eb16be4ddc2a54b5f8db61fac30a852b2bc60dfc5af960d0a952d7e36d852b2bc61fac0d6920b2bb21dac3cd874d03f65fe46d382e096af3ff4c574ad98f2a14b455283032e85254e56c80232cf1196e8fb865b12a6491a5aac52d00a65d0c2718b34969f1b6c30a4a93acd6122a2a5c11b0a952a468f69155235e03244e480b1020a5e6c0d88169103e64e48ca4a398db6578a4f2d14f208249ec90480053421272607280e724b11f0608d8f6d20263fcc0a987c092cf1ebc3a19816922f5ebc8b4490b8e9a194c3cd4889848a0772432d7f90622129c2814847a9d65c3c28147eb87e6435a066d14f241249ec94880cd231d0f168ab83c525091f067898fab1fae3cc23c4c44d25a11c8661e8a911d31152e8f6854b24c91b7693395eb20d5196e8bb95652269192631f93d7078d18560789a1c8be70bb422345e9b42206c40ae91388bcf179c2ba856f19c5179e680856d19d502ee05d88f28aab0a7ca6e94a126f24dd483880312e7502ee40688111d6e1fec05d82ad1c61112617682eb22d910f69988847036110ce86695b1211510a69248828884b49742249256878b0b7490942a7a5a64b7c933428da20a56c485a4289a59e42c420a92b0803738fc00d41f18cf61a0c15041dbacfa536c18b41d781ce036487c418780724dca08ad38d0dc9044634d86a116f103ce5db8b67174221e45c1406783ae453200dce491c85002e033800b02da14cc00d80f3035264b2079c0670bcd0376216891680cf045400581a5001606a400581910016006ca4286850d1219ec3b387a500ce110483883f313ca18545ab406781ba006ca42868500161e943b386890ab25beca43952f0ef653a4911850513ca0f14bf785c506c60dac016845f0442019c15382ad0851037600581870036521434486db0ab204441c681c51d4d019e8ba91c324a6498c921921b02a22192005c00b003607c2005c00b0356076c005806701e6006c36d80dd087a1714212843305120a3221ec1db0a650a26a3e82892c450a36639992c81bb006c03381db01e61b6c2a980dc822b006c08a41db8036019c08ac36d2a5d019e36d811500ce0aa4146800b003653a428292232b5e0682033c00b032a006ca74850501e6045403381db08be51fcbd082a708520ab493244298c922e2a153cb7316f62dbc5aa8b7483b7006c06ec5c50a65019e00d800b022a03cc03386db01ba0fcc24740dd801656bc00d94e92446045407986db0b8a57b45f780dd02250686148854c822b002c0ca801b2a5e141400594e9054e117c1f980f70db6123c0d08493085a14c41b194850d120d54a4397a10bd22b640ed81150be64994156843c854f006c0058767217653a4911952f290e0d541488b8b17a607b6ce38ba4834310c40f640f3803603cc1ba952f0bcd03ce2f3800b00361b6ca4280f30cf61a2415381a1038a400421d42a78016006ca4286db01e607140c486890342156475342919f8667dccf940f387e616f4af140dda18e43ec95d918f25a6497406d8888815f037407490de8107020c8734067854e03dc2e2400b801605a403380f32f2a14e41f782a90889002e03380f30552006c079947f00ce14cc214865b29d2488cc96814d326a165c92a86db24d60a44639855506c6087c7fa811b207a002cb2681b5104602bc93491071fae42da214c1712de610a232dd46f0b8919265c885f3972e2d545c74291807200dc83c40f3803603cc0f8d8c52a1903ce00d806729d21b6c91180f324d61b6c2a9829129d214140f845e7838a14ca079c01b29d2488ca3f80670a0a1b6c299927324d6034407985e7051a07c22f3d92d30ee1712079c01b00ce14cc36d94e924d65bcc07940afab9e18bc93b80af17991556b7b922906fd154e1f9996685230a44a3e92e283e307c47e1854d981267d4602428d87e616dc14641f1a18e463c856914f25764b4c0f890fa88fb4ad420a90b6881b08bc11491f4815f15349194067803654bc1b6801b0db652140338111290e02bca4c80d10aaa06b2057c01b00ce1b6ca428111081a54bc1b583630d1219eca438767015e10ac2a981ad0a62491423e85e70e9a17cc32984830bd325e44b9896300fe25aa057c6db003652140338111023653a4911840d2a5e02bc1b5836306aa521caee81990aca391c08a821f1f864c722f3d7f92b8a28e22aac56526491036344867b20e210fc2db8552823740dc83340af8ece1e940b48145005e046c08c80ae82231a2433d8111264a400491a41118b7216f4aee4067803654bc1b68067033204420f6c5b70915044600d952f00ce5b54a749223290e52641b18111248a60341b590bf290a19eca7494872a5e0d543bd86db0bce165c29785c5091e021c06a821f081a1974c3481cb03da06ec40f880b0a961552206d4872a5e0d542f38597217e41d420645e78db6122c24a4555a266494c931917509aa23ca2a5c6dd232912ae0ab8151222510367fa903d001659340c692b507a24b1a0c6c3dd07ae4a9a088c11107ee071475d411180360e3403394850d1254bc3b383730f361c740e2818d0aaa2d7a033c01b2a5e0db403340b182ae057489d40678222019c3a6989320ea006ca4286890e3a) (ReplayFast.packedGroup 6 0x16443698806854f103c432960320ea0aba05dc007002206ac15884e90ed61e441538563033206a420780ba8563001c008823f0f2e09140d480a7000e08fc15884e5221600440d48797048a06ac8348199263a42fc4ca82230156185c1bf93d306aa11d47ba42b1800e00440d59069047e06643cb931d035242fc122899501561dac43282b122be44ba158c007002206ac3b580ab10ca580c0d48797048a06644ca8563081e0aba14bd4db30650a1e2b696588157001c20787910ed600440d481ab0332158c055816b89d20a9c05dcb57052e47ba055c0070ca614b405583bb002206ac0d4840f098a05ac8e291232116459c05d90cc82d7001c329852d01560eec3cb801103561f043c886b3085617e40b594db26b505ae00881ab000e194c29680ab077606643cb840f035242fc0f786bd0f221acc21585f90236117c2b1861701962d5c9e48aaf02d61b747db933120465c4a0b5c79107ee1922065c11b24ce42d47eb9104815700442b18199035606a435980070c7e194c3c887970a5a1dac1fb86db02d6014c27184e909d602441c780ff054e02ac5ab90608157138c296876b061a5d0c5aa8a75019602ac36c8286854f13a41534297a2ae42d421491b082d7194c20787970a5a0fdc85f816b052e03fc0f78f2b0122020c233899e82d742fc4af91e7238a448c8e4908b233e459c543823300961fbc78f880323b25b340b542978d66103c14b9603087e101c06990750f2e1dac157859106ca1f1a157d069098a211c9e482af16ae499a14bc7970bda26542139069081e131432d89e5055e16443d2837f052e1f0c21a42afa46242fc1588b570b3a52044ce964d055e2e4a158d0bf22ae29ac15890b4854f36643e441ef823641ac21e8432800f001c51e8011034606ac008800703de06a4089803909d20a9c80692eb20d2055c975944b0b3a497436f92d483df00440d580110332068c8348a38819f1414991944b2892034406784670b42098446c869711ea1a6435991e905fd001e00881a30a56004436d881109d213ac00392eb09161b6c9758b07081e10ac1df91d7211647c48f791e123b2433422881ef24290efe5a792ea8473013c3ef807110f6223411c42b1b42664f441082b12a75001e36d83bf09161b6c2958011077e2c1c207881109d613a400386150db9001e0d4842b20ea13ac2968007216e456496392b502ae013c1e8993d04460abc15883bb1e06441a214c96f084b3adc4ea4007885e10ac40281a9081e066400342398706575c1de4007a0ea13ac00381570162445c7a790792292452c552896f070618343f7912b10fa4f72003c23509d60634072852d200606348d490a9254e25bc23c87ef009a001c02c887d24660eec9ee823924090efe40884e9054e13ac00881a90a56131444f81ab218e044c0ab803920d210a423e86df24ba109492b859d009e06ccb26881f0c460efa23ed2d5258e11f42ce83a703660e0440f88832e111b7e86386de913f0a9c20781ab0853431c089815700723414834889f0dbe4974212859d0851227e96a92c70b3a227a36fc2350dbe400c95d439f8c560e7a408c01103322042548c4372e1d204600881a90a5a14ac2628b2b22ce1b6c9758b07102242148cd911911e6203475b8e4315222282408d19f211603844af908b224647c4479814f046a20344089015065e3adc1ee91e111425ddc8ec4b2b8db62d7c5958e4381aa6872595c01103521b6c2958b5f160e2caa71fc81f1042202c75b95b502712d7e51c80e521b92cae2628b2b20fe245c8414b2b9656131448b81510362207c40588f3222d2cae36d915d09561fb4548c40f091528e697584c51e1243f448bc151021644b2304c60911e5211e85f90690bd206c2304cb2b114117a640f882110163adc2f4896f22b623cc88a45e9a10241ec2a5c10b2d1d1256c598b1c86031d6c29b40c997b215b45e9408b855a3202034cbbd0aea2f3a008d05b002203241fb9727011601a40d2819501920044262979b02e62a42045c06901920fdc51c40698db60044064854b343e0fdc991979b3042022c0b6817302d2177433081ad06fe1dd4922830106aa211c03484a5319a140ca4486950d12182415184948a97032400884e926465e6c0b681ad2912152a034d17d03e6465493290b322aa4a0c908826900d10c0682895dd060103260648a3d002314ac29685e9122e1e443cb837f0022014c0ce818b03820244111824520ba5d0c1728b5e802317a448b879706fe0704295852d1e561e5c3bd84c5232a4a0c008923a922f245c06445e986de0dac48b876b098a032482e91ed13921e44b0683a50bd2207c405915511e6465270dd5af019e06b401397ee9b4f2c9c18c4d998ee21e940b4830c8a3b119c5fd8c0917fe2e9428e8bbc947b1b6cd0f430dac0e0c32001c0e3000502fe0738a3c80fb02fc03e4a198e662862445c3d3111535ee351904c9a3334646bd4d6986ae3bfa4f9c6a113e518ee3a5863a9ac71a7417f49d38092274a4bac57b12e904ee0a7813a8807055c80e438f88060e3a680c5271ac5090e12181f2955f08e455742879e7e0a1a321c3f30c8504b601c812c91032204b0d48ed8d8623b223cc0df08f1264639e89909117038c4454b2f8d7267e256cc775165d245e29586db15b2122caf1891696bf4a0c8aa91af154e484256cc52b0db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32dc08f87450e8235820acc76b0f360dfc39b874d06aa32dc08f8e0f1ab632cc12a99d4823f1eac493893125d21f6c3dd85a10aea39c207dced91dce35bc7558cbd334a4c2a054c52d0ed614ac3c88159015209147a5962f29b607cc359863f3066008c016895301225fbc34886892d9e5eb407d81f5035902a63f581590f2e1e44295800706fe0d5408f80a90c7e4f5c62481a10f4e129454994f90306124c2b4817700ea2cd45e581b9145e24e498287d72a1e55046fa41b99c2e3aac1a78cbc834310b42e781a11db23b9c70b8eab197a3a0c1ff988f0d560954361938683431d6c0d08e771c1e3b346ad8e970af60b4431a41a186aa4ed4859921124ca24e413488c519423254c478cac81530e4430b81a101520e246bd8a9329f2587c709411f8f2229141aa87910c2e1dac29580070152129454984e50f4e53e4c1995e30926047c9019071262d05663cb87910c2e103c296876b0a56001c2178423085606640d481ab0346158c83a837f06aa02a4485863f27ae17e41dd8c4929b659f47ca811b078e434c0e686d903721a5c7c58f371e363e5c7c98f8f1f0e2af40ac83d11d5d0736b3e83550f221dac15183610d0e2f2c4e78763092e30c46288491180d06e662486d90d2e06e439580b12af643847c08f13204e0f441578478837334346b78e1710ce32f2054c0a9034232dc3d7892725d21eec7698d52834335bc7778e1731d632f2054ce0f1ab632ccc758ede800f001c05486db06ee3e34ad294b50e7668ec0d4905a829b0904a6d4121a8920a2a07ad0ad2082479c8a7927b13c64822067d73d0fee38c2065c051265d02ae3088ef6815302a4003836d06f60ddc0e686db01563d14acf96bd051e4f6ca4592e3289200ac0138293301a5fbc06790750f4e1294066869709d2139c27286b5062a315c519952b218e2fbc06540cf8ace386a066c4a53199032e91b80cd04564b52055c0a9000e0db41bd8377039a131406584e905c202aa065cbef24f6479c948918f213217ca055cbef24f6479c94892d3208243ec0ae909903622d5c40f8821094a62cc3fa8eb73002367c856973d04fe5c12054c00706da02a409083771e8a073436d828f01ea023c1fb83ef0a560b2cc9880cb052656bc05584af0a0a2d5c067854c82431dc487540f581521b6c003828f2d7a0144207837b039a1314a4592e32b5e0a4c5688b33029a05b42968169095e1c845ab851d23ce17a44e881b0819b4aec8f39137009e27449e940a9839a02a429583ef07ee0fa40478089000e1b6c28282cb2c7a51d406581a109c253e42c840cb832a066422240a9800e0db405484e701961f1c344867b26661e9427284e909c2103c1bd8377039a1314cd5830d070603340d48120819b1b6c639903d217e07bc07a82cb1a42088c12480a7019a431c07381b922f220a20f7cfbd03de0ac21c1c6890cf662c2186d1890bde51920dcd4c708ce11ac18681b8819702a427484e1081e001c1bd8377039a13142c8856329f206540c88fbd217e032c0d891ec83af1a749cb865e8153001c1b682e1039a02a414681d685c31dc43e4428d894a3ae20ebc00706f60db41bb84c516ae47bc94d9197250a075c2f940a9800e073427184ed09d63ae41b687c902d2014c56883770a7a0a3407a81ab0152024469087190e3e1e443a68241062e338c079829105c247e4bdf8b8a851b103c1488b5705190d063b5852d0c8508e634e97690cbd073636d959b000d063635d86b918990046cd58566801f35a41ae8b86800f004400381a3031a066400784c51efe3ea448b8f6a831b001c0e6902d0022068c36d806d007a5ebc2628eed0352122c2078ff120ca3ea47a6903501ca359c0c6815704710a76391872f0e621c6cc3f829d0acd0736008819903990a76391868d0e5e19f42818f053355073636d8011000e175c27883f7346e3cac2ea86852df23b040d481ab20223f7c7e28f7f1e9a68f40e640078022068c0034299868209e413e90d8800f00440cc80068177083c18a40ab8cfe1a4421f4007802206ac1c1800701565e6c0b9837f0db60fdc0b4814d264600446b684c50176159c29f84a52122512406898cd05320a74272952a8177103c05d4383815628f2186c4ab0fea202c867813911e6042c88b40bf813a02fa185c38307a20ef2157c2331fb50a565058f7883df032c0d841d9848a536a0b5c4251141032e40f882110163adc065973d1c7e4302065d07911e641fa05dd06901760ac40d8881f1042202c75b80cb222638fc83c40cb91e64574543907e815700440cc80070f22032c00884e909c602ac296856700a61dac3d39833092a5d0a065c0ab0db6122c00880ab035613145f780bba0d2463c8f38917235502ae00880bb0db6001c1fb8b07081e1e443b581a90332158c0b580bb055e02ac00386db07ee00442b181990352108c2178b07081e14b41dd87970f8242fc08d86db07ee19743c884c5056207bc06584e526b616449f986d3348e1a5c0ec830b052a5ea2065d4e913ea032a157c0bb0db65762153c0d301fd02ee20780070f221dac00881a9035606642b1816b000e02ec05586db07ee197400881ab20d2158c0cc81a9081e1e5c296876b098a0ac415382af01fe0244cf585908563448c845919f0c12459a157c3f70db619740088563033206ac0d487910f2e1dac15384e109ca) (ReplayFast.packedGroup 6 0x2d14b77802305b109fe0038c1700c24cec3d2876b000e09249f987c705c209fc33d83210f2e0d0c19e9a0118c20b34a6d955b2f1e24b442a8bb31396310a13fc7c706fe19ec34481a3033e1fac22042498e860d541b18bcb2a222f846858b7c848751acaa04219a60e295a0f7cd0b02b2645a0e6c2d3323505663518b78823f337c7f08d0880c314b4295850500c2047c37e99090c2e1e5c0f7827f06fe0d540e68159043234f464e8df131d63a4a10cc24304320a4c64442198d5609541248fe133aa35620acc6fd0f2e0dfc1aa852b0a5a07bc320815904320a5c6428c670a02327a14bc6ab04aa2c4c36099d51a8108666e98d1b0a022f7a0acc6fd0c8214ac29681ef0f2e0dfc1aa87432a82249c974931f276a1eec5ef93eb0ad215d4d0381ab02b2324a01ac6a70069073660d81cd04323234149cfe116f109fe0d183a90379086678a86ab04aa342ccea87131a5a3bec6b241efb2121bf435886fb279a1a24cd580fb07560704060802b054d047e003811f03de30ec00382191c4e32846fa8fa11cb9086600385052a821d0c4938931263e1f6c10c996104fd0a2e2b78c3084ff548c145827f035e16a4146cbf508c2301a145cc9525fa322a13fc27f06aa0dfc19e8d951f42360a13fc2552c4e34dc3834219aa8224c43ed8dd925fa379a0f7c11f000e3b9c6b78e171d5632f47278af32a460954777930b125e249c4488e83278a1d343b583fb1aa2623cb4e83911db231243b4863f06860a5c2fb411f80c2047c0d0c0071875047e08f80070a0a06846a18ca11bea1d1416886ab04aa6584ce581610f5636840bb8cf312620cf4a6183610fb63a34778837e8343047c00395410e8624b4493893110aa1f6c98f92e90a5614140d081ef32c2086413f835506fe06bc0c585a3298629da13fc7bb27d615a42ba828d1ce1086619e8a7313f907be54c8de713fa15d49e08f330b45068698f92e90382030407f81a132c22df407f81ef0d662eccb1383551e8a0c843cb8a7903be5e3a0f7c0ff010e07ecd059a030b3a4fac1aa8f4506420cf468b8dc105a22a220d0cc7f1bce1aac36385752782539c1aa875f1e8a0cf46bb411f800e3b9c7558cbd023e556c0bb8927278a530ccd18ed880c3018424581ef0d26117c3b5852b091a0e34525808701e2068410c827f1a7a32747118e571be23a4c12a86c7040d09fe121827f192232245bc8a9f273250d213fc2492ab624bc4938891263e09fc69a8a9f1ab109fe3a187e115e60d346dc8b011a0509266948e3b266a4c7cbd5834d1b022c0466c42439bae347c63e8af31c15086628280590432090c1248c85191e553c49492fc84931aac0b082491f42553c72c8d2f049b24bc42f89348493389466a8741160265846bf42439bbe374c6f985752629086628281832a821d0c4938931263e1f6c2d085690aea2dbc0acc6930ed61aac0ac84a5019a1a04c9994230f2e1e2c1bf82cd06aa342c9db8bde82b3159c6f081591a6507be030848b0d26117c3b5852b091a021c0d08c1b03de32646468cb516f250d49cc8b2283df306caad892f112207bc6968d39153e35920f7c1b9183507366ee8d2319022bcc70a41b997f22bcc62341a188261d3450994db29d9056612a86ab05a267541a8835502ee0dfc0d68795074902a682c94e480c3117c296876b0a561dec00380a90d621a4c242942300c212941468563080a53e44fc856909d213940bb81950322062c0c0903d0886046c1c880fb1f8e06e41d58025006227f404881f9043242fc111824d20e607f40ac835525f62f7c517893d127223bc3eb89070c0e0f5ca1a957e82b3056460d81a1069e07320dcc41314665e74b76415986aa05641bf41a19546348c64089fd0122242c2588e1481f7192cbbf8b4480c31ac4a11850501f606846a48fc70d6e06e40308e0119f232a46a6835b10cd01860f78243192232c464e8c6b1cc6173c3ad874305a20182121c6ab04aa090c74a8e5719da1d6c2bd988706b624f43df424386a6339469a81f586b65ee20f7cdf11bc631f435583528373060c0dc81ef18ba2b8463441ef90f2179c1808cfc8373378463d8bdf0aea0c020d0c6170c962d140d08b3d15a62bd459489e10d4e0d4a0d0c183165a28fc54689de830715bc0c181b911aa1c1438094e281f71ac4a11850501f60d540ac837f034235243cd94010e6e1d341c88c1b187e07bc6ab8caf09623b520f7c49b0976229c45493c5125a623ca1a8e7c8343195cb7a41598f2e0cf44fe8fc712f228941ab8a7c81f703ec7e381591a0e38446ae8867196905660d081ef0f3627f44f88ae91672056458641ef8e6e1d340e686ab04aa4c0ccea892f1a7235acc438d56839b2de46318c6d0d465ee20d0ce091bd637e464081598ada1aac54140fb8c2e195c3258b4534aa501452898eb12f102a63f580a90ed614ac00380fb094a0a342b194f92bb21854af1856909ca05dc08f815906aa0dfc3ca833d0aaa003c5e54159a5f637d46f396492a81047e6b78e171d5632f412a82d1337a556a07dc0a908be001c28280fb02b20cf408f8d170e8a06840dc8e0f06b236f20dcd7ff0305068670283591b65060e2b785a0823f1414003845f015203ec0ac833d06d6047c7078d5b196636f43a287e0823f1e5422f876b0a0a407c1d2811f0d662014bc7842b085a090c8be81ac823f)) (q (ReplayFast.packedGroup 6 0x61624e2c7392a6107563a681d483bf077cc2f49958da2136a49ac6c9126925ee76d805b1b6d25be74795031b35257e465893f309509be35082ad04a209ba4a9c5cd206524d63ae85792925179e12f85e692531ce43c049238e861f8248ec1672c1124663a9875d1bf9245e11382029217185c22f902288bb0a0422e48f38e22550a46cd84b1092557244fc091158227fa441cceb19d2540c663487d8e9a1e62432c4990f21217e6c98e7e908f15f410c44c78932198a256c2cf09590ba6c1d82e9098d128e2e884a3121d2046393879c900f0ffc9c395728c4f189c7d34805881610246e180328fef0edc47647eb959a5e5a3e0c6d105865c0a3dfd435328a1eaa3ddc61f20a51e463a298da8f1b52e449d478b8e725954aae47318d52539a395c76505a6243a10cc35b04324c02390c4052d7d1c4e06d927c8e0f1a0434486f48e0b1c9c3cd46f98e3a1c943cd46df9e7e369a32fd19123d646b494a927f05da197a212c4031f96447a06bc55101ae43320a7c14f2b761094c1f46dd80da0e447fc46b5a38e448416e91b68c930234324428da1aa0a3221fc43f173516662cc86b483ab38dc0ea46d99ed2467a2cccc6f0b311ad663791ea8c9b193c32680908d230fb41c3468fa89e1bc4376891c8d0f5ca4015971a863b007c0118263063919fe3c9878d0e6916668f7859923cd11f6376847c8cbf464456290ae85b30b646ba465d8f421e743a6962c8cb71a8cc4b46538e8a0b44ce54649810a124a23ec6f108f9190e08596d08a271d0c289460d8c1a314230ac405091511462288c508c1b2f2c1ac8be08c131db44e045f9842e0c5221ec43d18a1026e1eb92b68133026c04c88fa80cf4b249548067096e4532228c451189d17ce6658b868bdf3034cdc8c268bdb1d0c3a087451a7d17a678795e88a271d4c289994e82b31aac0ac45e784260a8a2d4c33b067202422d1c7392a6915563a989190f051536d1a89fa8a3b3b24744850d0a0e3ab2280c71d0e4a1e62276c48508fe0242275c08d275113861188dba895f47b496b859b25b512ae3fa89d288fb03dc502446ba7464bda07dc65501f511465f09503179511166298be5179e016c60d443f971a2e1402d8b86886b1a0434486fa877f0d8c9f9897b062a08ec1bf438999be3d946ee434185ba09a463242bf81e227e2157d18b233217fc8b7429da2fa482c08b9126852f1aac12a99ca8493430413d916e834306848e180e12111068607280df212502ce0b698ac80c30fccbb9401d87ee0fcc37e401787de0072008c017049214ac03095bd00da1cbc2ea876b00222bd4cf38b3d0ad21a8c1cd8ab315a62a0c59481a10ac60a5a008c06120b6092403086850d1a1cbc39887290cfa1c6c296876b0a5606a40cc81ab0022033414e84e901665dcc1578e750df50abebb986f925c60afc7b04297a7be2d240ca8075075245a42464011849214ac03095bd0d0a1a3433e871b0a5a159c008848506820e2200bc2490ed6018438d843f0f36195c62f86850d1e19f4296852b002e068423984350df60eec151876b00c21c6c3cd852b2b7a1a3439880cd09d20c6c1b4837f1e86067c0d196c0802f09243b580610e3610fc3cd86570c2e1754296852b052e2d64bd2947506aa0db42b495bd0baa0abc1df8017088725e44ad896b31d6269221fc797280d0a5e03084730b220184124843f0e5e1dac2ea87290e363c7453b8296853b158c5a4424980c2175c00382490d1a03342c48c4908e615a42ea93e1196e4ec2124c0610ed6001c12485d50e5e1ca438d95551e3a3f12124c06104920ddc7c642498a560184ade86850d1a19f438d876b000e0a74be3836b04921e6ccd59a3734390a76030872f0ed61754394871b1e3a001c239828b0b220a5e030905500c214acade80070352068c0cc81ab053a3bb4036803d1fd63f047a4902f1f463c341168157009e0f44b4641a18b125e92030c52b0a5a018414b81a105560ddc1b682c915820b0c79f8d2112f229a4507943305062cfa0d0c2970341110624d945c886730b45d58af316e910be961961124750e3ecae834b04aa2d9214bc42f0ed60a5c805836d00c10a5e21780610ed614ac003850506da0a5c3e398a7074219ec34499ab0722305c603838f186110be21780610a5a14ac21a8432887f14ac296843595820b0c4bc895b10f2258a219c42f00c214b429589c515810b1615f82c5012110be030852d0a56001c21a8433000e10bc2b48c512a82249c974931f17c210f49f5442f800e01841bd836d18a210bc21ecbe106b62e62217c52b074210ba21ac9b515a110ce7558df516062b446798879194110be94d91cf0b3a4a42214d88f1861109e1c88a12884b1d2ca4a4407a7264f821c7c743071d0efe35884850182580c37d43bda86a1a8ccbe892e871f126ca2f988e87132d1437b427fa7461eb449393c525d22422030c76b00c24cec13f82970d9e4f2c8059703313e15a41aa82af855e0c321c1cdd31a3631e46f98bdf13ba333a186cbd5174e2fa45c683018d525ee216cc2d305a2344a158cdd518f6380c5798d1c855f0a9c5ec8bab16ea219c5c842a7a9fa2f9c54b8bf0852f001c124c24931a60664c6842499862305ca9187430f56092449382e1278a15a44918e1c84ff01843d2852d0ed614ac13f86cf279663643588d4909c21bec32b878b090a) (q (ReplayFast.packedGroup 6 0x175432c8b2b0d0a19f437d9a1b048a088c65586db00da00f45438fcf1fe268f415d40038352000c08385b70b76165c2ea85db00363c145438049058e317c0fb8b2b0459041e0d480030b6e16ec004806d007a1a1433e8b2b0036121c37b8ad5339232ac7828223048a2a1c7e781ab01d21f8c41180030b6e3c1454385bb0b2e2cac0cc81bb0259006e2db80ca800706ac36e86850006002403685d50cfa175c0839a530dea41948218f11148e105400d410783561a14001867d2be200242eb85d50cb2176c0fc8348800707140d480028197002403683912cf6032ca5a40038356165c00486850cfa0d04ad28377084a2cac59a800900da17542eb8fb50cb20fac36d8c5f0092041c7cc8ef916460894001410780da0e4465c81071cd63f647fd44258dea1cea1a0c1ab0baa176c0fc80090d0a175433e85d70df619641a4412d89ee04b2065c0090baa175c74d80ca845b01b401e8fa9117a32e4b26401b80363902083c107044a06ec41288a308f62c0a083c06d007a01c4b2688a508f63e62065c0090baa175c74e40098682032c0048011020e16f4cf841078682004421280cb00ae014c03d800900da0e4494f8ebb155a16cc73040cb80120d040b88011019616f441d40cb8e461c6c06581070f35032e1a080090f2e03e40658425033a067c1164425834600221a0c107346508b60368391253e3fa48038fbf20763c2c1a08f46820f0de400440cb8e461a142ea867d0bae1c6c37d8b0d0f3501860ab964c8013416c0d480088023149c00840098012032c2db8011020e1c8c34287290baa1c6c3cd8617084a52143e38355033206ac116806131b254342218b5280c316dccb58060884b041c391871b0f36002406585b7002259fc0d5819907e616dc346872f0b9613c421298cd0bd63f047d190091e92278c78644258b6e01842b1858a845b16dc2ea85d71c8e688a065c0cb0e461c6c083879a819700241168199019508b634285d50cfa175cad282450df6688a065c107001208b42eb85d901960044c828049084913c639187290a6a67c40b48b52884b01b47d490431f8a3d347bf9011045e21fcb6640cb845a00241fb87230e3614c42d580cb035601b47d4904320be3cbc78883d9082a2272116c10700120fdc342867d0df608b4278842508e7004429a4425820e237400485d70bb2149cc828fcf03561092083c199020d0d2603683910baa2ba2083c009020e16dc1f98011141d041e00487971dc6175c2ec81070022641478081ab06922cb47ee842580da00f47d490431e9a3dfc78881571e3d0d2600487970d0a19f437a806d0baa175c8168fc520ca177c7758b251dc9041e00487970d0a19f437a8ee302e601b41c887230d1a1cbc2ea85d70bb21c6c293852f0b560d24c82855d08e6417c4e981ab205a2cb40658ee5052236fc73d4009801268ca024c049020e3f3a096cf9d1e6a3dbc5918a370259002682d81a900110ae603d80750919002682d8ee3164a002459587230baa175c38d81ab06d60ddc3cc8955294e1b6c7ef804d1fe22bd4074806d007a3d545438ef5057103a665c8f8901c23be2004cb3501d25a1421281950011109621280e983320ddc074424b89e60522074c0e9345e2cd43bd87230e361e64a4d824b09e268dc5928ab91dc63c04583852281d332e47cc80e91f112ab603685d5155a2bb41cd8b1691db0fec47644258ef61092543ca8700d908967c182251f0922f67e282251fbd148e595877b00da00f49b8964d117a3e745918522960f01b457a8fe716ba3cea116cb07348608b47d84049809e01247914b3580da0f641ed9038965b1c8c3948055020e560c5a94b2bad5a3a92004c77b00da412481d8f4700123c2a591c06d072238aa586c24534452c1ed218fe296073f541128fba95eb08b41138fac956730245598bbc95d336fcd1e8b7895ab1a1433e86f734921bea02fc05f32192b363678a92958b427c8fe8269249529de948859f25290a361468a7693eb1ce44fa4a57a1960bb452b4abd85da4652559cbd32a06302a557c00708a12aae5e597df17c12a9655287590ebe314a552cbcd0ea62f3a36cc6d923592a8e91690db23090c7e1b183390ee60c7a54fc16502312a6665d8bb2949710c45254a938dfa57cc37d4a8787a20f6c8154341882a0d0253ec6b131111c86c50872094f30f841ef903e94ef2fbc61d4a75800e002a18fcaab063d0b9e5cc8c4905ce2f82539c36904361de418d414596d62e045b4950316fd04660a28149005a0464b214a6b97f22fdc5e8950317750d7621f844506ba0d6c5dc42c58da20b14af84a5785ea489a528c7791b4d291647f8ab90f411ceea5a9a3b0e75035e2a880d72115022e0458cd085330a64925921f0502437a51fc76b2ece13fa51ec683208927061ea83db254d11268fd844922f5100e3bc89c082ab100c0aa4a3989f6015c56a4a258e2e1c7427e452d889a562a212c06d1e8e3decb4b904882ab3f2c2128155221114ae296852b0121283e0b98534941707a4353827092bf257cc5f49058ec23c62334d38f0cd224124fdc2552d3927e62868b6093eb187ca9893951ac527c691b979324652796156823890d31af443449e1894215ac63849dd8e7e2d824eac7530e722d424b6c6af12d9274e4e9857b0af2399a4e9ce710afa3aca4e8c7610eca372a4e7c6bd0c3e) (ReplayFast.packedGroup 6 0xb0c37e86410cae185c9e68699147a1b444b6869307120d541bf82a10bda07f47bb87ab0cfe24bc493849711de4f1448394611cb50e262f68389177e1f845b8438997be31e468d8691145d0bee16186fd0c2e1b444b68c1b17f21d0c4498c46839f050c1b481cf0666171a0e7c5650b5a073cbab864106ee1bf20e7c569039e181424d874329fa38f44d841cf917a073c24d874329fa0e2417d8cde87cf1a4c3b598ab07ce059c3d088ff2f5a000a502c6ab0d52321a4f2ccd719f631745798cc093c7662c56e49b197e61d6c5178491127635f4aaf8d2485f7361c72582fb1a5918b612c862c909b0d6cca38709272107fea7e8a831c41073e6fc8da519ea27a46a341438286073c2b081ff186215842b28bed17fe118cccb884d140907fe0a181ff0ac230c20ffc143039e1584607869d1786227499d8bab172227a45ec41d58aee2a0a0a1c1cf0aca050c0ea873b03fe631239dcbcb189e12a660b805b17c107fe2b48bf529fa305a0eac143039e159434e81d503d663142b484a929fa07fa254cbe913520ca6a348c0c83ab073c2b281d50b0e1dc4a7485c706520f9e25483e72eca516cc5541d58286073c2b281d514a21d0c2f789b12a8e1cea4d8d8a529f923e602d8b9e83ab050c2b28be917f630349128c188287073c2b2933b109a050c0ea8bf515561aa447c8743180e551c61248f999e6350cbdc8df482871d9c2c394e90b8e2a3c1948143095200bcbb2484da6760cf4455999706c664541bf87eb8e9a3c3ca3141d58d3a073c99d856503aa1b9e5e88bbb174627a45c441d5839e4cec3b387a50ac2159437385c7290a117c30281d5112224bc9d941d58e8619ecbb7839107360754610954718051b9e99d85650ad253f4302cbd5177e0c34187c3571719073e0e7856118621b9c34e86bb039e15842b287eb136254c4497892711ea4ba4607860518662f6444e8569061e171c1ad845f17222814c2a86e08fd7303c5f68bd92766249c974971517861db419e88ab0f3a185c7f0874d18591b9e0e7856118690bee16787eb1e5109a63ac82fa839f15940e7826917ea683c5f342698dce53f42b4857b2982117c60387430d520ff435d937d276624bc496889111ea2154c2686e10dca025c11a8bd3174a0584168884d328609a482788f905c522ae19e87a08dcf305cd078bfa839f2ae42b28bf918361d0c4558be518a22ba462992ef29fa4df44978927126615a40bc817b112223d498f94c108be5dbc59789e307262edc5c082d113860b9412a962713ca2e741af95cd10e6185c41c87d30dce56140f081ce93cb1afc4f24ae98eda0cf43d0879d0c2e1d34270489387fa0e6c40a88930ad22b5622f94c0957315945fc86a917ca306c5e7844505a6126c3a194fd0ad2530422f8bb713d22e749d9892f125a2244a8e976f189a0e6c30d8c46955b1d0ca9187aa954f1aecbe2496f92de37ba543cdc5212929465e88bbb00b62fda523c57b17cd28e66048577184d0bce17990628fef1d843fb4a3786fe0d54ab84a199b2e397c6f48923192d237625284870ef2593c27e83c7027e2372506c97517fd281e7f08bea940b30cc5f68b2f185d278e5fc8c53165e313240ec5cf04b22072001c0032bed2476001891c863b000c18e467f800619fa347c0030d1d11f6001847c853b000c14e49d380065c02056c003015927460018a04874b000c1d244f5800613d215fc003057d0c260018308939f000cc19495f80065d0a4aac00326a50a6e001829a9227000cb72469780061a5a39ac0030e6923763228afc917b1aac3548c8c91671d544e748a58af6257a44ed9b718651cee39d8c0690ff050451c4849a7c221243a9984b29e22fea424cc091896532cb1d8c4483af1aec0eb4811989e5664612468b8d061a2c37a473b980a30245fe82e917791cbe1ff89c68e532f5ca818bc089bf2fdc5da8c3309be309a2edd54f0bb51c8e2a18c508e372fe461a8c2928e6314a385c02b006210244894495892a61fa36ec25904a22daa348c84926151a366298c1b0a1230a228ecbf917122e8c5e88be917d60d6c28e42e98e7254c449688e30d72187c17488328d0b2e5c1ad8bde8c0b30cc4ea8c3483ff2fdc5f58be70e7265ba090c1ff0c0903be971800301de048233ecc272736302232cc5bb0c23685462945e78d12102c57b86108bbf1d7443245d98d7658542ec87b88bb755745fb45d98eba2f022ebd395303917565db8c53064a2f3a2e5cbe306b22f322ddcc5317f230a47178c1a8b171d4c3ae8c268a872fe42318c0a8a4708ccae9451d85a24cb227bc71f102113c670a8fe11bf113865fc8c1b1fc2311a221d43518251096001879309e900261ec800888433cfc52843498b2e14721a0c73309290cce0e48b4a8093054c02442bb81ca283213bc725143108be3ae89d0845b1b542f3422588421a420fcd393279e1c041fe870b2a4e150a0fbc05904ed074e0af8a06825b074c779410780761382074c7611165032e2bb8dcc80db1aac589404984520cca00dc22f154d002620a80e32de23b2c23d4003a0b6068c0d48009000656940d585cb1f5240447e28f4d13c63c42004c377000706a40248003003606ac00483492a263b0a024c0030012006c1fb95133391006e342867d00361bdc065401b80121a142ea867d0bae196437d8f050356068c07480090bae)))) (q (q (ReplayFast.packedGroup 6 0x15940fac2a10376171c2b481f5054e23fa0ffc359054206ec28285b70dfa185c2b285611352147460d8c5317ca30d460584e117022edc0ff930305a2126cb1d98d71451147619d833889232f9445e849086771d4c3c54339986630646048b9b17c615ec47942a1a7f60b0c19c833b15fa4f3428e86fd2bea0a842e344df8e72595a1acc1f9056214a429285b703762b0437f84df06d20d6226fc5610b6e4f3434c844515664e94194c89d181d0a4ec20915683f307e414998d9318a0aa62d58142852706ec0fc82a9028615842b283291352548c3d5892d11c614142bc858b0526137ccfa87810c2e57345f98c23152a30ba2bccc510b76615432c42a98ac215940fc81bb0552122424385a927f60ca6186857903ea0ca437385d883eb28140fa45d993520ca43024579861a22f40fa81ff18350aa615485610b2a171a28ec2c3279a0d8410b81f0855307e40dd85b70ac2159415485db0a3a249c35492e90af20c3442481f48af30c3438d42a9a7f60b0cb8c86fc8527204461841f985260ac40dd82a90ac217bc2bc844508a207e4c5e889c8af3002c39d4359ae4a0dfa149c1bb056216ac2db829324aa111436794e90f960db41ac42938ac20ac42d581bb0f6a0a4c1ae83690af2664494d45798f6a06ec149835d0562158415485ef087e227449a8a5085270ac40dd85610b6e64bc16193cd0dfa1abc30b971906fe26a41aa8579052625ba2bcc5ef2b32137a291c6990e72185cb2b4359803a2b320ddc3bd028614bc2988359067a17642d598c505ca149c2db85970aca15840dd8c1b0b2e0ef40a185ab0b6e149c297853106b20b94c62833d0bb215942b081bb17ca0ef40a1852f0a620d642d598c5067a17642b285610b2e16dc29382e50376314434e8b9d186a2fe461486bf04b20ff42488bb706aa0b441bf93b305562e04496899730fa15e462341bb8ef61a4435d85f3332247bc969928501ce05740dd882310c20cc419a8745046e148a2f9c7432a62249c97485f317ae1d0ca98892725d217cc497869d183a2fac5c783fd10991a4621e8c17186230945cc893517e917cec5e875d17224e441ad8bd88bb32b44d1045798ed231321acc561077a050c29385ab0a0a0d64a74800b179654946188c25180e032c62443598ac215941de81430a4e1414a91857906b22fe460d8bcf17ca30a43a187cf05a61d943d59857105a24b42198c472a3a186c626435983f22ab449392e90bb217cc1ac8bd7317a2f622f9cbc3317a2f020fcd99117d207e46074579877a31441de8bcb182e2f844918b7c886717cc77e8be4877b0b64320843311560b643208433077a16dc2448487067e1e82219c2d90c820ac42db83bd8a5e14c437f43538e3e0c5a065c3b701950c36bb1830d14190b661de85ab0a6214bc29385b715821bfc30b879706fe0d54c8497a50aca15842f681590f56249c9e292e9263e0b641a98c1b1b5210cc6cd8def2f56326a219d9b52f763624bd58c8e86a705642f6829306a607fca7e8a830d210d4e2f68293093605643d5892d06a613c47408d191a16547463b4353893636a41a985791cca362c4d18d30861b5d8c4ba857917f90b66bd28b01061a05642f682d92ec607fc3d5892f11de10cc7f08d4f1c065ee467d44339c3238d44888e2c877b0ac43b694470ac21594c6c82a116020cf445594c10f3a185c32a865708be1224199809103520d54a21813f05b2306c1de8c3485b30c3416c8a0d1cca15e450342d986520b62150c2b1028615842b28433054223fe2b48c19183623645fd46e7ab32236472946059d5a38a454a8e8685432c04150838318363d041864433828616b42b285610dce15a4153843289232e74bdc8bb6854f126c0ff94f50c0a23cc24893cd0d5e0a9a479c49b29ea0d6c5da834d28a25ee2219c5ad0ad215842b28a0503ea10cc9e646e78ad20a8415382d88c0b53f46ed41ff917a07fa248d4fd19b910ce35782d883eb07d45ec8c3508662e420fac1f51c0d10ce1ad85a283eb3b6c6aa81f519fd0ca6a7e851c8563050c0e782b10aca10cc248832928fe1812194c9a932be15942b4832917d112462b08c0e8867657c2b28433092228e42f78577337d1246a7e8a508867158444e42d988662fb2158c143039e15842b297a50b5a17c42f6943106aa5e942b4933b13c6185c3028159052653f4373429385b20ac46858292839f073c22281cf0ac21594248896f11fe26c46d1835911e526c6a818d7f274e3622479cca31cbe38a435582550af623ca47fcdd3274e377a248c1cf0ac2227424885cb114a2aca248c49b0e86124447f8ab28923126c4d8875309222aca4d8ca1932e635e247fc57b092253d4386875f1a1631d2278c4f11bb90ef647f8ddd1c42337c7228711077923fe35493b3125e2244bb7839b1c2a342473e871132f90876018821c8d23320c6e887e11af9073e0a185610aca073c1c4cc3507121b4416197030bda303c15886910526185c37e87a111270dac19946918fc22f0a149c293190d0e2661a8a0505b20da41998aeb181e1d0c15082b113ca3324bdc8d0b18d10a864ae8594839f050c2b281cf0542171c17dc48709121b4419982c313fa0d54b8185ed2eae1e8430b84e105f60a9c2bd8a471126300a17dd99307110a860a181cf0aca16b42b482fb05421d0c2b494fd17762db43f08bd08543) (ReplayFast.packedGroup 6 0x19bcb1a406b80d6131493384cb22ee5bec26492570b361414037909504d60ad48d1406fa4ce166c087806b098a132492b806f0366208440084cb22ee5bec89a8505017e468cb718a4f1522499205fc19724c901be07380d924ba1a1c86f406ba4ce166c006806b24ae0f5417981d280d7499c2cd9265008206a489a8505020a09ac84a806f00d6039c095925d017e293a037c505001a06a41359095226a04140e996bb00de293c075970e84d744d4082810f01be5cdcb5d840f2e1e293a0f1c2f103c30544ac740eb881e10c421b81a724ba4944527913501ce49341ce40bf801a3e4205ec223010e023c006973308f25e0492e40b787ea3caa006d26506060034020c199234500360878597001a5a5484a85650ac2069c89a909516e22dd45b6959f276653f486f892f00822244c26400d801a45dc05b9377226902de2b280bf021e165c58a80b7017902fe06f80d9212a567c86f40bd817a06ac84a40bd8366207c40b81052d761d2c0d780972e6e05f435682d104aa09aca17883f06424c7cb1b837e816f041401c810f035e1594006917700a6165c0f182dd03c2491c0d5909501be025cb9b96bb016e013490f81bb2bf902de0d988212c9a1f441e7839707020e9c928404182ae02fa006c1c524ca003492e85b724c216b493384cb238a165c14a8193034e2a1c8d1400d801a49940d39095001a07148e280e702a249942cb81b3103e20844058eb7016e5bc405c9251081e5c3c92b80bd24ce27b402040bda4ca064c2d591a30c86498205bd265012e01060c991a2801b07148e280e724ca05442cb8fef226a040c075909503665aec40f8821104a1fd44058eb7100221ec451968f1c9a010424c82e50eca0b3cbee874b0fd220ac48188a7016e437c02882b10a0a12ec1ec84151fa25bc405e882908f60034350839f307102deb9e8e312e0a025420884171ece02da075d135020607148e280e724ca165c7f782fb24c216ac933837d2f6a2c5440f970713da3cb4b5d87f509a2135c92b82cf0e960fa43f488a709763f441118323248e05cc075833e86fb0df493242fb838a4714932859705f60df60cb91a285f7141489a810301ce5c1cb5d84c5099e0bec527433f8a5a437a14ac1b5052a44d2181c1c523890beea6a925685e7037c06c90952b5e437a16cc5ad07da0afa0dfc3db07aa494492b83852b71043e0ae815102ae491c8bb9135021e5ec20dbc22904564a1a0b7c5ab056103ee37985c88007149c3b580031fda1c746d687a101f6224c37e40fb81f6149c00187a1048e1dac7f6871d1b5a22ac1a282b115fa1f7207dc52700061e841be852700061e840b786fd3432121c24485b5157617cca19833f07cd000e3208655036e195c07d8655037e000c06082d912ba38cc30b8527077a172469380c1066637541aa98eb190d0b6616c800312ba03045f88be7148e2a5c5f442d98006657c0608bf880070bcc00180fb0c82195432b995f0a4e030434981bf05b223842e489fd0dde1bac19984f713a20c0c51f83c7006229cc58082fa85b3195c07d8655037e190416c4303a6ee0a740d642f38caa19040dbcd01289a6672001c65501f6195c0df80fb0c82149c00182d90b91000e0db856901f61954320861712ba657c293869308be122418189fd147e0ec4a268003049e0e241798ed71daa39cc36186a912a50bce1d58e6d05e639ba1d5c3fb0d8e115444b889b271e19e44748ed087133a2c7488e550eb623b2181c0fb0cae2bf409f852732be03041c441b781f6195432b8527036e28940df85c70cca04fc57e41b78caa03ec32b876b0a4e1a4c3ce81b7094e06fc07d86570c82149c2e3866515fa5d943d141b78ed6149c39a84fd02ce0c0c4af40fb8c2e257429380c10be628842b4897f131a266440a89a4818306dc26e83ab09021ac4298852f335a030407d452f89ba0eac32b852f0182299a297c52f09ba0eac32b86550a6203ac29384810b2a261c02b82908ff72ad44b1452f8ece1b3c805836d09b513761d5864b0aca13721d5c52f0392120438385650d6210ec03d80250ff65e3c1d547fb804601e40f9452f89021c1c2b286b1087617242978079004a008cbfc81f3082514bec9584810aca1724298852f15811f763d0837d0b911f3e9a281d126f2618a3cbc5870cc91cb6604805b17f50a9e625805b182900ee01c803b054e259238dd0d905e24302373c5270b0e170a348c79d0f421cdc4a446718a4e002a220c7430881199615885c28cb350f44e946258a0a24a21dac3b50c4a55ea302c2b10b8117de35593032f7a09aa2f9c0531cf10296519874d0bee0294c30444187fe1102049c7270e5a1c7c1b1833d1d62024c489895088bb1d8422e45db8ed6273a2ecc3ff0d5627ec49393028b7718f47ff967d2e7d16a606c80e708b1162e35c87ba8af31dbcca6451d8e721d4cc5b44e1a7c23122248cafd15821bea22ec3b70b9e12841ff890d11d658d444a845d26510cc60a995c306610d663fd96b686731d146c7930a854f1d14ba482d110b107fe35e87dc83eb07e41ac81ff058e0b2415081f5090e2bf42d4813f035205d20fac1f903fe0a842b0856503ea0d62150c5250a522b020ffc359054206ec2b28561135207fc24484870b520dfc1aa849106720dfc1aa8753146e199433686c90d8e33343388791197d07fe1ac81ff0ac2)) (q (ReplayFast.packedGroup 6 0x1ea498189de83372d0c59f8c110cb61d0c9db419792e60cf4020418f80aa0144be5417f943a14f20bec563075105ce03b807500f201ecb7a414f82762c242868aec827766342838b1e8273636436799eb00a201e41618365294104de33f99c4826751ac3d7412f8d7a655a095c56d28c1045e3b18d44821f24843d6410b8eca278207fd613295e2772075c74b30f503a62c285590aae1a243929630817f1b3c4aa40bd84b21172059c1430b81024e0069465237101fea818505094a160c049807f0c2e0cea049ca2733cd01fe15085290a4a1bfcc9985b7283d01ce53b91ce80df2f6c608944b0e8601cc99d8c3f00de2f143f08b7680df2ddc5ed806f05a22eb2037cbad17b6095460887430d56672c0bb9303125a215449788431fca0b9416b899d00de30dc0f489cb1f4e4bfc41e82e3046e0e640c3406f924e4ba4496944b00e64cec61f8c11133e1d34bae979d187230ec9f0987d00de15a460f83410bb501ce03980b31726512c5ed899f01260d8c5e28bad00fe5ee461d86a30be230da049c0b3289601cc5c98bdb286230ec34e97b9175901ce5c9807318721b14a2580b30ece30445ed835506ae50c45e28c3b067a54bc34e856901263004b338317026607f45418c2b0b12307c24c83b701d101ce059944b0da601cc5d68c1117b60b44c8540b397b62e4c61f835b14a62eb2057c6170a0a6402037cc2b17b61a744cf8c3f0d76584c0b0892f124e2e4c47a92e906c263ec60f806b187262bc9f0406b8ef24f9410b92e50daa61c413083c315b22c9c0a095508093045ca83403d807a438c1bc90cd007a438c02a90d900a643041b5837721d20aec006403d80aa014c860871b007a01bc024806b21790126037803d00aa014c38d90d9045243040a980490336063c86690c51026152a037c02300f202cc0f990d0809301240ce90cc809300f402a80530e3643042a88446807b014c860805721ea01dc03d84c5099e135487f91051eb600f402990c100ae43d426790ff098a015438d90d90452054c03b807b017a218c29c877b066900f602990c100ae43d426790ff098a67b4037804900a60c8402a80250ef61db418d80210e3e42f43cd82dd007a4344ae290f2809301bc05780532182015c87a84cf21fe131402a90d900de02f443180490ef667b205ec05721ea43ec1e9805500a61c6c4a390c109aa441426790ff21b208a40a98059075a4dc486685b314d211a452d40af80a6430402b90f5099e43fc26290fb33da015c87a83d300a60154190831521824364114815300b21dec0248863128a02bc9b8403da1f6014c02a8321062a430402b90f521b208a40a98059007a02f402488632e7202be1d680af06ea433205ec0530642015418d80b303b24342059c2dd004242f2037c05721ea014c86084cf21fe01ec03b84c509aa3d6c882406baace04ea006d265001a068c8e240419e7e25ca006d265008203ac0359261001a4254059816d26ee45dc0379247017e02f429a40bf80d649841e783f307ee4974734926880df01ac93080b326ee45dc0859095021e0034095808f079e0fcc1fb83e900de497493481372d1e5ccc118822b05ca13148fb921f0f9e14ca059c0bf212a0bcc0bb806b24c2043c07f9177016604ac1f9925d26ce28b2095c06b24c2003405e8a0e8167491c89a9095021e0bcc01b80ff22ee02cc05f925126ce22841cb96db00960414401880f0fc60814191813681ff44d405f806b24c200347f98169025603fc923847305e605dc035926107e60fdc1f4925d24d2495c51688350fdd04ae035926102d20034a25853d32520fccae840ff82d21e3c3ca865912be138c18440bfa12a01ac930800d07de02fc8bb816908e662b205fc06b24c20fbc1c882f30166043c00680ff1ada14cc29e9135098a05cc05f88f7248d03fe085806b24c20fbc1c882f30166043c00680bd1c8e283c5309247226a23dc05f80ff026e078c172921f26ce22842079893074e1da410e40ff8216025c406880b1d6e200440c881f114205fc0d9856b029d02fe08580970272206cab2880d09361d2c75b881909765aac0be98c7114d02f6085810f098a01bc09c40b385e6499405f81a7017e4ddc8bb810b021e425403787ed00d6498405f816d001a02ccb47925d098a20ea037c80b00dd02ce84a898d001a3044059805900d6498405f816d021e06bc22f846d08de03fc05e8c17003a0242059c0bf00d64984087800d025649749328c11034e42543f6840f08de105460b92510dfa02cc3259892825701ac930800d1fe60fcc15f40bfa3b644d2037c81f26c501ae03581a924c901ae075909501be01bc03585690a0a00347f991350256663452784b928962804932859f0a0e14440cc925d234610ac16c83ed074e5c3c1d790df0702495c05f8453091663a46258bf70ace634435499c318a504ae932819923465b8c075909501be043cb7f406f80de03ae0d5926480df425415a91a3012e1dec035800d24ca06a489a810500de167c92e80eb2dc61ffc404880b102e23040bf853f2d5201ac087851f027206fc8bb40eb8a0a0034527842b07da62641d380250916511c2f8876b0b2502fe3fe958a80df44d4082809701be01ac2b48505021e00347f796bb162a06ccb9b969504d612e4259881f10461ab492b881711760f540be817f025e095416883fd099a) (q (ReplayFast.packedGroup 6 0x4bd403685a524764654961893d0a2a144406c85ff11de111c09093d280ef01dc00f87b500fe164a03bd44b003e03142b98076818b01fc4c9407780fe512c0a78077008220bc96c407f80fe010407f8053018a015c27d85b7142a007a03fc0ff00a60314020805709f65e2400f807500f6519c4bc89bd00fe123a07fc05700a6031427d807700f605fc037804100ea01ec249801f01fe04ec46b88d5118a4ba49f081730d9a28420b9cb3112122b6a09dc041003e03fc02b8053018a13ec282845f0b4103fe2b78998818b010403a807b01fe124c06281770ad2007c4bc92fb0273007c1aa835b03c5031607f801f0f6a0314a61859081ff160c4c38999003e01049d3897f0902683c4da40e980ae014c96c98cb258901e66d5801e80db4c343db40258ae615bc588402380ea015c03d81e50925007e036801f02e500862b080e8803f007c99d805333d601e4843823100ae01544c389ad12e6258c4c98201284d007e01086cf31b204e4caf8041090267ac00f80230ac22c6407486f712f205dc30b89ad12e664444b14023b3d6261c4d6899912c6256c4bf89930d86173c12886ad100d007e01086cf0272010424087a500ea007c011802500f61bc41b688db28a6098c34b4021b3d6010422f807500f200841b68a6d059651fc2b48585130e26b44cc89bd136a1cbc4c9402180f6010403a848f004215940e285c3318a14144de897312d6256c35580fe804367ac03b802300a601e42b485870b0a00841a388fd11ca0c7c35b82cd1326261c4d68999137a25e44b187390179008603c858500ee01ec03a81c50082123c2b281850f4a0dfc3e18365063a00840d6406d808201d403d81730f4a01b4249848d0d9e1ac42b1842308561a5c127813b133267ac03a807b0926284c0be819d15fe2b1c57d94350d860ffc35193aa833b01d403d849314261b3ca428569033a261c03a807b0926284cc4788cb126266044d2419d95a62ca459e8a97182104ee03a804100f61234249806d0ac6292ccf5845f00ee512c29e819d037e04ec5768ac711862c2209dc075008201ec246840f00a200f422f813b050e56c485741bf80ae2bc45988b11159e141c790419d80ee01ec29e805700a61dc4b1c84ff0ad2125c4cc819d03a62b1c57188d728d90676a3093c511aa2634a3689bc832f0db4bb6406d80de67ac020806d032e67c457692d70a2a04ec3b3805725864b5c1ea805524762c6c2ff8601085e173c4a78051007a01d4023807b09262b2c1e086db288e113c0068b17037e036c13d8227056e1a8caac8265125d065ecf5845f00ea01ec532877109264f2c2b4899900ae01540cb88d7130e26344d6946d152e10bc4de864b1349065e3d4898c818b0ae4020406d898a263428399f125ad010603689b5130e0874135856900a200f403b807500ae01e403d80c5040a5bd40ce81d905020bd44b18973032e010497289bd064226b44b5873f0c3e3a8a0cec07900ea08140628051007a01b402b8295033a0bc43898973001a0d84165429580ee01e403a807b043a5bd4135856906aa4f0449e88f5128208140628051007a015c023837306e2531c006904b02a2089c13d8cc327a61a84232897d218d08764c3806d043a67ac02b8051007a03140ec836506c63ee2135c98700ae0144148423180ae014c2c39788843b67ac02b805100f201ec10e826b0ef619841188a1b142e187c01e92c725aa112c501423180f267ac03d826b0ef6198402889b5046200f414080c484d708744b1897906aa0d5c0cb89bc846367ac118861f15b508c61aa805500a20062114c2ad00190876cf5835532961d9c0288055053e0aac10e835500a2015414f994b0ece0aac47e99eb137a08c43618228846329bc06282f5040908a63dd89b4843b2b7c56d858b15c501b60368986840b014401e805700a60872036c06d04090876c78918a840b0314028803d00ae076414081e3831e258a0ecd29108964a320d9d01b25e5066e4d687fb032d05f62e685cf168d01b6036805700a215a40cd408386da1bea036c06d00ee01d403c807b2dea020c1aa817d018a014401e813906da003413d896282fb1b3c4b68ad70d461d04c6c813914b6280c3168a84818b014401e805700aa48cc2259236810701b403b807500f201ecb7a807900f667ac1b68acc80db05f41aa806d278224e404180c50fae1ce43df4083ac7626b40be8083137903160be89bc81070d549e0893d11de1ce41da81d90366014401e80c5291e0c841aa805700aa014c0f1861700ca55ec3ec844b231e020c2238375298d078e028803d018a015c02a804700a61bf4157837502a6531c4a093d283b31b1c028803d00ae15540ce8617331506ce35793cd12c5067693d844b24ed01b61aa8ae32aa624e43eb943515ae58ec56d89d70d820d540368a8482fb015c028817d03370a444c3417d80ae07943da8355033603040d9893902fa074c3da80c102fa015c0f28355036624e446281d9033a2bc20ecd8bf274a1aac4ed41d3959e1ea4563419b80ae07941aa81b3127e1f6c49c87d70f6a066c00181d30b2906fe02b81be83a7000c02b81e506aa06cc49c87d7004a01ec2b083a7142606fea1a92c3162e3afc5a3419b8f6a16441aa94350b26015c0f287b5004a01ec51083a70a0a284c0cd8ab725fa2b5a0d9d3e127822b6a0cec7d70e86) (ReplayFast.packedGroup 6 0xcf41bd82c705860b2418d81390de61904304813f02d207e42c9831d8b3201ba18dc33d0eda0b1c16182c91d621e84162816900222cdc0f28118802b0054623431388662ee41ad8b8486132edc183cba106b62e0a182cf7125350c0e94c8abd25050bee02b813b0f410bde52b8aa285eb2d5c77042f385ca003c21942e388920b8a07cc0f900ae16fa178d26f252a1dfc94e42ef8e2e0d4a176c6510f410b665f28c47170229fc5db417d97421d0c5b582ed17ae12640be811531b22f745dc85cd2ca64cd20bec6ab17ca0b6403780c102e62f440dd8af317ba192c3e0979d056e0da40be42ed96d62e843b58011288e3c9c5ee81e90962484490684b7035244aa16cc2d90f650b8e915844923060bc493642df8ed600443ce424b85da0cc2051c0a3255908f613285c3028615841868773279504de27a871f0e2e13bc183823d1462092c09b802d2e450aee0a185c284e306a42574253848e0fb407e830484131b6c0a141ff8b1a156c34497c70b2506fe31f81be82b71a7c2eb93b280a701440a1805281c708d4763401581c602842b2801509021ac460d853f038a649c2e485690a0a056cc9584350c2e10ec1c881ff152e32620ffc49b0bba3c54a3c88ac82b7159424081c50b92649c1188594824f049c28a84bc8143302c60d853f16ae2a5a045cbb703d22e0200ac15b002a02840458e1681432edc5c0801502b64c2c4978843288a09445c34015976e056c60d8e17002a1a6c04083ff1bd5005670b869b15422a742ee8f150b9a32040f4930b151a12c449689270c2e18641ca885517be573468c82e3024a37ac0c380a104a600520f3c1410065056e60d815b1ade31b412a869b0bba3c542e687ab124e34e40c3c3ff03fd056e62885dd18363c545c082d10936173499a931f0fd2589c34d82d10f562a345448109125e185c30c82ef14f62d6c42195cd0f62288a084c69b0f5624b442a892f10863f9416881e904aa2a345448d0b0c4e20f417186290c56061a082c109020a151a071c2f5176e1d242e68c1b0936038c5618abf191a377435381e905a209540f382df288a20f413882350576056c05c81270fde0b8c52a883910ae214c0bc8fe5263e1fa42f29627072a1f4c3f382f704f2082216fc843125e4c2a15dc25505a207a4353849b0e921f8c3f782bb05e609c4420883f10aa198c98f82df2c4e1df40c3c2ef030d08262fe820885e7056c05c42bb84aa0b440f486a70e922954687817b0171079e24d83e307ba0aea0adc09708020bca071cc1b176e2bcc60d839b0d4a0ff417a8bb70e9227ac4f787ab26fa24bc4968fe5112222a49a1841f2ede056c0f3809707c2038c79242f597f23f8460d40b3838a02ca0adc49b073613040ad84ba85e7126c12a82d106a221bc465854685170bcc1458ecc85e715bc037416f8b5e05ba109c21307150b662b9875d125a249c45892e926424f841d88fae85af0b4428482cd8932173c3b088ae858b1c5cba742bb8e8e51dc25d42b98142096412b801483f3078c2e441bf8e9a3ac432387691fda0f949d683432149010e02186cd037e021c0fc40438d9a121c02142b782e61bf42e482c9058e014215ac2550bed054603d8a92827b05447ac813c856326a4a9842af87be0f8c95c42a189e6164a14fc2c902710a76364997e852b5b0c8a186e4850f16bc0dd406b82be3b1a00fc01f00d505be00f816e84d7007c3024265803e1992127c01f0f2d07d600f81f4839f007c0e74249803e0b12118c01f0541087600f88dc840b007c15841f9803e12420f1c01f03f106ee00f81ba83b3007c24a41d3803e1c2a0e4c01f0a5506fe00f889e837b007c326419d803e4d620cdc01f09d9063e00f829c830b007c1a0417f803e3ce20bec01f066505ce00f81c8829f007c0de413b803e2aa207cc01f01f104e600f8b448243007c5994115803e17c207fc01f164103a600f8b1c818b007c5874091803e120a03fc01f160901ee00f8afc80ef007c1894057803e2b9a02ac01f15b9014e00f8ac880a3007c5334047803e2452020c01f158100ce00f8032807b007c0484025803e27f2011d6512da5007e01180c5003e00940c78355007a67444c34025804a26d201ec023008e007a012c023003e03143ae80250082117c02a80510d761edc49c93050d3a00f4155829f008f0d844bc89732f56256a01ec6bb0229008e4c38023008200f4240897f0d52011c0298025003e168c4de4053807a04e44bc4047807a007c062805703ca011c9c283550335011e1fd801f0d8e0314012804108be24f444c8455076e26b201ec9b5003e03143ae80250046010422f805700a2014c35d869d279e24f447a86e50dc208d401e80db00ee280c4a180470b62663c8cb92c507e205441978824808f031401181c50b2e015c0238053296e01e4b2683b3204901e60a8815f232101b68b7806d246501de028803d018a0094011804100ae0154029824904f648f491985b100db133c91c402580fe01e2011c07f003e01b40378025018a01ec00f806f00da01dc020802308be2cc49f0893f0fb64c6c578407b818a007c3ae806f301611ac563406d80da01ba03ac57331361382036c07f003e1ed4cf8806d0ae6164c074406d80ee0104011807f003e117c03a805700aa011c028805300f6253c58d86c10eb61234565856315da15d401e874327c2))))) (q (q (q (ReplayFast.packedGroup 6 0x42e40c890c2822b045485140df8b663ef42cb80fb01be045695492a1111643ba07dd0a720da42ac2258be681bf16cc2cb80df23c643dc0ab969281bf165c0048095220502862e4800104090276013802d0ef221fa049c1e30b8901f612a865280ab02740af9020808f157c3f840358ece21f200eda050b9201ba000c33d000a5e7402a80350142007406f835500fa024c0b980c1008e0ebc3bd800117622ebc5d18ba712d206ec7f0839b0c3a493c938812923a9037e00280a1003a0cf41bf801102e63aea03ec0a1000a01f406f80478c82191402386fc80fb01f406fc055006a5e7406f8b8705a21d146858b6481bf0564bdc806f0182037a050c0552f3a0014007833d30de1e84bab87370c2e053c1bf83550126000c06080a10376170c2b480fb022a047c5ef8383145e24f449c88ef0fae4ecc5f589111ba1047e1a6821910da1d6c3ae8fe51d7a3e9c6534115970e0b4408f811519de182c62d411f99b6182c62c41159fc2342c5bc40fb82b213c460d97b9023d02860608003001e06ec0fc85c308be15a40508d3b1a822fa408a8d2e814303ec0508d4b1a7234b408ac3fb0fed03ee6af8fe11a550286517893d127223bc3eb93b317d62444692409380aa00d403740558da22c041b0979d000a0cf4c71814f025a1bf445587e5041a0eea01ac00f006a03ca025c9c1255e0f4495f40358096024cbce815901f601540b0803480ab1d14bce81590b2e003c60d87ab125e210c02a8e15190202842588251141638241c880b514690156bce81590e8a1eac4968093001e5ee416887c501d62e046238055185103ee3a28159001e1eac493931f01f6306c083c1b9170103ee1a680df82fa0e0a049c59700fb001419e86410d9a5d5c37e8d49002218da025d79d000a003c19e804b0c821b34b2394232eae1bf4c9986f91a921cdc34c850508be2e0c5c387ab125e24b47f288a900fa2824677824d18b501f65c382d100fa34246318cdf09862a2203ec183048627942b498cc80975e745ca979d02b22e0c5c3800f009501de2e6874505a212646d74055867a00443d086171519012e2e68745173a2e5c5b286c10eb60954ce68aef29ce1e441fc8b910ad2125cc66400f801e053c36780051a92003ca188373000a1bf41c687a0801f003ca18835531b24cec0258b8517762ee45df871104b21aa49d9892731ce2ef2025c7672796003c025943106aa045499d800500ee185c03e80550f420074239407d86d650c2025c00f28620d54c6c8115267601f403b804a80fb00141a287672796003c30b86fd00aa13aa03bc077171a304c5ea82590e82073203bc74300ee2fc45ca8bdd0d5218b203bc7431fc21a8c5c4862d17a1012e5dd8bbf1fc22f1a007c0050d9e1ac437d84851a9219540128767284603049e5856928620d54c6c81152676003c2c482df0e6e01bc03b803505a20e3c03e804b172101f603e8bbf177a0564541407d90d621bc43888cb1266110c24d988f2a3a301203bcb9f17422d9c1698d0a809709640f7400f800a1b3c6a486570d621bec08a87670336185ca1180c10d264f2c99d98d92326163434b8563029601f41318031009606540d294f92886125ca18835531b2045499d81590bda003c01a97b9173e2ec4169879e806b05f45ea400f8ece2e0c5ca8b87006a2d92002c00506da50c2002c2c706f60b24161813906ee03ec007800500ee103c2c9836901a206ac0d48563020617ac8e690e5227e3b7484e407786f60b2409c82c706ee03ec03b84eb05f501de06f800506f60b2409c82c706ee03ec16182ab020e010414f83cf0df21c1c3d0868b287e2cdc1f7856703ca284c10f81fb2b0e049c0ee807706da06ac07a90ed028e058c0db91bf239e024c8cf91c922460bac00d41b781624f4a0b1c04f009a48ca0a3c40d036e489a093c71f0e09041e1b6837b059204e4163837701f60b0c08180df00de01cc16c8a1303f647f48a0926f05ba03ca081c2f30625037e0d4800481871d2c093406987aa0aba025c72114f901160e48a44802f1d6417e4005839e0ddc00781390592001400b8169008a40c40a3401785920b0c09c800f000a005ca19837706f60db416380fb05c601bc5e08bb9170a2f3c5cf8069045e0862022c6b1058e010417d83ef2ffa290a00bcf57267e00a402280c2800b058c1b681cf06f604e41bb800f05861b6c3bd81ad202e005c046831b2cfa4cfc20985fb008a19041d790bf035a012c06f800527ea471c35a86e922c9037e84d907d211a425c08182dd0495001688080df3426041c82b9281000a483a083c823110e18e431983dd0b9a49c400292008097444489090772252451c8a9804b01be041a18dc1cf02c60ddc1bd800f027206b480b817706da0b0c1718bb9170a2da45df8efd069d0b6604683a7312600c4bcc8412802f003c0e7813902c60dec0d6901706da0b24163837701f60b0c02082fb166e0fbc00b81e505b1058e1b681cf06f60b24163813906ee03ec00782c302c605b4530829f05f62cdc38381e5034a5afc16cd33f05c63f346c08d87198a34446b98da9043215cc5f541cf86f60b24163813906ee03ec3d086f3340a01ba07dc051039e03ec3d0400f86ee0dec18d82c902720b1c0e482c30f421bcc15587a10c2e1daca23800300de0b64039800f060e31545dc8a59178d0c6ec92813986da) (ReplayFast.packedGroup 6 0xf7419586530ba606ac0d18f071f36025cc0c40bf83ca2e8203ec7733299011e02380be807f00fc08e807d189d047601f811d182e1a740fc88c72faa1adc3698bfb171a305430f81eb17aa02ac5df8c0f07fe20720fcc11d181a00fc60b800b0d3a089c2b48585181e2fec1ff81c503f22f5422f89c7182a1dbcccb9333177e10fc4f48ba6844f3034a7498c5182a0ba45df411d801a00fc08e822d045e089c1568b72845f08b411297d529d21cf4c6281150156077421f869d336e54c4419892f04ea621a116c73d0305089e5c788fd0bdd08962cb85690b0a161cbad8c1d0c1e309208ec4c50e7a00fc112818300160472112c03f03261424262873d0306002c96b4183982e2f842548bcb03d6665cc628c07184a31242b482d7176500fe36784db32be08940c18c0d17d200fc2b4858528e6303a01fcbd527961dcc5df947f007e10fa0c1c225044e1b3c26d995f0ad216140c1822d17d653f460e422d8a121d5c96b85b10dfa148c37d4227844a1b3c26d995f29d24f2c3b981150bde087c71799952766185c49786f711de51fc357843f03ba266c5e342258d9e136ccaf8c2718322fdc3a193b3125a0894a7493cb18961dcc5f1987d05a62f32112c5690b0a51a4619421f94a22fa208ac115179106f6055941f267202dc07c99330e9e0874244852903790856a3795690b910846a98892f11ea226434e856d08ce596c33b870f2fc1033e85a80cf220908361568b6e840b08045ef417182d205c20fdd2952536166c8e7411789321d1c395410d8d8a09641398bcb155626bc4d98bb305a608043b1874526025024173828310da21ac0a98233109623bca8e82850fb2045c08680db09a60f5ca4641ef8e7e58647d341e5976a23e45d341cd8936128469d4085810a03dc0e641dd97a61cb45de4171aa1a1db44e940f98b8a16fc21a870702e203e2056c68f28de02b4b9440b7ac8a160c05b81c8839b5534b7d81ac832716bc1544183b1b205ba065c7610195012622281810e721a743d5892725d2060c55998fd273615d4394804900dd060e5ec9715178506065f1818118a6260c34e87ab124e4ba4b8a8bcd125e23d403e8c3d12b2309c35d816117360d8400f8c4b33064f820c0c9830d3a01f461e89b713761eac49789271262226447a93c50fb606043b88c0900d630cc2c4950503062dfa0c0c98300fa30f44db89bb184e302434e87ab12621f6c49788f508ce15c409782ff30f2169411a83e30a1e64f2035d88f00d505fe2c184a5333a0314c5997d282c72fdc9d38c0880fb2ed45f19749124e4ba40b18c530db605fc619856100fa05dcb22867c82ff058c6298be32e92249c97498fb184e4c7c49788f50d3a05845cd8d9d179a0b4435d8b7f03260d8400f8c4b0b9e1d6c3c8416382fe30242b4816318661a745418c1882ff30240b18c330db6071415d800b18325f545cd94e91896173c34e87430f5624bccbe8be282c71b6c2c294e91896158401098d3267206040058c2718120f3415d83b7257e4b14b2f84cb2315048e1fd93ab276502061fe849b0e8602043d58177125e24b444888a9083a048c25e411d838a0aea031c1c500c503fe024858502c502de39982d5023a03fa055c5830ac259140e685610b06031402492ed32f2634c22884870912507c34486950d02160c99c84a503ca14a403d80b701561c9c4ff97650a0502de3448695015664cc05b8888815705fc690824101561c9c0ee41cf81da5d4c95241c385ee2f2a024c5830ac265dc02486db0b06519c0e781c30b7a4d7427d41cfb33a513c2c180490ac2089434486950d024ce406292ed0db6519c2cb81cf0a4a154c4a5848f313e00340f7843f055a05120f7c6db04e60a8c1168a81139a17d40a291e9341642dc8838a5d233107962c19339094a647427d97650b7d073e2c184a5323a13ecbb2826a80931b6c2b0858328ce591402496c711e250e20e6c0492d8e09920e4c779139d06e6168873f121d06de515885b04d1069e10a80c480fb313c5da8b7f0d3a01f20cdc3ff076e15dc301854880471a74011419782ae237c726419384aa15041a841838d422e6c4348c08815b1b44056417d900a15720b1c00b04c905664ab89a0829f08142e4414b848a00f209bc167026d051e11a8227247d04e6d0385c500dd01ae34e83ff0d7a15b46b18467025e55cc22c84550b42169411a80db07ae01aa098c07f0052097cbaf82110d12507c13b98cc804b00943d0412981b608cc09440ad84c202b414d82a4825b0b541d1412984fa2be2093c7792af20c6208fcb8b0af62e42004c16d058e04ec08f8009000a14cc02083f706f61c1c0cb944b340e05b42c8980f2eb1047e08f816d034e01041fb83ef058e04ec35896030de9047e0b68041000a002429983f707de0b1c09d8567094a1e9c0c9816d0e0e15742738131074a00b43a79799168100261bd823103c606440d28008822b0a9c5ef400982da0104bfd837b058e04ec11882c9166e0fdc38383ef000a17142b4816d0db62b942ca98d9065217bc00489a928d103ee1b688da81bf00141bf40b982861722012c1730049028660a8be91836101c6074025814212242438024812b05cc00183450686025403d9719014102561a2807b056d00262d98fbd0b2e037c08a80fb012a002405c914d23c63adc9bb88212f6a463204ac097012a)) (q (ReplayFast.packedGroup 6 0x4542f781dd087e0aac36284a1017e26a404d80b71771008601080bd1862158408240dd8b72078a05ec02127e629b45cc8c49180e30945f086cb0aee026c5d940b78d960a0c10083b7111e2e8204dc74505a202f2043c37f0f421e741fa9416810b0cf4455986f09ee599c177823f153d00860e280210556021c536800b27e60aec0a185c9016e06b407e8f0f2df60674042933f2eea0bdc3d08bc90b160602010c0870042026a043c1c5010d02de536800b016e064c2c293f31e2e29b4005979301ee03740d298c3014e303c5c68bfb17aa3054250876107fe0edc34e82590b9e1e4451d914b308222d2053c2251819021e9f98a6d0016050c2e482bb042a16148be8f1708be05dc08e8087014e02149df4087810e03f410d8298814f29b4005819102aa0aec2c28143042a06549f98f170b92117c0bb811d22fa01642cb80850442026c16597752f320ddc11187a10032029c83981810c5e1544b26411d971e2e5c5c8819b17150216536800b010a0efc15d858506ee026a042ca6d00160aec3b98585028617243d2808501360ddc7878c731a420bbc4e941058b0a1f243e58725104d026e53693f3020a026c1148b7a813729b4082809b04522dca04dc5cf14da04143b0800d055a1a745ba8b6b09421e445b3406994f2026c03492ca820b1a745c78b8b172207545c640c9838a093a062cf0f18e614ec1d09a048177080441940b98302313a05bc1c50171028e055836102fd028605b80aa813f07140fa4061813e30d42b0809f186a519c5fc8583094a302c03085252c8a507c1c385c5039e062408e8288813f027c2dc8c0b07fe306c24d80610a4e35c42cb85050aca2fe43548a1f276624bc4968927112223d445493c5097a12ec08283930736311c0508c510e461af421c904123ce6134a9b815704ce5a52050cc1b0aca2fe49d9892f0d5201844df89c30a521494357963b049231345ce82b93069027e6058c1b00c2149c62984c50b2e141404f85690b6613a422087a923da4654968891b01ce55944ee813c813f302c03085271ae2149404f85c525a24b6c226910301465c4204fcc0b1836126c2828bf929fa4ecc49688a909760e449688fcd089a56bc88140618b62027c0308c0a813f16c42db8c1b137e270c2948525098a165c61a93652cd6507c0bb978b17f20e1cc078bb70d52031496d9103256645545f281cb0b020e4c0928653119e027c3e940618b7a16dc22f85271ae2314c60d89bf1386165c282806118a2649c5fc80818d5216f42db845f0a0a0202030c49b0d3a54c435e91ed125e24b447a88a90dca1b8425e80e50c6218bc0304091805e009c0a086de810702ec10795bf2f21017636d8569057615a45ab806f29020b841aa80c900ba2e4434e97b9175501762b681ed171501360e2814e80731b3c04140138ed61e643a687190a021e849bb80910026630c91d8311026e13e2009c0910ed61e649bb871925ae13143d0877b009a07f401c8597340a12bc288805d09e64b74c619155001a4b0c11583ed0ff2004c15f827b220500e602680910ed61e649bb874d25ae057c262877b25ba630c8aa83e304560c4401c852125865d1445f88b701aa02844698226814303944e481a124be10b4c4c4091a6ee4b5c262877b01420244026815f25ba455400683e3045600e40728ec681431dac3cc87190f42059c05084ae82cf1dac3cc87190f4230442e180a1826e48ea048c7a126ee4b5c3bd81fd012201762629a05095e094c2799155258610bc02e92b2812307f43d081670ed6091c00e8c110b861b9c2c180910ad213cc30980a0844f08ac96b83e30f42091c262877b0bfe004c31c82730db60b2a091c5cf024503a616a98cd316601fc2a780e884274ee45dc41f997aa2efc5d38d9d183507969499289096e44f2083cc1b020e2eda0becb87173a2e146ce8b8281370f841f1809a82f70504252855d30ea05f20bcc293232d04763c49102812f02fc16884990e9604743ab813502f6025c0bc417b8cd619d43c84179b3960d443339018826b0b4449d8939121e1f5c09a409783ca111408e80bf05a2025ca25875700b607940bc8177045a12643c8866d0b9e1314ad49747273615a42b080c50aae1564441885f0e4a084a0bcc11d0eae02fc16884990e9607e40f2811d00b614243ab80bf0932584c3c8892f125a249c33a85d10ba6210c45488551162238c974865313123d8c49297f12c820cac113817902f6259c53887d105ba0f743ef883d16d1089e4bd939b1b19079608e805b0a121d5c04b944b017e0b4424c874b098a089c11781e50ad218d444e422f823a016c116c6ab16d1089e168858503ca07e6333984e83cb53a416896130f22249c33a85cf209e4c7c1a5800b06aa236c6e3411d812e512c05f82d109321d2c08e81e50b0a53a40fc8765044e1e442e782a6844f1a749948877189d07e624c84c51b92173c3b087910d521a746c28327189d07960f28db52a82249c9e298731b2d0796619876505a21d2c31a954130ae043c2b48577125a0d543e580eb2ec1047605f82d109321d2c08e8dcf0eba172cad5411d817e36746294097817e12643a584c50b2e141caa08533125a025c5e6904f0e55025e05f874b2a8224b4454956d024a65ec24c80c30c760b4447188b1098a165c29985070eae0b6c9d797f109463d8c33a8667208e) (q (ReplayFast.packedGroup 6 0x11c614992f173a1a3460d84990262136cc9586cd0c2e3e94626413185562e0435582511d3d047e0218bf900fa087a021c5610086020408f892725d2612c9cd856917d64ce4055941f037a03e4118821c823f010c39c930316d9010e04086c70ea61204358988b2b5e519ccd694d5052215a43db893d11de3f941c8855f023e04c4363875309020a442b487b7127a3f940ac893b11c622c42cb804302962494c4697f10c2e054c11b86fd03ee0deca63414b98466624610404389021ac40219985038e185c312801c82631ce46068c130d4666cc2f094fb1829047e04086c70ea61204358988b2b5e519ccd694d5052215a43db89390fae24ec45887392c764c0c5b887392606239ca5e8b7280cb1b6c4dd89b71866047c5fb86b1008e1204a33988b335a314c61395af29aa020433e857d127a24ec49c88ef11621f5ca1a8c452c76312c60c8065271624141db822b07c6142c87a95812575047e619811f18a61aa45f1816117360b0c5bf8bb501020954b0983fb0d8e081c4979835188a63a4625411f80fa2f345f1802106aa1b3c4638c2730ae306206ad8e90c9e0542061cba117ba2a345b540c191ea04bc04040858ece0d8c19e808506fd02de34e841b148102065e98bfb0e8602045de81dd016e302c99d810f171502de0a5808197f6030401298d92676301c60480810e1a1d5c5fe8ba531aa02da012c36104e60b94012806f0e862f4c4c289811816030c6048001067a1db46039923174a04b434e895932b60b445fe892f124e035404888ef11ea4c7c2b48b57100a007c252855d180a05dc2e7875b06a21e4412e825b093a127c3e88885106e047c483891703ad047e31086230772080c30340c3804a01bc5e9998d0ea6602c5ff8081180e030c60285cf0d8211c460186af023e185cc9d845f0a262dbc2b4894d0d560954aad84a5125e2e9447d8d150ca5047e3a98025331a1e2a061d5cd310a2e945b7861703de300a040c025331a1a744c8808109bd03065e98b8b0186030460540c397162fecc6c8c0732b624b447180c317fa047c190833d2fe2302208fd8d9180e656c496877306c62f4c5d282d130fa047c6028e0d1811030e5fd98d9180e656c493931f0ee60d8c5e98b8b174a0b4465281770f9a02dc19e811e816f009403798d9180e656c49688a917fe126c06189310fb6249c9e288e30e8626144c08c09016e54fc4fb946d27d211d423b93d3065618c43c3411f8d7e009453a820d0d21020630b95cd180900960128c070d3a020408f81eb1816648c5d28bd32c260584168892f125a2e2c47a80a306c2007c5ff8c050b9e1d6ca728bfa810307140f18bfd004a301c34e8ba50e8a020460599230eba053c5e9898b316e539c5c583550ad204c4186414f9816052e5d28bbd1b3a2f4a040c025180e1a74010836506c62f4c5c589e9177900965fd814b17ce00945fe811f31b2165c0e2809f23da06d440f88cd01022ffc2bf858325b50206a7e8569027202042e14025804a2f9c0a5d92f1716047cc6c814b181500960128c0917f6142424c811f31b2302c3a993b3125a2e9416d809f20b100e601c802082972f4c060c87916dd00965fd800317fa03045f387432766126449688a90296009428294d90976109c601414b8c2e192c7f08c0282530d9436b8028823f04a4603811f124e4c7c9748bbd17a60774b8a8c0b00424cec1aa8b8b26022e92094c11f125a2fec3a18bbd17a60774169800302e62ff40dd84990eca641a08fcbfb27662f9c08f8c070182077208fc69d2c262e9206ac69d125e249c47a92e927c21ef4c4a829d180a0d545fe801f1715020e31e980280e31aec39c87790ea6149c29485250a0a1314c5b869d05625d1c1aa8307125e24b4448889911ea238c3c087850c2e18bc318861f06420cb43428091010600f406a811f28ce09b40a5835b12ee2f4c5e8807107f6118c20c99cf08722234094830b08ad052e136896117162e2403887d507f62904231888d0fea10741858e3108ad047e0a5835b023d052ec908bd4827b2e645f098ef176504ce3d08f2705da052a059c0b306f60c72095c8c50fae5dac09540e7a3d64b340739a05033206a40d586d922a242bc0ab87ed29aa3f2208bc5cd022d04963819518823b149c0e28587057502bec9b80af05fd0456515893927d64f9c984410586da003207bd5cd30562ed205fc25906b61b249f640bd86da008205bc06f331a3024c478c32815b249c49893c50fb616942338429182d026e05c802100de026c6038c3118922f8439c85d916f9026e05389a7135630145e48bb10d3a119c35e809b119204cc11c862f0c62057cc9e40a78c3e029c04d89f51749026e04d97b6814f27d45de409b92361f5cba4408f8fae4c2c5be402980424fcc3e387710ece00a402fca010e7604542f781dd25160602014c0210f8e1d9c3b893f300de280408a85ef03ba14cc1db92bf2f26577c96693d108c2087a010c0a7004251f447e93f30f4a0b0c047805f013616d4056972933ae07c40149682814f008447e947d02de16142b486d72f8e4fcc5368329014e04540ee83ff007e0dec05b8c4f2a2e060a05bc00b0302172422f89c6811f008447e86d727e602240478b4d0791026e01086d72f8e4fcc37d8acd0dfa08fc0f8402194da4fcc01094310d9e627446d858520160ca43a88569007e) (ReplayFast.packedGroup 6 0x312462893e112721f5caa08c16806f00cc05c83770ed232dc1bb803301721da403782ab00ba2f8401b943517b901761bb803301721da403782ab0bda1eac497808111ea04bc5d98b7d188601660f482b4808b022c15a40338036001c3bd803308a255140244033803601bc15587390066314434e9531006f030449740338556001c2b4801b00661ce43a98b51000e1dec037837706da0dec09e82bd058217e497284f31ee64d3474280e680671ce40198c4918a22df43aa86c12cc900ce0c6869d0b165d1c626401b800e15a41bb836d06f60aac9f980370ef601bc020805d0036629ca3a8f0f25c6026c1d0931100b20efc27484f3003a3d44a4b806903560574195803280370aac1b693f3006e1dec1bb806f008201741bd801b0a1a01141df88fd27e2031478783a10ac6401414692cc80bb2ecc2c58bb0808b1d5c037850d0e7201143c2927f123629d404740458ef62a64192858b1791010636798d9005100de01b82c3267602e201bc36d27e60aac01b800531b22e6c5e68c4b05062f8a01bc0b906da4fcc1bb837b006e004453a8041077e4cfc0e140418ece4fcc0b48e47023100de4a887eb0f4100ce4ec8037292d001e1b6800701f663149f9952f05c2017a00dcc250b16308a003c007003600140198a011d8a4b62019c0070082006e0038ec500ba001c019806f06f6006cb6a804480375bec8ab8377250a0b941b691b10036484cb3e8241029a5e640ed95a1005a1ddc9af80b92fd202349888ee080bb001c019806f06f654340a486490b3100ce037800706ee0db40198ec5060a2f2c02bcbcf131e2f02019c37b000e00cc76291ee80670db41bb82c506f601bc02e803300fe12bc2cc986f02ea06ac05c80570cbe166c770407f86f601fcacd813880ff0dec1b6837700de0174019910d062a08ec172800703560a3cb3e85510362207c405807f01fa031c165840f2f4209cc2f580ce80ff1fcc07a81e10b3a465a019c315047609c40b681a9006501760c8836d06ee0c54172837b00de001c022805d153659f41e2817880bb0db41bb80070a66599c39980e8808b06642574037806e6542020c0050a6500ce257813b340d001e0378045002201040038c4f006602fc60b8c312a663142022c04106f61664324804106ee0dec2cc80fd00ba0af4022805700660bd405c405d86f60db40fd8599008200cc1bb807f00ae1e8421e805d1dc202e203fcc73008300cc1bb836d06f60b0c03f84af0b3207ec0668103008204fc093407f858e0b241618033098a0ddc1b6837b00fe05a49718b57060a465c8f7910501b2111a03fc13b166e4b8c03f40cd88fe159a059c005289500ce037836d00660dec05980d5058612941bb80cd0aba074c2058615084203e2066c0d505860dec06681990c2a681a06ac11f01aa01ba08fc033016612941bb836d0aba074c1fc840b080a10845528a6b0d52040c0a2817d0366111207ccaaf0b31035601980f9094a0dec75c819901aa17a4d0340f9894a0ddc1b682c501d20722019c06f023e03e43bc813f02820db4066837b081610242a78033095e681c105813a823f03e43bc813f094a05041bb836d0aba06140e9817b0816101418b803326ee2bdc03781d1010203cc1e295b30aea1b743658b81183631345fc86ad024503e605984a50a7e512c07c855d080a29ac04080492a9e114449382c325d211141ae993e81f302cca25837b03325b1c25740d585860db40cc8103253102ce252837706da0dec06f876b002213e43d083eb074202ca05fc28b18a102561b781c506f214cc75d952f07ee1be40d1818b03fd01fe148808080fb010c0018739038a011c29f92ef124e4ba4040807d00fe53f460d407f8ad2170c030830c8087165c36d800f013e0714000800523da06d4412884f012a47b400680e506fe4a0c119941b06d1000e6298003184e011cc5e8c188007000c629804300fe027c0e285c5003a15a428284e90462020460c94f108821d7c8f691951392065a03fc48102c501f62bd984a80cb14fc023c043007201940408047181a01f403f8c1a80fb1aa4363857d2e8d011e02386af0102010c01c80652766249c97480dd183a03e403e8c290d8e1ee41aa8bd70bde02fc5c786d1279a0b0c7e3848731c6035203ec07d0bdd03e63a88753329a30a206ed3b3125a238c45486af0e721d5c28484993226619438b80dd05b62eacca68bb681bb416406e904e808f011c040804300ca1ce401c8c213226311c03fc0bd007d011e01c804300ca011ccca8b7315e62ea2023c081008600e40328c0d181e4bc4497892711de4ba4cd9939b182a15e460d40438072019402385dd0e9e010c07c8c0e808f011c607807f1825011e01c806501f201fc02340f9a766249c974892f112202041fd995f0d5230d4363984b0ad2027c0e290590b8a170cc2d845f04622dd420e8267001901fe2c180ab0ac201fccce80a101f206f404197ad04625872023c74f00871584050403980ca010c5f68039008e019461a875309021ce404081c503ea649c2e485690a0a08c4c95878d3095011e24086b100ca011c040830d0b2a53548308093052203bc4ca9568808f307461a8481010216549cd80931276238c02386172cc24514b014047924a303a01ccbed09021ac401c40438086047c3588481311656bc0409467335a53541488569016a)))) (q (q (ReplayFast.packedGroup 6 0x845e88be9005e012c70f8e2131de334a025cbeb17a200840258c8d18b21d74423404b97a20b445f58255009a1d742be86c7305e012a026cbeb09321d2c0108e510a121d5c02c8e45009a15dc023404d859a18d47258e390c7a069cc5c404b97a2086466e4045a8d253f4744403b804e0db40038021000a01942ca402786da001c01080050006001c118836d00420ddc1618005004e01341ae86f305e1009e0038231005a0ddc16182c705920db41bd80270de601ec17880d1027e60b40d281a9235e525c8ca928301ae23da013c021004e172201ac36d000e00841bb82c3000a0dec5da803504620c2417886f3013e172201ac005176a1ce41b6800700420b0c0328035039a00ec02295990af634c2022c005176a1ce46a58d2d2a8e34e201dd4f51a9651a469640359a3a31a466088791aad00be5e88be9012e2faa016c007033206440168231032a0ddc161836d06f65b54bc280d7060646548aa819723d900b61b6800700420ddc1618005058e0dec2e185c90de601ec2438175005a1e9c2ca917d241604fcbcc83a706ba3fdc1788f3d03ca0cdc7d9402d800e0dec1bb82c70b9201ec0ba86ed0de20014032818e804f027c0a1401981624ddc886400ba862004c00c802700163092013d431004e004c00c8c24804f1d9cca593f30096017c558801900260084037808118462e3c5e0846704020a64a379236803300f40178019076e020200cc03b0ece652c9f98ab100ba00bc013802d00261f1c33d952f0f4a00d400c928d246609e4140800d01de43d200cc03b0ece652c9f98ab100ba00bc013802d00261e94bc996c52d0e24dcaef8299014a00641bd861900e636441ab8de4806b15a423380450c2e186401a8bc7040227c202ec03b005e009c01680130ece652ca1893f3007a2ac402e8507252a48e410082811b2a43fc1db96c5257d017601d876732964fcc01e8ab1005e00b4a18806700ba0edc72e406780761d9cca593f3007a2ac4013802d002650c4bc996c505320dec6d0807306ae37d202ed23304022f2a01ec03b0096017a01dc013005e00b4a188021012a00ec19e93f3001604345f0403b800e0dfa017c013005e4fcca18800b189100be017802d00261d9cca593f30f4a00f4025800d00be2ac414c956906fe1e4c02e891d04f200ea02fc0130ece652c9f9808480bb1e4c19e891d156201b201ec7a10ece4fcc013802d329622ac1a283431562012c006829900ba00f407680f100e609e491c92370b3e46fa02ec08901a1012e0108006805f00b40098767329650c49f996c5079a0f2caef80310f425fac7878298805b00840378013005a002c3b3952f0ad2652c9f9802f0096011430b8619006a1364677404b89b233c2022c4670fee19a4488402f8ece652c5c3802d27e6339c0178cbe80775244946402f8ec2173c34e879109323382016c767329650c45cc4013a86254bcc53801317c215a434e808117b22a0c5ea401380261d9cca5943127e600bc5cc8c49005a0432017c02f0026629c3b3994b17221a740168bab13d22f0a017c027002654bc26287670f8e1adc2b4877b010200ec34e83ff08ce2a0c095889511ae240c22a84590b4216946b1812f009e0f5406d850500f2038a016d74b067a1c7c16f4027804201ba009d52f09e61e9427498a70ece1f1c35b8569329650c401080070026068c0d584bf06fe0cf4a5584f5026e109401780270e6e1d34069811b21a6011422f96b9005a044403780810f5661e405682390096057c0a393d2805b004c010800703460dfc19e94ab005a0d0c0f9832103561d9cca5943127e62aac5628c60808b54bc3d28021000e004c0d1837f0ece652c19e94ab004e034c21298a70ace103c0d5819909d24ddca188045155601cc037404582363c2468292eb02d6044a009c021000e54bc27493770ece1f1ca1893f30ef6004c0cf837902ca070416f87a10266298c3a6854d0cba0a340334013aa5e1e94010837f067a52ac27a94ad068a0d0c21281010e9a01bca9784e926ee06b4a188021340a578cbbe83cf098a1dec00992d7096a22e4890403782062e1c5f28b6b0d920ab402e843d067a037a019cbe5176e2e043a2829680371db4177831505be1962003c033000a0b0c022805f000e2dfc43c8b9a800f01143a9805f00660b0c00d80070ad20ddc1b682ab01e608645b2817d022a00dc3558b952e8e1b0434287770b7618f416282a12dd1017e0228033000e15a400282c3170e1b2402ecb6b305e2f8a022c01b0066001402e8d7105562f945c08045188d017600d8be500362e04003801b00660b0c1b6805f176e00146b882c706ee4c0c493931f2c4e0d746298c1b331a01a427484e500b9017e00d8033016600141618377055614cc1a4904f00be49fa034c2d106ee49fc1b6837b05560ad414b82dd02ee45440d293770cbd017e6b88b8101e6314c6148c1b056a0b4416e8b3a80bb646420140598b9a51144228714806f1d0402c40338036001c2b48033017200dc02e805f00d2240c3eb8075aa82306a034c01b189a063434e806f000e0ddc1b682ab0dc6655430b861917f21e8462380110e9a61742c78eb102e24d1417b8bce80bf00cc05c80070ad2006c037803700ba1a741bb82ab00be24bc49388f525d2279c03a93e10c2e308c00887a080bf006c00383772a621cdc16f859280bb) (q (ReplayFast.packedGroup 6 0x5e5da8b67001e4cec0058b83055a0412006c0110e7200345cf8ba116ce4c0c493931f281604a45c1400d8e7201bc3bd8011001a005c5dc8b6905a20a5c0bb80191782025c5df4019810a00a43e686d3008a029c6d84017802201bc006805f002e2e1c00c8085005202eccdd4017802e016c187405f8252004200cc7390031005e094801680332dac5eb930b295e27e200bc2cf0e72005cbd3838e802f0c941678759170e2dac985892d282212b410282f8801b0d541b68365001a0dac1b7805f0eb20b3c192900f2392006407281b1104220040358b6b2616005c19c892d2b822172035c325059e1ce41c7805b036e21acae0956080bf2ee45b488671709015e5da8be326022e6a008c02f176e2e049858927263e24bc3558011179e0b3c5f2803304aa589c0bb8433293e2fe404083fb306a3134083861b088900460178bb717024c2c49688e300ae00bc0378bcf176e1d141678c352616042c61489310fb6249c9e2892f11ea22644df89c30ef61dac00880150072017a02bcc53154a175402b405daf7e24044f981df188d015e5b18c1a80a7005461a40458e72020409489f504222e5a01cc06b010100ded078080805f00bc03c874500de1eb449392e9006e00e4022800100a62b845cd87530135014e0438be2808b1ed40be8ae1042500e60378079005e00dc3a2803916d61aac0228bb90ebe0252022d5cd00c6028a01cc06f00f200bc01b87450f5a249c974892f1fca367404085750d8e23643db80390002018c5bf80f7188900e602980050f6a2da45528fa100ba01cc5dd40378e8a1eb449788f50f6a1a744c7803717ae36745708057171e573430b8082806f1a743a287ad12621f6c49392e9125e23d43ba80810aea64fcc9b8d6308ce04bc4dc93bd013e141430b85a50f3206bc3a680372b9a25c45dc8b69008a2f1a01bc3550f6a00dc5708b6512c201145ca402f805e01e43a2806f0f5a249c974803927c102ae5eb898b171d00be037803916f601e45ef806f015600bc04040ab8e8a1aac3d689310fb624bc47a8d9d179226ac3a9875d1896308c000833d008a0204620874d015d029613f80808147185c061409f93aa060204dc7b5010256ccc7f407980de026c5da809f00f22ebc3518741286a24bc49388f525d22e84cb08b9f06c2000435d989b1752007c5d885e3010101e604d8bb500de027c051975d17621d6c03c86bb16ce00e429b40a3813e01e435d8b9f174220c45b3409f9706027c34e81611741027e0008b9f277224e43eb9541174d026e04d86ab16cd026e3a9873900de02564dc808081231d143a18ba6811f2f04c7d8bc2811b313461480eb1835022e5fc8301173902260e2807a810f2934040408385fe020201dc6db007500c636d80308027020c009407d80fa004a021c04300250216bb68012800b00140094047808e004a03fc09f002501ee36d82ba80030004009400f801e004a03cc7c1002501de322801280e73524009406da712004a034d92f0025019ec6c801280cb63a40094063b10a004a02fd44700250176320801280b31b3c00940538d9a004a028cb9128ce2e22026c56d02564f0a025c7450269000e00180b8808b1c040844041a6be179a01ec569047900ee3d381c50061004e0098c16805f1b1c29b40258fae04944864013aa8200bc0098c5117c2249c98f80250ea21d743ad8753184a3124627833d17660d345cc836125ca573410b86d5025a02441f58b0b04c20482012c92725d2004c628802532461eda012c01318a2009401cc575010100be5f0801318a22f2c6ce8bb28027004c5e5874302522e640878be080272ecc0128013184a00bc627808105ca00d63ab85710a0e12643a187ad29ee24bc4968899115222c416d84bd277619cc33685a9032d004e1b1801318621d0cc6487cd173205dc5d98be12f4e3292009c363004a0204c4788cb126200d4009955d189d00d6040853f004a165c612858d0a0e21440658c4880630cf43b6836106fe006c15e82c1042e014c028808680135f0c972821714be1b54004402da7360202012c06f0e862f840128bb305a200b45e58031184a02ac08e8c3118a2183424d875f265500b65f080251766071401a8c25005e31440168b7c806b149c08e82bb30de314404085830e9a30c4a658c42804b2f843a18c4f0e76060c6288bb305a2546c09e892d006a30940518c31114a009201ac8e301d62494c2a8c488063676cc2b8c5106aa0082017c363007900b63ae807705a2310c985892d124e238c075931f18925eac1a68bcb1732573430d8617124a313a015c75d098d0026a6a802b00621c7cb3c86832fc9001e08b893a800b001c002800906f612042b282310b9100160168009081e0014003848100c6165429f8038805b0db402040278ef237ec201850307861b7a004c027006a0db400382c3000a0aac01d802f010200240168045274e303c3a593b3124e4c7c1a6991319ed011601a8007004e00ec155836d000a0b0c0178009010200840228c0f195e3ad476d8af301ba3b52022c36d000e00840028d71006a009c01d82ab058600bc004830d008900b6040836d004200140258d711bfe551c7044009807600b400382c906f61e9c2b099790ab211f42e19449001206b2025c08105862e1c36580051232012c6fb8ded0e7215f4398404b81021d2cc898bd6805f) (ReplayFast.packedGroup 6 0x15845f296130ca624bc0bb884311ea4fdc5c08b9d055a673c13786e517f202d422f86b33115004e04080110012306c00080070006004c62686112e9a056c614946717f1004e00080070006002460d8bb70022005c35e89bf13861a740098499093e1274614946717f2150c9d9815b07f624bc49686170c6218bc47d889111ea238cae6841d087259045ce80e10132095c49540138002001c001800918362edc00880170d3a004a00bc0010ea21d5c3aa8c29189a160c03094672b3a0274b278bf9027e0f0c0ad861700826672008c0090002001c0018c35138a24bc04086bd07fe00443848be532862e02008c0090002306c61a869d010207546148061000e000c24d8bb7137e270c00880138f222f92008c9c5125a238cb20869d150615a435e892f11ea00040088ad50dc100464e2892f11ea1a7400085970c6218bc006c1c5052a08247cf4009800e003402486bb0002000c3a9869d0e72020400495310a3a2d4449783550afa23bc47a8ba911662ec400f83068013000400380030d761a74ba380810afa00040038003001a012400886bb0ea61a74ba4851d125e24b41aa88ef11ea215447188b32c82004c0b082d113122204004801700a2006400f8c2e802f5d2449788f511322244231843907f61a7439c90230c6218bc00b841d095638c2004cc231842002405540198d3a0004a338b89003e2fca00bc69d07f602dc20e845701c2013cb96830a802700040038003001a0124ba4892f11de1a7404088f51166226428e83550afa15a435d8bd917ae2f7c25294670ef2007c5e88b8700e2118c21c83fb09f209f4c0d401181021aec3a9869d0e722e9cba4851d16a224bc1aa857d11de23d460688b3182a007c7a08bd4801b1aec000800700061a74040857b2e8d001e0008043001a004400380371755001e008800d012200040219531125a002c0dd800705ca1d7ccb082cf03f202a45ec400b838a0002003c011001a001c3a6800100861a74009852730de01ec04085690015004e0008043012254c449392e90d76023c0098eb11216024a008c00d01220004021869d17ca30d4a988927038a2e040dd825520b2061c040400d8122001c3a6800100861584050800d176e2f94a9882d1125a06fc046400d80021d342b080a1038a1e9c04880430d3a0034a98892725d200b45eb8d9d02c22f040188b8e801b1e9c0488ba10002010c34e996102c22e7c0188b82800f0034003800100861a740088053014a30b45ec8c0f183a17342ef40138ad202440008043002630743ae8b508027000402186bb002630345ea875d0942012ca10401380020a1c2b4833d008653c4c5e8aa70eb62f5c1aa835b20ba308c00d8217171d00465db8ba7175262f45d5400d800e0004021869d0a4e07140dd807b003a02042b4845f0d7a002cc3788ab0e32185c018902301e5002e0fc8a83186a2eac5e18d9d17b1001e0008043000e149c2c18088800f00040218091000e00eca9880f3125e249c42188f525d2002c5ce8b8100ba041a005c00100861a74040939b17ae05845c7400780020244021869d03f2002c003800d0101001e5cf8ba1175e2ea40039714801b00345e38bc1177254c4015892c801b36743af8bdd17ae173424c8a492735002e6238c29176e2f945e785cd0eca2192000c02f00162edc3a28013186a2d5c60d849b00021a74b2d80808003002c0178c1b00223134006801316ae30d403780150f52235c002800100da667c6294013801600bc0098177002e2f92009c00d005e002c0088c4d005201dc0008023094a1ddc5db803303b2074ca6198b30e9e2f9400c80630026079c0134033801600bc60d800d00520004629998d004602045db874500de15a4a6994c317f100a6017800b002231340408bb7001a01bc34e9749125e23d46b1812f0c2e57345ce82ad1701008e005802f010230a45db800d05ca01bc60d803509b200046294017801600bc5db82d10065004604086c3001600bc5db951b125e2f9416880110b9e2e04019990302ee527c5fc40118b9e002c017800d186a00440008c530eaa005c60d401980160034017835506c2022a00bc00b005e2edccc6849b05b665b2008c00b005e01bc5db8c352e9224c43ed8927278a26fc49788f51386226401c800b005e264460d400b801a019c00886b906c6002c0c0861f00de02042338022802300440068363002e00645d8990f1751006600680810022019c03784d9174d005e040800d00ce0d8c00581810e7254c449393c5125e2264008806f0d3a119c35e801717560ffc2b684590a8a61e402a804c802f08445d54011810201bc006806706c6002c0c087390d3a1eac49887db124e4c7c49788f505ca00bc233812f1ac6185c318862f0c3e004413983672b9a15a45ef89a713562dec168962705660d7c43987e3065a146c19c92170b4d0046006806706c6002c0c0806f0e721a743d5892f11ea358c30f8617025e1af4233889900222d945b58b7b338e214428c827d0ad255ba008c00d00ce0d8c005818100de24bc47a8d630c3e185c34e812f0d7a119c493931f11321ce4172802f055a0acc5c38b9705a20a5cb1388510a320d7c2b483b110ea0d6422d400d8022003400b800b030201640144017802e0d541b2801916fe2d945b599c7001d00661b2836d06aa4c2c493931f00ae589c0078229170d))) (q (ReplayFast.packedGroup 3 0xd345ea40118002001c0018009008e00140068be900fe01f2006c75329c20202002c001000e002402380050006306c5db80150936019462685cf0eaa01d449681b917c90026000800700061ce42cb869d0012270c4df8c1b176e00445e78aa50baa0124167849b138a009449689031236243c4ee96410f0619b428285170c620032008c009176e306c4e1869d0002001c0018597002214fc00985cf0ce61c2462687770102005c262858300c2519cb278bf90a860ec49d9815b125e24b4318862f1122226447a88e3083a247c21c9641151623442c040178102002400985cf189a1734623866d0cea00445db869d0002) (q (ReplayFast.packedGroup 2 0x841b180c9001600f400280ff01021d9c34e836506d61e843ce86170e9a00245418bab172230b4c7b8b748013000c002800100420d945c68ba7182663dc5b84007800a000400180bd0ce200fa002c003000202f4007803e8007000400380030012011c0028753001a2e9c0088069171a02047548939260a) (ReplayFast.packedGroup 0 0x8003017a00fc00380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36103 : (runProg 6 (evenMask 217) (s36103,get4 s36103 0) p36103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h79 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s36103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z6509,(R u1 Z4 1)⟩,⟨Z935,(R Z4210 u103 103),(R Z7542 u46 46),Z935⟩,⟨(R u53 Z1891 53),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2632,(R Z5559 u93 93),Z2632,Z2632⟩⟩,⟨⟨(R u68 Z166 68),Z3641,Z6773,(R u68 Z166 68)⟩,⟨Z1146,(R (R Z4377 u93 93) u103 103),(R Z7728 u46 46),Z1146⟩,⟨Z2070,(R (R Z5114 u86 86) u93 93),Z2070,Z2070⟩,⟨(R u117 Z2740 117),(R Z5746 u103 103),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3826,(R Z7031 u46 46),Z387⟩,⟨Z1369,(R Z4574 u106 106),Z1369,Z1369⟩,⟨Z2240,Z5291,Z2240,Z2240⟩,⟨(R u57 Z2914 57),Z5986,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4077 u15 15) u79 79) u103 103),Z7259,(R u78 Z632 78)⟩,⟨Z1659,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1659,Z1659⟩,⟨(R Z2424 u15 15),Z5447,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R Z3073 u64 64),(R (R Z6292 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3470,Z6602,(R u65 Z25 65)⟩,⟨Z969,Z4250,Z7582,Z969⟩,⟨Z1951,(R (R Z5023 u15 15) u79 79),Z1951,Z1951⟩,⟨Z2672,(R Z5662 u103 103),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z192 1),Z3691,Z6857,(R u1 Z192 1)⟩,⟨Z1177,(R Z4419 u93 93),(R Z7799 u46 46),Z1177⟩,⟨(R u57 Z2095 57),(R (R Z5153 u86 86) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2757 53),(R Z5778 u106 106),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z436,Z3862,(R Z7078 u46 46),Z436⟩,⟨Z1394,Z4618,Z1394,Z1394⟩,⟨Z2267,(R (R Z5336 u90 90) u93 93),Z2267,Z2267⟩,⟨(R u121 Z2935 121),Z6054,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4097 u15 15) u79 79),Z7337,(R u78 Z693 78)⟩,⟨Z1736,(R (R (R (R Z4938 u15 15) u79 79) u90 90) u93 93),Z1736,Z1736⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5469 u106 106),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R Z3103 u128 128),(R Z6334 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,(R (R Z6669 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4290 u90 90),Z7637,(R u68 Z1008 68)⟩,⟨Z1974,(R (R Z5042 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2697,Z5694,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z269 78),Z3732,(R (R Z6916 u64 64) u128 128),(R u78 Z269 78)⟩,⟨(R u96 Z1216 96),Z4510,(R Z7827 u46 46),(R u96 Z1216 96)⟩,⟨(R Z2161 u46 46),(R Z5200 u90 90),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u53 Z2817 53),Z5807,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z535,(R (R Z3898 u15 15) u79 79),(R (R Z7144 u64 64) u128 128),Z535⟩,⟨Z1430,Z4670,Z1430,Z1430⟩,⟨Z2313,(R (R Z5377 u90 90) u106 106),Z2313,Z2313⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6145,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4118 u15 15) u79 79),Z7428,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1799,(R (R Z4957 u15 15) u79 79),Z1799,Z1799⟩,⟨Z2502,Z5495,Z2502,Z2502⟩,⟨Z3256,Z6390,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3583,(R (R Z6708 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),Z4333,(R (R Z7681 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨Z2032,(R Z5069 u86 86),Z2032,Z2032⟩,⟨Z2717,(R Z5717 u103 103),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z346 4),Z3776,Z6990,(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),(R Z4542 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2216,(R (R Z5258 u103 103) u106 106),Z2216,Z2216⟩,⟨(R Z2880 u64 64),Z5842,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4055 u15 15) u79 79),Z7191,(R u4 Z566 4)⟩,⟨(R u96 Z1584 96),Z4718,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u78 Z2378 78),(R Z5404 u90 90),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3013 57),Z6210,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z869,(R Z4164 u86 86),(R (R Z7473 u64 64) u128 128),Z869⟩,⟨(R u4 Z1837 4),(R (R (R Z4975 u15 15) u79 79) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,(R (R Z5534 u93 93) u103 103),Z2581,Z2581⟩,⟨Z3352,(R (R Z6448 u64 64) u128 128),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z6522,(R u1 Z12 1)⟩,⟨Z942,(R Z4215 u106 106),(R (R Z7556 u64 64) u128 128),Z942⟩,⟨(R u117 Z1914 117),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2649,(R Z5565 u93 93),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3647,(R Z6789 u46 46),(R u68 Z170 68)⟩,⟨Z1157,(R (R Z4382 u93 93) u106 106),(R Z7772 u46 46),Z1157⟩,⟨Z2076,(R Z5131 u86 86),Z2076,Z2076⟩,⟨(R u117 Z2744 117),(R Z5760 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3830,Z7038,(R u1 Z396 1)⟩,⟨Z1377,(R Z4580 u106 106),Z1377,Z1377⟩,⟨Z2245,Z5302,Z2245,Z2245⟩,⟨(R u57 Z2920 57),Z6010,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7273,(R u78 Z680 78)⟩,⟨(R u65 Z1694 65),(R (R Z4925 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2439,(R (R Z5454 u103 103) u106 106),Z2439,Z2439⟩,⟨(R Z3078 u64 64),Z6302,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3475,Z6630,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R Z4257 u90 90) u93 93),Z7599,(R u4 Z978 4)⟩,⟨Z1957,(R (R Z5028 u15 15) u79 79),Z1957,Z1957⟩,⟨Z2678,(R Z5669 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3710,(R (R Z6868 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1181,(R Z4474 u106 106),(R Z7804 u46 46),Z1181⟩,⟨(R u121 Z2125 121),(R Z5165 u86 86),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z5783 u106 106),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z3874,(R Z7091 u46 46),(R Z461 u14 14)⟩,⟨Z1404,Z4624,Z1404,Z1404⟩,⟨Z2275,(R Z5356 u90 90),Z2275,Z2275⟩,⟨(R u121 Z2939 121),Z6078,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4102 u15 15) u79 79),(R (R Z7382 u64 64) u128 128),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1761,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1761,Z1761⟩,⟨(R (R Z2480 u46 46) u64 64),Z5476,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z6346 u64 64) u128 128),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3538,(R Z6674 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4302 u90 90),Z7658,(R u68 Z1015 68)⟩,⟨Z1982,(R (R Z5047 u15 15) u79 79),Z1982,Z1982⟩,⟨Z2701,Z5699,Z2701,Z2701⟩⟩,⟨⟨(R Z303 u15 15),Z3738,Z6940,(R Z303 u15 15)⟩,⟨(R u96 Z1228 96),(R Z4518 u103 103),(R Z7833 u46 46),(R u96 Z1228 96)⟩,⟨Z2194,Z5214,Z2194,Z2194⟩,⟨(R u53 Z2821 53),Z5815,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3915,(R (R Z7151 u64 64) u128 128),(R Z544 u79 79)⟩,⟨Z1461,Z4678,Z1461,Z1461⟩,⟨(R Z2321 u61 61),(R Z5385 u90 90),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u57 Z2955 57),Z6158,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4125 u86 86) u90 90),(R (R Z7443 u64 64) u128 128),(R u96 Z804 96)⟩,⟨Z1815,(R (R Z4961 u15 15) u79 79),Z1815,Z1815⟩,⟨(R Z2506 u128 128),Z5500,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3260 u128 128),Z6406,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3591,Z6719,(R u4 Z153 4)⟩,⟨Z1088,Z4344,(R (R Z7687 u64 64) u128 128),Z1088⟩,⟨Z2039,(R (R Z5080 u86 86) u90 90),Z2039,Z2039⟩,⟨(R u53 Z2724 53),(R Z5724 u103 103),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3784,(R (R Z7008 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1343,(R Z4552 u103 103),Z1343,Z1343⟩,⟨Z2222,(R Z5265 u103 103),Z2222,Z2222⟩,⟨(R Z2885 u64 64),Z5851,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4059 u15 15) u79 79) u90 90),Z7220,(R u68 Z581 68)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z4906 u15 15) u79 79) u86 86),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2401,(R Z5409 u90 90),Z2401,Z2401⟩,⟨(R u121 Z3027 121),Z6226,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z882,(R Z4178 u86 86),(R Z7479 u46 46),Z882⟩,⟨(R u68 Z1853 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2600,(R (R Z5539 u93 93) u103 103),Z2600,Z2600⟩,⟨Z3359,(R Z6478 u46 46),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,(R (R Z6530 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z954,Z4230,(R (R (R Z7563 u46 46) u64 64) u128 128),Z954⟩,⟨Z1928,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1928,Z1928⟩,⟨Z2661,(R Z5571 u93 93),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3675,Z6823,(R u68 Z174 68)⟩,⟨Z1163,(R Z4398 u93 93),(R (R Z7786 u64 64) u128 128),Z1163⟩,⟨(R Z2080 u103 103),(R (R Z5141 u86 86) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2749 117),(R Z5767 u106 106),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3839,(R Z7049 u46 46),(R u65 Z418 65)⟩,⟨Z1384,Z4592,Z1384,Z1384⟩,⟨Z2253,(R Z5315 u90 90),Z2253,Z2253⟩,⟨(R u57 Z2927 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4086 u15 15) u79 79),(R (R Z7286 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1712,(R (R Z4929 u15 15) u79 79),Z1712,Z1712⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5458 u103 103),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3092,Z6318,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,Z6646,(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R (R Z4270 u90 90) u103 103),Z7613,(R u4 Z986 4)⟩,⟨Z1965,(R (R Z5032 u15 15) u79 79),Z1965,Z1965⟩,⟨Z2684,Z5676,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z219 65),Z3719,(R Z6878 u46 46),(R u65 Z219 65)⟩,⟨Z1195,Z4486,(R Z7812 u46 46),Z1195⟩,⟨Z2138,(R Z5173 u86 86),Z2138,Z2138⟩,⟨(R u117 Z2782 117),Z5790,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3878,Z7112,(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1417 u32 32),Z4632,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2287,(R (R Z5364 u90 90) u103 103),Z2287,Z2287⟩,⟨(R u121 Z2943 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4106 u15 15) u79 79),(R (R Z7396 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1765,(R (R (R Z4947 u15 15) u79 79) u90 90),Z1765,Z1765⟩,⟨Z2485,Z5483,Z2485,Z2485⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),Z6358,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R (R Z6686 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4312 u90 90),(R (R Z7666 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1995,(R (R Z5053 u15 15) u79 79),Z1995,Z1995⟩,⟨Z2706,Z5706,Z2706,Z2706⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3754,(R (R Z6958 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z4526 u103 103),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z1242 57)⟩,⟨Z2202,(R Z5234 u93 93),Z2202,Z2202⟩,⟨(R u117 Z2836 117),Z5823,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3942,(R (R Z7166 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R Z1472 u30 30) u61 61),Z4690,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,(R Z5392 u90 90),Z2334,Z2334⟩,⟨Z2999,Z6174,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4134 u86 86) u93 93),Z7461,(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z4967 u15 15) u79 79) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5521 u93 93) u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3319,Z6424,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,Z6733,(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),Z4354,(R Z7708 u46 46),(R Z1101 u30 30)⟩,⟨Z2045,(R Z5095 u86 86),Z2045,Z2045⟩,⟨(R u53 Z2729 53),(R Z5728 u103 103),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3793,Z7013,(R u68 Z367 68)⟩,⟨Z1349,(R Z4560 u106 106),Z1349,Z1349⟩,⟨Z2230,(R Z5272 u106 106),Z2230,Z2230⟩,⟨Z2901,Z5861,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4063 u15 15) u79 79),Z7227,(R u68 Z590 68)⟩,⟨(R u96 Z1637 96),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2406,(R Z5416 u90 90),Z2406,Z2406⟩,⟨(R u121 Z3037 121),Z6238,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z890,(R Z4188 u86 86),(R (R Z7488 u64 64) u128 128),Z890⟩,⟨(R u68 Z1860 68),(R (R Z4996 u15 15) u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R (R Z5544 u93 93) u106 106),Z2607,Z2607⟩,⟨Z3376,(R (R Z6490 u64 64) u128 128),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z6592,(R u65 Z21 65)⟩,⟨Z964,Z4238,Z7572,Z964⟩,⟨(R Z1945 u46 46),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2667,(R Z5655 u103 103),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z181 1),Z3684,(R (R Z6838 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1172,(R Z4408 u93 93),(R (R (R Z7793 u46 46) u64 64) u128 128),Z1172⟩,⟨(R u57 Z2086 57),(R (R Z5147 u86 86) u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2753,(R Z5773 u106 106),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3858,Z7070,(R u65 Z427 65)⟩,⟨Z1390,Z4603,Z1390,Z1390⟩,⟨Z2258,(R Z5326 u90 90),Z2258,Z2258⟩,⟨(R u121 Z2931 121),Z6042,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z4092 u15 15) u79 79),(R (R Z7292 u64 64) u128 128),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1726,(R (R Z4933 u15 15) u79 79),Z1726,Z1726⟩,⟨Z2459,(R Z5463 u103 103),Z2459,Z2459⟩,⟨(R Z3099 u128 128),Z6326,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3501,Z6654,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z4277 u90 90),(R (R Z7626 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1969,(R (R Z5037 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2691,Z5686,Z2691,Z2691⟩⟩,⟨⟨(R Z250 u14 14),Z3726,(R Z6897 u46 46),(R Z250 u14 14)⟩,⟨(R Z1207 u32 32),Z4494,Z7821,(R Z1207 u32 32)⟩,⟨Z2152,(R Z5182 u86 86),Z2152,Z2152⟩,⟨(R u53 Z2807 53),Z5797,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3882,(R Z7124 u46 46),(R Z515 u15 15)⟩,⟨(R u96 Z1425 96),Z4648,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2292 u106 106),(R (R Z5372 u90 90) u103 103),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6114,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4110 u15 15) u79 79),(R (R Z7410 u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,(R (R (R Z4952 u15 15) u79 79) u93 93),Z1787,Z1787⟩,⟨Z2493,Z5488,Z2493,Z2493⟩,⟨(R (R Z3233 u61 61) u64 64),Z6377,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3570,(R (R (R Z6697 u46 46) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R Z4326 u103 103),(R Z7674 u46 46),(R u53 Z1038 53)⟩,⟨Z2001,(R Z5061 u86 86),Z2001,Z2001⟩,⟨Z2713,(R (R Z5711 u103 103) u106 106),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z339 4),Z3761,(R (R Z6970 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4534 u103 103),(R (R Z7847 u64 64) u128 128),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2210,Z5251,Z2210,Z2210⟩,⟨(R Z2857 u103 103),Z5834,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4050 u15 15) u79 79) u86 86),(R (R Z7172 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1566,Z4706,Z1566,Z1566⟩,⟨Z2345,(R Z5397 u90 90),Z2345,Z2345⟩,⟨(R u57 Z3003 57),Z6188,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4150 u86 86) u106 106),(R (R Z7467 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z4971 u15 15) u79 79) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5528 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3335,Z6438,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,(R (R Z6747 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1134,Z4366,(R Z7719 u46 46),Z1134⟩,⟨Z2052,(R (R (R Z5105 u86 86) u93 93) u106 106),Z2052,Z2052⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z5737 u103 103),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z377 68),Z3803,Z7024,(R u68 Z377 68)⟩,⟨Z1363,(R Z4567 u106 106),Z1363,Z1363⟩,⟨Z2236,Z5285,Z2236,Z2236⟩,⟨Z2908,Z5970,Z2908,Z2908⟩⟩,⟨⟨Z618,(R (R (R Z4068 u15 15) u79 79) u93 93),Z7242,Z618⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2413,(R Z5428 u93 93),Z2413,Z2413⟩,⟨(R u121 Z3041 121),Z6274,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4194,(R Z7518 u46 46),(R (R Z915 u86 86) u90 90)⟩,⟨Z1871,(R (R Z5001 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2611,(R (R Z5550 u93 93) u106 106),Z2611,Z2611⟩,⟨Z3385,Z6501,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,Z6510,(R u1 Z8 1)⟩,⟨Z938,(R Z4212 u103 103),Z7544,Z938⟩,⟨(R u117 Z1903 117),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,(R Z5560 u93 93),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z167 68),Z3642,(R (R Z6778 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z4378 u93 93) u103 103),(R (R (R Z7729 u46 46) u64 64) u128 128),Z1151⟩,⟨Z2071,(R (R Z5127 u86 86) u103 103),Z2071,Z2071⟩,⟨(R u117 Z2741 117),(R Z5749 u103 103),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3827,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1370,(R Z4576 u106 106),Z1370,Z1370⟩,⟨Z2241,Z5292,Z2241,Z2241⟩,⟨(R u57 Z2916 57),Z6002,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4078 u15 15) u79 79) u103 103),(R Z7261 u46 46),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z4921 u15 15) u79 79) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z5450,Z2428,Z2428⟩,⟨(R Z3074 u64 64),Z6294,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,Z6618,(R u65 Z26 65)⟩,⟨Z970,Z4251,(R Z7584 u46 46),Z970⟩,⟨Z1952,(R (R Z5024 u15 15) u79 79),Z1952,Z1952⟩,⟨Z2673,(R Z5665 u106 106),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z202 65),Z3692,(R Z6859 u46 46),(R u65 Z202 65)⟩,⟨Z1178,(R Z4420 u93 93),Z7800,Z1178⟩,⟨(R u57 Z2097 57),(R (R Z5154 u86 86) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z5779 u106 106),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z440,Z3866,(R (R Z7081 u64 64) u128 128),Z440⟩,⟨Z1396,Z4619,Z1396,Z1396⟩,⟨Z2268,(R (R Z5339 u90 90) u93 93),Z2268,Z2268⟩,⟨(R u121 Z2936 121),Z6074,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R (R Z4098 u15 15) u79 79),(R (R Z7342 u64 64) u128 128),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1744,(R (R (R Z4940 u15 15) u79 79) u90 90),Z1744,Z1744⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5470 u106 106),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R Z3104 u128 128),Z6338,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,(R (R Z6670 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4291 u90 90),(R Z7639 u46 46),(R u68 Z1010 68)⟩,⟨Z1975,(R (R Z5043 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2698,Z5695,Z2698,Z2698⟩⟩,⟨⟨(R Z277 u86 86),Z3733,(R Z6928 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1217 96),Z4511,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u96 Z1217 96)⟩,⟨(R Z2162 u46 46),(R Z5207 u90 90),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u53 Z2818 53),Z5808,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3906,Z7145,(R Z540 u79 79)⟩,⟨(R u96 Z1438 96),Z4672,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5378 u90 90) u106 106),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6146,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4119 u15 15) u79 79),(R Z7430 u46 46),(R u78 Z799 78)⟩,⟨Z1805,(R (R Z4958 u15 15) u79 79),Z1805,Z1805⟩,⟨(R Z2503 u128 128),Z5496,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3257,Z6394,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,(R (R Z6709 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4334,(R Z7682 u46 46),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2033,(R Z5072 u86 86),Z2033,Z2033⟩,⟨Z2718,(R Z5718 u103 103),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z347 4),Z3778,(R (R Z6991 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R Z4544 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2219,(R Z5260 u103 103),Z2219,Z2219⟩,⟨(R Z2881 u64 64),Z5843,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4056 u15 15) u79 79),Z7197,(R u68 Z574 68)⟩,⟨(R u96 Z1586 96),Z4726,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u78 Z2383 78),(R Z5405 u90 90),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3014 57),(R Z6217 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z875,(R Z4166 u86 86),(R Z7475 u46 46),Z875⟩,⟨(R u4 Z1838 4),(R (R (R Z4976 u15 15) u79 79) u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R (R Z5535 u93 93) u103 103),Z2582,Z2582⟩,⟨Z3353,Z6450,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,Z6524,(R u1 Z13 1)⟩,⟨Z945,Z4220,(R Z7557 u46 46),Z945⟩,⟨(R u117 Z1917 117),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2658,(R Z5566 u93 93),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z171 68),Z3649,(R (R Z6792 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1158,(R Z4385 u93 93),Z7777,Z1158⟩,⟨(R Z2077 u103 103),(R Z5134 u86 86),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2745 117),(R Z5763 u106 106),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,Z7042,(R u1 Z398 1)⟩,⟨Z1378,(R Z4586 u106 106),Z1378,Z1378⟩,⟨Z2246,Z5306,Z2246,Z2246⟩,⟨(R u57 Z2921 57),(R Z6014 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z7277 u64 64) u128 128),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z4926 u15 15) u79 79) u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u103 103),(R Z5455 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3086,Z6304,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3477,Z6634,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R (R Z4258 u90 90) u93 93),(R Z7601 u46 46),(R u4 Z980 4)⟩,⟨Z1961,(R (R Z5029 u15 15) u79 79),Z1961,Z1961⟩,⟨Z2679,(R Z5671 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z3712,(R Z6870 u46 46),(R u65 Z213 65)⟩,⟨Z1182,Z4478,Z7805,Z1182⟩,⟨(R u121 Z2126 121),(R Z5166 u86 86),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z5785 u106 106),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z3875,(R (R Z7094 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1409,Z4626,Z1409,Z1409⟩,⟨Z2276,(R Z5358 u90 90),Z2276,Z2276⟩,⟨(R u121 Z2940 121),Z6082,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4103 u15 15) u79 79),(R (R Z7387 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1762 u106 106),(R (R (R Z4944 u15 15) u79 79) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2481,Z5478,Z2481,Z2481⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R Z6348 u64 64) u128 128),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3540,Z6678,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4303 u90 90),(R (R Z7659 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1984,(R (R Z5048 u15 15) u79 79),Z1984,Z1984⟩,⟨Z2703,Z5701,Z2703,Z2703⟩⟩,⟨⟨Z310,Z3739,(R Z6942 u46 46),Z310⟩,⟨(R Z1231 u86 86),(R Z4520 u103 103),Z7835,(R Z1231 u86 86)⟩,⟨Z2196,Z5221,Z2196,Z2196⟩,⟨(R u53 Z2822 53),Z5817,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z3934 u106 106),(R (R Z7157 u64 64) u128 128),(R Z545 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z4682,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2322,(R Z5389 u90 90),Z2322,Z2322⟩,⟨(R u57 Z2956 57),Z6162,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z811,(R (R Z4126 u86 86) u90 90),(R Z7457 u46 46),Z811⟩,⟨(R Z1816 u103 103),(R (R Z4962 u15 15) u79 79),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2507,Z5502,Z2507,Z2507⟩,⟨(R Z3261 u128 128),Z6414,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,Z6725,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z4346,Z7699,(R Z1098 u30 30)⟩,⟨Z2040,(R (R Z5081 u86 86) u90 90),Z2040,Z2040⟩,⟨(R u53 Z2725 53),(R Z5725 u103 103),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3786,Z7009,(R u68 Z361 68)⟩,⟨Z1346,(R Z4554 u106 106),Z1346,Z1346⟩,⟨Z2224,(R Z5267 u103 103),Z2224,Z2224⟩,⟨Z2891,Z5853,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4060 u15 15) u79 79) u90 90),Z7221,(R u68 Z586 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R (R (R Z4907 u15 15) u79 79) u86 86) u93 93),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2402,(R Z5411 u90 90),Z2402,Z2402⟩,⟨(R u121 Z3028 121),(R (R Z6230 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z885,(R Z4185 u86 86),(R (R Z7482 u64 64) u128 128),Z885⟩,⟨(R u68 Z1854 68),(R (R Z4993 u15 15) u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,(R (R Z5541 u93 93) u103 103),Z2601,Z2601⟩,⟨Z3372,Z6482,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,(R (R Z6532 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z956,Z4232,(R (R Z7565 u64 64) u128 128),Z956⟩,⟨Z1931,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1931,Z1931⟩,⟨Z2663,(R Z5573 u93 93),Z2663,Z2663⟩⟩,⟨⟨Z175,Z3677,(R Z6825 u46 46),Z175⟩,⟨Z1165,(R Z4400 u93 93),(R Z7787 u46 46),Z1165⟩,⟨(R Z2081 u103 103),(R (R Z5143 u86 86) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2750 117),(R Z5768 u106 106),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3840,(R (R Z7052 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1387,Z4598,Z1387,Z1387⟩,⟨Z2254,(R Z5319 u90 90),Z2254,Z2254⟩,⟨(R u57 Z2928 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4088 u15 15) u79 79),(R Z7288 u46 46),(R u78 Z685 78)⟩,⟨Z1717,(R (R Z4930 u15 15) u79 79),Z1717,Z1717⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5459 u103 103),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3093,Z6320,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R (R Z6649 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z987 4),(R (R Z4273 u90 90) u106 106),(R (R Z7617 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1966,(R (R Z5033 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2688,Z5681,Z2688,Z2688⟩⟩,⟨⟨Z225,Z3721,(R (R (R Z6880 u46 46) u64 64) u128 128),Z225⟩,⟨Z1198,Z4488,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1198⟩,⟨Z2140,(R Z5174 u86 86),Z2140,Z2140⟩,⟨(R u117 Z2785 117),Z5792,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z493,Z3879,(R Z7114 u46 46),Z493⟩,⟨Z1418,Z4634,Z1418,Z1418⟩,⟨(R Z2289 u106 106),(R (R Z5365 u90 90) u103 103),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2944 121),Z6106,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4107 u15 15) u79 79),(R (R Z7397 u64 64) u128 128),(R (R Z780 u14 14) u15 15)⟩,⟨Z1770,(R (R (R Z4948 u15 15) u79 79) u90 90),Z1770,Z1770⟩,⟨Z2487,Z5484,Z2487,Z2487⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),Z6368,(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R (R Z6688 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4314 u93 93),(R Z7669 u46 46),(R u53 Z1030 53)⟩,⟨Z1996,(R (R Z5055 u15 15) u79 79),Z1996,Z1996⟩,⟨Z2707,(R (R Z5708 u103 103) u106 106),Z2707,Z2707⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3756,Z6964,(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R Z4528 u103 103),(R (R Z7841 u64 64) u128 128),(R u57 Z1248 57)⟩,⟨Z2204,(R Z5247 u103 103),Z2204,Z2204⟩,⟨(R u117 Z2843 117),Z5824,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3955,(R Z7168 u46 46),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),Z4692,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,(R Z5393 u90 90),Z2336,Z2336⟩,⟨(R u57 Z3000 57),Z6178,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4142 u86 86),Z7462,(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z4968 u15 15) u79 79) u93 93) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5522 u93 93) u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3321,Z6425,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3609,Z6734,(R u68 Z159 68)⟩,⟨Z1129,Z4356,(R (R Z7711 u64 64) u128 128),Z1129⟩,⟨Z2046,(R Z5098 u86 86),Z2046,Z2046⟩,⟨(R u53 Z2731 53),(R Z5731 u103 103),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3795,(R (R Z7015 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1355,(R Z4562 u106 106),Z1355,Z1355⟩,⟨Z2233,(R Z5273 u106 106),Z2233,Z2233⟩,⟨Z2904,Z5865,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4064 u15 15) u79 79),Z7232,(R u68 Z592 68)⟩,⟨(R u96 Z1638 96),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2407,(R Z5419 u93 93),Z2407,Z2407⟩,⟨(R u121 Z3038 121),Z6246,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4189 u90 90),Z7495,(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1862 68),(R (R Z4997 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R (R Z5545 u93 93) u106 106),Z2608,Z2608⟩,⟨Z3380,(R (R Z6492 u64 64) u128 128),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R (R Z6597 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z966,Z4240,(R Z7574 u46 46),Z966⟩,⟨Z1947,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1947,Z1947⟩,⟨Z2668,(R Z5657 u103 103),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z182 1),Z3686,(R Z6852 u46 46),(R u1 Z182 1)⟩,⟨Z1174,(R Z4410 u93 93),(R (R Z7795 u64 64) u128 128),Z1174⟩,⟨(R u57 Z2089 57),(R (R Z5149 u86 86) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2754 53),(R Z5774 u106 106),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,Z7071,(R u65 Z428 65)⟩,⟨Z1391,Z4604,Z1391,Z1391⟩,⟨Z2261,(R (R (R Z5330 u90 90) u93 93) u106 106),Z2261,Z2261⟩,⟨(R u121 Z2932 121),Z6044,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4094 u15 15) u79 79),Z7295,(R u78 Z689 78)⟩,⟨Z1729,(R (R Z4934 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2461,(R Z5465 u106 106),Z2461,Z2461⟩,⟨(R Z3100 u128 128),Z6329,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3503,(R Z6658 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4279 u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1971,(R (R Z5038 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2692,Z5687,Z2692,Z2692⟩⟩,⟨⟨Z251,Z3727,Z6899,Z251⟩,⟨(R Z1208 u32 32),Z4498,(R (R Z7822 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨(R Z2157 u46 46),(R Z5183 u86 86),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u53 Z2808 53),Z5801,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z517,Z3883,(R (R Z7127 u64 64) u128 128),Z517⟩,⟨(R u96 Z1426 96),Z4650,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2293,(R (R Z5373 u90 90) u106 106),Z2293,Z2293⟩,⟨(R u57 Z2948 57),Z6122,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4111 u15 15) u79 79),Z7412,(R (R Z784 u14 14) u32 32)⟩,⟨Z1788,(R (R Z4954 u15 15) u79 79),Z1788,Z1788⟩,⟨Z2495,Z5489,Z2495,Z2495⟩,⟨(R (R Z3234 u61 61) u64 64),Z6378,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R Z4328 u103 103),Z7676,(R u53 Z1041 53)⟩,⟨Z2002,(R (R Z5063 u86 86) u106 106),Z2002,Z2002⟩,⟨Z2714,(R (R Z5712 u103 103) u106 106),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z340 4),Z3762,Z6976,(R u4 Z340 4)⟩,⟨Z1291,(R Z4536 u103 103),(R (R (R Z7850 u46 46) u64 64) u128 128),Z1291⟩,⟨Z2212,Z5252,Z2212,Z2212⟩,⟨Z2859,Z5836,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4052 u15 15) u79 79) u86 86),Z7182,(R u4 Z561 4)⟩,⟨Z1568,Z4707,Z1568,Z1568⟩,⟨Z2346,(R Z5399 u90 90),Z2346,Z2346⟩,⟨(R u57 Z3010 57),Z6190,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4152 u86 86) u106 106),Z7468,(R u65 Z854 65)⟩,⟨(R u4 Z1833 4),(R (R (R Z4972 u15 15) u79 79) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5529 u93 93),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3337,Z6440,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,Z6758,(R u68 Z163 68)⟩,⟨Z1135,Z4367,(R (R Z7722 u64 64) u128 128),Z1135⟩,⟨Z2056,(R (R Z5107 u86 86) u93 93),Z2056,Z2056⟩,⟨(R u117 Z2737 117),(R Z5738 u103 103),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3806,(R (R Z7026 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1364,(R Z4568 u106 106),Z1364,Z1364⟩,⟨Z2237,Z5286,Z2237,Z2237⟩,⟨(R Z2909 u128 128),Z5974,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z619,(R (R Z4073 u15 15) u79 79),(R Z7244 u46 46),Z619⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2415,(R Z5430 u93 93),Z2415,Z2415⟩,⟨Z3052,(R Z6278 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4196,(R (R Z7521 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨(R u53 Z1874 53),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,(R Z5552 u93 93),Z2613,Z2613⟩,⟨Z3386,Z6502,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z6514,(R u1 Z9 1)⟩,⟨Z940,(R Z4213 u106 106),(R (R Z7551 u64 64) u128 128),Z940⟩,⟨(R u117 Z1905 117),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2635,(R Z5562 u93 93),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z168 68),Z3644,Z6781,(R u68 Z168 68)⟩,⟨Z1155,(R (R Z4380 u93 93) u103 103),(R (R Z7731 u64 64) u128 128),Z1155⟩,⟨Z2072,(R (R Z5128 u86 86) u106 106),Z2072,Z2072⟩,⟨(R u117 Z2742 117),(R Z5757 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R (R Z7035 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1372,(R Z4578 u106 106),Z1372,Z1372⟩,⟨Z2242,Z5294,Z2242,Z2242⟩,⟨(R u57 Z2917 57),Z6006,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4079 u15 15) u79 79) u103 103),(R (R Z7264 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z4922 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z5451,Z2430,Z2430⟩,⟨(R Z3075 u64 64),Z6298,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,(R (R Z6626 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4252,Z7586,(R u4 Z973 4)⟩,⟨Z1954,(R (R Z5025 u15 15) u79 79),Z1954,Z1954⟩,⟨Z2674,(R Z5666 u106 106),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z6861,(R u65 Z207 65)⟩,⟨Z1179,(R Z4470 u103 103),Z7801,Z1179⟩,⟨(R u121 Z2121 121),(R Z5158 u86 86),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2759 53),(R Z5780 u106 106),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z450,Z3868,Z7087,Z450⟩,⟨Z1398,Z4620,Z1398,Z1398⟩,⟨Z2273,(R (R Z5352 u90 90) u103 103),Z2273,Z2273⟩,⟨(R u121 Z2937 121),Z6076,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4100 u15 15) u79 79),(R (R Z7376 u64 64) u128 128),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1750,(R (R (R (R Z4941 u15 15) u79 79) u90 90) u103 103),Z1750,Z1750⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5472 u106 106),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6342,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3534,(R (R Z6672 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4294 u90 90),Z7641,(R u68 Z1012 68)⟩,⟨Z1976,(R (R Z5044 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2699,Z5697,Z2699,Z2699⟩⟩,⟨⟨Z291,Z3735,(R (R Z6931 u64 64) u128 128),Z291⟩,⟨Z1218,(R (R Z4513 u103 103) u106 106),(R (R Z7831 u64 64) u128 128),Z1218⟩,⟨Z2189,Z5210,Z2189,Z2189⟩,⟨(R u53 Z2819 53),Z5810,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z3910 u90 90),Z7146,(R Z541 u79 79)⟩,⟨(R u96 Z1439 96),Z4674,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5379 u90 90) u106 106),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6150,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4120 u15 15) u79 79),(R (R Z7433 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1813 u103 103),(R (R Z4959 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2504 u128 128),Z5498,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z6398 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,(R (R Z6710 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1077,Z4338,(R (R (R Z7684 u46 46) u64 64) u128 128),Z1077⟩,⟨Z2036,(R (R Z5076 u86 86) u90 90),Z2036,Z2036⟩,⟨(R u53 Z2721 53),(R Z5719 u103 103),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3780,Z7006,(R u4 Z351 4)⟩,⟨Z1341,(R Z4549 u103 103),Z1341,Z1341⟩,⟨Z2220,(R Z5261 u103 103),Z2220,Z2220⟩,⟨(R Z2883 u64 64),Z5846,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R Z7198 u46 46),(R u68 Z577 68)⟩,⟨(R u96 Z1588 96),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2389 78),(R Z5407 u90 90),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z3015 57),(R Z6218 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z877,(R Z4170 u86 86),Z7476,Z877⟩,⟨(R u68 Z1848 68),(R (R (R Z4978 u15 15) u79 79) u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,(R (R Z5536 u93 93) u103 103),Z2585,Z2585⟩,⟨Z3355,Z6468,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z6526,(R u1 Z14 1)⟩,⟨Z948,Z4222,(R (R Z7560 u64 64) u128 128),Z948⟩,⟨(R Z1919 u103 103),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2659,(R Z5567 u93 93),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z172 68),Z3651,(R Z6802 u46 46),(R u68 Z172 68)⟩,⟨Z1160,(R Z4386 u93 93),(R (R Z7781 u64 64) u128 128),Z1160⟩,⟨(R Z2078 u103 103),(R Z5137 u86 86),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2747 117),(R Z5764 u106 106),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3835,Z7047,(R u1 Z402 1)⟩,⟨Z1379,(R Z4588 u106 106),Z1379,Z1379⟩,⟨Z2248,Z5309,Z2248,Z2248⟩,⟨(R u57 Z2922 57),Z6018,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7279 u46 46),(R u78 Z682 78)⟩,⟨(R u65 Z1700 65),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5456 u103 103),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3087,Z6306,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3486,(R Z6638 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4266 u90 90),(R (R Z7604 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1963,(R (R Z5030 u15 15) u79 79),Z1963,Z1963⟩,⟨Z2680,Z5672,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3713,(R (R Z6873 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1186,Z4480,Z7806,Z1186⟩,⟨(R u121 Z2128 121),(R Z5168 u86 86),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2763 53),(R Z5787 u106 106),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z464,Z3876,Z7100,Z464⟩,⟨Z1410,Z4628,Z1410,Z1410⟩,⟨Z2278,(R Z5362 u90 90),Z2278,Z2278⟩,⟨(R u121 Z2941 121),Z6092,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4104 u15 15) u79 79),(R (R Z7391 u64 64) u128 128),(R u78 Z700 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z4945 u15 15) u79 79) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2482,Z5480,Z2482,Z2482⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z6350,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,Z6682,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,(R Z4310 u90 90),Z7662,Z1018⟩,⟨Z1986,(R (R Z5050 u15 15) u79 79),Z1986,Z1986⟩,⟨Z2704,Z5702,Z2704,Z2704⟩⟩,⟨⟨(R Z328 u79 79),Z3750,(R (R Z6945 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1235,(R Z4522 u103 103),(R (R Z7836 u64 64) u128 128),Z1235⟩,⟨Z2197,(R (R Z5224 u93 93) u103 103),Z2197,Z2197⟩,⟨(R u117 Z2833 117),Z5819,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,(R Z3935 u106 106),(R Z7159 u46 46),Z546⟩,⟨(R (R Z1470 u30 30) u61 61),Z4683,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2325,(R Z5390 u90 90),Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4130 u86 86),Z7458,(R u1 Z814 1)⟩,⟨(R Z1817 u103 103),(R (R Z4963 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5505,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3263,Z6418,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3594,(R Z6727 u46 46),(R u4 Z155 4)⟩,⟨Z1099,Z4350,(R Z7701 u46 46),Z1099⟩,⟨Z2041,(R (R Z5087 u86 86) u90 90),Z2041,Z2041⟩,⟨(R u53 Z2726 53),(R Z5726 u103 103),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,Z7010,(R u68 Z365 68)⟩,⟨Z1347,(R Z4556 u106 106),Z1347,Z1347⟩,⟨Z2225,(R Z5270 u106 106),Z2225,Z2225⟩,⟨Z2895,Z5856,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4061 u15 15) u79 79),(R Z7223 u46 46),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2403,(R Z5412 u90 90),Z2403,Z2403⟩,⟨(R u121 Z3029 121),(R (R Z6232 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z888,(R Z4186 u86 86),(R (R (R Z7485 u46 46) u64 64) u128 128),Z888⟩,⟨(R u68 Z1857 68),(R (R Z4994 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,(R (R Z5542 u93 93) u106 106),Z2602,Z2602⟩,⟨Z3373,Z6484,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z6577,(R u1 Z18 1)⟩,⟨Z958,Z4234,(R (R Z7566 u64 64) u128 128),Z958⟩,⟨Z1937,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1937,Z1937⟩,⟨Z2665,(R Z5576 u93 93),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z176 1),Z3682,(R (R Z6828 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1166,(R Z4402 u93 93),(R (R Z7790 u64 64) u128 128),Z1166⟩,⟨Z2082,(R (R Z5144 u86 86) u103 103),Z2082,Z2082⟩,⟨(R u117 Z2751 117),(R Z5769 u106 106),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3841,Z7062,(R u65 Z422 65)⟩,⟨Z1388,Z4599,Z1388,Z1388⟩,⟨Z2255,(R Z5320 u90 90),Z2255,Z2255⟩,⟨(R (R u57 Z2929 57) u61 61),Z6030,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4089 u15 15) u79 79),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1720,(R (R Z4931 u15 15) u79 79),Z1720,Z1720⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z5460 u103 103),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3094,Z6322,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z6650 u64 64) u128 128),Z35⟩,⟨(R u4 Z989 4),(R (R Z4274 u90 90) u106 106),(R Z7619 u46 46),(R u4 Z989 4)⟩,⟨Z1967,(R (R Z5035 u15 15) u79 79),Z1967,Z1967⟩,⟨Z2689,Z5682,Z2689,Z2689⟩⟩,⟨⟨Z228,Z3722,(R (R Z6882 u64 64) u128 128),Z228⟩,⟨(R Z1203 u32 32),Z4490,(R (R Z7817 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2145,(R Z5177 u86 86),Z2145,Z2145⟩,⟨(R (R Z2805 u86 86) u126 126),Z5795,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z509,Z3880,(R (R Z7117 u64 64) u128 128),Z509⟩,⟨(R Z1419 u32 32),Z4638,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2290 u106 106),(R (R Z5366 u90 90) u103 103),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2945 121),Z6110,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4108 u15 15) u79 79),Z7405,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1771,(R (R (R Z4949 u15 15) u79 79) u90 90),Z1771,Z1771⟩,⟨Z2489,Z5485,Z2489,Z2489⟩,⟨Z3211,Z6370,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R Z6690 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4322,Z7671,(R u53 Z1032 53)⟩,⟨Z1998,(R Z5058 u86 86),Z1998,Z1998⟩,⟨Z2709,(R (R Z5709 u103 103) u106 106),Z2709,Z2709⟩⟩,⟨⟨Z334,Z3758,Z6965,Z334⟩,⟨(R u121 Z1276 121),(R Z4530 u103 103),(R (R Z7842 u64 64) u128 128),(R u121 Z1276 121)⟩,⟨Z2207,(R Z5248 u106 106),Z2207,Z2207⟩,⟨(R u117 Z2845 117),Z5827,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3963,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1553,Z4694,Z1553,Z1553⟩,⟨Z2342,(R Z5394 u90 90),Z2342,Z2342⟩,⟨(R u57 Z3001 57),Z6182,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4146 u86 86) u103 103),(R Z7464 u46 46),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R (R (R (R Z4969 u15 15) u79 79) u93 93) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5524 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3323,Z6426,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3610,Z6740,(R u68 Z160 68)⟩,⟨Z1130,Z4358,Z7712,Z1130⟩,⟨Z2047,(R Z5099 u86 86),Z2047,Z2047⟩,⟨(R u53 Z2732 53),(R Z5732 u103 103),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3799,(R (R Z7021 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1358,(R Z4564 u106 106),Z1358,Z1358⟩,⟨Z2234,(R Z5276 u106 106),Z2234,Z2234⟩,⟨(R Z2906 u128 128),Z5867,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z595,(R (R (R Z4066 u15 15) u79 79) u93 93),(R Z7234 u46 46),Z595⟩,⟨(R u96 Z1640 96),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2409,(R Z5423 u93 93),Z2409,Z2409⟩,⟨(R u121 Z3039 121),Z6266,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4190 u90 90),(R (R Z7500 u64 64) u128 128),(R Z913 u86 86)⟩,⟨(R u68 Z1863 68),(R (R Z4998 u15 15) u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,(R (R Z5547 u93 93) u106 106),Z2609,Z2609⟩,⟨Z3382,Z6498,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R (R Z6598 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z967,Z4242,Z7576,Z967⟩,⟨(R Z1948 u46 46),(R (R Z5021 u15 15) u79 79),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2669,(R Z5659 u103 103),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z186 1),Z3689,Z6853,(R u1 Z186 1)⟩,⟨Z1175,(R Z4417 u93 93),(R (R Z7796 u64 64) u128 128),Z1175⟩,⟨(R u57 Z2091 57),(R (R Z5150 u86 86) u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z5775 u106 106),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,Z7076,(R u65 Z430 65)⟩,⟨Z1392,Z4610,Z1392,Z1392⟩,⟨Z2264,(R (R Z5332 u90 90) u93 93),Z2264,Z2264⟩,⟨(R u121 Z2933 121),Z6046,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4095 u15 15) u79 79),Z7301,(R u94 (R u78 Z690 78) 94)⟩,⟨Z1734,(R (R Z4936 u15 15) u79 79),Z1734,Z1734⟩,⟨Z2463,(R Z5466 u106 106),Z2463,Z2463⟩,⟨(R Z3101 u128 128),Z6330,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,Z6662,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4282 u90 90),(R (R Z7631 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1972,(R (R Z5039 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2693,Z5689,Z2693,Z2693⟩⟩,⟨⟨(R Z254 u14 14),Z3729,(R (R Z6900 u64 64) u128 128),(R Z254 u14 14)⟩,⟨(R u96 Z1213 96),Z4502,Z7825,(R u96 Z1213 96)⟩,⟨(R Z2159 u46 46),(R Z5189 u86 86),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u53 Z2809 53),Z5802,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3884,(R Z7141 u46 46),(R Z518 u15 15)⟩,⟨(R u96 Z1427 96),Z4652,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2294 u106 106),(R (R Z5375 u90 90) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2949 57),Z6136,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4112 u15 15) u79 79),(R Z7419 u46 46),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1789,(R (R (R Z4955 u15 15) u79 79) u103 103),Z1789,Z1789⟩,⟨Z2498,Z5490,Z2498,Z2498⟩,⟨(R (R Z3235 u61 61) u64 64),Z6382,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3575,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z4329 u106 106),(R (R Z7677 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z2003,(R Z5065 u86 86),Z2003,Z2003⟩,⟨Z2715,(R (R Z5713 u103 103) u106 106),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z341 4),Z3763,Z6980,(R u4 Z341 4)⟩,⟨Z1302,(R Z4538 u103 103),(R (R (R Z7851 u46 46) u64 64) u128 128),Z1302⟩,⟨Z2213,Z5255,Z2213,Z2213⟩,⟨Z2875,Z5838,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4053 u15 15) u79 79),(R (R Z7187 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1571,Z4708,Z1571,Z1571⟩,⟨Z2347,(R Z5402 u90 90),Z2347,Z2347⟩,⟨(R u57 Z3011 57),Z6206,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z859,(R Z4158 u86 86),(R Z7470 u46 46),Z859⟩,⟨(R u4 Z1834 4),(R (R (R Z4973 u15 15) u79 79) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,(R Z5531 u93 93),Z2560,Z2560⟩,⟨Z3341,Z6442,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3635,(R Z6760 u46 46),(R u68 Z164 68)⟩,⟨Z1137,Z4368,(R Z7723 u46 46),Z1137⟩,⟨Z2067,(R (R Z5108 u86 86) u93 93),Z2067,Z2067⟩,⟨(R u117 Z2738 117),(R Z5742 u103 103),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3808,(R Z7027 u46 46),(R u68 Z379 68)⟩,⟨Z1365,(R Z4570 u106 106),Z1365,Z1365⟩,⟨Z2238,Z5287,Z2238,Z2238⟩,⟨(R Z2910 u128 128),Z5978,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4074 u15 15) u79 79),Z7246,(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1649 96),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2418,(R Z5443 u103 103),Z2418,Z2418⟩,⟨Z3061,Z6286,Z3061,Z3061⟩⟩,⟨⟨Z917,(R Z4198 u93 93),(R (R Z7538 u64 64) u128 128),Z917⟩,⟨(R u53 Z1879 53),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2622,(R Z5556 u93 93),Z2622,Z2622⟩,⟨Z3390,Z6506,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3418,(R Z6518 u46 46),(R u1 Z11 1)⟩,⟨Z941,(R Z4214 u106 106),(R Z7553 u46 46),Z941⟩,⟨(R u117 Z1907 117),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2639,(R Z5563 u93 93),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z169 68),Z3645,Z6787,(R u68 Z169 68)⟩,⟨Z1156,(R (R Z4381 u93 93) u106 106),(R (R Z7732 u64 64) u128 128),Z1156⟩,⟨Z2073,(R Z5130 u86 86),Z2073,Z2073⟩,⟨(R u117 Z2743 117),(R Z5758 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3829,(R (R Z7036 u64 64) u128 128),(R u1 Z395 1)⟩,⟨Z1375,(R Z4579 u106 106),Z1375,Z1375⟩,⟨Z2243,Z5297,Z2243,Z2243⟩,⟨(R u57 Z2918 57),Z6009,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7272,(R u78 Z679 78)⟩,⟨(R u65 Z1692 65),(R (R (R Z4923 u15 15) u79 79) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z5453,Z2433,Z2433⟩,⟨(R Z3077 u64 64),Z6300,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3473,(R (R Z6628 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z4254 u90 90),(R (R Z7587 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1955,(R (R Z5026 u15 15) u79 79),Z1955,Z1955⟩,⟨Z2677,(R Z5668 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3707,(R Z6865 u46 46),(R u65 Z208 65)⟩,⟨Z1180,(R Z4473 u106 106),(R (R Z7802 u64 64) u128 128),Z1180⟩,⟨(R u121 Z2123 121),(R Z5160 u86 86),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2760 53),(R Z5782 u106 106),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z456,Z3873,Z7088,Z456⟩,⟨Z1403,Z4622,Z1403,Z1403⟩,⟨Z2274,(R Z5355 u90 90),Z2274,Z2274⟩,⟨(R u121 Z2938 121),Z6077,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4101 u15 15) u79 79),Z7377,(R u78 Z696 78)⟩,⟨(R Z1760 u106 106),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2479 u64 64),Z5474,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6345 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R Z6673 u46 46),Z88⟩,⟨(R u68 Z1013 68),(R Z4298 u90 90),(R (R Z7642 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1978,(R (R Z5046 u15 15) u79 79),Z1978,Z1978⟩,⟨Z2700,Z5698,Z2700,Z2700⟩⟩,⟨⟨(R Z302 u15 15),Z3737,Z6934,(R Z302 u15 15)⟩,⟨(R u96 Z1226 96),(R (R Z4516 u103 103) u106 106),(R (R Z7832 u64 64) u128 128),(R u96 Z1226 96)⟩,⟨Z2191,(R Z5211 u103 103),Z2191,Z2191⟩,⟨(R u53 Z2820 53),Z5811,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z543,Z3914,(R Z7148 u46 46),Z543⟩,⟨(R Z1444 u90 90),Z4676,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5381 u90 90) u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u57 Z2954 57),(R Z6154 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4122 u86 86),(R Z7440 u46 46),(R u96 Z803 96)⟩,⟨(R Z1814 u103 103),(R (R Z4960 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2505 u128 128),Z5499,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3259 u128 128),(R (R Z6400 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3589,Z6716,(R u4 Z152 4)⟩,⟨Z1079,Z4340,(R (R Z7686 u64 64) u128 128),Z1079⟩,⟨Z2038,(R (R (R Z5078 u86 86) u90 90) u106 106),Z2038,Z2038⟩,⟨(R u53 Z2722 53),(R Z5721 u103 103),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3782,Z7007,(R u4 Z352 4)⟩,⟨Z1342,(R Z4550 u103 103),Z1342,Z1342⟩,⟨Z2221,(R Z5263 u103 103),Z2221,Z2221⟩,⟨(R Z2884 u64 64),Z5849,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4058 u15 15) u79 79) u90 90),(R (R Z7201 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1597,(R (R (R (R Z4905 u15 15) u79 79) u86 86) u90 90),Z1597,Z1597⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5408 u90 90),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u121 Z3026 121),Z6224,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z879,(R Z4174 u86 86),(R (R Z7478 u64 64) u128 128),Z879⟩,⟨(R u68 Z1851 68),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2599,(R (R Z5538 u93 93) u103 103),Z2599,Z2599⟩,⟨Z3357,Z6474,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R (R Z6529 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z952,Z4228,(R Z7562 u46 46),Z952⟩,⟨Z1924,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1924,Z1924⟩,⟨Z2660,(R Z5568 u93 93),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3671,Z6821,(R u68 Z173 68)⟩,⟨Z1161,(R Z4390 u93 93),(R Z7783 u46 46),Z1161⟩,⟨(R Z2079 u103 103),(R (R (R Z5138 u86 86) u103 103) u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2748 117),(R Z5765 u106 106),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3837,Z7048,(R u65 Z415 65)⟩,⟨Z1381,Z4590,Z1381,Z1381⟩,⟨Z2249,Z5311,Z2249,Z2249⟩,⟨(R u57 Z2926 57),Z6022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4085 u15 15) u79 79),(R (R Z7282 u64 64) u128 128),(R u78 Z683 78)⟩,⟨Z1706,(R (R Z4928 u15 15) u79 79),Z1706,Z1706⟩,⟨(R Z2450 u79 79),(R Z5457 u103 103),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3088,Z6308,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z6642,(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R (R Z4269 u90 90) u103 103),Z7612,(R u4 Z984 4)⟩,⟨Z1964,(R (R Z5031 u15 15) u79 79),Z1964,Z1964⟩,⟨Z2683,Z5675,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z218 65),Z3718,(R (R Z6877 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1189,Z4482,(R (R Z7811 u64 64) u128 128),Z1189⟩,⟨(R Z2131 u106 106),(R Z5171 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2780 117),Z5789,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3877,(R (R Z7106 u64 64) u128 128),(R Z466 u14 14)⟩,⟨(R Z1415 u32 32),Z4630,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2285,(R (R (R Z5363 u90 90) u103 103) u106 106),Z2285,Z2285⟩,⟨(R u121 Z2942 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z758,(R (R Z4105 u15 15) u79 79),(R (R (R Z7394 u46 46) u64 64) u128 128),Z758⟩,⟨(R Z1764 u106 106),(R (R (R Z4946 u15 15) u79 79) u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2484,Z5481,Z2484,Z2484⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),Z6354,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R (R Z6685 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4311 u90 90),(R Z7663 u46 46),Z1023⟩,⟨Z1990,(R (R Z5051 u15 15) u79 79),Z1990,Z1990⟩,⟨Z2705,Z5704,Z2705,Z2705⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3753,Z6957,(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R Z4524 u103 103),(R Z7837 u46 46),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5225 u93 93) u106 106),Z2198,Z2198⟩,⟨(R u117 Z2834 117),Z5822,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3938,(R (R Z7162 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R Z1471 u30 30) u61 61),Z4689,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2330,(R Z5391 u90 90),Z2330,Z2330⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R Z6168 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z833,(R (R Z4133 u86 86) u93 93),(R (R Z7460 u64 64) u128 128),Z833⟩,⟨Z1818,(R (R Z4965 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5507,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,Z6422,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R (R Z6730 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),Z4352,(R (R Z7704 u64 64) u128 128),(R Z1100 u30 30)⟩,⟨Z2044,(R (R Z5088 u86 86) u93 93),Z2044,Z2044⟩,⟨(R u53 Z2728 53),(R Z5727 u103 103),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R Z7012 u46 46),(R u68 Z366 68)⟩,⟨Z1348,(R Z4558 u106 106),Z1348,Z1348⟩,⟨Z2228,(R Z5271 u106 106),Z2228,Z2228⟩,⟨Z2897,Z5859,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4062 u15 15) u79 79),(R (R Z7226 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R (R Z4910 u15 15) u79 79) u86 86) u103 103),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2404,(R Z5414 u90 90),Z2404,Z2404⟩,⟨(R u121 Z3036 121),Z6234,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z889,(R Z4187 u86 86),(R (R Z7487 u64 64) u128 128),Z889⟩,⟨(R u68 Z1859 68),(R (R Z4995 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2606,(R (R Z5543 u93 93) u106 106),Z2606,Z2606⟩,⟨Z3375,(R (R Z6489 u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R Z6588 u46 46),(R u65 Z20 65)⟩,⟨Z961,Z4236,Z7567,Z961⟩,⟨Z1940,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1940,Z1940⟩,⟨Z2666,(R Z5583 u93 93),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3683,(R Z6835 u46 46),(R u1 Z180 1)⟩,⟨Z1169,(R Z4406 u93 93),(R Z7792 u46 46),Z1169⟩,⟨Z2083,(R (R Z5145 u86 86) u103 103),Z2083,Z2083⟩,⟨(R u117 Z2752 117),(R Z5770 u106 106),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R (R Z7067 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1389,Z4600,Z1389,Z1389⟩,⟨Z2256,(R Z5323 u90 90),Z2256,Z2256⟩,⟨(R u121 Z2930 121),Z6036,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4090 u15 15) u79 79),(R (R Z7291 u64 64) u128 128),(R u78 Z687 78)⟩,⟨Z1723,(R (R Z4932 u15 15) u79 79),Z1723,Z1723⟩,⟨Z2454,(R Z5461 u103 103),Z2454,Z2454⟩,⟨Z3098,Z6324,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3500,(R (R Z6652 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4275 u90 90) u106 106),(R (R Z7622 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1968,(R (R Z5036 u15 15) u79 79),Z1968,Z1968⟩,⟨Z2690,Z5683,Z2690,Z2690⟩⟩,⟨⟨(R Z249 u14 14),Z3725,(R (R Z6883 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1205,Z4492,Z7818,Z1205⟩,⟨Z2151,(R Z5179 u86 86),Z2151,Z2151⟩,⟨Z2806,Z5796,Z2806,Z2806⟩⟩,⟨⟨(R Z514 u15 15),Z3881,Z7122,(R Z514 u15 15)⟩,⟨(R Z1420 u32 32),Z4646,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2291 u106 106),(R (R Z5369 u90 90) u103 103),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z2946,Z6112,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4109 u15 15) u79 79),(R Z7407 u46 46),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1782,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1782,Z1782⟩,⟨Z2491,Z5487,Z2491,Z2491⟩,⟨(R (R Z3232 u61 61) u64 64),Z6374,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R Z6693 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4325 u103 103),(R (R Z7672 u64 64) u128 128),(R u53 Z1036 53)⟩,⟨Z2000,(R (R Z5059 u86 86) u93 93),Z2000,Z2000⟩,⟨Z2710,(R (R Z5710 u103 103) u106 106),Z2710,Z2710⟩⟩,⟨⟨(R u4 Z335 4),Z3759,Z6969,(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R Z4532 u103 103),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u121 Z1277 121)⟩,⟨Z2208,Z5250,Z2208,Z2208⟩,⟨(R u117 Z2847 117),Z5831,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3970,(R (R Z7171 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1564,Z4698,Z1564,Z1564⟩,⟨Z2344,(R Z5396 u90 90),Z2344,Z2344⟩,⟨(R u57 Z3002 57),Z6184,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4148 u86 86) u103 103),Z7466,(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z4970 u15 15) u79 79) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5525 u93 93),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,Z6430,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,(R Z6744 u46 46),(R u68 Z161 68)⟩,⟨Z1132,Z4365,(R (R Z7717 u64 64) u128 128),Z1132⟩,⟨Z2050,(R Z5101 u86 86),Z2050,Z2050⟩,⟨(R u53 Z2735 53),(R Z5734 u103 103),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R Z7023 u46 46),(R u68 Z373 68)⟩,⟨Z1359,(R Z4566 u106 106),Z1359,Z1359⟩,⟨Z2235,Z5277,Z2235,Z2235⟩,⟨(R Z2907 u128 128),Z5954,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4067 u15 15) u79 79) u93 93),(R (R Z7237 u64 64) u128 128),Z599⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2412,(R Z5427 u93 93),Z2412,Z2412⟩,⟨(R u121 Z3040 121),Z6270,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z914 u90 90),Z4193,(R (R Z7511 u64 64) u128 128),(R Z914 u90 90)⟩,⟨(R u68 Z1864 68),(R (R Z4999 u15 15) u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,(R (R Z5548 u93 93) u106 106),Z2610,Z2610⟩,⟨Z3384,Z6500,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,(R (R Z6600 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z968,Z4249,(R (R Z7577 u64 64) u128 128),Z968⟩,⟨(R Z1949 u46 46),(R (R Z5022 u15 15) u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2671,(R Z5660 u103 103),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z187 1),Z3690,(R (R Z6855 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1176,(R Z4418 u93 93),Z7797,Z1176⟩,⟨(R u57 Z2093 57),(R (R Z5152 u86 86) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2756 53),(R Z5776 u106 106),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,Z7077,(R u65 Z431 65)⟩,⟨Z1393,Z4612,Z1393,Z1393⟩,⟨Z2266,(R (R Z5333 u90 90) u93 93),Z2266,Z2266⟩,⟨(R u121 Z2934 121),Z6052,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R (R Z4096 u15 15) u79 79),(R (R Z7306 u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1735,(R (R (R Z4937 u15 15) u79 79) u90 90),Z1735,Z1735⟩,⟨Z2472,(R Z5467 u106 106),Z2472,Z2472⟩,⟨Z3102,(R Z6333 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3527,Z6666,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4284 u90 90),(R (R Z7632 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1973,(R (R Z5041 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2694,Z5693,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z263 78),Z3730,Z6910,(R u78 Z263 78)⟩,⟨Z1215,Z4509,(R (R Z7826 u64 64) u128 128),Z1215⟩,⟨Z2160,(R (R Z5197 u90 90) u103 103),Z2160,Z2160⟩,⟨(R u53 Z2810 53),Z5806,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z529,Z3885,Z7142,Z529⟩,⟨Z1429,Z4656,Z1429,Z1429⟩,⟨Z2295,(R (R Z5376 u90 90) u106 106),Z2295,Z2295⟩,⟨(R u57 Z2950 57),Z6142,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4117 u15 15) u79 79),(R (R Z7422 u64 64) u128 128),(R u78 Z797 78)⟩,⟨Z1790,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1790,Z1790⟩,⟨(R Z2501 u128 128),Z5493,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨(R Z3237 u61 61),(R Z6386 u46 46),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3577,(R (R Z6706 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z4330 u106 106),(R Z7678 u46 46),(R u117 Z1062 117)⟩,⟨Z2030,(R Z5068 u86 86),Z2030,Z2030⟩,⟨Z2716,(R (R Z5714 u103 103) u106 106),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z345 4),Z3775,(R (R Z6981 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R Z4540 u103 103),(R (R Z7852 u64 64) u128 128),(R Z1310 u30 30)⟩,⟨Z2215,Z5257,Z2215,Z2215⟩,⟨Z2878,Z5839,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4054 u15 15) u79 79),Z7189,(R u4 Z564 4)⟩,⟨(R (R Z1578 u15 15) u32 32),Z4717,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2376,(R Z5403 u90 90),Z2376,Z2376⟩,⟨(R u57 Z3012 57),Z6208,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z864,(R Z4160 u86 86),Z7472,Z864⟩,⟨(R u4 Z1836 4),(R (R (R Z4974 u15 15) u79 79) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,(R (R (R Z5532 u93 93) u103 103) u106 106),Z2576,Z2576⟩,⟨Z3351,(R (R Z6446 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3637,(R (R Z6763 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1143,(R Z4374 u93 93),(R (R Z7726 u64 64) u128 128),Z1143⟩,⟨Z2068,(R (R Z5111 u86 86) u93 93),Z2068,Z2068⟩,⟨(R u117 Z2739 117),(R Z5744 u103 103),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z3823,(R (R Z7030 u64 64) u128 128),Z384⟩,⟨Z1367,(R Z4572 u106 106),Z1367,Z1367⟩,⟨Z2239,Z5289,Z2239,Z2239⟩,⟨(R Z2911 u128 128),Z5982,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4076 u15 15) u79 79),(R (R Z7247 u64 64) u128 128),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z4918 u15 15) u79 79) u86 86),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2423 u15 15),(R Z5444 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3072,(R (R Z6290 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z926,Z4206,Z7540,Z926⟩,⟨(R u53 Z1885 53),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2623,(R Z5558 u93 93),Z2623,Z2623⟩,⟨Z3412,Z6508,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36103 ok36103)
