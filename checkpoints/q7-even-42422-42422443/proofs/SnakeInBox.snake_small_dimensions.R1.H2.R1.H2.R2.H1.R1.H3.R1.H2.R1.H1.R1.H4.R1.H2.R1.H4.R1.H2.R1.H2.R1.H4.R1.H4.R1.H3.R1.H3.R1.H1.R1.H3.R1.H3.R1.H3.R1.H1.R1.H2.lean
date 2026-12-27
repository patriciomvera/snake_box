import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162431) (lf 8191345269503022563398) (lf 155653)) (node (lf 12416524453) (lf 783720896249823260) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 138552827412566) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 8560226076996030562318) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 1135001672419213342) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297862) (lf 1022431474018287628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 114361826410556) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 136348502523934) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 1144052852273938462) (lf 12819308711) (lf 12819308711)) (node (lf 122609976533143) (lf 1130524466708447312) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 8117414151631694954518) (lf 16980549813) (lf 16980549813))) (node (node (lf 52231030431759) (lf 112159112249420) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551150149804) (lf 9150611976940543574062) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810649) (lf 8191291194421656813580) (lf 1810649) (lf 1810649)) (node (lf 17114783967) (lf 8560145022098342395936) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 15301640220) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 87971265249306) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 918836583665713182) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 15235072038) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194345) (lf 127556637229126) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563877015) (lf 11678031918) (lf 14563877015) (lf 14563877015)) (node (lf 1107989973884518550) (lf 138550008840236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711885015) (lf 87970325725196) (lf 16711885015) (lf 16711885015)) (node (lf 2089207) (lf 6936696432321592819738) (lf 2089207) (lf 2089207))) (node (node (lf 2886000675) (lf 1026938371710943318) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 131953475846196) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 5682272792713718054926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 8191147092427720228900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3342681) (lf 1171591) (lf 1171591)) (node (lf 103915728511147) (lf 1117005965339246620) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 9372081008709192351820) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 104464342564896) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 98965106622492) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1080961228892078224) (lf 17046683678) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586579) (lf 1022425977131155478) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 7674539171474529533974) (lf 974899) (lf 974899))) (node (node (lf 102264984453258) (lf 12482723845) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 7896044228741662457902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 6493929530858903093260) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712114393) (lf 8117414153830718210074) (lf 16712114393) (lf 16712114393))) (node (node (lf 125905692598437) (lf 138547525812314) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630687883331) (lf 125356808634426) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 8117261024846317568014) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 8560145030894435418160) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253509) (lf 3359079) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 1117018059967332380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 9298194958719975735382) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 120957419880486) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 245765) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 1117010363385823262) (lf 1482805) (lf 1482805)) (node (lf 134155184259268) (lf 1022418281489170468) (lf 134155184259268) (lf 134155184259268)) (node (lf 1859795) (lf 6789194535126662774806) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 16107217008) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504349) (lf 9371864819434403758126) (lf 33539064504349) (lf 33539064504349)) (node (lf 52232641437727) (lf 8560009903114404757516) (lf 52232641437727) (lf 52232641437727)) (node (lf 14020088513050675347516) (lf 6936768493214165762080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 131955086458956) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642343) (lf 8191102044336818536462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 8117504244514963456060) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 8560280156475442823248) (lf 548871)) (node (lf 15637881001) (lf 95663551791132) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 16107044954) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8560289127390813863950) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624270987) (lf 3391859) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 963865983540641822) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 1130488178395004942) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 127555966140476) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429659287) (lf 810742499852582956) (lf 14429659287) (lf 14429659287)) (node (lf 16577405095) (lf 8855220876281263800364) (lf 16577405095) (lf 16577405095)) (node (lf 8191327264458147414166) (lf 1044959922616074328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8191210135125922136086) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 1080976069681348684) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 9298194936729743179822) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777873) (lf 84671925010446) (lf 1777873) (lf 1777873)) (node (lf 17114587327) (lf 8117459193125526880288) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 16912449564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 138555109113976) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 103364428267546) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 1116994970222805022) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 15235252284) (lf 14027448521) (lf 14027448521)) (node (lf 16175177937) (lf 127557308317776) (lf 16175177937) (lf 16175177937))) (node (node (lf 972878685320454294) (lf 1144009971790233646) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1405154423310975000) (lf 927836087278747692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777865) (lf 101164465455116) (lf 1777865) (lf 1777865)) (node (lf 2039929) (lf 7674566195271317061658) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 1117010364258517078) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 927840485325258804) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 6936651389728249266190) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 7969849213937586257956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204817) (lf 3473755) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 1035945568885194780) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1026933971449757774) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 120957017227296) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731791) (lf 1105948) (lf 2214731791) (lf 2214731791)) (node (lf 3557187603) (lf 1035940071326973982) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 1130507970409906202) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 6493974572352735019030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 13690830855) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 9371783754641110941742) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810637) (lf 5903651734897633214476) (lf 1810637) (lf 1810637)) (node (lf 16711884985) (lf 8191210137324945391642) (lf 16711884985) (lf 16711884985))) (node (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393167559) (lf 138550948364346) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 6789122473134578204686) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522845) (lf 8117504237917893689392) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384593) (lf 3506535) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 1135033558256893980) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 1035953265466703962) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 114361021104176) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879587985) (lf 113258623778846) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 131948912263198) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 1130525563401519142) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 7674638250666331865110) (lf 2007157) (lf 2007157))) (node (node (lf 34636831121423) (lf 16644087928) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860061) (lf 9371873826633658515502) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967038159) (lf 7231916387398939181068) (lf 14967038159) (lf 14967038159)) (node (lf 16980549821) (lf 7010591498306157215776) (lf 16980549821) (lf 16980549821))) (node (node (lf 7046766631) (lf 102258473943068) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 117661569302606) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 8191147080333092323342) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457327) (lf 8560280145480326545468) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468899) (lf 12080021532) (lf 3154468899) (lf 3154468899)) (node (lf 6107521091) (lf 126459138850916) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 103364159832086) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1116988373152940062) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434569) (lf 1022431474152505358) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 122058542137406) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214797335) (lf 963864887183458348) (lf 2214797335) (lf 2214797335)) (node (lf 12819161239) (lf 98967589650476) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 5534662810227242549260) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8117504223624242528278) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625473221738958618640) (lf 963883578881130574) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732696719070832476190) (lf 9372062977818008420398) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 827491) (lf 103363622961166) (lf 827491) (lf 827491)) (node (lf 2089201) (lf 8560226086891635212320) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1155205) (lf 3359063) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 112156226453532) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 9298086866831360507980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 118757591285786) (lf 1958091) (lf 1958091))) (node (node (lf 81604190059559036492267526) (lf 3441023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 13825064990) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948557) (lf 13959454800) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 122060555403356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50029859676187) (lf 963869285229969460) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622837) (lf 1135001672419590188) (lf 16711622837) (lf 16711622837)) (node (lf 52233044189211) (lf 108861046964236) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466164280) (lf 8560009910810986151962) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894275619) (lf 1144031962157006934) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940561512800755716) (lf 1116991671688183860) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 7969669057857863204878) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195149) (lf 8560118003799113007142) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3277151) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 1144031961552699420) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 8855473096552094679118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 101166076067876) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 136348368306204) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 963883575726948382) (lf 12550840499) (lf 12550840499)) (node (lf 14832836805) (lf 1130525562596212762) (lf 14832836805) (lf 14832836805)) (node (lf 2007251) (lf 7231844335302459260950) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 14362402902) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911211163) (lf 11677679662) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 8117261023746805940236) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 8191246166121964421146) (lf 1040507) (lf 1040507))) (node (node (lf 56628003266595) (lf 1144039658604183652) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023044291) (lf 1135009369000984634) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 7969714093854136991758) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211553) (lf 8191345257408394657840) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3359083) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 1135043453861691420) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 1144050653250650202) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 103366441533496) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 117656804573214) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 1035953265466703902) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 103367511432038939215151126) (lf 1022435875017654328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 7674674279463350894614) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 16912449543) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570745373) (lf 9371909855430677545006) (lf 68723570745373) (lf 68723570745373)) (node (lf 139652943757518) (lf 7674674273965792755724) (lf 139652943757518) (lf 139652943757518)) (node (lf 2089087) (lf 7010609512704666730528) (lf 2089087) (lf 2089087))) (node (node (lf 3825606697) (lf 117653515780124) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 131955220676686) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 8117414147233648443406) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227961) (lf 7969930296323065118788) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 13690830876) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 139653278580836) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 118757322850326) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 1080962874132037662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540220488) (lf 15234940950) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 122058944790596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 1080958477495304236) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270054) (lf 11543461932) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12691900403601495359512) (lf 8117206980551277395980) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 8191345243114743496726) (lf 16712130775) (lf 16712130775))) (node (node (lf 1297054836638023696) (lf 1035941172919189582) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325167) (lf 113261777895476) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 118756785979406) (lf 1859779) (lf 1859779)) (node (lf 139654890193136) (lf 8560280130087163756576) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 122887) (lf 3211609) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1144026463994478620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 1135019264605634636) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 91270202834976) (lf 2056395) (lf 2056395))) (node (node (lf 113811198697611) (lf 94566925828124) (lf 113811198697611) (lf 113811198697611)) (node (lf 797232803100295312) (lf 15435874334) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855378520966094717072) (lf 15235530846) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 958547) (lf 6493947550754970746902) (lf 958547) (lf 958547))) (node (node (lf 10403070090) (lf 1035926879268028468) (lf 10403070090) (lf 10403070090)) (node (lf 1531963) (lf 810743596478529582) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 122055186694156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 8191147086930162090010) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413499043) (lf 126452897726554) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 112162668904506) (lf 15369576645) (lf 15369576645)) (node (lf 9003056068993060733092) (lf 6493947546356924235790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244303) (lf 8117396151526836600880) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253511) (lf 3391845) (lf 1253511) (lf 1253511)) (node (lf 130304812884133) (lf 138546787336220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 1035945568885227606) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 127554355527716) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 94566925828126) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1144027563506122782) (lf 1466531) (lf 1466531)) (node (lf 1098999269854691524) (lf 1022439171941974048) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 10478164998020038606860) (lf 1106010) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224218816401005428890) (lf 136351119769646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 7010483400919983849484) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089211) (lf 8560262112390119358490) (lf 2089211) (lf 2089211))) (node (node (lf 11745419427) (lf 1135039056419192944) (lf 11745419427) (lf 11745419427)) (node (lf 8486466154191170060422) (lf 117661435084876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 8191093037137563779086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522851) (lf 8191210156016643063868) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 837764092583575582) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491847) (lf 15234859020) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927727) (lf 120958627840056) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 125353386082334) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1135033558256893982) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976631495) (lf 936853182742134846) (lf 122609976631495) (lf 122609976631495)) (node (lf 2040053) (lf 7010609507207108591638) (lf 2040053) (lf 2040053))) (node (node (lf 52231030431771) (lf 17046683655) (lf 52231030431771) (lf 52231030431771)) (node (lf 139100905971885) (lf 1135002771931217966) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827033) (lf 7674728317161321299980) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902398014) (lf 8560136014899087638560) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879653543) (lf 131948911771676) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 14362034262) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 8191210130727875624974) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391803) (lf 8191345268403510935620) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 8117540284307098763344) (lf 548869)) (node (lf 15637749925) (lf 11543085084) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 139652339056726) (lf 14564335817) (lf 14564335817)) (node (lf 136904835899561) (lf 8117540248023215046670) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 1144008871808172062) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 1022435872064864268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 118759872987196) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256524826167014998022) (lf 139646903238686) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308695) (lf 6862972516317008347180) (lf 12819308695) (lf 12819308695)) (node (lf 135804653068439) (lf 1130525566220091472) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 8191201127926667378710) (lf 2007269) (lf 2007269))) (node (node (lf 86441664369572614550798358) (lf 1026932871938015237) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 9298185929530488422446) (lf 1564735) (lf 1564735)) (node (lf 1810641) (lf 8191345237617185357836) (lf 1810641) (lf 1810641)) (node (lf 17114783935) (lf 7305793446681575456800) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 15435874332) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 136355548954736) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958125) (lf 91269800181786) (lf 1958125) (lf 1958125))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365801) (lf 927843783054671902) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716465226405969936) (lf 15235153968) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194321) (lf 118761215164496) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458905) (lf 11677319175) (lf 12416458905) (lf 12416458905)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 90169349013516) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 7010483408616565243930) (lf 16577781975) (lf 16577781975))) (node (node (lf 87650737709102135901454371) (lf 1035945570965700694) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161584323) (lf 136351522422836) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 8117396144929766834212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1135020364117164060) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 9150548944137946316878) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 108862389141536) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837190347636870) (lf 229381) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1466419) (lf 927853678659469342) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 1130525562327777302) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 8117261029244364079126) (lf 811091) (lf 811091))) (node (node (lf 18143888236557) (lf 12483338298) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124557991190806554) (lf 837765194242801710) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 7010438364923710062604) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712114361) (lf 8191201130125690634266) (lf 16712114361) (lf 16712114361))) (node (node (lf 125906229502117) (lf 139646903238746) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 126456320278586) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 8191048001141289992206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 7674728336952530599984) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3408231) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 1135032458745249820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 9298276023513268551766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 101166881374256) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715085) (lf 1089566) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 1135024762163740702) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184308420) (lf 1044959919126413348) (lf 134155184308420) (lf 134155184308420)) (node (lf 1859763) (lf 6936768487716607623190) (lf 1859763) (lf 1859763))) (node (node (lf 18144022421519) (lf 16107044871) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 927837186790375470) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 6936714439023520940044) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020088513050675216444) (lf 7010555469509138186272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2751782949) (lf 94560953024540) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 136353133035596) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 7010555459613533536270) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457325) (lf 8117540273311982485564) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 8191345279398627213400) (lf 155659)) (node (lf 1400875) (lf 1080959575597105180) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 16643981402) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 84672461881366) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 95663551791134) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 1130491476929937422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 114361960628286) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 11543085061) (lf 14429642899) (lf 14429642899)) (node (lf 16577405079) (lf 9150368781461153497132) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571222) (lf 1022439175968505948) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523817079) (lf 8560145016600784257046) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 1117004866700378188) (lf 1318945) (lf 1318945)) (node (lf 69823216607263) (lf 9298239972726016966702) (lf 69823216607263) (lf 69823216607263)) (node (lf 1777825) (lf 87970459942926) (lf 1777825) (lf 1777825)) (node (lf 9408965512754617893054) (lf 8560181050895361425440) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 106501) (lf 3260753) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 17046683676) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 139654620758136) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 104463939911706) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126800) (lf 1135009369000722462) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948559) (lf 15235268670) (lf 16174948559) (lf 16174948559)) (node (lf 16175177905) (lf 120960775323736) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (node (lf 1405189058262794264) (lf 963864884297777196) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 2040025) (lf 103363488743436) (lf 2040025) (lf 2040025)) (node (lf 66528306077785) (lf 7969714100451206758426) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476983971) (lf 1135024762768031830) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 9371873829932193398836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644037) (lf 7010438366023221690382) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 8560280132286187012132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335889) (lf 3490139) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 1080981565829988380) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 1117005965339344974) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501029) (lf 122056528871456) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 8926216220) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 1117004865827602462) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1130524463084568602) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 6789122477532624715798) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 13691314252) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 112161863598126) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 6493947545257412608012) (lf 2072797) (lf 2072797)) (node (lf 136904835801273) (lf 8560145018799807512602) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526040113556504708) (lf 1117018059967332357) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 139650460008506) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 6936696425724523053070) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408159) (lf 8191291214212866113584) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646737) (lf 3539303) (lf 1646737) (lf 1646737)) (node (lf 26941189349415) (lf 1117024657037197340) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 1135032458745249882) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 118759067680816) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 113258757996574) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 136347495645214) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 1044959919260631078) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389599349) (lf 8191147084731138834454) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165839) (lf 16643981319) (lf 52229017165839) (lf 52229017165839)) (node (lf 33538661785629) (lf 963865983809404974) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114587351) (lf 7674638245168773726220) (lf 17114587351) (lf 17114587351)) (node (lf 16980484285) (lf 7674674284960909033504) (lf 16980484285) (lf 16980484285))) (node (node (lf 3288670245) (lf 245788) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 13825163342) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227497) (lf 8560081961807954444302) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178801) (lf 8117540274411494113342) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 12482723868) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 131956697071716) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 104463671476246) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 1135002771930857502) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434513) (lf 1022435872199081998) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372026984762097385646) (lf 127556100358206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410071) (lf 94566926204972) (lf 3825410071) (lf 3825410071)) (node (lf 16577454247) (lf 102266124582956) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882121) (lf 5903597691702104670220) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800663) (lf 8191291199919214952470) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625473221738958618640) (lf 963883579015348302) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 104463134605326) (lf 843875) (lf 843875)) (node (lf 2072825) (lf 8117540257918819696672) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1080976068271767580) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 963882476483821644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 120956614574106) (lf 1958059) (lf 1958059))) (node (node (lf 81605370651179753903570950) (lf 3473791) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 132503030849709) (lf 14362001438) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 15235416144) (lf 14027432081) (lf 14027432081)) (node (lf 8892402629997261095088) (lf 127558113624156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738724379) (lf 98964972716084) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622825) (lf 1144008871808548908) (lf 16711622825) (lf 16711622825)) (node (lf 51133398212635) (lf 114358605185036) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466033208) (lf 7010555466210603302938) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 55528894308389) (lf 125353251864666) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931139) (lf 1135006070466101300) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 8117243010447808053262) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 7010591507102250238000) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3318163) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 126450683035676) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 9372062995410194464846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 103365099356196) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 138546786828293) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 113255738097694) (lf 12148170915) (lf 12148170915)) (node (lf 16443482329) (lf 1130506871300915232) (lf 16443482329) (lf 16443482329)) (node (lf 2007219) (lf 7674566193072293806102) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 737285) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029098) (lf 125356003328046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 8191048000041778364428) (lf 52232909938767) (lf 52232909938767)) (node (lf 1007707) (lf 8117504225823265783834) (lf 1007707) (lf 1007707))) (node (node (lf 10846892702916925472774) (lf 1144039658738401380) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023109831) (lf 1144016568389943354) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 8117288046444081840142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 8560280138883256778800) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379454317793767374980) (lf 3391851) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1144050653250650140) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439695047) (lf 1144052852273938522) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584210991) (lf 104465953177656) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 8926216222) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1117018059967332382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1130525564609478712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 7969822184643240591382) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 16912539772) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399665325) (lf 1026916379263713326) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967087321) (lf 7674692288364302270476) (lf 14967087321) (lf 14967087321)) (node (lf 69826438225983) (lf 7674692299359418548256) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7046832169) (lf 6040043548) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 136353267253326) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205353373736) (lf 8191201123528620867598) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277113) (lf 8191291225207982391364) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 13825064988) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 131956831289446) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 120956346138646) (lf 811083) (lf 811083))) (node (node (lf 81000834017453136398098436) (lf 3219847) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 1116991671687872542) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396576851988690042896) (lf 15234973722) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510992464) (lf 114362497499206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270038) (lf 125355869110316) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691900403601495359512) (lf 8190993956846249820172) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2040055) (lf 8560289131788860375062) (lf 2040055) (lf 2040055))) (node (node (lf 1297054836503805968) (lf 1144027563976278094) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 139650796044462) (lf 117659824472116) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 120955809267726) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3227993) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 113255738097692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1144026463994593356) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 96767761055776) (lf 2056363) (lf 2056363))) (node (node (lf 783705509597364358) (lf 95666437472284) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026328744) (lf 16107044894) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1728595) (lf 15571116136) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 6789095455934860443670) (lf 958515) (lf 958515))) (node (node (lf 12483518610) (lf 1080962875541815348) (lf 12483518610) (lf 12483518610)) (node (lf 94905178124558541550665770) (lf 9297969756748374245422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 127552744914956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130777) (lf 7010591495007622332442) (lf 16712130777) (lf 16712130777))) (node (node (lf 125905692565667) (lf 131950321729626) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 113262180548666) (lf 15369609413) (lf 15369609413)) (node (lf 9003074083391570215076) (lf 6789095451536813932558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260687) (lf 8560118009296671146032) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384583) (lf 3424613) (lf 1384583) (lf 1384583)) (node (lf 130304812884109) (lf 139646433181724) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 1117010363385856086) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177901) (lf 96768163708966) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 94567060045854) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 117653784674334) (lf 1466515) (lf 1466515)) (node (lf 120960776290500) (lf 1130525562998865952) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023603) (lf 8560009908611962896406) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454295) (lf 15301640197) (lf 18144022454295) (lf 18144022454295)) (node (lf 9224227823600260169882) (lf 138550143057966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909873183) (lf 7674566187574735667212) (lf 52232909873183) (lf 52232909873183)) (node (lf 2056379) (lf 8191345245313766752282) (lf 2056379) (lf 2056379))) (node (node (lf 15503515811) (lf 1144046255673950320) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093574) (lf 13690945612) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 6936723447322287325198) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7969876248729490063420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1812062219) (lf 3375473) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 11543085086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439662223) (lf 1130488178260787212) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 122058139484216) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013756563) (lf 126452763508766) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520925860) (lf 1135039055815114782) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976631447) (lf 999903577525436478) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114357) (lf 7305757412386998288406) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636696838159) (lf 17046757502) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 1144009971320176686) (lf 103916332548268) (lf 103916332548268)) (node (lf 1827025) (lf 8191237151226128269324) (lf 1827025) (lf 1827025)) (node (lf 14093884496544365527102) (lf 7674701306558673305632) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416524455) (lf 136347495153692) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 125358687682646) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 8117459183229922230286) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473723) (lf 8117504250012521594950) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 8560262142076933308496) (lf 90119)) (node (lf 12416589993) (lf 1035922479140667420) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 15301640282) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579048063176) (lf 8191327224318187470862) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403045515) (lf 3539313) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 837765192095219742) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 1022439170599796748) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 120958896275516) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 139647037456414) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577454265) (lf 95669054717996) (lf 16577454265) (lf 16577454265)) (node (lf 135804116066455) (lf 1044959922079203408) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7674701301061115166742) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798350) (lf 1026932874152804428) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 9371972905825460846638) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832771233) (lf 8560280119092047478796) (lf 14832771233) (lf 14832771233)) (node (lf 17114718431) (lf 7674728328156437577760) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 12550758563) (lf 16107044892) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 138554572243056) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 96767358402586) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688749) (lf 963872580610506782) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448525) (lf 15235219512) (lf 14027448525) (lf 14027448525)) (node (lf 16175194289) (lf 120960238452816) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 8855355984270085161004) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885015) (lf 91268860657676) (lf 16711885015) (lf 16711885015)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 11208532131) (lf 1080981567239487574) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 138550545711156) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 6493929531958414721038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 8117414159328276348964) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 1144027563506122780) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 9298122896727891165262) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 114359947362336) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 1089564) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 963882476215304222) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1130491477735243802) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 8191048005539336503318) (lf 811059) (lf 811059))) (node (node (lf 33537319477275) (lf 13690830853) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559987) (lf 8855274920576303972398) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605853) (lf 7305586270103599759372) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016089) (lf 8560136011600552755226) (lf 16712016089) (lf 16712016089))) (node (node (lf 6641602578041397330052) (lf 139646433181703) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 8559982882616152113166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 8117450194722365145136) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 1080990361923141660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 9372062999808240975958) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 103365904662576) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456909) (lf 245767) (lf 11879456909) (lf 11879456909)) (node (lf 33538661834789) (lf 1144031961552699422) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 1022413883576811558) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7010555464011580047382) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121431) (lf 16107233392) (lf 34636831121431) (lf 34636831121431)) (node (lf 33539064438813) (lf 8486430111093989425198) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364353055) (lf 8191093036038052151308) (lf 69825364353055) (lf 69825364353055)) (node (lf 14020088513050138345532) (lf 7674638256163890004000) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3288670247) (lf 95660598870044) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 138552156323916) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 7674638246268285353998) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 8191327249606954909756) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 8560289170271767347292) (lf 548875)) (node (lf 3154485291) (lf 1135002771930857500) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 16912449626) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 87970996813846) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 1026916379263352862) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1130507969604599822) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 118760007204926) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 11543814188) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819259559) (lf 9297942734051098345516) (lf 12819259559) (lf 12819259559)) (node (lf 9076770979996205891734) (lf 1130525567025397852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 7674737329858134196246) (lf 8121147495) (lf 8121147495))) (node (node (lf 18144022470681) (lf 1135019265209892940) (lf 18144022470681) (lf 18144022470681)) (node (lf 1432179320012783646) (lf 9372026949020989390894) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1712289) (lf 96766553096206) (lf 1712289) (lf 1712289)) (node (lf 2089213) (lf 8117504229121800667168) (lf 2089213) (lf 2089213)))) (node (node (node (lf 303109) (lf 3293521) (lf 303109) (lf 303109)) (node (lf 26941055131685) (lf 927853678659469340) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 139654889193596) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 108861986488346) (lf 1958115) (lf 1958115))) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 11216124826914795094032) (lf 1144016568389681182) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027448465) (lf 15235317828) (lf 14027448465) (lf 14027448465)) (node (lf 16175145169) (lf 122060286967896) (lf 16175145169) (lf 16175145169))) (node (node (lf 17044376608787) (lf 12080685108) (lf 17044376608787) (lf 17044376608787)) (node (lf 12416622761) (lf 8412679162496524402732) (lf 12416622761) (lf 12416622761)) (node (lf 1777817) (lf 104463000387596) (lf 1777817) (lf 1777817)) (node (lf 66527500640313) (lf 8117288053041151606810) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 1135024762902249558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 963869282344288308) (lf 1613893) (lf 1613893)) (node (lf 134705812644005) (lf 7305586271203111387150) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598033) (lf 3539291) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 1117010363385823260) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1135020364117262414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 127554087092256) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 125351036682245) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 1135019264605519902) (lf 3959840787) (lf 3959840787)) (node (lf 14564352197) (lf 999883786316136474) (lf 14564352197) (lf 14564352197)) (node (lf 2056437) (lf 6936696430122569564182) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 13825515598) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399583387) (lf 113261375242286) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353229) (lf 6936669403027247153164) (lf 16980353229) (lf 16980353229)) (node (lf 9187586568371679461560) (lf 7674728324857902694426) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8412526040113757855876) (lf 1117018060839911524) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 9150503897146556252218) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 7010483402019495477262) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490079) (lf 8560226095687728234544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384601) (lf 3211625) (lf 1384601) (lf 1384601)) (node (lf 34637904994347) (lf 1135039055815114780) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609573945543) (lf 1144039658134208602) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211047) (lf 120958090969136) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 117653515780101) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 138546787336222) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1022418282294476848) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 8560081966206000955414) (lf 8121131109) (lf 8121131109))) (node (node (lf 52231030448159) (lf 16912449541) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570810925) (lf 9150548926545760272430) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587343) (lf 8117360102938608271372) (lf 17114587343) (lf 17114587343)) (node (lf 16980353213) (lf 7969822190140798730272) (lf 16980353213) (lf 16980353213))) (node (node (lf 3825541157) (lf 112155286552604) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 125358150811726) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 8191183109130111352846) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 7674737355146901635140) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 3154468875) (lf 1135009369000722460) (lf 3154468875) (lf 3154468875)) (node (lf 13893214411) (lf 136354743648356) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 108861718052886) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 1144009971319816222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 1130524462279262222) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 114362363281476) (lf 1974385) (lf 1974385))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 5972893719) (lf 5972893719)) (node (lf 16577454231) (lf 112161729380396) (lf 16577454231) (lf 16577454231)) (node (lf 66526426882073) (lf 7010402336126691033100) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 8117540252421261557782) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297054836638056472) (lf 113258623877198) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 107761669537806) (lf 1876195) (lf 1876195)) (node (lf 2072817) (lf 8191327234213792120864) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 1117004865827602460) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 9298122895628379537484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 122056126218266) (lf 1859787) (lf 1859787))) (node (node (lf 113809185431691) (lf 3506559) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833321) (lf 737310) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948553) (lf 15235481688) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 127558247841886) (lf 974965) (lf 974965))) (node (node (lf 50031738740763) (lf 98965106933812) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622809) (lf 98967723868206) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 118756651761676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543862660726840) (lf 7231916395095520575514) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894341157) (lf 125353386082394) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 9371981916323250487348) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 8191029986742780477454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 7231952435987167510576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 131948912263196) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 9372081009808703979598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 114360215797796) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 138547391594524) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1117005965339246622) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 1130507970812559392) (lf 16443449541) (lf 16443449541)) (node (lf 2056439) (lf 7969714098252183502870) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 1089626) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 126455514972206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 6493974566855176880140) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007675) (lf 8191291202118238208026) (lf 1007675) (lf 1007675))) (node (node (lf 88859811084653856798556166) (lf 1080990363332509798) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 9372026955618059157562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394278) (lf 8191075022739054264334) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277089) (lf 8560280143281303289912) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 1144052852273938460) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 9150621013826612281444) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735143) (lf 114361557975096) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 9060433950) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925874) (lf 1080990361923141662) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441748119) (lf 1044959920468590648) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 8191183113528157863958) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 17046683653) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100906021045) (lf 1080959575597465646) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827037) (lf 8117414146134136815628) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 8117414157129253093408) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046897705) (lf 125351036698652) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 138552290541646) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404901) (lf 7674701296663068655630) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 8560226106682844512324) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 14362001436) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 136354877866086) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 122055857782806) (lf 811051) (lf 811051))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715618958) (lf 1144013269854748702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901283135817486237712) (lf 15235022880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 120959567364166) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 810743599364210734) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675349635222) (lf 131952938975276) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1549304248486395928) (lf 82472767504396) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114783975) (lf 6493974574551758274586) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805772432) (lf 117656670388310) (lf 10805772432) (lf 10805772432)) (node (lf 4765294659) (lf 12080332852) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 122055320911886) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7010510435711887654948) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3277145) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1035941170838618140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 9298185946023162839116) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 101165807632416) (lf 1663147) (lf 1663147))) (node (node (lf 927820697673220230) (lf 95666571690012) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961229026328720) (lf 16643981342) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 6936669408524805292054) (lf 974947) (lf 974947))) (node (node (lf 12483518602) (lf 1116991672560844852) (lf 12483518602) (lf 12483518602)) (node (lf 94905178124558541550665754) (lf 9371756733043346669614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 5682272791614206427148) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130745) (lf 7674674281662374150170) (lf 16712130745) (lf 16712130745))) (node (node (lf 125906229436579) (lf 136348368306266) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 117660227125306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 6936669404126758780942) (lf 1892455) (lf 1892455)) (node (lf 3293455) (lf 8117414165925346115632) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646727) (lf 3457381) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1035953265466703900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1135024762163773526) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 101166210285606) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 95666571690014) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 1035945568885194782) (lf 12550824099) (lf 12550824099)) (node (lf 134155184308434) (lf 1022408385884373028) (lf 134155184308434) (lf 134155184308434)) (node (lf 2056403) (lf 8191093041535610290198) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454287) (lf 15301910628) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 139649654702126) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 8117288045344570212364) (lf 69825364451359) (lf 69825364451359)) (node (lf 2072701) (lf 8560289133987883630618) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 1135043454465704056) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 125358016593996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 7305658328797149446158) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162407) (lf 7969885255928744820796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 963864884028997662) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 1130491476795719692) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735087) (lf 127555697705016) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161240211) (lf 126452897726494) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 1144046255204073502) (lf 12819308723) (lf 12819308723)) (node (lf 118211661586583) (lf 1130525565012131902) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 7674692293861860409366) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882882575) (lf 927853682350473292) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150198964) (lf 8486529190285791756334) (lf 138551150198964) (lf 138551150198964)) (node (lf 1826977) (lf 8560172032700990390284) (lf 1826977) (lf 1826977)) (node (lf 115457101795695841518534718) (lf 8117423164328507850784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637749927) (lf 138546786844700) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 131955757547606) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 8191246159524894654478) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506491) (lf 8560226107782356140102) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 8191345275000580702288) (lf 155655)) (node (lf 15637815465) (lf 11677319196) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 15435874394) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 8191345238716696985614) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 11677319198) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 15234875406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 122058407919676) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 783720902088310828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 783720899202629676) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571270) (lf 1130525566756962392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007221) (lf 8117423158830949711894) (lf 2007221) (lf 2007221))) (node (node (lf 86441664369572614550765582) (lf 1035940073407561804) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705583) (lf 9150620984139798331438) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810593) (lf 82472901722126) (lf 1810593) (lf 1810593)) (node (lf 17114718399) (lf 7674737335355692335136) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 12550758539) (lf 16643981340) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 139654083887216) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056429) (lf 101165404979226) (lf 2056429) (lf 2056429))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672337) (lf 1080966172666970142) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595533) (lf 12617277500) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 122059750096976) (lf 16175177961) (lf 16175177961))) (node (node (lf 14564139161) (lf 1035923580867362862) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 9150503889449974857772) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384921) (lf 96766418878476) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 7305631313796454940698) (lf 2023639) (lf 2023639))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 139650057355316) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 6789077437138304417806) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 8191201135623248773156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 117653784674332) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9371909873022863589454) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 118757993938976) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 229383) (lf 1140973581) (lf 1140973581)) (node (lf 3557187619) (lf 112156226453534) (lf 3557187619) (lf 3557187619)) (node (lf 1728659) (lf 1130506870898262042) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 8559982887014198624278) (lf 679987) (lf 679987))) (node (node (lf 51129505521691) (lf 13691297868) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559979) (lf 9297996778346138517550) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718491165) (lf 8191029985643268849676) (lf 68725718491165) (lf 68725718491165)) (node (lf 16712016057) (lf 8117423161029972967450) (lf 16712016057) (lf 16712016057))) (node (node (lf 8412490009117514285188) (lf 139647037456474) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 6493974567954688507918) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490077) (lf 8560172052492199690288) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253521) (lf 3457383) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 1117019159478976540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 9372081014206750490710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 104465416306736) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1105950) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 126450683035678) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1022425978204897318) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 7231916392896497319958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165847) (lf 16643981317) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860077) (lf 9298086850338686091310) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288357382577569822) (lf 6789194529629104635916) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 114852565098911132447113276) (lf 8191147090228696973344) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825541159) (lf 98959536406556) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 139651667968076) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 8117360104038119899150) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 8191345264005464424508) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 1144009971319816220) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 17046683738) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 101165136543766) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7453250302387237781643) (lf 3375481) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1080959575597105182) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 936826794463068174) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718383) (lf 120959030493246) (lf 17114718383) (lf 17114718383))) (node (node (lf 1253401) (lf 918828890909671468) (lf 1253401) (lf 1253401)) (node (lf 12819259543) (lf 9371729710346070769708) (lf 12819259543) (lf 12819259543)) (node (lf 9076798002144061472918) (lf 78074720927756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 8191246163922941165590) (lf 8121147479) (lf 8121147479))) (node (node (lf 18144022470673) (lf 1144026464464650316) (lf 18144022470673) (lf 18144022470673)) (node (lf 1432213954964701214) (lf 9298276001523035996206) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 999920078052524192) (lf 101164599672846) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 2089209) (lf 8191291205416773091360) (lf 2089209) (lf 2089209)))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 33538124898341) (lf 963882476215304220) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939109294114947140) (lf 927853679464792140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 114359544709146) (lf 2056431) (lf 2056431))) (node (node (lf 43433863667727) (lf 3408255) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914660876304) (lf 13690830878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027432137) (lf 15235334214) (lf 14027432137) (lf 14027432137)) (node (lf 16175145137) (lf 127557845188696) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437673631771) (lf 918833288956182580) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 9371909854331165917228) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 107761535320076) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 8191075029336124031002) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 1144031962022789206) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 9371909858729212428340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 7674521152677973508110) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335897) (lf 3162463) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 1135024762163740700) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 1144027563506221134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 96768029491236) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 125353251864604) (lf 2214731789) (lf 2214731789)) (node (lf 1482931) (lf 1144026463994478622) (lf 1482931) (lf 1482931)) (node (lf 14832787653) (lf 1022439171539320858) (lf 14832787653) (lf 14832787653)) (node (lf 2007267) (lf 7010483406417541988374) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 14362386518) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276699) (lf 117659421818926) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 7674539165976971395084) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 8560172040397571784730) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 1135032459349426276) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 927843783860142138) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 7674566188674247294990) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178785) (lf 8117540266714912718896) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3309929) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 1144046255204073500) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858267791) (lf 1117019159478976602) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 122057602613296) (lf 8523751535) (lf 8523751535))) (node (node (lf 7674638256168252850316) (lf 117656670355486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 139646433181726) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1044959919931719728) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 7010591492808599076886) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 16912523388) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810909) (lf 9298122879135705120814) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579599) (lf 8191147079233580695564) (lf 140202699579599) (lf 140202699579599)) (node (lf 9335178535360133824700) (lf 8191183119025716002848) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046766629) (lf 113254932398108) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 126457662455886) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 7674692289463813898254) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 8560181070686570725444) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1144016568389681180) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 114359276273686) (lf 909387) (lf 909387))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 12080021534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 1130525561790906382) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 120959433146436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3825475609) (lf 1035922481221517356) (lf 3825475609) (lf 3825475609)) (node (lf 855785096216887446) (lf 117659287601196) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1549287205854838808) (lf 7674485122781442850828) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712130791) (lf 8191327228716233981974) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297054836638056464) (lf 1026933971449659397) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 140200551866543) (lf 112162266251316) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 114358739402766) (lf 1892579) (lf 1892579)) (node (lf 2040049) (lf 8191345248612301635616) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 1135019264605519900) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1117004865827717196) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 127553684439066) (lf 1859755) (lf 1859755))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030833297) (lf 15301640222) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 15235514460) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 5903651740395191353366) (lf 958563) (lf 958563))) (node (node (lf 102264984453258) (lf 1026919680013271092) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 7600869301964008489006) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961242) (lf 120955675049996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496542763149099064) (lf 8117360110635189665818) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88253503491431971867082756) (lf 126452763508826) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 9372062981116543303732) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 5903651735997144842254) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211535) (lf 7674674293757002055728) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 136347495645212) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1026938369496268886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177957) (lf 120957285662756) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 139646903238684) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 1135020364117164062) (lf 1532083) (lf 1532083)) (node (lf 16443482309) (lf 1130524463487221792) (lf 16443482309) (lf 16443482309)) (node (lf 2023651) (lf 8117288050842128351254) (lf 2023651) (lf 2023651))) (node (node (lf 85837127663781805736280076) (lf 737287) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 131953073193006) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938719) (lf 6936696424625011425292) (lf 52232909938719) (lf 52232909938719)) (node (lf 2072827) (lf 8191327230915257237530) (lf 2072827) (lf 2072827))) (node (node (lf 15503532199) (lf 1117019159478976517) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 113263388508236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 8560009904213916385294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326241) (lf 8117423179721670639676) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1006739467) (lf 3539307) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 783720896249823262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439694991) (lf 9372081032898448162936) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927759) (lf 118759604551736) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 125353251864606) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1117019159478976542) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311441649815) (lf 1130524465366270012) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114405) (lf 8560117995003019984918) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 17046741118) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 1116988373153300526) (lf 139100906021037) (lf 139100906021037)) (node (lf 14967087265) (lf 8191201122429109239820) (lf 14967087265) (lf 14967087265)) (node (lf 14093884496544902529086) (lf 8191201133424225517600) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11342766245) (lf 126450682544156) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 139651802185806) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 8117423154432903200782) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 8560262135479863541828) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 737308) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 138553901154406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 127553416003606) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 12482723870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220432) (lf 15235055652) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510795824) (lf 122059079008326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 11677319173) (lf 12416393367) (lf 12416393367)) (node (lf 1107989974287171734) (lf 136350985551916) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1777879) (lf 84671790792716) (lf 1777879) (lf 1777879)) (node (lf 17114783959) (lf 6789122479731647971354) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 117656804606038) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 125356405981236) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 127552879132686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 8117360116132747804708) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3293529) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1080977167783411740) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9372062994310682837068) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 103364830920736) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 98964972404764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 16912449566) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 1130507970141470742) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 7010456384819777716246) (lf 974931) (lf 974931))) (node (node (lf 102264984453258) (lf 1135006071070359604) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 102266258800686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 5903633720499123699724) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 7010609509406131847194) (lf 16712114409) (lf 16712114409))) (node (node (lf 99517413531813) (lf 138547391594586) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 12482986042) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7010456380421731205134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 8191201142220318539824) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3539301) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1080989262411497500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 1144031961552732246) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 103365233573926) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456911) (lf 102263641554974) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1080981565829988382) (lf 12550824083) (lf 12550824083)) (node (lf 134154915823812) (lf 1022413883442593828) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056371) (lf 7305658333195195957270) (lf 2056371) (lf 2056371))) (node (node (lf 34636831121435) (lf 15436128358) (lf 34636831121435) (lf 34636831121435)) (node (lf 33539064504365) (lf 918829987535618094) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 8191075021639542636556) (lf 69825364418639) (lf 69825364418639)) (node (lf 14020088513050675347548) (lf 8191093047033168429088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486285992611741450374) (lf 1144050653720461432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 126457528238156) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 7674593210272011567118) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 8191246184813662093372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 94564040146974) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 1022425976460066828) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449731119) (lf 104466221613116) (lf 7449731119) (lf 7449731119))) (node (node (lf 945853788618670227) (lf 136348368306206) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416606359) (lf 1144050653250650142) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068487) (lf 1022435876628267088) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072821) (lf 7969840199041750106134) (lf 2072821) (lf 2072821))) (node (node (lf 52231030431767) (lf 963882479369502796) (lf 52231030431767) (lf 52231030431767)) (node (lf 138551150198956) (lf 8855464071760653877294) (lf 138551150198956) (lf 138551150198956)) (node (lf 14832836817) (lf 8117504218126684389388) (lf 14832836817) (lf 14832836817)) (node (lf 17114783983) (lf 8191210140623480274976) (lf 17114783983) (lf 17114783983))) (node (node (lf 11879653541) (lf 139646432690204) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 136353804124246) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 8117504219226196017166) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522875) (lf 8117540278809540624454) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p29441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455613f828706b5454e34085d48b6716542d9486590ca225440f45fd85ae0c622d9c6f70bfa16ca8a8c5210a0d2176441885ca29f14ac26f514d8eb21d6c143839aa29719d42e047a9911a1ea402a5149905e064c40287d6a28f12844e9c9d300a945165438387153d450e17d831ca2831bc4325859105ee0bd40d7835d0b461d8489fc85b112a228a89ec11f00e50a0614081dea27720dc3e0c8990f81222645088890d9144be8978b1306c62c42897c36706da2e523e1c193225e1f0a898d131033544e689587a6a0ef1f4c0cd47ed8fe21fb23d8d0770f61122e1ec848aa26f0e1c5ad51358086011419051338dea222e44a888b0d9120ee446883a8f6b22643da5131907644be44687d2a23f44bc88f8c5ca25f15542af8c4ca25b209c895c89b0f6144a60758072936b26d44d980728d9b1b7436684dca0fb015483e883ca24f152422949d393a61ea2892c83b13a7223441447ab80aa1eac43c883d0a3927464e889d300e5448e0708072a243049c039413d8a42142a09dc13d003a04ea88fc559188944761078367067d446e15991198d0a0a6a850c33f214214f2271c321063203d408f810c89b7136c36884e2a22f0e9c1cf84d8a1431ffc403884c9067225441948718c421a6c850887090e719c4247862110e6118a411c855104541263aa81330a86412288ac8070ffd219e4418866a2270f4c2e948ab91561fdc3bbc7510eee1b0419d5111a08e2272887c69d05420a5a40dc8ad103542362c9908ca21b1c4433a8774a217037c05e510987861702858d0db2161441e0a38e2a8c0f181c882c205066d440e2808320a203129c24250ff882a113287ec40100e543ee3ea90f9a0fa01523f8c88d0fe143de101860c90e721cc450881c8feb214c3fa50f5897a13c2879c51f21c943c62e6860a908719bc42150ef8f461dd244fc66f0ee921d643a86208f3f1e7c44f5089891e1a7a3d1c5450ea622ac45787a30f3e227442290890c261d9284ec753081a194484e50ed8f4622743b050eb844218fa874c75b04420e5c347878b0db60d6a873c3bb0899210e3a990db108642c2872c4c30a15438e36986e509b9210e42187750f461ad444e875ea1c322b442150b18ea614e429b861721611dee3a8877aa1bf0f4c80850dd8cf61dea86dc74f115622bc3d1879f113a211486d50278eb6409a86dc5390a6e184c35c875ea1b303d409c50d78dfe137215ec4c5098e00a215dc2bd00d20aea86ac75b072a403a869c75b072a1e2a287c51f0a13143c36c8508a1a31a0c31f50cf883a106c01450cd8ea21d7c84990cb8ea21c4433a87768b8b164c2e250c98b2e1a241e987230bb1431e0fe81f70b6943162cb859b03bd430e3d188710c41212e310889d115a21c23d0c7a1109543063288541217f15643a890bd0ebe22743d18843115640f285ec559081e19ec3a886b50d721dd48228534a177228442244178832105c0145045a08a211285cc02502710ea604683a901fa00a285bc3770cca097a85ac281057d42ce84888b0a1631afc3ba50af8eb60b5c1ad50ad8e26157c3ba50ab914a205e4418816a1531a74853c89f114221f2852d01510f5428e261850ca14322b443d509f8cce419284ec8af0f3e211445587a3113a15043af86b90a6942162cb9084a13719bc84cc7510eed42163149084a12f088414d50958b2a19848325093a10222aa848c89510c9423e10682a504ed406e80d8620a11b0f0c2e2508b81ca0afa844c7530a8a14d435c8762a10f185430f869f04de119a842c7030b691dd63a88774a107210c840c8ad11391fa644187e8a0ff030c060801d00ce04323f9c32b00aa1fcc83ec8790f5541ee16d86e701f20c6a83cc39f07ad0bee01981f7034a0722178c2f10da60bea83bc89b0fa141d61688352a0e71c9c08640a38d0a02a405186590106088c31f5071859e0c6a808c725202141be2cb85cf0c7d41b60d281c6a0d71c1c17a5067808e0e9420a83d49f073e0c1f183e11f093e0e7c383e91f0511b6833906907b60f64236839f089941a61fa83f70899419e23983dca0cb1d6c10d863ea0c71a2420a863ea0bb085c82e5061808a07ec03944ff83e20ca227cc4ff09f21b9a82fc123033941763458298a0b7011c1fd8072a0b30944160505781fa04e282ac5970eb21c743735053a09e0294333825ea0a3038c0ce46ad880a1d1c356860ca09f00c405144af895e01ca826c74f0fee1ff43d187a1113a212c29b85390d72184c3b3504b870a02bc0c2504986821b1c29d5047915a1fda822c79f115d40ae32a902aa04b164437a864f2049410e16882f8a08316542d9503f8e4e1b9a81ec7510cf6103c3ba86bf0a6940ee3a88389025e0d94107833ea07304d41a1503785ae1b9a81ac1c3206716541dd85baa05b1bcc329836d0ec1408e3ad82d706a51fe63a8902d0f46227481187f90f3e22bc3bc877b0d6a18443b05023867a1aec8115031915e40be45087f8a05b1d443fb88ab067a1b043bc502b812608f2814c2c50675409e16b822106a540960da85a4a0470cfc30a8760a0431004306501f8ea2210c42287a30f3e2274457875f0c221dd280ec621115e406e4508872a0331bac3288760a02f1d4c09a833ea02b22b445550138dfe1dba808c5970d1607742ec43dd874a0f72807c7210f15181e033806d0581181630280710c0d) (ReplayFast.packedGroup 6 0x1bc43af5205810e030a901c21b20e9480611291ff844e0af28fec081209d47ee0dc825ea3f3150c29c51f787a612028fad01f0a6a184c30b875f21261dd28f9d0150a6a185c3ba51f190ba16828f7c5db077e174a8f6c5110e5d47ae8498760a3d306a40e251e7873e0f528f2c15b09e1478e3b0911106794786343871d07f2101c2e951df8d0e1c742ec85d323bb07f430751db898613628ecc0f520e5475e3d088b52219475685d8534900b0ebc4028054a3a71bb42d051d18a9211328e7c8950e5e4736418888e9113222445751cb86460bca8d6c65d2359472604280baa38f1e7c44851c5891a118a434c6ed0bbe1cc241ac2090c19208e20784bd10c621a485d8823106a14f4234816f09e5470e2a584dca3831f743d351bf84420d4a8ded1b70a711ffe1c487ff23453c9e79384ed1e5546ee04280c2a373070c17951b7a1061d9a8dac6fb05e946ce08391b18f821e728d7c703208146b637e9040a35715241dd84c30a3e1c0c26c50e7894a105432f854921cd46a632f90e6a34f021405e51a5894a1054240519f8ca21d7a8c9c65f0e060eec820517da1061d8a8aac6eb229719442a090a121061d7a8a0d111067d447607080c0a213208442450a1897a150420685348fe707c43f9508f840e1822843c40f0a690abe3d387dd055d42061098342a0ff081c306505981be0302829c20d10a5120e3188482a0930e7c1ec503d8e9e450281cc755214121ce2058872a05319fc84348ad8082467a245c0190915228616d917c9137103482444e3a26a138a051c031014522660189052912b1c54884446d808e11b2449c559207922363aa9038910f164c8c948838eb64552440c755205121e62c9914a8503011414048778ea2420243ac755223921be339908e90c3010c83f485b80fe415a42cc0e520b10cfe3aa833e8b4316442d045c18b2617020dbc02d036d0ebe01783ae813300ac04c40958056025204bc02b012d026e015809a820f00ec083410580760412081c03b020502c601c80b0816700e405941d5807a07520e9c03d03a50ec601783b0878f00fc1e343c5807e0f123bcc7510ef1170e2c985c2902b228440a485591422162364c8ad0d9120c64568860905722b441847bb90f21eea407c8791055203643c880e9013223440447df911a1f7a403c88d1019068e40381a28fcb201c3f247c9900e1f2241ac85510691f3642a87cc8f8f21543e34853910621d2427c8831101210644a88929017225442d4805900a202a417c80510812046402882e90072014408480190a621ba3f7c85310051f7642987ee8023226c008479b91321e6a3ecc899109d1ebe44c88008f5b22643ee46c9910e1b22310c8770c41068e3ec81a280ab1ebc02a47a78f5a01523d2c7a700a91e763d2805480231e7400847ff8ffe201c45b877ca34715741c48135067a1b1c3a8833f0c3e1b0430c877d108b22bc45088450a7943763a890dc86771d5419d43438eaa0d0a19ec75506790d063aa83408ebf1d3c3af47678e9e1d9a3b2c74f0ec940663a790188efb1d443be45398ea614e229ec7530a7914d63a985348a6f1d4c29b453b8ea614ea2d1c5910b4516962c885a4a31f01048c7510b8082442a8a9c59722a546062539180a2cb19648b2511b842e446a839c04320e5404e3ab9012a18f16548635079808e41e285bc21b216d42b633d90aca0eb1d6c83a506d83ee41b2356c2090d59077e02281de87b3011c1ec43d7808e0f5a1eac04707a90f6e02383da87bb011c1ee478b8eb21e2a807c759201d071e01981c686b71d6c1ad40a78062029a052c031014906b62cd81ac875716641d540bf808202fa061c041018517662cb85d8821b010c08640c18082030205dc041017502f602080bc815300c405445b58b2a16d22dcc5950b71175e2cb85d68bab165c2ea45d38b2e174a0e2c0330389073601981cc839300cc0e441cb8066072a1dec03507790d4e3ad835286ab1d6c1aa43578eb60d5a1acc75b06b140b63a7902c8b6f16542db45bb8b2a16ea3b7c7570edd46460209190a30b1d3c8c245b38cae16ca8acc65b22b1431602290c48f371e6c00851a181b21fca8cfc0bb010e022431f519d984a2d6c1528b20a3370f642cc83a70dcd466631b8227044a1b9c8cbc4c9099600a28cac025003a107a8c9c6750b854646070846b231f022405e518d84420e4c14d518b8082011414c51618b2e07748b051898ac631128c3c64f036a08e28c2c7530ea231ca889c7190d06165c2fd911298c31c443898c60a2f70cd48bd448b8042107424551838986137a8a7c6f9229d4606341917f882a121a8bed135004603d40ef8320a2f70ccc03951799d62054469c51779c8a362c22e8e429d3f3a9c6ce845d1d3d45d67968ed702de374a8b9c019003604e23fbc74f0fed45c680a8856a2db1bc4109838722d945be29f916aa2db19f4455c74f115545ae01a9166a2d31bc432587618e9e1d823f1c8830fc5459e29584daa2cb00c401a84b108ad458e34184ab09111d8e3a78762a053084c81451618bf61c5c8a9515f848218fa8aec1cf054209da8adc38b11c5420625e85550a6d22ae3b09081115520864418820a1db15543ba47f7a1da1fda8acc03100660acc10b82608fc3216c44a87e0a2af1bec01982cf22ad1f9e45687e6a2af0cc417b41e383c633aa89cd13900a9)) (q (ReplayFast.packedGroup 6 0x217442085a30e6206bc8e54b05960a459c1b48b3ea2cf19143b28b5f8a8a2d42582c645160a0d743b287610a7e15142a38b5e960b1914582853f0a8a151c917876116bf1bac5b98b5f0776459c5bb522f8a8e15141b8836f16722d4c5a587050776197c9178b06960b19143b2875f245a0dc437486b5166a2c14322866f043641d41c190991166213c98185db0d3a0a845a993058386198412f5303a606070c5a95303a5de2d4a42ac85510f94c0623688b0a5ff179c2d192fd91221cc297dc5e70b41224642a8890a3e347c444b48858fca221297cc6d90e994bde38d833120e14bd637983630ec142968528774a51b0eec27052398cc248e2833c3d907aa419c94652f381f203dc37352e380fa036c82780a5258e02ec920c4150d224b8a22bc0dd0339113e30492410c1d112e22b8629089d10f6225843d0c7d452606b914909354bc616e822506b107562df81d4a5df19842da52ed8056034c3ce51318c5618f422940538e8e0cda025c053009e012c898851689131c142dd448389061222975c6870f1549ee036927aa5d30fec1ed517f8d1a45fa973c6cb0db21372972c6230c62114a971c667249d4b863a5860ca153191485452df87ce1ea296ec2cf21f94b6e392868b03ba1752222c6290c7a097a21cc6650e021dba18fc439088a18fa18bc31f0db60c5a96cc209080e1d2c30752d7899a135437352d581f61b9a969c6890e4a1752968c2cf0dcd4b3e2d681c890a316bc30742ff86160bfc37347bb8f762142966c07f01494b2e04581388f6f01dc059809722561eda964c2db00514b1e03e80db01794b1637186d706391dde3aa92c510a61fec4598776a58b1af436292c3a1324af6818833aa53b07fc0e450a9a1521d7a8e8d0cf251943f638d8318900700d487e400fa1f201543e28803020e003c1e2512787de035c8a3446d90821cc2051c683094e105405184870cb2120423686b304124a7489380db20b6048c95e91d0a583155490452bf8e0e0af426f52bd888e163a872d13f0b4111b634184a7082a028c243865921ca4aea051d0e50cb2129c34180a30d664aec2538683082a121432c80a308da0ed6182830122a5028e20a8659094e1a0c1da848508da129c20a8683076a121435790e5079e172c2e680a2a573032c0648f64893f01ec059449981ae03346e340a3894e10543418485008e0c0c3c48659253a028c1cd875b05fa18fc1a88227044a00a415e80fe8147129c20a8683090a011c32c929d0532088c10f863b00520b6c05184c70dcd028e2538659082a1a0c14c82170c7615d422987072572028a026c499009a127a1dac68308f60ed418092b18e4a17621dac04104121d1c181878921ca129c32c8415253a1a0c1da50e5882a196425386830b2e165487287470412182c1fd92bf0901439625386590d061acc2cb8415257a43949584d0587de3412400c8011059439636b8597082a11ec06f90e4a57b1054242848101be0a1c05d807d25794afe3a382090c1610042ba844c876b4afc3ad863b0dba1b7c1cd8575060202e422684010c1616bc1da81ad005204ec07f52bf8c7e021c14680bb01b64af62ba8452a577037c143914d11594ae6034806701ca0cdc3a386b2a56f465c28552b58e22432c8598878a5671b9428552b188da121a957c21304f1439614390e520921144956c07d017541261fa9048a1cb08140238415253a0f24039811f21c94aae42088b088db15d42b4846ca55309340e352a786ca2842952d2a506be0d8450152a596260dac50952a3850e037c15c4b2d8c96194c59652a18042413a94fc36f14054a7601a803108a14a5e38d9296a5370efc27952998ca61d9294bc75b05a21bec1ac86370dcd4a563ad82d7207d4a4e10d8356a5231b4c1ac527985ae49e2947c0dd01814a36344863ea51701fc09c5289810a04e2943c67d0ef94a160b78dcca5070b5c18d528183de43e293fc6eb0ec549f616b839506a949ee03382bea4f30e4c93bc22106b549d620684348a3343e428c52738e161de2938c12b06b1146641e8518a4df0774190526d81a6128c8968098a4d719443b2526981ea0432450c8a103be007c09c522b841a48aa8dac3312369499e45a88a70ef61de430886b50ebd49961099016a48f1c2c92352638e0e1b9a92dc84d0f42445445a925aa4c3101c30746f5836a1bd42d1525f8c3e0d0a92ec38b0ef1496e1c4877b0ef218643608342a4b30e2c92a525786c6220292ac67d0ef546d616791b4911b0e14109888ca4a7085c1315251842e0a6a927c2170c7d493634783970f15492e207867f08d14926867863ea3731c148dc52478ebe424c3bc522386d204cc9115245894a10548fbc68923ed490e3829040a4831c5c2ec504d86d241348d1523f8ca246da91ec6f32477407c8585239838616d291bc7230ba948d61688354a467436c3bc50538cfe414a918c5db0ba940d63819034a45f070c2dd522d86de1bcc3b1522b815e19fc13c50fba1f60642914c7a90f71489e31e8262a44b103c057867f08cd488e826833ca443176c2da521f80d60ef290ec4dd09b61c0c1de521b8986137290cd0830a71485e16882f49e2f0d2409d4e059e2e058c702521584b218fa909c1c3242319842dd520f86ea1dba906c6910c7d274e16886e6893b274c24e520b8f4222d43bc52098e161bac8fa52078c96) (ReplayFast.packedGroup 6 0x1ede22f816b0f6d506e22085b10779506601381c6a82f1a0c20a86590c7d5056328840d0a8210ba894c11d2251274e3ad89d2a8270b4c16a90cea823037c45643f787ee0f5a62fc29d15ca2b642a98aee853b0a74623855b18bd0a762b08557189d0a5614e86330529503e2c9866d218517de2fb92daa6cb19749b24701a0ea1c04a06c62b0edd4fde9fb844ca81706ec0d65409914a21742d25405a80a0612a03c0dd234d50163e688b4a8071b4c18d540186c20cf29ffc0e327fb01fc82753fb8c8a4bd29fcc6eb26794fde333904f08954fd683993990dcd4fce280810ca76f4ec422d93b6a7e3195c2da53ef8d96137a9f6c2db01fd4fae1ea93ab07b14b5607e92d48f8b01dc3e253e98c0a40ce32f90328f8b031c04b41078f8a041a9f3c31f01491ec63d88096a7cb0fe403953a580f64e929f1c72d0a391d061fb846f07a91cee3a0873b25e5099e23780bc84bb09743158266a7c30fec2e683d8a57f007400d801500464afa8e5c02303be0b6c8e545c98b92077c342860ca7bf16bc30553dd824e4ee289dd13b020d4f6e1fd83d8a7b31c0c0e453d7838a4d6c0e453d5888e02929e9c0e301494f46071904ea79f1b2c18582f48f77033422f853101661eec2b353cd81a610a404b53cb8856025a9e4c079012d15be38f856f27354ede4148827100e44ac9db83e307891f0e088815b0f8604129e3c077018e02ca9e2d2f302194f0e0939060a7830c3c18a86e6a77f0fe41ea53bd80fa036c05253bb860a0bf437349058406416a481c905120601ca9dcc209066d4ede0068096913301fc44c53b5807e4b7a9d9c013003201ca9d8c3e308b6126a9d7c3a107790bae17581c8a75b0e7c82483d527571a242ea413f81fa04fa9d4c081010618fa9d3c5af07794d560fb9354a74b117405953a3824249a29d0c9ef13e615644ff539f81b6413a9cec03101c601ca235c46b08e218fa9cdc68d0f1511f6375876088730de421c428b88ea11f431f427f84fe0a2c31f485188022142081c11101e6056c081539989f603e4086539783be007c05d5395841208042da53938986148437c84de901b203487c800307894e4668f81451a554e3e12f826501ca02929c6c0df057e0a1c14190fc9923032464852ad86624dda66ec6e10d9e0eb426f41e399ba078c671419181b64ab2081c10303214e2e019803104c94e2603c8094a53b16542cd929c99bb07bc0f48cdca6f7033c06b8c80a6f3037c14382be99cb3394654530f8032015c0524c518cca3144367930ea6d701f405f4ceba58e0a62672c14f18f132e665c8cef03ca33aa65cc1f303d23392628c5970b320de49b5937b024e1d243ca85790b124de49c18337040a07ec628851f07b1314665c86350c5a12042cb8cbb1966328c6508699195e116c2df8c50a70f32bc2768c98a70b01a40338336a70701bc03883369a174e0c65b4ccf9a16051c6675383828e326a8e0c0d5238130462f08c10a70304549b0536ba6d6162c9bd537f823a06729bdc76d26cd4dce082913ba276145a9b5d36b19494dc62ee8c1c94bb17842f38a5ca6d708ac9bd81f5193a045c9b5872d0f2a4dc43b6935704ae094464f8ca3196a00b42c48cb307e21a644b19372a6d71e543c9936aa6db4dc49b6537ba6f632ea9bec7b501611ec63d881928f8307e418e41038f9e1f04081537b8b2a165c3c987950c094de62ca85970412182c0378336a6ef16542cd81b0a6e3165c9b893758bc2288a9b9c0d5055d330601f803b19814dc62ca8597118329942ef8a5e917f22fc4608072917b22ec45e8072887f10fc9b7c3fd07794db62ca859714d7298453585dd14cd4dae2cb85950c0a307460a8c230bba32ea9b4c8af205e0cf29abccb702a231e28e0c7a926ad0aa68e082a88423049c039820503a3080413041b1840207220d1c21103a206c416381a2a6cf1b8436784dca6cb1bf43b753638cde1c2c84c52398e0a48e2878c3fb21e14d8683e8516a6bf1e9c3fa84fea6bb203441e535b8cc24102878c1fd21e14d6627e85050dcd4d5e3e98198a6ab06940e2535381ca413a9a8c2d70e4a0c6a9a7c1c905f6080c2ea534d85ba08941a9534b8b76080c82052fb8cce09927d3c6ed25f535de6bb8fa704663efa9a4c73d0e861b9a9a3c0dd239149c6938853ca68b12f429e40538412048c029534385a21d6c931534189be111c26e52638986498a99fc71b063548fe8508541247d4cf68f58774912b164c44a533b823a0432841d0830a754ce63af9083210d4c8638e9320a38f1d7c8e3872ea1a71a342b690d2a66f1c8481b53358b821cbc1df85110a0d4cce1df848d0901473e33885930bc2473a998c68d201d4cbe418889ca65b2294427869aa6570f4c3918506a1db1c4c87650778f5241da994c71b206d4c9e3308262a64b179c39753238cc6153c8095321872a4baa98fc6f9263b130c94a50638b2e418a98dc3ad0b4140de3ad9036a63322c4420872ea0671c0c81942f38e0e0bca448c8910b454c5e0ff82b8a62b1c1c94a531391221cba8e6c72f239a1702988c2d505f14c3e2a5876ea61b10041de530b8bee1d32984c3c3215a157c459882108c54c1e1ca837ea6071d6439092d0a45f083c19d51ff8bb6464a8e5c7250dcd43fe37292f123fe0d6281ac4a521fd2d7e3339034960b191458286f116be1d7a8b3c8b31162))) (q (q (ReplayFast.packedGroup 6 0x44127d2cd7504663e92a8dd0472a2514661f98518aa3312942c7551784360e02a60d4c10681545634485d2aa271874362833aaa23176c37d550f8bba517aa86c135025e296a37dc71b0df60cc43a6435786b60d5c1688380a5f31b4497c550b87e21ea2a84c691090d41062ed83ad2081541e38b85d2aa0b1b4c36d874caa07197ca19550182de381aa7fc67f10a553f602280470bb153ee31e8260a96319b4a58524d8e3e15ac92654f9825649e2896d12d093553de0d281de8f6319b42f0870d0b8501e603c80cf02861ec2a7ac5e10e1a1cc22dbc65f0b6d53ce095927785ae49daa3bc39528ed53c61c19212a9df0e0c807544984365122a76c7d90acd454e39291528a4f149c09454eb8a76187c19f54e98ce25382a73c72503ba0c728aed2db22ba4042a72c6910901538e037806d0c1d5386247869aa9bf3e9c42ac8550d35537629d861b1115536e0998aeea4631fa442782770d3a073c918545b85a6516aa6cc6870e3a1752a6bc68d295d53563aa8847109a222c88a861d0685208e1e188231129534e2b6939aa9a33e6c6eb817d1db5516e10c945aa99f18a431e8264a95f1054a5754cd806600c412e54cb8d1e0e6480754c9825e04d452c442388461a7a0a0c021028130f632386431879531e25294c5882a114a0a0c0250281530e96a8140a9831b1442954bfa70a417aa5ec0930caa08ea15cc06d00ce0ae2a5dcf671e3a05cc7644f6f9daa05f46e84dcb9b963b340be8f7687430e8420f4ef59ba63b5c0be8f969b533bd4781816b1b513bd60b381631be537b66f68f6f1d9605f46e44ded9bda3bd40b58da6a9733834725817d1b1552de10d82d106e60d62901c37324053bbe0ad8eeea96b103c29e50898ce24222a59c16b1b4952c62f0869ca95f129424354ad8d1a435293bc39506b63cf631990d4889310ec224863e872f0e5c93b4d719e7a35c40a18f6aa95749ec07452ff8c864bfaa54c40d0a75529e9d480a4a94b053c69454a38f6a1e72a50c21b28514e3e9c7807f04c9527e32185e71f4e215434e549d81ca02a2a4dc6230c621132a4cc6632069525e40b8434a81b50341ac548ba91639b2a4ac6730d39524e38b85d49e0337c47ba81631e01409e1c99026a173008485c549180aa204424d548f80d601bc0ce548d9d1e39040a88d2ca91738940a38e3aa91307ec0ef548781ce4ff2a42d06d052e0a7c0ff82c0a907048408640e981d20672937c72524dd31c613193bd24a131966388c530aa63192885c29722160a7aa40c2dd276e0d6aa3fc60d0b6951f69a5860d208151e6a368071080251e2a3dd0c703bd51e60e285b4a8ef408ca3ac633201d51ce324823aa8e319dc1e188230b8951be86390218b6a40842dd42c181be0b02a36c5bb26960712310c40d0c42214c88a88491135475687684bd0aaa4754457546b80fe029a9efc54d27bd457610483fb0c1d454e34086b322ba454a8fdc21923f551a642e884f0b4608c434e5461859e06e4a305467823e0432a32c1dd0e4a4b6c18c85db06461cc2a31c5db0d39518610f81d90359517e32586f10b4551760ed81aca43310342a09219240d516e0dc81ac895f12cc25754598c86179c42e884f1f4e109c34d54578aba151409890b0a8ab196c10d825ea8a74edc97854518412183a887c68b25b607742ed910ea89f086c811544d842e196c31f50398aba04d43bd87790c32185c35f9038a897404496d943f87f60f52a15d02d21264962a02c67d0aca02bca02877ca8530b5c1ac53b7803e008c09c51bd881a15048de52f5803e08649c74d6381260dac6b148a986da0834152902d230e1f9445451eba3d64262917d2f52222495a1afc2c506be48ba8e8c59723a1003e1f2800ea39f034c9db51cb8e2a473a893c119224d208e2ad8822a3331d6c8cc519b808e466a439c64710e51f0e1f794288f6f033c3db47bb81e61f0a03dc07b0f75431686291caa7f31c2c9fc53098cf64c22911c54524451ffe2ae87fe875f0fcc1d75129808644a29d2c0cd274917260fe85c8a75b0fd49d641a38b22068a0eac1e903a94b8610492e0a54f0d7c953529f86da4a7a434c70d10d1506e072943ea6bb080c9ae53a7840650aa9cfc3fd28351c061ba8700a59f080c96742eb84020baa428c20310a14df620093a69f4f190c7d352dd86624b7244ac67711294aa60ff92a8a573033495c449981b21262443c711110d21e63888878850307e41404859840a21623f5c0cb055a4df43f5480d81b620329b5c07d273d4bae06d936aa4271c7497547058e0a484a8f3c3f523cd41e61fa9078a0db00cc8364ded82c6059c6f65449872a408aa0ec2d52839494e1599252a44b156c9125447a22a22a43b154458e424b52a21c5590a715106822877ca20740440ee9102a2430814890543f83fe0934160543d840e183a3cec3ef01b21e72a1dc0e7015150e638185b8a7bf198c3b7535d88024f7a406c07d258e0f1634880ba820f139c083935d0a2d041e273845b0789003e01f84ed001e20340008106a86f01c403582bea86b00ec08a87a8a487071492181c6a8671bdc2da54318d060afaa17c6830d6650b63148486a85716bc0e4542988be126a9f1c65b0d650ebe08d93e2801300bc40487a900120ebaa13c0e527f9509606f91c8a847477c3025421811a022c31f541f811a107aa0ec2d30051) (ReplayFast.packedGroup 6 0x165c2ca860a915722ac84c86bb2579426684c86b51155588e3228760ac430d9c329820f0ffa229c2a281330ece587e35d83408c9b193437885410ecd58762ec85d5074a50fab0dc7030b2a1c843ac862b042e088c15e93030dce51b41db92c8ac33080c0e356179c22058c6c8531d8dfe4c72b0ac3b709c155c680a90e1097a1554ab890eca11b19dc84652218ed6488434e5613897a155438991f4a887103ca2156118e064b52b07c07f0051482e9058538ac1b0e242b2877cac171b1c35c86190c221fdc19d56098e0e00cc17b5607837a581683685d92baa1752b01c5e70bbe306a825c755209558065e1821316a9517e42e945eabff12f409a853cabfb15aca65487586ce21d4aa8d11122d1412e2ad904aa1031644aa8887b29c1412e09a840f2bc21fec424888d0d8e14f23e5c135081e412c3e590bb205e14f43639080abf71c3c1e186772399538633894e08cf319e42e050538b22414a929c65b24a555463aa9550abf3188c24055f7825e0d0299ac70d266957d61b48a2aabe718f422650a98bce19cc15290a8abe30efcaf7c5df10f147362ef91ccaa8b19f4aa254e18bce5382af6c23d01a208e2a2cc5890b163e3a8f9d0e123e543c6878831ca48b51648ea50538c9e414a5b7cb6716de49145c452ab8e1655349559324abd7496455e55e98e26293219fc385067d579e09d92cd0436098aaf2c0e52599499e3d09266abc7156456a55e1842653faa6ad4d50a79478e1b4812f23d61b048f14af78bba2bdaaefc66f0ef5577625e9338abb7177444a48238e2a208aaecc12b0a79575e2ab90a0abab0fec101860eaba7196487551c78e1a19142f091c6a65f19143d8932f0ebd574606e80baab9f19ec2ac8774a8831554a208876ab83103cae053018e164c04aa655cd8ce219cc5b455cb9816179c60255c98d1a1202ae3c66f0ac61c4c3ba55c587f20f629a5c7190e9912be38183bb08964d2c25755c38962112aae0c67b23a956fe389889eab7b1c6c3a655bb8a8a421aadcc553229556de2aa914aab6b1c2c3ba55b383560c72ad8c48f0ab63d52ad7c35d264504f6261813cab5b4aac87655ab84a2509aad4c2ef04964d52a18c0df282250c406051f187fe00d402080df224121a643485df23e1569e1bb9592ab4b196425886b2ab47205c93a55a1814e51ac113835887cb1a949d4410787ca041aacfc4430b1d56762ab914aa41b088490654478f42511a843c4bd0aa6421a93ac54324e9566e1dd84daab3322546105597881a214a008c4bf002140c61c49030a1d71d6c8755481844a52023e1c0cd0f8501ee0bb807aaa5f15a4ab4545d8cae54ba2e2c7110b89114632c8450a49f1d5c9274c3d8c8a30f2970c2d928b91bd632786f485d7101c97041a983520baa82dd05b00e6010424151678dda459aacac0690c1d564e3329012a2f345e4725552b8e3a54aa30ec847109a222c88a861d068156260379588ab231e44512558f8f1a1e44612558d8f222ff2ac5c65d2a51562603384b8aa3315a4a8c55879832179c61350898c8e4222ac2c21705660a6289fd13f0ebd560e15993e2aaef0e7c1de525fa05e42ec92f535b8e064d6a299c5332aed56063418484aaff19bc34d552f8d0254ba98dc6b3089a176c98d51ed8e06464c1dd85db23da1362924c68324914dce08a9372a0831a6c8208430aafb1c1c26e540182665002abdc4dd09c214a41de55798bb64f8a92fd25f0a7955de3aa820f0c92214aabac495092e4d82ab9cfa7264a0eb428884d8a64b1bb499250398d224942818d1a3206240e262ec56318b922de88a88b70ffa1e8425e85550efa55c630b853c8e47142c3919078aadf130c28f85090a161b2c391956da0f2137aab5c5e1112955a626195678a3e4caaab2c1332953150ca5454dd82665372ab1c55f17f1558633d85590ef9557e10b8298aabb0d94506423f847e093c31f45d78d02175a922c569248948ae152922aa64f086c993555b815e15946fc555986d6555e10682a52979492e057924aaaab1a0439185f50ba5537e2f394dea3df19143af4197806a00c422a419588161a6c8f78462809306540248196aaa71e6c3ce55518426430a982c21726094c4e2f393131f4d475e2aa91d710ed553e2f085c0aa9b1c2c44f554b90ee552682290ecaa8f19bc87654c186ca083c32494c08fc3190c15286f50fc2461aa8ac7252a294f4e03f93d2aa8b0e2c84c51e58ac64792961c3870cfa084c9615369825e0e249b4909885c7168c1718730aa8702ac14f5541a08e215a861c67f0816430aa7fc40f29fd54fe3198262aa7b196c13041d983b20c62a9dc65327f154e633d85650ee954de32d82628b8b19d42e25535875a527a8a0d1410ec54d7e0f8935e91030d8c440547f8c86214aa3cc1c528f251faa96c385245d49961c29264a5930b64964551f8e3e1b9a7b1c2ed0dcd3b9601982f89bc73d8c77281631bc5511e453919e894f129ca8f952c9103511c44050eb8d0a43aa04cc077018e0262a26c685289954ce3ac868f21d5545ea8b835aaa630d3431f552f8bea1acaa96c659094e53127becdf71e0e058c7be4451894e105422851b186ee513a082d1b10209530ea1094c2aa571a1c2e9524f8cca31449275529806a00cc2dd55278e3e141aa92c0dd1159548e0d28260aa43042c26580feaa3f4dac242551d823e)) (q (ReplayFast.packedGroup 6 0x18942688c2f0c6a0ebc8478452887f0f8c87c43af995a000c2cd85952552327407283fd05ea0ffc37080351966035c1d78043024213dc8908073195e32940f0803f07c60f1e08b9076875f326496286e1022232b400183fd1966134407282f5185e10841ff803523e24484643804702c632bc1f1914885eb32b400184d10dc24d5c0f195ab196e054c65441e3995a000c2688d0b0dc1000e65693672cae000c0f082f5195a4d9c31686370b2a18942cb859b197607bc1d7844703c60c040ef8c9f26ee071c95482ef18e1078e2ca859b19724aa40f143af800632ec0f48ca10dc2000c65d81ef05ea07840f983c7075e3394b298c9e878f18dc2ca86250b36337cb349376875f165c2cd81df193e16542cd81c72ca64ab4929936c80fb037cb3b4003800632d202ac7a522561b3a001c2f5195a4d9c21f8cff075e0f1c37081190b2a16640018421077a01bc02a807d09361ea49b087d309ca31e49c392692cd6326c0c9815f060632aa03ed367195a10fc67f82f5075e000c21080550dae0f1c65d86e1064618b431a967b277a121408c8595195e326c643845d274a1ee43df883b0f52204428b851d005a265c25084eb0e564bfa02accad087e1b8464893bd26f5000e6569367087e1b8403e9367195a10fc67f82f519760ebc00183c70dc20464417849b100e1e9402a912b10221b3c657843f08b232cc64d84a308ba1a646438ca301be469a403c3c70dc2046424d80551022201a417ccad087e111c6598caf08ba4ef46434807995a10fc6408c7f276215d464246cf82864f2224dc02b18f10f1e67383071981000e37081190b2a1b3c36b849b105220ec28e8caf100e4ed400183c70bbe15244c146d7995a10fc65946cf995a10fc370807d818a32449bd807d27a90ebe65689d726cd0bd665d8ca5195a4d9c21f82f519c2537c3708cf119fe20bc9b38cad087e1b841d780d7192215249de8c8085eb1b5c367874d0c5a16543128597193a32d417a872d0d66272a417ccad26ce3384a6f86d70d9e1d3401c882f0e5a25aa417cc832cba324a1d7c055105e0ebc65a4ce199c607cc0fa81ef19da0bd46704ce399ea07c40f68cef05ea338aa6fccbb194a1b846788cad26ce10fc67f8cb50dc2033c0158cad0b2a166439694df0f5600fc65749d78b2a1664a6f49cb93ae54344e5512587de126c8928516a74b05749d24ce7807e00f467348698dda21a2b3fc42b0f8933c608c811719e1324606b8c90a293321c6578cb308ba452264ec02d193d1b8664e85870dc21b3c2c584dcacbb111c9de56578b2a1664200965ca9bf0fd4b2e51a18c86537a3f5c0770fd5423e2cb9656986303ac0ce46b18b2a165c358908e985f1b842ca85990d9e46841de4443888630c42a28c2e8887150c2a38c4c87fb16542cc83fd088541460929050a27f1bc4325913eacfb0474934567b8b2a166403f8447243e4f52b07c04301ea583ab3cc7450c091fc613987ea89ff1fc427f560f8b361664018960eacef0a1c8e4567581c6417a3a5c0dd20bd1016104874b08094a7606b819285eb1b8c367965305ea4a72b39c251057559c612b936aacdf30140da8b18aa1b177c2ee8c22a14f1a7485396229107220c1bf54db80da0672684d50d29b627fa682d655184d33fe68283f307e233fa682cd051a1110fe2ca8599087d502632586f12812481aafacbcb2bea30b21afc6f52a820d7ab36d3b3209d59ae0a18c9aacd3071c1778262accf07f40ef56658262303ab31c6f51016228c816566185320e6aa3fc40f28fd110e22183bcacbf1b8436784e089ef165c2cc84f707b159762a483bca58b1b5c37185970b360c6c14092c4acb71c542e15659805a07b483b513fa27e1682b2bc4a520f159565ae82a51645594e2ca859b049607fc0e351a187fe1372891c1f1234142662ca91228fc308343f04405880a4262b28c4c30a3e470e37f91c2ac9f1a148c6564d881a103c5eb512389861c0c94a44038806448ab13d627115d11b6b1185e708da228a9a1c72726854ad62ee92b4ac972d441528b18aa2f545c1aa564984c250b6311942cac8f0db41b888bea1af130c86b503fa59240fa960c4bd2581591632886eb0bc24cb48cf5643a00e381c22e9000ac83129424151c78dd6471a880c683008e010420a9100ab6b19ecada563f8d0e1c74a7e55078d160774b0e924e8bf717eca83563d86de588a482c03312094bd633081bb25e958ee252844aac73199c81a5637882214f2a02c38b280958d605280a90cb64ea29f2c04727c9065e31e862b032d58ce332876ea8030b14a005543839e550a881c2d703ba49e49379103063258c608f9268a3f310348fc562f8fd209eab03c1b92c0d58861b3820f070e582e33e88aa916f1c4c45b4773ac421e842a2836502661034b1795650a721dccb05562f841e0d943a995650caa1b0c31052918cca0ddc10d92910edd58b62a0919eac570e2409787f8ac531e7c91647f986d21fe2884c40f210e44242345627a176510a92fc6f322951df60ae8df88687155425e88b724be0d0c45786190ef952d625e94b4aa131054a844887a19642cc44356258e26158c3be55f786d21fec45295f70d761d82846c7152119546e388877ca8ff156c29c52bd8b2251fa425c7550ec2229444e951b2bc11fde2c8864b109645a21a0c7f706810cfe109833ea133) (ReplayFast.packedGroup 6 0x235437c85b30c8a18948ab88f306ba409c8978217271619844ae48f3a2de1d921e3c8d5002a00d49c9864b078e1896031806100be01941198625114a22744279015221a23cc48b866f2b7e577c4888383042e443a48bc01522c22582479c625122e268c8ac95bf13a9235600a80352726455c031806100be01941198625006223cc48c910d134624e438990ad2b7e1bcc3ba899913aa11444c3914b11a9246600a9157115e1e7c816892c91e7194c00a915700c6018402f8065046618948b085f725b6176c47988b3115e1e7c816893b126e19bc378946922d123ce4799663127656fc49848f3939256fc4d048d5802a18943378675137645844db48b9802a18d62a5916a8b67005401980350c6a16cc2dd866112310f1e00a8625006a4e4c8b5853f0a92152c90389bf1356263420691d50cde1e5c4ec42118ee2018402f806300ca08441e3856313390a9e153935e90570dbc45c47d78cde191499e46358fae245200ac97d10560054479870312d6273c0da8707045618d4018803311aa1dce1c08d62802b005431a897d12aa189446287731285005641587070da625f4115896b0702088400a801302720d62415c625105618d44bf898112aa1504960894e930325ac4b7497f806a130c28f84de92fb18944b5890d22b21dc43cc496b806a152c26d851100c6019417a87950c1e5944415897d12ba189438586ed12d626942aa92db13aa177c98c910c92d71894030805f00c601944b5497d8c4a018402f806300ca26cc4dd896b84664aaa497c555247d20ae31a8625006a20ac29f854b137a2774468892f1352130c28f84df0dd258b444e90e128ae23fa497c713097a15543e291f50cde1bc46118811139920ae31a862507fe26a449789cd05ea204441589dc925f0ffc4d486350c4a24bc4ee8795184626f4337840d23aa150c468492f8c6a0ffc4d486250de256dc4de482b984619bc4de87c5881a15048ea4635806200d431a882b131518d63128033006a018c0328635111e261417a94390e0620444c685db0c1a1f144c486eb0cde243c29f8981258242fc4bf952f12f9243e385803509b60ffc288897f0e5e56b44c0488f806200d44154635806200d431a882b8a92136c364c5890895100e3b884028c6b1bb42c886250e1624fc288851f0d92223c44e93250e66262419191590f2a243c4c6864f0ebe40b429f8635125d1b264bf86250ea240544158981080a12f487a8779221a1b240808383130e0b0c937493f8dda00d426d853f0a9626044c692c10c961d7c4bf90bf114a130c4be886709be54bc2b486cb130e57c42834927807646ca479c7070dfe24fa477d27905ae437c0ee872509c518963128976905f018402f8033006a018c03285db0bce50e44e8482d8a924592408c033006a1c0c32b85ba900f164489947df836a358a3eec2351f411f5e8ac89c88f8b190432586452a5227223dfc6450ec91e9609a872b8dd61b8632891bc8daf05dc0b78ed88d6337540b98da28c4b18942ba94ca8c4b1894a654635806a1c1cb04862d8dca1382312c0350af2136a2dfc6cb0db213822cdcf23250a3b3a2cccd2b1c7e050c714450f822e39da27bc37f075d13ae167960889a3192c329891489671bb48e6449b934215544d9440592fe15544c04403880626742af89948807100c2aa85531335100e4d7855913210ffe01a83fd8a3e136a1e3c2110aba155c4d742f58dfa562a119c23300e60bd44aa43af8e0e0b3c77242f5846601cc17a855d11c50bd62a894cb12ed08ce2a894cb0086011c11989c71206155c28789b085570aac478855f11d50aae2b18565132508ce02380430aa2143c11985630aba267a119c8f10aaa23d2108c90311e6155447741e387ea55da0eacb5d033f0e2459f40ed8eae1d6c1be409b848647f2027c4e901e605cc9b9404999ba000a01bc003075a597a001ccad0006165c01b851f209100de3708cad000618942688c2f0c6a32bc04d84530092078cb078c99022201fc21080371946035465983e301da128c40887d7105a1f740cc8163190e036c05d936b04d208ac1554049995a000c2688c2f08421b8401b8ca301aa32bc04d8cb307c603b425188110fae20b43ee86250c6a114c024819b009e04441568c9904d2583c64d815d0322321a076c0370006328c2ca85970d2a1a64b3c8cba81371b8401b8cad0006328c06a84d1185e10842ca859b07fa4d5c63c80ed19761014652811703361f44895809b045608ccb0c8c9e81db32b400184d1185e067c65284b301d9067e1f38037195a000c65181f307fa31e401586e109a24d5c01f80d5078d03b601b8cad0006328c1fe8c790dc213449ab83ff006a18dc3128597024e418465085bf01da321c02084030422080464f8233140903b6656800307fe049c01a9061194216fc63c86e109a24d5c01b8ca3185e108431686370b2e02ac3e2827105321ecc49387df00e60754100819f193d00de656800309a230bc1ff80350c6a18941d7845301da1ac465d849b195e00dc0fa81e9194a4f0c65040378dc232b40018037194a045c1d78c79019e00ac1ff862509a230bc31a84530d6232ec17a803f07ce41da01bc6e1075e32b40018c79019e00ac1ff862509a230bc31a84530d6232ec07682f5084200d48f89121190e010c01b80470f8a326465787b302224b7a24dccad0006)))) (q (q (q (ReplayFast.packedGroup 6 0x2adc32e86fd235a41041d6842f0a7e4d94137837714f6024c4f5426f95762abc323848f0ce22b0485688b3109e1a6c2ed840b26122ae496d826e85032acc3c6878f157e2af437595b9156909be5438a9f04261d5455d8aaf0c8e123c205867115820e6c2af90ad070e22cc4298cf90af633ea0cac671109e2084247819484db102c338846284730214245422383ca0fbc0d3c11b01b24d820cbc649041a0a9411c40bf805a4a0205cc7072621023e11180b9011d01961c9868504420a5a030c66504ba098c0d381c880bf0f549f583d90b8e121a01ac31b05020c72019c013008644f2018c02f08520fa440240158c4618cc1324013802613ac0cb89770eb2017c4b48013075e00cc2ce870700ca0ba401886c10e1a1c3c00a895f129e0e0c3c8859723be1a1c27c900e80630c8c02f8013075e0d744b4862100661bc4364846d12c1005600983af06ba00c44a180151242084c31080332aa20cea019c0311286004c01a80330e0a2572019c013006600d4030848912b9018648680610026455c3108367122e1884009870712ba25a432b86eb12c21d8433982a509ee2292031c56d07a901863108013006600d4320848909a100c60cb897712aa1884009915712d21bac00a89210e0e00cc8218373121a083432988c500c20d743a78031006a15143b388a50fc652f44a3862512ba164485494ff08a22582030c0130e0e00cc8218373002a248448682a50f22258202fd15700270bd44b78013128e017c4868015124224b403085db0806223c454895c80c31b244b08917002624b417a867312de251c379864500be24341b682a5214d017e00a805f00c61b2415f82f504da1dca00bcdeb1f8209d47d74013905a253448b888f0c42123c323805f00ca1b244168421097224b401a874f0de6004c3af8017085a3a5200bc0311a65004e24786470cfe102c02f80650d9220b421084b900c2004c00a80bf002e018c452889d1042213c34f869b0bb609bc2328c8f077e430ca95826b03be377a137c48f0c8e09bc65890c280c3065c36489db105a266c49688bf114a228c410884105ea065c4f086f3002a24a4030805f00c601941ff8549131e270c247922512050ffe0cb803522d60ffc26d89df135e1444417870f0e5d22fe0cb86c913b60bd44f0892d0de658f446b482d832e20b44bb48bd872a0df245dc6452a59223e3648960905b1b244b08621105a24b400a89210c8a0e0c9178395128520b639094d2905705a40bd8ec890231c84869477386fa5332364c1970f2225da31ac4bd0a7517f639083950bf9188617a896e8b73190c84045b785ae0c82212c20d036a0dac81544058e0e4c0a1bcc7530c410bd60cb878d12ed065e0cb86350809065e4b4870b0b6e22cc427801500be018c0cb82bf080a0bd448b867d006625844ae86430bce1a74152890d06f2533485b892d12860d7421245b791c6245a27bc84f006600d4a9485b90c82518a269c42b1f85126e3839042832f065c3ca896e884b0b149614405832e25ba1bcc01500be018c1bc82bf2999100e01980350b6d09b600a805f006200cc031866704360afc130423d870e2462108c35d04b9065e018803504da136c364803504da136c2888211032e25fc201916b047a19bc019898b0dd6243c95585db28722612136c2110a92251a0cbc2110df21c0c0cb854909a6262c49f8984832f1c0c37c87070dd2084411e8031006600d426d83ff0a2209b4b11835d080610144c5893d032e40b497d891a880b1c0c955888f1309100e0188035080a58ec201426d847a228c44e8841202a09b4385932509365532136c23d0cde26a487689bc842308f410884250dd247bcb168547119508464aa8211084a1c0c20684f7113a4054452884f047a19143378751002a018402f806300ca22f446788d1257a179c9b1826d0d3913de11e889d21c2515c33787c52182109438186d10d9608444528867129e147c474952f0ad2141c1df88ff11ee57bc47d4425847a19bc4bf8930842300d49c9914f22d612ec29f8955113a438420682110a6908f64b0881109ee23544168015047a24744838925036a0054483891d0eba00c40198773117508f646a84f7127220b411e8915121220ac8b4889d202a1094488892f1225109601a9393123623643859544847b13dc01a823d11e640b444e9015084a1c2c38989cd27262682212d54511ed08f6030805f00c60194b23820d0cfa20b43a8806100be018c03291690fee229442e823d0126109481288be847b45a445287e3105a083433e87510fee1034328823d036a24ca27bc8d5102224dc3ae84f6926f1c1c019904306ba20b43a8801512ba2434490820d0cfa1fdc206895491ab00cc46a8707126e0dcc821493791aa24dc4a180350e0a20b4328801512ba45b4490493786ba0eba46ac82d0ca224dc48b88d5245e24b246ac65b11aa0d749c5821b1285235649c89170cfa24dc41686510ec247ac44e870b0e2623543cb89a891ab405446a896892731bc437988f2926f00548ad89209263253c3e289548bf71a042fd49198426582a48bc015124122ae1b388aa905b2584416894691e7204449b48d591aa1c44471d54511c5235647192590aba15944db9113132922e61c3925688a311444a64625806600d432f85ba8b6719bc34e43c78de248fa00ac8b912de0f1c01a80152726) (ReplayFast.packedGroup 6 0x39040a78d2c93431a2c110839303ba49e4477910b010a0a7a4cec20304120bda4cdc2c5100d266610c940a932f1c9c392904892470814100825c923f1c0c26e424781ce091c9d493e68847191c427842310a521ce1ac92f10dc60b7c4bf44938b260f0c439422d8bce190c37685911246247c4cb86710f1a2d743a8870b16a2103cae7855911664aac980885d109e214c08d85a10b4655fc2d983eb03d608b424982a8932f265c3c68b5c932f2d342f386ed0e1619bc5a886ff0a96265c5a58909075a23148d08fa7293e036442b885d202a225c8768731023644924cbc66f0e16190c491891f132e2d3c261851f2a5e13645aa83ad10d223148d0949f023607c4aba4997881a19bc8769245116526465f082a51695262e3888ab8925b1ad435f85451259259e330943292830e1c943486d881a150c29a484b8d8e0cf21e9c6752a3509ee1e9827b0f1a307a1e9c27b07a61e3c60e43d387a6156c13d85512996212c86a868d17dd212e3758bc316aa58041c283cb14450f4e55c827b8aa2532c343921321aa0e0c425894104f6155c5438a9f0f1e084c55e86eb13d60f2e099854510d909ee909963f07a62accb1f921307a60e0c34390d50b2e532c5a78bbd2b1a19149178b9b080a131c909963f07a61a1c86a8bbd026a1e3c5ff86eb0b2e532c5a783832b1a19149178b9b080a12ec4ad8bd9059e19cc3c8827b29b24ac42ed83cb21ce2feca2888ce92b71034b168541210509ee1e98383039e076c0eb8311060209ec2c484a9095a1634094807284f7250c1098487015609ec3f495f714390f4e86483d32ace132c0ed83110a12250c2c491f69283212c2a8892b0aae1e34ab48c009097212c495855b0f1a2fd2495c78d157d212e2a8921307061a1c86a94cb125625045588a870f1e1e4455e8abb0dd61914425836913d525062a8868721aa484c49583830b2e532c3ac85570ab62fa45a6879117e21914917848b173124ae5dd855b153d242e0fb94f690330a94a4a47c98ea6565a1d5c2bd075510d620691d482b3259c4a9802b118615144c8895b121624ac4a2843510321f240ac813111c124ae461899112b615144c544358ca210d2485c8c306ba0dbc1b483711256250448581c316be086c330938f296d26462a28990801700b4017864b0015262e2a4898a932b4444b11496792da1e4c4b34993912a42cc856492f8de624ba4c8c02d005e502221ac02b005e10342a08434931f0da419f498d8a9610e24c5c02f07763a5a4c4c66104360dcca5b81c316be4e3a005c6f10b4900060058001019a48a40594987822a386a009c0132c35261600993e49307004c81f44af802612ba4c0c01320b525fe009924892fb004c9644977802644a24b7c013282525ae009941c92d3004c8904961802648024afc01321fd257600991d092ab004c95b494f8026465a4a6c01323310ea600983a8928f004c8bd49438026433a20bc013082d0af600982bc927f004c8304029802600a2039c01300e524f63ad813a923719f448d44d3927a134c7e484291f89134e21684d2927b35b46b584271ad124ee2a08a1e9273151c2a18c0c926f0d241be49338eb2547a498c0130dbe0b7c16e821b249124b68be853692531a3c34381de887f00fc21f45c18ca61702492c5532211248639295068fef1d3c3fb43438e260d0a3e5c3850f95247637695fa92371c4ca2049198ea65782253c683094d09b6247826c922f1d6c906419f8716067a48ac6312c39244e379963c922319ecb0648238cee208a487c6eb265d099e0708266811f107404748ef872623ba486c4bf2c6d24262a69498920f19bcae648ff85b6548247dc707242d23de38389d285f31c1c17c462189861882479c03b1c3923a638392ce91c7196498d48d98e0e459a46bc75529812356321946891a31c4c8f244a7882a129a467c7072079232e1c5955a918b1bb498948818de6220245fc6ed25fd003e08a800e911f07c48e04031885200243d98097000a0034018443f81ae10fa244c48906e20dbc588486d86d24502432c3990d1e4942417c0130776131c15e8417013e115231bc2d70eb60c8418c84e301f20bfc31b835a81f30c8418c80f928cd20b61ba9026901b198c83147bba04a304a19fc12f067d1dce0ae8db28ecf55348b88fa68d9f130c29084028d9305a40bd8ed28d831b2c368850c8cff151c8cf462586ea4d92310c0470086148438c850c8be310041dd860a8b8f12948d28483101a4b922e0c20f06ce587c3b0447f88fe11dc31f44f984b20914145405f8026011c1ea90cf00bd13de1bf838106960bde38382f689d7047c9cc82fe89170b3c24544d18a62052c2158a30897313bc3dd448b8e4e498a02ac02b00a9122694f8a1088db130c38c915088cb01ac034860c88a31c3c33883c30bc217044328462885f1c2c3888c6e88071be426e43ff819e1b3a1d7c3e907e23fba1b6c02b1a410cee198870705ae46d417b837320d90bd62af92aa850312f42a98545267109be5598abb0ce22abc205848f0c8e0a0456087510abe4c248568ab9116622bc40b8821109e42ec136846721121a6c1f380cb03e609bc3948717032a188c3458a8720520a9495e8853156e17c436186f710da410455a912b210e150c9c4853c84df2aec5578647091e19c456090ad1166213c34d85db102e102c55e879929c2)) (q (ReplayFast.packedGroup 6 0x35a2067c0d5019d329606780d901a2356a3d4cd1107e2342c3d44005807600e40028ca49d73112c478480990123912691c02d0056348a750c1651d21371654382a514f536564c88b149ac7358c0ad81611e35358e76381671eb933d60b98ed28daf1b5c67a8dc518eb1a646d14af789060fe46dc4af1810a121a2f4cdd70bd23b6a2f7caf715e6178457845e982f63e021d7c3e3075d178e2f485ef0bc631d2640cd6303da07d47d5459b9902166a57bc5e715ed18b6369862c9afb35f46558d949d37526c8074e978c5657ca74ac111022e3bc273fc5e726e137166568dc49cc7532c0c84e5182e23c8270cc05b2c7e23ac2b391929b47368c0ad81611e25383e9aa935b05f5382e03484650c1e1c7434385d90e0632d26f5ccb52422508a6d7cf4f0d323d32364cdaf0d923c126dcc68d0fab121c241841b07b110fe6568d9e8327035c0c987d30faa1ea421f83ae9b473d540b38ec09afb00bc06b8e0a91f300ec6dc48f18d2a09ba475c8fd11e22404475891d11f1126606a849898ff19142f38cec8b37166c63f8db702f63ada6bcc05b12f9134e26984988fb31f6471d4d6b9d7205847754d5582b605940b38f489a970eb4001825704b609242da93af0c7d35063ac8783068a1b9a3eccdeb1c8917ae3bf92d689a703643ec43b1840e159a04bcd7d0d3235e202ac00d007600146a08ee91dda0ec4773400d9c1e368a004c11709a601540178009100a1f4c3d9800d0bd6025c6b545eb822e00c46a585eb1aa901566b480551e69383e1f483f11f8d382e1f490769bd71a647264de99cc61a6473e4de5874a0f526efc399062d373e0f1839f20cd36e601f803d1dbd358e7d181ef1fa9346e0b3816502c634543c48d1a9aab045c94e4d17808a07e40394d0b9a1639f40f78e509a1707b40fa8e5890132024724836d1b1638346908e3d1ac63932404c0cd01ae362a2f5cd5502b63502227c40103c6113a1d8c429279a00c43d985eb10120ec266fcd1719bd143e2d7850e99eb33d43c48d0a91af010446b4dad818a031c02080729b473f341f68fc2994734446948d2f1a3a34ec68781f5005e0fb401d8ca29a2f345c0ae815b1b0d345e706816f1b15320663f8c8102d205946d040cf9a2e033c06b8d6a9a2f35540698f64818f345c68980c69acb35946e74d1381a6033468940c79ab6031c6e74d17819e035c0648d169b270af427080ff185d35de7228d8b1c92392c03d8e209adf1b5c66f4d658d923dea6b1d67f07e200ec08981f5227135160b181671bd11ede21587b69a23045c0888e0e9a171b5c4eb4cff9c4a39b47348d8d00f639ba67dc759021a32ec390907a89334ae424c8de4994b34446d793cb1b6532866528ca11b0d33e66e38ec902fa3d9a495c92b155e2af455a901921565052137c26f156133d663f89d699e32af42f38ab6912b2f0c5dd8895177933be5fa8c1f10463032676d1690de24392673c707133a41543064ce5854a2d62671ce451c2e058c6cb4ce18db258fcb0382bc8db71b6c20094fd12d60e7c1db91dd0bb119a62d3866899bf362471081631c1533760dc82bc8fb3032c6e745678c1a58fc0394531808e0fd403944b99c2e38bc7528ea70222056c29884b903263a6c3e78cb50fb211642b34cc19c3e3acc6588eb51c6e04440ad8cb50a62064c22c94ed0f9d32ee3ac810d0f064bca65cc0391b5932de0d682bc996b479c1ea8cb3874e1382658ceb51c6e387c25c8ea0995f2c6c1528b52995b05ac0b18f1a995705ac0b18e1c9953044408c8e18994b058c0b48e129947058c87d473b8e760432650c1651b25327e0178804993b1b7c36a831a99371b7436a8c99823a04942854c9399263ee40f58fa2992707b40f88f9e83d3324c0f481f303ca3ec20f4cc931f5a07a47dd4c9383ce07d40f88fae9923045cb2c4c8f83ea542a349c4830d25321e2cc814f27210d7e2f3835e990b4a945084c8382923482640cebf1e46058c6df4c7f98fe05d40af81711b4531fe2cd815d02b636aa36bc6b10dae056c0b08db498f3284c4f58135143d1ac663c86d70d6131e66db8eb702fa3cba638cd4508ba3442617c3b30051165e38385970e4a4b425f7c417213d2d9625e85570a6d28162ca86610c7d24ee49d8a189157083c45547f7881e19c43fb49e18e0e3d8a4efc68b249d277632996208b5f046408d8e3c888f2acc56085551569022e042808b05350ffe2d7941926f901e622392cc80a3033c03c83ff00a244b24edd2f326752766383920e9353130c37f851f13511b5e0ae86d693af36e478e81631d710d0e099834293ab04048ba815b02c637024e9cd09155927460a38eb0939f102c82949cd828639024e5c3ef0a39235e06f8072909b213469980d11cd1213606980d91a4d1a5e69c8e3502963ac2219c849109a205c3f19115086652f434b88d6939301140fe8072911f045c44749c38ce619c43368b648fbb053c72544ad86a60b7c09c4237895a12a403942319aee1f7411882371add1f763ee8d64937f4e842ae85651475268e4d18e7e8b3f08dc2cf8b1a827b1c6409e437986ca0de24dec11b1d590de6107865506f126ee14691910c7d26de38382d106ea50324d9c5452c2526be16981c693571c1c1c044f3897a13ca4d4c6e709b20eb400149a5859e0cc417b42f38dda202c42085a30e6206bc19182f29347) (ReplayFast.packedGroup 6 0x23c2174c07f0c661e1c256813a83270054294852d006e04fc3ac869501ca506c12182551a2e0ec4966838f03264e8c224862d0b7e0be40d691050069032606b80c91c01064e07292cd00fe16243ac86310efe1a3c9fb908b25ae0ecc6bc40158a5200dc09f8695002a339c0c9871d28920ba20c9c589027e00542488ce72746162c12e86950e8a0fe40c990950275064e2488895049e1cdc0c944918c52489a0c9c25d0a5214b49db81932172021402082bd2af61c1c0e48069234d07867cd8d611f223e642488f8a8327097407787d91d5223ac12785e31a16078410081f7006223e46be81929a1745cc0394ce78c4654fa00ac5290a5a00dc09f87590d2a005438e963f0d0e107c381866125aa508465684af25e932b615e8de8883f477c85c83d4802b04fc29480370eb21a5483f801524721c0c330947d232616d497a81ff083e08fca1083a094d74dd44fd4a5d9012093e1278e3f1a420554724441f8a5a44143c3892927460c5a127c24f029e054c69b424f9d0a054469540158b1200dc00a824f0896133420281ff276e0722127c01503fe093c01b8759083e08fc3ac9421232a04e220fc78702764edc90181c8802b14a434a907f0b161624296813f002a533c44a93a3083e1cdc475862d0b7e0be43c5910500fa202421f8eb891d742e41de441f9822393420f8fe9029e361209fc579027d1cde34a87368fef1f6475987cf828e38da018cd1100611ebe3fb8e4c8e6f2974535464d90a20f822f5c21d12f90fe61fc83da85d31d640a083d523be1c0c33094c2848b091490a400d819e00347b242418d6217bc03d4199824232ea03dcf311f223e646eb807b1f3504fe3c685290d2a00dc120825b04ae066439b870705d204fc6f584cd19cd04fe17483730e0e092412d8251006e14a43ac838f027e17ac326413fa47214a4383858b0b1214b428884e1258e131c09f810d0fb21b5c47588f1013e02846c9893f28b504fe03f813e8e6f16243ac837d270a1c8486a927705ae18c49668345a5ae11320ccc24104ae38640cc824104ae092412d80370a521d6434a837d0e6e1c7434392130c7e0d1448a92d703fa37ac381860e8e6f1a54302870328de17f20ccc24104ae3864294824104b609241c780370eb20df40cc84cd09aa19343bf90368c9b09242248d4a871f1d64a6c952b1bca41ba0ccc24106fa4d6c12d825124ee16fc963862d06fa0ce401b858b0b121dc474a807f0f1618c422680a5018a1f646088ea91a163a4c0cc93a3195906660cc87cf0f5e0e3a120c0370a521d6434a82410c9a4f74175945105d21c7496b87048c9b090401b852d0c9a1cd41b987371387133420248958cce114a39bc5290e0e32d491c858b0b1214b422584e1098e1f6409d87368fef107c7594737aa5604346088d6311e11cd61be8337043643541008ec08c9b090419180370a521624296835d0eb2144415091050e0e48e41b982e90e42532c65a92d72a56112c61e89c318221a7443f887d212221043cf88950e6a19345f98c291816305410987f68e6b1cd435a8736883f054469d4241806e14a43ac86951caa1e1c3c18241083e382c73f8707196a477c0e186610e0a0bdc130821d0db53b1e2c586b111e1382e30287450c1a1c0c33092111a5e016c13083b725ae419410e896b06f9107e01b85290a5a1d641d8824b287a382c3819211061a4b5a120c2411caa1e0c3c380370b1614a42c4852d0eb23b1c12282590c7e39fc4f081bf098a1334225841f011203bc9d94ec79cfe386616782f69c131a64a4542419caa1e1c70480370b1614a429687590a22092c12982410c7e39fc01b86950e0e48e417b8cbb05aa0b4c31693af082e010402b8d6f1c313b0631182609cab39542668037080a39fe704927706f93956704862d0b7e1e2c319835b06fa0bdc0dc81bf12520c62704c5291c12188c12c86610cce403c49b834905ee05041de862c9c1300dc29486951c1218b42df8e95242639fc3a28e549d2b1d6449b878706920bdc4f09421027d39fe704935b0b7e1624225858b0a5214b434a92130f1618cc73f93a31ad230441378cad1c9939fe2df862d04c204ec1b98e0f06313956909907f28ea0982704c4cd006e1d64704834b0e424b5a704c0371beb10141be48918c861bb44489324845b08b45a94ce599ca2c7a6f4c7032c2a00a26eec70325dd36be1ca92829a5f18a4a7d43ab875600a207bc0f706310f9e1f683e71fd9342e08b8de8900b4f649eb47458e8a201267fc77119fe1a647598e371d6a01ec6cf42e79d0239d41738e54997319149968ca58de6588a326cb4b16b62d443268b52812f00fc01e80391bb9014604b869900a2358c47288e12381124676d842b0921201620390f68bc700bc0158d2e87c31c0ca3e81bb09c258fc15e40cf819e32921d7c5e3075e3ff41f08ff4873b05940b18df480ab00fc65c40319c1a044c71e400d801a3e0c7c38f851f1a356c7b58ed3073a10b40f881131009003601f803b1e19002604b80cf00aa003400480311f6d304673f8c11182932b66568e0902da059c7854031812e033c68580309ad3037c46b82b101760304010808907b257226b3c9430901124627791ce812f35a474a40319f6a00c46b34051801a178c1f48491092a358c04b80511b5d35a608881171dc21a6477b4d0b819e01540044097812e))) (q (q (ReplayFast.packedGroup 6 0xda455f400982a2051c6a64005800a15e4004800d1cc6535a00ac8eb01020b9c5d185e7173d00360048037000a15e429585290b12162c3468695261e4ef46dc8483090e1c7490983cf0c52107405280c501ca0034222838f275606944a182bd00621c0c0cc801480634d3c383957a802b00dc3ac87710e064d6c91c92d5075a49f400a82b119fe12e200ac08119c624ac54b8361153d003600480050b121a342bc93bd090e107405280690c5214a46dc9213006e1e34295869504ae00341d2860e801b15e42c485291b72484c38e868d090e4eac84293af0c5a0c0417b878d1179002600280090cce531a004c5790a52162429680050b160b7c004800d2b92005438e90490b7d005634a852d0a5214ac00695c90062534c00a810d004a0c449f5403180620974aea8851120a198405a83e08063081c46b4015801a572402080370d1a1d6434a85110062078c31680150e0e0be40df84e1233601cc028c0b519c10056127801511ae44143e0401584ba06bc17d94d90e6e288400a8a2680634d6c1db8a050bd64b5a006c47503361242004c0370f1a15e429680050012043400686cb00f50036346875925e61c1c01840098e420b7c01b878d0af214ac29485890a5a001434687590d2a002400680512b9209141e790d306fa04fc98692d90c5a0bda09fca050e0a087436d92d680a318a420e847523be17e446b864d1a5d003683f8e0a80130014a6982df006e1e343ac80092a560f3c9d584f921a60df438392392af61b9418082f680130014a69878d0af214a42c4875900125724824862d075e466a004c2df008215e429485890a5a00142c58475001235a46974009883a00dc3c685290eb204fc9d7800906fa33744f040098b12092ca69878d0af214ac296837306920bec39a88f903d200343ec80090e6e014475442df800a15e429585290b121a3434a8db90906121c38e963f242618a420e82df299e0e3c9d581a50602250c15e83111b5e04ec9f642df8af2162429480051b721e3429582de875f1c1c45e43a58e0616ec2668d411be90e3e42883e12ba90b7e3468487083a18f4b1f869505be1c1c4b79055057a338497042df917a484a158c6b113d5090e0a78d50847f35740a48f2c8337572424194cf03fe235a006c5e322f2522c3d7869907ce385c0068d7102ce223a09fc03724724d6c0dd8cad06fa0b7c96b41039572177455b40f79a66054475240058a56001204ac36106de2f22040ce0911d500c686a837c800b15e4002401591221c3c3868a48800b00dc09f87590d2a14b42948015000a1c0c3308cb500620204b1f8687242654ac2fc8cbb0ace0254131825d043a193204ac661006e4ea405092f5057a03da040c0310a5200143818661027e1a54a3e83bb01024ef413182172409020600287030a52198434a947d077600c409f8095020611943a280a50102097a081c0050e0614a4330869528fa0eec04a930f006e14b400a807b027e4bd426685b5038201cc04e80f7a7da32b204ac0370a5a001438180150b1601ec29486610d2a51f41dd8031196a162409f824f04ba1d146588ec70dae29aa03dc759021a1c8497940318a5200143818cb50cc200542c585890a5a00dc09f822b0ee21a5403d80f70e3a58fc34392132a5617e42ec807311ae0314072824f095e4bd41808031061a41546bb82bd033601d43e8912b012a347c0818d1c81ef1c0c65a8661006e1dc434a947d20fe0eec91c85b5220a506c0ff8031049e235c6d68a5d03361f448958cc10d2a506c115875901ee08fc1d08075012a29ac6d18d1b18e2286a07bc7870b3629aa03dc199242641fc91c910519f5001600a858b0a5216242968695000a01ec96380f723be479c1ea8021004a0e9408682b100d2183c1218d6f13d50ac69fb80a48487522c3fb869919c633c207bc005258e01ec00a858b0b1203da0c9cd63019103de05e87370d2a181467f8ea8817b1a543028c110fed01ee00280150b1614a42c487710d2a14441218255287a0e3c07b8737017a4b1c03d843f019327dc4fa89f113de24744fd40bd800a090c34a8529287a09541c780f70e6e0fe429680e51a2e506c00a858b0b1200dc3ac8771008601cc4b482b125d6025c03d80bd275218fc052843b075e032439b8e59192239f207bc00504861a54294943d04aa0e3c2c5813f182223aa05ec77f0f0e03dc0864005802a162c29485890a5a04fc1158695049e02f438e868723be32d48f383d50e0e178c0128027269e043412e943d220a536401881f911ae36b4404819b0fa21f4c895800519460ec49c487a91c5d02f62c5813f049e00542c4852d0d2a0fe430287370f6e09743c58cb1032601a4086801d017932c6067824f196207820c9c03703251ede29485890a5a35a43c5c58b027e093c39b86950c0a00542c4877100f60ec669d8eb51d66367c3db8ea885d316fc3c54193821a008c263840503910056294852d006e04fc3ac801500fe064c3818cb505d21c74b1f952b0bf24b540398cad01424bd2174c6610e0601fc29480370eb21a54a3e83bb261e4bd4a228cac832714b409f801505d24e8c0c98529006e0ec4050841f088a10ec31685bf1a1608040fb831c91d7393474481531d65107e84f813a876300542948695259a4ef420f85292746162c1d844ad880a4e121d8cc110d2a01a43078e4d087e) (ReplayFast.packedGroup 6 0x109c6c0442d885610b47f9464d9f363d9c34c8f8e8c6f3c7479886991e51035631b80d701aa3f2a31bcf6701b23e3a2b3c5670c6e051c0a88d528c6f3cbc0a58d5e8c5b28ac307ca1f0aaa287203dc60f00f639240a28e3280f701ec0a68e208c1f38fc03d8e848bf339bc75a86991d4d17ae72589d11c6916ee6678cd88b6b336c686814719a1159e6c18f5b02863e5a1dbc3b7028a054c66543b799ee051c6634253876e159c12943e183fe0f822cfd427049d166669881511d39020604082fd1c42052c69040f781ee39120e0c1c112cd13e6852869e87c30f840e640ef89f203bc0b081671d8513e67968ed702e63e5a270cd491a7e05cc6af446188c23fea222cfd3088a35b226ac37f06fa095c17b44d3837616ea21fc43f29a10ac66b182b0897333e46a294b31dd511862308dfe895f123c50d44999c4e050c69444659c5e39140a18d3283330664a5d44459f7a3e7c2cf8fc4883b0d941b48b2087f337bc0b18efc86bf00dc38192d51bba06ec6564345950e2a7c55f8881152d0c3633382490c7d07860f08e3a85fb02040a381511a3d0be6333826285db126426942eb9bae3cc40b78eda85d30a1c82c42539ab605547b9423f801208fc7ba4241828a3a220ebc1d71c89081e128949c83af075c75241e993ae07a40ae815b1b4907a66e3816f1d9102060408e4883af051c717419b83d227543b991748327070c4d240ef9eb6056c78c40c99be205146e0407b82a6051c714400585da47a2001c00504a6000c34690d5027501469db9173002b04e44a18af0800b1e3412980050d2a11142c5825300061a3400286950b02162401b8241002a01ec38384d5299649dc807838108960e0c0188207190a399449d919c802b001400182530b12090429585810b161a3434a82eb06fe00c400a841523524694a63844b0c820eb426a84cd2092484c82a83830192176c96c84f9190a014425c94cb233a33b4657405180a227a2064d0490e3a0c349d640158b16001400182530b120904175837f006214ac29485810d2a005436586d30e0e1c0c509939b190a064c1c180c900a206fc9ee8605016b173418e405193f6278c4f3835f13e9005600282eb06fe000c12985890482160401b852b0a5a14a42c5868d0eb21a5407782e903361e0ca6580152772082441a93bb05fa260402882f8802b01040eb80150dca0c744e481db016a0af200ac041006e138437393ed0cd20b64456895d016a00520ebc60d068a07f4372831c8337000c129933081df000c129858b0a561624175800504820dfc01893310a5a14a407780410336536418681db03ae415415e80b500e5066e288819a868b00dc27086e727da412416c8d6681df03bc2418af7130a075ca6c42eb8006094ca5642e9806e14b4294868d0eb203bc241848715ee26144e48905008e18a431e841b083a17e46e7957b0c5a32da137ced702f6374a129c56d0005053e71d8d27029e3992120d36b0d1a121c8bf841d014d066e5148a231276471c513419380621a54a1191df0e6e32c205ec4150cc6114a00ac22905b256ca001c57900060ba4257400385d60ba429485810af2000c34a852b0b12001405e871d24260fe400a819324c2477c03492a1277d064e819826f2351005634a852b0af202f490982e90b020fe4343871d05d600dc2c5800500064dac2c491932a5658149df8021004a13148279353290612b400a819b13d502f617582e90f1a162c2c08579000a000c9b586950a5616243b8851104a6464c05e9353003a520c1208c1111d6064a129c74527d102f68c980bd04a50bae2c5800500064daca3580a7003a520c66f88f085d3160401b878d0af2000c2c480050eb20dfc1c082d105d611941d8834d068a112417443458eb2188c318877f068911963c6800506fe15e493b42eb8f1a00141bf8579000651ac93b40c988ca3dca004c0c9001235d40a18f40848705340aa8d48819305140a982428007000c17586950a5603242bc92130b020fe6343871d23c21c1c65a952b0bb20c0427c42eb8d2a14ac2c4858b01921c1c00283f90b0215e401b807b00060e94222869505d61604127857928ee04ec6588a6b037e1f62001c003019200143c6837f0e0e15e42cc86d9072a0cb486a8637290224a22ccc0c90b0200dc2024003819200143c6837f0e0e160401b807b000616fc6d7400381920eb400189c28acf054c0a88d7289f30bc483588510c59134671d8e6d02a2349a137d3551229078671281431a4d03263c6852b0b1609bc00286950a220e042c085890a5215e401b824f089613548f383bb00f6508c8ef8737019207846b184afa8ee04ea137c0050af21a542228579299616042c580050f1a0e0412785790d2a09bc2578a0689733efc7b081671dc512be1c08a291436287450184890ac20a947df44659e423ddc7ba84d11aad094e5148a27143628741298a2287c30f848354445a9960aea1f3c417185e0eaa1f0c9af05e10ede7c68fe1029e35fa1d8c34906fd0ebe1528a02874b0b3c835438fa6aa47a418c42e792d641aa16fd1fb12850ac676d8f9b02e63cc2129c6eb2395081e5098a07142222045144055807601520f4c9d51d8506fe6b18c750331066e36b86b0833335ac0b3815b1e7104fe129915e810338cc0a18d36800b1604002407b824201ea018cc870b32320c710400d953e)) (q (ReplayFast.packedGroup 6 0x4eac1e7896e9afb1bcc5d1486d85ae21b26bdd267288535e61b78b9a8fef1c943fb4453896219642294d778cee11a61e1882110ce11a4aa1908c964f4a6493f926b164d2ec693f922d176133fe37c8cfe98ef1bac5db86f318ed35d68709047113535b615d8d051ad910ce324820f026635042a1840d012610ca6b9c22d16ad35c61528b4e845b08b45ac423b8c920a94106823a9123179c448489786c2225a444c5931111352e25e8d4b1a81225e38788968eef084c1c387768a771adc29d4cf98d0658d49de8cf89ad315142a38bda9ab71bac3878545058a35a4916486da022356c937461d8aea15f47eb81471ee109d61e184bd0a8609d4436453b8d861af4362861d0a7506ee81991ed037620ba2afc55f1ad756d4849927e9a8b3f7c7ee84e91df52496822954c84eb2124492886704ea4232449c5451125154e2a98d44960b22bc3cf8b049ad3227487088a30e9e12f42a294dc912f12f409985531a963512417c667105d0b8e42086ef0c86179c171880681b3472c431909110ce1454289879f10fe225c9fd869d0d3653d406c935e9aaf0654424484b909653aa363c1330a8a0d0430985388c3f197c6ab43418ec2227487081330a8a14e429b861f0d8e0d026b3c6892925358e30e853c9ac30b5ca8b4d5f8de61b826aec67d21dd355e1dd8d569ab7040494d4d578e0651b26a8d489064135362f386f4832b191c0ca4d4b858a1bbc30ec7550c39351609994b49a8312f4ab24d3ba77a34ba698d1690ec2194c58d4d218e2e1bdc9854499893238f2400c0a9209e0c7c21e84490cb2020c22643dd88ea0f722f9ce37028a3932120cf4504823de2251c3f10be620042514d1b81021db40184d178a8610d2689c3772c6502f62a780bc939b38ac4e68d2c9a2307bc8a342d386fa0dfc16981b905ed0b7674382258fba34e20d6c22505ba06b2685c2d7267d33fe15e932899f718bc67cc639090d32ceae290491965324679081731d99310e6218c911efd33de6568f2302fe3ada67acca91c8d33b616b896106b533866088c132c06308a100c201062d33760158d2a99b30e7c9be42e7957e2acc55a8aaf24be2a5a0a0c8fb02820b9a2cac5952c21180666c8cc102e236d22ffc6010bfe01ca651cca31b9133660ba8cc099ab18a431886b2999f05a40ba8f2c807f00fc01c8dfc988732446214cc19bf23d240b78f08923b196448e4cbb8802272259fcb3f1fd509f613e839a8e83099c0108740996f00f401c8de08efb32dc0af877c996f3d240b48dc2992332446aa8ec502da3afa658c62b0c661aca656c17302f23b3a651cf1f02ea3da239ec73d0e86047c9e24c9182be056c7844c8b99563672643cdf91e12058c7bf48d991622104459885d0bce236437295729387179c46c426f938609bc7be4c859aae052c79044d38cc2134a641d21f25990f8612683e098e304546384c7587464dba18fc0e7063e50ea638c11b1d95044608b81111de531961268894863f47f418f4c439e5e05c476c4c2f9bb23b740b18f5e97ab078ca2e90488dc7176c3714b9f8d96500a48ac06b2b29241648a8904968b1c1c9684b3f9c0605a47c9411382263b521f2c3e526a52c4689b8b1115552c86375924696230e2c5a347318dda1cc257bd30d26de1aca578c66f2a9214f24cdc755133529ae337954a94bb4a949538b10891312245148b2106d62e9220eca5d083a2c4c1b88bc894bb284c5018367145127ee59f8b5b06d2281a10cc219005127d6a82871b0df6450a4f7c6f12679211620788452ac11aa635186a893d3196c86849e7a6d6029ca1d8083090d0f9e04f83e692cf279c725491592ce0e2448a49e79c6a050c69c49e388a61a8c31f49e185ae0c6c0939385270624fc2db49d79e3254047ad46a98d5218fa4eac1e328ba41e24e8cebb1b76058c78f49c3938605940b18df693873c1c0b48db2935f3a8470e49858082011c241496f83b600a24b4ce0702ba3d6a15bc943090d0ad615a82b700e5259e5538387151d24c65ad89a1221a307a495c389179122263a887111112443248ed2e50d65224e85e8763113a438480a88928fd709cc3f5491587162d12482cbd515fa0e145c6427fa31e09fa421c645108509f613e82890c7d1dfe77a877f1e32058c70348f18da60c62475c1771b99235e4a194e4917b10548c7488f911e336c66281771915223e4478cd102d63222447c15d02c2325a3c5c78b19b633140bc8cd48dc7174c39b464d81ea4a2a31bc6370c9a1a6467a421f8dc624c207cc6e501f1004e10f801289671c3425948819b52372a17ec18b05f921560fc90b490a3192c676482b8ab6492a40cc649103120262ac95628e2b1c54a3847f78726440a3e5c55b0f951f662b694d68fa71c846d7460381ae344a1ffc20307fd070630181c08fa319cc91847c180764e0237ec6fd24411ede1c491e28f5319b4b22478b8f1605840b68cc88f1733f40af8cd08f0f343466b816119951e0e6f1882b1b4a05946e3477f82ce05ac6d9477382c21d160b58dc083ab07540cf838517950c369d4830c8e6b0e6c2cd46db9d4a117c6cd430d861a413a2ddc5bb1a5e57e236bc8550b451ac6381928c884f109c8038d8308523fe2334cc650cd215642aa8c428cd3312c2af8c5a8b7734bc1308633090116d62dd85670b6a4b8a216d3bd2c724daa213c42d1af6) (q (ReplayFast.packedGroup 6 0x12ec57887bf113a438480a88872a2e04ac564cac9158a52a456d4ac98ee2262e22395be910f19bc1c1830121361dec389898b1012359c56847c58cde1dc436c86e50dba1be48c185db0e8e126499f831d0706073c4438ea102760e6c808828f1ade2b7456487c515cd3a86372933f0db21b7437c91831d3207f482b885b1e2e02148da82dd1d3b22046bcc5631af107f601b8d6f25c607f274cc3830ee23a4c42d8f171d2b111c16e4e938cde1dc44af835d0f7e227480a84470ef5387e5768ae31a2e2b3270bc66d2a9d38167028db19ede05ac0b38db09c0b38147ca4ad595c242b456a4e158a3628aa6aac2cf277a35bc18184d507492db65b682dc930b3a4c70f817f02ca3e6a31bc2410a1e00c46aa8699130a044a0dfc2b11ade4de40cc81bf0c6d37561b48bc49ae30c44aaf839a9aab00dc018850f0482385c34c81128bf30b74af285f884ab00dc12a4d258aca462267bcd71162d3246648816102ce3af2622d27f15950e8662183a119ee355475f4143988633dc6aa816d02852db60b681811b152b6601889afa77a0a22475c70b2bd120fe4d78e4a8feb1c4c5b647ab8e161c4c570477d986a123c6224739959e123c56c45f382da33da144c2890be605e40b681811b6d17ce144877d1e5e05d46ea4289851217cc4758f228be705840b58dbe85131df47bf4255a93a0954144451b93d60e2450944998e721d1c39f851a8657119469283ef0e8e126408b87390e7e1ca40fe83110be600f40f387aa83fb12646928967022e1ca418e8d6f03fa4e3419584e709d2385428dc3fb016a466a195c46507de146c41f87f503c207c41954def806e4f02656c0372651321656b848f15992bc655f836f152d261612a949c91af129464248ab8a3e37ba44fc55515e110ce1b284328eef19f43bb4601825618023e0c98511ad0e860b08cac843f196c10f40f98db203e2041c083074114d62a0909d113e1ad420686bf288e14d2222c25d0889001e27487c08003001c00048738eb621ca2cfc59f00f5012632988aa806f00dc2c080489d1300344f54e7f86060bda73eca1f144627ac50e8823143539761c589ea99a737d43b7449d819a1272126c24d262d026e072809b2c690ede1db8cd7198a05346694e5996ba2d3c5a891d716a939561b28371155532c6a2e8af68bff301c5f58bf9181211446054329859e41c419483168253267409482f70bfe071a574d58115d24f6c6584503826204bc5df449d88ba127227dc50309f623da3f6c37f09ee4d44485831686531c94a7b82f6855b07c415687ed0651394e15e84dc9ca31a8435393a89b93139452e4dc59b8a2aea248cce704ba124484a81c89b4f369c0b881651e3d369e765815f1d75050e7678d4302863afa4e8c9d11b4e37240b78eca9b4f05740ad8da69aa3354418d4cd599aa23a41304e4d811a04e2721c31726a2077a71dc06724d21f4a714cd2b291a389e0b4817b1c19381e1398d2b9b36381c6c54c7198e234ac7288ecc9c4b007c00c801d043a25fa6adc133156934ae0b2815f1d7931c67b88ef902b63cfa2cccd2b029638a2200c5991c85051690e840109b5044e7328e3b028a3892088cc710222044c7b64ae99962172cac04adf8e4e0c72553c2bd1c4d112601b84489533308c56f8afb15322a9c6ad8ae8851b0a3423f4e3f8a8a3d024a6c94d06b538e672681191d5d38de2a68663298d38b67f0845f1be138ae10d91fc9c4f0eec38184de9c47130c12193409a4b349472342798cfa09e270bc0e50136529a0d5c1ab2a45382e9f195a528d510ee2e69666874310ec1d047eb83e21faa704c2432435381e0a88d0e9c0319643ad8419044e278a6fdce71294a38f22d7c1f10b5d33d63ad9530995332a467a4df9a74e09822f9c5f31c7137de124825b0c7d02d605a95bc92ab14240238954990b112ca4d842d295d090e36586d10a1508fe73c8e27029634a2004c23f0012090c6424df58cca198ca35446187de0f8c7ff445b88b611826f5ce9d028e38b222dc45b08be37ea67accf5022a383228cc72d0a310fa61f48deb200a0fb47f84def89864fbc8794d259a6a050c71845f39a4a050c71145af83ca3972287c5f31d010fa61f783e8822f143c2d78116805b00b47294c71823231c2144c0e50512529a298c3ef0f5507061cf81e3261e070497a8531013a00a208bcf6d022e391a1f4c3e907e23fda6f5c3eb07e63fd2017c02f1d3137a65cc8ba70ab22e7233bd2a50ced31466288e3e9bb70fbc1f48fda9b7300f401c8dda98a3046474144ed98a213b22f9ce45028a38ba04ac0951b7109062f982409bcb130cab6952694bb0fbc9b0467794ba2e52276c21b0cca339c248863e887b3f942768f028137039404d843c8893112426d44698cee11a44244de386ee4c8a6f0c6870e3a065224ec3e30939375eb258c089b97345c5df4dc7925a48f26dccb9506d22e92277c4e709de3bfa36bc6430dad25be4b78c2c95e312f45784db597d6123c5ed4daf9a9a30126d4d54d1b52302a6d6c4c7218936a6aa3954d17fd2c965928ce58ab215545f44caf99ca3e9c6574da59c7a39e40a38e269b4739e471e81511a512c96ab18bea927f0c8418d9383127d26464c88b249b3f02041a4948c9b27152cac94d858d064dac8c089e69b0715148418b269b03009c1ec496f86de2e9a1e7c7252a2a) (ReplayFast.packedGroup 6 0x164420686470ea616f43868e1709661814431886b07d238e485d901b0346145ca5482151072130400844998c8e04c4600855716ca2124a658b5b0ce6126460f868721aa04ec5e48ccd04261f2224cc673109e219c32385930bc2596ca58826b0f9109b66148107820e1e6455a8c0b04da14fc37591ef114a213c433864517b612642619527077e13c48c18c070e064cacae594e917d5126629f86eb23de2274823872129962d444c78bbf24ee0e5416b84e32426073c4878c0684db14fc37591ef114a15442b6856b17d62f6c6da840b1bc217fa083c53f09321bac8f788a51042219c2ba8799020e12fc2619527077e13c48c1870715e22abca9383bf0a6e04ac09985af265649dc13d826d154514de375827b0dc112fe08386eb23de227487088a510ce12fc5628537025604cc93b8aa08a6f421c56184bd0c6a14dc20495c9077e13c413d44bf820e12fa2d7d277178512fe20686eb23de22748708ab31a8218d4a798a9e820f1bac8f7889d21c22294433813128fe041c2619527077e12fc2788bd726562f7a278c70d1c2d12fea9383bf0dd647bc44e90e102622294433840d295214e435f8e1704f5041e37591ef113a43840988b6517b21bac8f7889d21c204c420694a90a721afc25f827b0dd647bc4518841114a219c8e387a91c2e53d408d8106893314fc2ba8799157a04c424c91830dd21c1c8f7889d208e13c409d809506fa3d0c790816d174614c6a008bc689e304c48f7889d21c251fc1ca856f17e512660988be30932155c5ff4499881a486429c87a1114e1efc4898371174630543828b1e892b03d445544918da6460a214cf251e5210a46a4422384461a6a232c55d108510d6580866f1c3d0cce57f8acf22aa2b92195cacb158a2b0c37595dc84fb04c44e9405f80be09f2169c40d0aaa452c8ea86f10cfa19d452f8a0b0bee299213eca250a7e09f461282b198122aec2ae813128ae436c3d0910d24b209fe453920718362d5c2fb8c1284fb1e3c61342558aba2aea0fec50319a1078619986b90d7e111c99e41bf9a7e3b4c2148ed0817f2b046018c0f2bae2f9a02fc6f92306017c3c780bf029e28ac50f8a190a6a28a20cfcc8b2971053e0a78a510aae296a0a7c55d0ac6291a087ca59146e10d452740bf93e627b44fe89f113fe155429a40a5a0b200dc06f827e80bf02fc3c78c2d006e453c05f85750f1e2b0436e86f9230614fc02f92f90e7a02949db90570752021421f8ce30d3212e401b8205027604ac36c86dd09760cc44b787bf110222741a4838121c203e409f828511421a240cf40a5806e0ac46b792e308ca050c34c81bf040a078202fc6450f1e453c26384c50db21b9436e84bb0df2460c3a38117014a04ac09d92cb20ae216c04285e3021e017c87e835306ba1efc452889d109e43840a789a127b6120c0cfcc5f0a6e303a0a7c0c7276e176c394843b0906241c62f8be70d3a1a6c73d803f092a1fca02fc10d00de4edc78b831105ba017c2418c5e821f1d1c24c933f09063c5c62f82dc814b00dc3a3878f229e131c37286dd0df2460c052810f021a0954037806d05122b6424892e303aa2732087c0370e8e35bc97189670062050c62f82d3073612643e040a58bb6453c26384c50db21b9436e86f9230633b44af835d0f7e229444e884f21c207f4086831124f201bc033927b014a178c067832a814b19149de80a5003e2f9c02f94e90906313caeb8c4681ab1a449de820709064f8414c40bf806e453c36e86f9230614fc3b8866f0aea02fc39e92f90bb6053c70f824101aa04ec12a89af12cd03563378e1f0482131c08680d502563034aa58c0081ab00bc087806700de040433784c7098a1b6425d86f90e5233b44af927912ce0e0c188927b277a02a4052877b196e035412b801f116622c4908805f109e20cc61e84832afe16cc3be85af0e2614c4278414f806e453c36e86f923061cf497c84c7021a01b4037877104fa053c09d825505122b649718491033e273212ad14f25f21be48c184c7021a043c036806f0dba1ca4188839b092246d4018850f012a4ef412a8ddb1b723a0c17681130a3a05642d7907c89231314372837d05a60dfc26a82bd0e0a023ca258608829f1b944b0863710b6053c2fc8352829f4edc03683931e2e49ec8da82dd0922053c2ae964a8c6f257c2fcc35d0f7e2274870901528ae571c5fc427d8dca12ec199896104fa04ac74c835306ba1efc44e90e1202a2b22199c7711d121efc44e90e1202a262c5628aa52aca2b6a13ecced07063a4a120c55d18b902fe33786f92306090470f85f925f21bec19980bf027602541be81bf18e102fe01b92f906661bec1f48ca90db21b9436e86f923061ca44b08add276e415c42d93d70752021467180c7087e381434c851d097220f413e835301f20e0409f82851aa2173c34480551a4a02fc7488edd02f6376213ec4c50db20c0413e8393286e4faa2fcc6d90dca1b7437c91830e8e126499f81fd04fb415c42d8f17010a0b742418d24848300dc3b886dd0df2460c29f87c525f21bec19985f902760df431b80310a1e090431186310d32044c13e908b050a03e22fcc03706661b6437286dd0a7e221c56e93b720ae0ea40428ce3087e1a6425c85f906ba0d241c087bf01f204fc44e828521c23544a2b86891b6917e674e85f895bb06fc67648878dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2104870904702120efc1e482b50d66176c99a86790c322d7444d92791795055e0ab8c2c8667125400a4157964e22748708c0f026251fc5fb8c0f164e229c3e386831b0a04c45f38b230e4e024c8798157021600548c189ab27210b7e38586eb203e515a112d0930cfd081e5588abf1566157c55e41eba77a029c0548d6f003a019c08641bf94f60dc455f41b1962e0dc460040bf96ba0cfc5e5409b86d229e2045c1e503d63e72017c02f0932004413d8575011600bc04d853f017e0d740dc81b11d1106e632d821b10e506c6afa84e7048102fe008827b0aea022c017809b0a7e02fc223414395ca2c0457f8aef159e12f4375827d12b502fe05f80370cb61c1c95f84df0dba1b942628e250052516c0dc82f7060e35bc9de8301028502fe25980bf01ab319c2ab8c72813700dc32d813b276e24f410d849908b21a0c71289e912fe035482b92bf01ea0d7457884df271e1c0c47481b101360f849f140d5806e04ec10d893d276e196c712897f20ae4afc07a84df0e06111c01b813b043624f44f4868308b242e49db809b277a57949668e0b110201a49c280d51e2e390a04dc0371952196c34a8cd50bc60acc357941107d236c4063843f19c61284414883b0a2e14742b1855709d231b461d89c5037e17b4893402f811600442ba827b0a7e00bc04d81fd040e02547448967277a35541444207844a0ccc55f83c7040d08964b393bd051235bc1cd83110d0a56120fec21b03fa0d74a1441fda96e14fc0fe83330bee081e3d585ff15aa1bac6b5901f044a2b4a0fed4b70aea14fc25f93bd051249e41c183ab06ad026e01b865b027642e449e941f20ca513435086a50d024edc04d885b00fe4b3426f813900d2019c36586d30e0e03d40ef83370639026e9ad813b04364edc16e82611e2e0d2c1b98e0f0362201403684e323b20c5a017c0370022022c32d857504f61a0c017820709e60d7404a8e89257e07f44b393bd01360b7c24344f38a7e13cc1998abf05ce0f1e38283c689e700dc341857503fa259c9de809b0906121c144942f1ade106c1cd93db06224172103c0370d06196c29f821f04364194a5b835b06b2106c1c1835d06ae259c9de820719f2120ca179385077e4f6c06a85cb0b9a0c7408083ab0f561de445885ff10662b8c2798aec8757182445785ff21760eaa304c77924b249cc3fa45ff915e1e7c3d18bb08757303409884ba86af30b405fcc77017e1d8a017c6830276005410f84c7257e03d426f87030d9600bc9de95e5259a120ca17938521e100be173803711e632a401786830cb604ec832821b127a4edc22c869505ba3a9c66a8f1704960acc3579411130a0fa40638d11185d022e008857504f614fc045837f083a3a1c1ab8c5f0cd2447c40486eb164e22748709047044a2f3c594903b15a50d5e1bf813b1b0a00c2045c0110aea09ec29f808b06ae12646c283ab06ba00c21d5c537075517e6571855515d914de22384b38aba0f6e2b18bf8875714dc6338c730aae2c021abc037002209ec2ba808b0eb612cc1ab835d0912514c4af92bf05a223dc1ac8355060a165c315863d044e0bc41d583db25d201c492143578aea14fc2d78357115e1e7c59384bf277a029c054801d00ce04346b785f795ae19ec70f43578aea12fc9de80a701520074113806706ae04341c18d6f0f561de225fc57512cd12ce008827b0aea022c6c2896681171d6c29f946b0966022c24ccb2518bd0896b09945715a1022e24c946b0a7e17dc09c8225006e04ac8c285af0bf2508435585ff01162b5c57195c115d9022e042812b05ba3c5c04584bf189a232c5bc45ff82562c9c44e90e1202a42c42ff8ad3215a2b6a2ffd25905ba3c5c0458b63215a2daa2fcc66b0d0a1a042fc8e1f18c212fc3ba8c39189a31ac5988b79139e22ca2fccb27113a438480a90b1085e1dd224cc65709321a848d744b3a76e1d6c3418499002a4afc2fb8381039612242d785f9096609042aa8ae28bf32c9c44e90e1088e515c2b18c3318ae2cac3ef8bac802b4edc00a45f7a57e0e0416e45af985a14de05f8b26893300dc9db86570e0651b4a10849889cf0da45de8bbf25822f1a1e3c3c715690cce1998b00878f1eac1e386eb2582407c3638aa4878f2bcc56583c715c11306167831c897f12ec3d088b516b60e2c48d925d0e16318a199c33315dd02fe44e90e1017d12ee29c8877081a30d2259cc3918d62ecc3ef8b3089334afc09c427b8f2e0042136d10d15cd068e13d8107a38e139c278405f94724b0451740118022309402f80110a7e041c52a8a3313f256446118a6f0aba4b048609209213a292c51f84bb221a15a49958a64820f0044604805f0022041c55d8c230aea068c8c1870304da12cc5f0813118461bacb16895b114a1afc43384988967156c5f84499a3061c0c2619527077e4cac60d8ce10cf2532c5ab426d82622f8490c8c128347068c2ab8bfc83472ff48aa8be0820f017c3cc401180be00445148a1f0f32289c4f58a190a7e1bac8f788a510ce15d408384c32a4e0efc278827b0dd647bc206889d21c214e4095813524ee284a083c6eb23de227487095d71439004602f8107181a041c55f879904da04c4083853f12da25c45f2840d0aea126427284c30e3e549c1df84df0e0e1c0c5d28c1729962d6c0088c1f04f64cac34385391aae2fd2008c6730bce) (ReplayFast.packedGroup 6 0x27421a8afa813b003415886450cde0782045c00d06fe00c4287802f1d063144053949d019a272c03a8113106e1ed405980b108be09a4139839b1fb101e604990ab24e901966428afa807f1ce457e4015817e15d43cb8011099e005409d803f00ca085c15980790d0a4f8c4ea808b277a35bc14483112abd022e03282b3042e196c130901126b901e601b865b0d064f8c03c839f19b2098412f93bd19f20df46b78289013a25ac73f40798d064f8c32d916309024ef420d808a80cb0e6c0ea85de807f0dfc01881eb1b0a527439389d50a0d005600884d7099e15d405f8015007e019403c408ba6fa098203cc03709ae133c94a87970a7e07f43348c5f01aa0eac1ed4065806e52dc10d875b043e27a43739517083649e401b865b1c4a1a0c4cb83150626458c07f94110052266457b403f806e00fc94a81eb0932259a01fc0371b0a259c94a802d8a6e303c2ab8c02802b004426b84cf0aea02fc29f90b9005a196c10d80150d0a0acc9f1937d04c2097c9de8f170535005601b80bf0a7e00442ba84cf09ae00b432d90b90f2e0054a0f91bb20ca1a8435289d505da4a5401b865b2172507c83286810cd646ec095875b09ae133c34a853f093200fc03293c11cb2033c7488c03181e2fdc5f382751841019601b84d7099e40dc8dd822b217232a4702843f09720fcc0f9806500f2320c034806713120cdc6f6872d02b20aba032d1bb011620fa00ac03704361d6c3cb868313d2005496a86830e4a265c8b1942527c64d7469d402d806e4a5401b90b90f2e0eb4016941f00ca43ac3558657077a01ac8d3964e80cb00dca3591bb206e1c240458064819f17fc7484065a8d646ec032835d025616bc59280f081173c5c18a830505ba220447d80d51af2317a032cb6d134500b601b93b702561d6c3cb83ad0d06005407d92d501ea1c240168221011618a4067904922c60e4c81380b7070206c43598065061204a20d8c38106ba1abc141831706460bbc9f885af01e203542ae856318ae316c62c8b2d10d103c612083c6819f18a4341946b217232c435780cf01e211d414185d681e31a0c8b185d1053d033e78b807d05ba220406a83710362158c591408b806e1a0c240863f0d562f52016c683002a03d465480fb01e20074a3593b70f2e157c31484090c7a1c944cb9163284a472435980cf01160ffcb33848907024e140168e5f1d023a0c70882dd1bf6079c1f784e9124d022e3928ca928d64edc095853906a60d743f682ef291223e42f6808b0bff0e2c72c408b9a46033c7458e911d1a399c2b1808b14b917b66168c0f1b0612f4601455f8d061204243942517a914e678b83050281147601b855f0021090628e83ab04822ffa28ecbdb18162c6432886eb164e4cf404988a50c2e525a120d2c116ca2f8c58f88490ca2024cad140bf817e004429f85ed0a3a2f946068c2d17921574206925b0a71035612080d48bbf0a249de89cc817f1e642ba85ff002214fc26784d7017e30246138bc51baa40c205fc5030c8a02fc232866f177e0da43db86b50d764da205fc0370c8a140c09d83ad181e2f9cafa8bcb2b6249ac2ef8bf7114a22742ab881721c2411c6019275017e212c236809107060e7c047878b130517fe2f680108bef44345ab89a1183517b626784d7195a1e622efc40d0ca214e442487a1102e229c93a87dd24d5172e01b855f89ae133c994451d826253245e844f399de300204dc371013500be01893bd1b21004601787910021125628183339ab62a7a0f5d46b03d500be017833314510fa633a85df26690cce1f480110aea1e5c01784950666146c5138a190a7e194426f8b208923287c8608a1a8667124429f8a2709be0cca273ca310aba27b226fc9eb097f157450f433394321bac3858651233e2c84451889d070639744209015140e56d4886868524f251941998a3c892b00bc51543e9805e28a40088797005e14fc5158357944e287c9608a1c85bf5324b138910847b08f428d8b210ca2286213dc9ff2bea29cc51c8a5b0f4a285a02fc05f146108f651a8a5721822902112ca3514ae428452641b9a8be22ca0abd27f24d630fa017c03702ae00bc0dc8e8926862bc20dcc02f02ae09ec00881b906ba14fc6168c0d18522f94385855d0262103429c87a1116a49745ad920b070624ac24891be8373130c29f8369047a0d5c0dc83ab177d06e601b853f044a0dbc3ad81b9091637a416f8b9c837300dc3ad835d0d060ccc0dc848b0911089638586eb0aa215a416f8beb17b60894a9c4357806e25bc98a95f4847b00dc1b78369178e4d0c5d1415782ae00bc13d8011047a0d5a1f0c3bf0e4e141a11ec4c3230a14fc55f8aaf157a2ad4449865124d610343758ab1114a228c34185692656219c42083331572164c33a90cd10a60e0c10583e1153e08f41bc8727150e29ec99a82b32af10f86248835a86af2b040abc15704f600bc2ba853f06ae0f1e6068c2917ca15740989031081a1c2c29c8bc924161e841c588b512610d5e1ab8bdb17c60eae2ae82de86af130c328926b113a438480a945718161c2c37595452a722d445f5869126560ccc60386750f6e49e45df4157981e09ec0ab8c2d02622fdc5f38c2b0ab61caa0abc53f002209ec017857502ae1a0c1998c2d09864cac341865b17ce30ac610926b0dd61c9c38688a511462274879850710ce)) (q (ReplayFast.packedGroup 6 0x405a1d9cb0916362c2c2f3913f0a8a28021a1c549094a10541d987d9068606441b38895160d0ece5bd8a8b21ce2dcc378864b07662dd434184150a92114c0c894af0ad22dac389855107120ce43bc88af0f3e1d841ae85fe876719bc3db8a088687439c5b98549094a10543c787d916ee06442258453075a31fc5ba4229845218f431d86330c561524a638569206a12940c88485209216f4023856d0aa20ecc22c8219095a131c99185ff17262c445b78b79141a0d0c1628b3b132e10d22ffc13b0bfe2dec545962b141117fe50385f386d204cc71f4229827615a42b6862b0a92531c31e86330c762d0c5038b49168208a42569323168e110637889b284532a140c8863b0c6618ac11e822923fa4f440118067021a1cd210cc21d043105ae0b58e4b1b1605dc710416b82d636740ae8e3482d705ac0b08d88886f110421b80a68bdb156c2ae8c528bbf342450b827d17a5175e01684468ba315cc29c45cb8d06121a1e2d641078a46922d7c52b0a7113ee34187d48743310c2f983a0853b13ec14e459799ca317a059c65b016515be13a91912235022604480a68abf155c79381828a73152c0064537a4ba083480e451da04e2d5a0ffc06903fe579a277c213111a1b143e4443d9a8a13bc21e450f8986549a27dc5630aca2fa2275d11d05260d5a273c55d051b156456b4037806e0a3226fc03709f5135e01b8e24899f00dc72844bb806e549225cc03719e912b601b8df6891700dc700447f806e33e223ac03719fd11b601b880088d700dc39e43e5806e0f9218fc037063d119601b86a8887f00dc4f44435806e2d1220fc0372691101601b89e2861b00dc18643ff806e4f121fac037083d04fe01b813e87e700dc6e743db806e12b2122c03704890f1e01b8bee86e300dc39d4357806e26ea1a2c03713b5091e01b8246865700dc2754313806e122a184c03708fd0c1601b891685ff00dcae942df806e0bfa16ec03712650b4e01b9634856f00dc98e42b1806e50c2157c03712fd0a6e01b90ea851700dca104283806e54ca13dc037248109d601b944c84db00dca0b4241806e23da11ec0372751089601b846a843f00dc96a4207806e0a2a0fec0372775078601b93f4838300dc9ac41b1806e498a0c9c03725e5055e01b9036828700dc9714129806e419a089c0370809043e01b929481f700dc95d40cf806e22b2066c03720f502fe01b909e816700dc83240a7806e18fa04ec0370dcd00362c1800c813700dc98f400d8a920032045c133154501e6085895480bf04c42ae83ab00f2017c86d95eb16b226845e34079826215741d590db221a3072032c70705a2253202fc131209900be1b48340802b24b4919401182621192006c037002a1d6400884cf09ae00342b5871f005e4f04879400d801a017c5148a1d143e27ac2ab8a1922aa289a02fc78f002900f601b9336802b003400884cf002a00f402f8065145628a429f8a270a361bac03c8a310ca22c8486689bf2656294a03cc6eb0a3601e44df84e70aba4cac32890cd13ed01e63858c792465019629f85510ad2019411e8a5914e2285452189fd0e160b7a032c55104f629d202fc03d001a14fc5158357145100f600a801109ae133c006805f0aea04f451584e50a36137c01b87291d220c449e0830319d233cc66d8d071a06045c0ac803d03ce035c52e405f801a28a40068a2b0a7e1e5c3168a19143e14d403c4015806e004426b84cf001a14fc032851d252a005402f810f0cfa022a02fc01511d6183c02f88af0ef2397404540158c5a0052045d279140d01e61698a4a80cb00dc095801109ae133c006853f0b964a5401b862d002a0194457910d206e1c945114065802a42ec02f84bb14b1017e3cf90bb044a017c375919e802b294453a8a3914b64554539400d806e004426b84cf001a00542b5871f126643cc187802fa42615bc6f24015806e004426b84cf001a1d6429f85750f221e3c00a813b0e421014373837d012a0b6c16c80310a1e00bc9de807901162b6454c80650c8a2ac4247845f06562b1a045c0370eb21c84373840529960e0c1878d6f068901e634682b6802b00dc00884d7099e4cdc006c08b0aea0054008853f099e027455f80790f32003405f88a510ce026c56087270a0e43cc1df83f503c6042415a89d528ba1a0c9f185db10f22ae204dc00d017e22748708143019e2b2c5548aeb1a822b8203cc3ad00f22bb45668a811556024c32a8e55041e49d46ba881280f304ec1d6809b00f21e641bf80311b0a029c054949d13aa007403382072ade41cc283409d8022135c267808b002a14fc04e80b315e200dc3cc80cd160203ec94a8e1e81f700dc32d866b0cfa19ec33a906515262b5c57c841b056632c2066c03701664a5456080cf019903c63429582819f2acc9608ab4819b2b2c54d8aeb125e2b8205fd26b188902ce01b82d124060dcc47b830520d5027600884d7099e15d400a809d006e0e0416b92952b423a5204ec01109ae133c0458575002a14fc01b9295037e0eb43cc809d00f214dc4b38d85040d01e65678b0115de055c541865100f102763ad812b013a165c0598e1f0cea2be2059c12b164e22748709015088e42c4136409d959e2c045778ae5081a12f46c1408b802215d43cb8729002a14fc28e813b01160274236813d03c6064c1be803111fe04240e0409d9582) (ReplayFast.packedGroup 6 0xd7415582d706b60e0c4738d6f0aea066c2a285470aa20f4c457879f22d2252c3c8805900ae016c02e91010ae242644da42ab870e0d743cb823305ae19e43c8868d00b2015c02380410086016c02e821b068e166c89a890311fa240446d87270cea194c9fc855122c60aaa1c3c23305ae232402b83591c5600c2119c68d0eba0e1c260869d046513061c387910d1a1d7402080430b360e6c260837e870f1e44464805900ae0104021805b00ba1e5c1198d6f0b3615d41cd8009098259b2119c6790f221a34464805900ae016c02e890311fa237c480867506d21bac1c388dd098208cca9d88da870f23241c38213079623d234ec04506f91a363ca89728cff0fbc8a344f98cde13e2260c21705661a148c54045808a010c38d8331098119ee8b98d6e8cf3011c022866b8d024ac2334d2e72436136c28381e38e06078a22dc45b2c8519562b2855b18e50ebe1d78a068ba31cc419188ce8a471c1c4b5809c891f025451480950a461742233c6710816123c233463f842e0acc92992c72231174604a8a108aef15dc2e845098ada12941d942438a12090c261872323b50e766b2839d0d91101620c801d0432027c20246379816303c3b38c0483eb07c40fa869c8c5328ac50f9031142518662618727013914be781815b1eed0dc6297837085bf07f416f83a08c2f520430f4609881a227a2f9c3ef25d910ee4df93a114b6156c52243fb87f610ec2e68d808a470d8c5094027804e4e9a26bc65b09ad142e08487270a46142a2eec20d054a1f422e3cf5b0af63d4a2dec19b06923c022dacbd90aae2b3a2cbc05900ae06722b9cdfd1e1e05bc7a8453b8a2228a2126c0e5049914461b18a10890b14849a544419a122f4a1fac6910d1641e2031c56b00c500362bb857300190fce3ad8312879f545402383ce876714e42c74089a40a022406143798e321be4261809c86cf16442f3887085eb1d5c18942798eda160400641eb97822f1c3b38bca807f147c295878d007e08c42bc87950a9614440f5812b0c5a28945138a2b13d6287450f8da918f212f445988b12b4e26dc3f488331082280c50890f511a21bbc93c817102de51643978a070d32083413c41eb807e1e342c487950a9614ac28f851103d508c64758a510e1e29ca0f5ca1f144a289c5158a1d0c5a227c9558409081a28848d48a18807f1e342c585790a9614b428f83b3156a147c295854b0f2a16242bc858b0f1a0fcc1fa82f5007e08c42cb85ea807f00fc2aa85ea807f2bfc387803f0932346c5678543081a1bfc3ab8143090650b43b7835d06ce26dc0f5827d0a762ab21b3c6ff06ce569c13e8378807f2b3c2a186ff0ace16d47ad900704fa00fcad3836709050bd61fa83f30f1a1e542a5852b0a2204ec9db95a7088237d4a3589d90462187c5588ac1156e2af417a8aba8883147c2a585790b161e3421cc5d722f10fd61f9851f15650fce3c6858b0af2152c296851f0767175c37f91790bd604ec9348cd3069220fa1bccae5155a2a7457f8d4b159d0d9e4f38689196507ae21c89d903d6279c5418aad159e19ac1bc42318eae147c25280bd028615e41a142298a9208a42b4851f2a320d9c071823086cf152411485690a3e54641a084a5298e115ca164341823a3822118c19d023a388a114c2290f221e548738b5116ba2d4c1188b5a845308a45ad90e70f2635ca114c2290f1e439c5a88b5d16a608c61a08b4e84531d7411490e70a92129420a87990ada1f64ae4836707662d441188a870aae2d3a1d9c7d9094a10540c8889486cf15b42a488d684630aec3ae87990ada1a34824871d242658140c8823121aa2c0a118c75d260e08c2008c54500210d0e8738549094a10542e38487285a41a4317863307e6526a1a0c441140d08a68738549094a105422c83410452083c1a183b317062de45498b8b06ce55743c7856d0fb22e3cae48191077e112c1d68fa710ae20c482384f1202e53c45c443b3868608a4115833926461e341ae82bb07360ecc54a8b7b1a0a075409a813b1e650ece543903116a10d9e19c8b7915262e2c5c981350cde2c44aae91a30ffe22dc3888b6e86870d043ca8b5a84530d0419c90e70a9210541b3819106861f6432c86830f2a46045c18b7915262c345c98b11026a0fd4114839b1992029a1b3c4a5082a225471b8b0c86870d040c887d906862c1c53b8b0f161a56bc818434383221f641a0833921ce1524b1c8a07075a0d0c54a8b9316f62e145c6879308722e4459e81d51f4e5504a00434396a20d0c5478a930f2608b21a1d03106ba4c8c5ad434186ce0d0c3ae833921ce152420a85bd0766114c0c891810aa215a41a08485151a2a2437889b313c90d065c286f10c961d7419c8a0f2bea0d022dec36706860ce48738549094a10542de8a95170a04d42ee8b0f2c72225409d8a0f075a0da42a285f310a23d4c12886991e6d177654a81350672075443a45bd868617742de8389150d17fe28f95188bbb04cc09a89e48b7b0d0c2de855d150d16f63fc89e506861d7419c848593f640c21d9c339171a2a3c482855d026a1fe450543678686439c2a484a5082a1a343c7856d0fb212040c883bf112a112c22983ad07660d9c5478b7f026a53bc43a4367841e0d9c2428a91170204d442888750bba0e0c9098b86890b1bac69888a5113a217443390471f4e13c45468b7d29e2))) (q (q (ReplayFast.packedGroup 6 0x198438281c30bb20eb41cf80b908620864132422f8f1a1e4c51385850f26286c257854b0d161d449b286ff2c66102c3388647144213e450186ed0bce0d9c11786d68b0b1bfc2a584af14361e4c1ae878d09f328ac27c8559143d13e65138a2b0e16102c32395b509f222cc2c2884f2afe176c2f092db144516161d78a071a261ddc509457f8afe1612346d4cb140d1a2e3c68a2a8cf70e14207855b026a412c36186b70d7a1b14a6a467994360f0c5114669898619a22c2c5850a71199632d852d0a52162415a86b28c87514c0e445ed8d1608841c981dd221511362ab95fe888f0fac11983918f2a0d74ad386ff056e49e42d983910f26113456089eb1b8a0aec55d8a8714f6111c6d488b30afa1f8c7e88f39029608ea226c39124f21e54ad385ed1bae49e437f85b32b4e34142ae818b056e26dc2268bfd144a2d5c5d08b1d0e2604c41c5891b24ba50142a188b30cca2fc231bc3ad2049113693c86ff0b66569c68282b7075e33dc098866f0ed616343c98d172ae2227c6ca8857081211348d486368bdb0e4437f85b30f2a569c93c82bb056e00b42be8e6e87231bfc2d987952b4e49e415d82b7136e17b41c8948b140e0d745128a0314222874515866f07160834324962511661f8c4279187032e28840d786fc87231bfc2d99279056e26dcad38dd71a0a15743218bfd144a2d5c5d08b1d0e2617ac098838b24ba246c1c888b30a86199642e89911212439c1d687ba8c8749e4ad38dd70dfe16cc682855d056e19bc1d78cf70bd604c41c887931a2e55c442b8d951212439c31bc3ad195d17b693c87952b4e3714ad3879524f20aeca4589ea868715441a184988b670e541f3803c8b470ae407441ff84364e3ca2981ff0391153616b9279072626849db947900da431c9ca831723b20c62298c4150609141e09891f88a071e343c795fd178e2f245de86eb153e56745df4419877a136a1f4cb052b8d0f46098854516c90dde39383e8861b130c37c8def027909f625e8555111109566cf81a79a5606048bc4129a6460ddc4c6827d06ba1e4c210825502520c341e8835d0832069c54f8bbb0a06103c44f8441aca22ef20d3d03111ca2ac44708559112e56d40d38ab323562ada20ccb9520622a5a1e8cb9d0e1619bc5df8ab5058a4da2186cba31816106418683d088332af41c48bc687a3577c457902f0a610c362f695e284fb0ddc1ae830c84ab04a412a8de3145626345608c0f02760e443c9827d0d2a2f2c1e88bb517562edc2f088230ab63d745d791ab0c090f466158bf7112e59446014391aca215c212ac2551bc62f2a12ac1291a120ce409d854d072200fc86b84990ae209521c8c1290a9a1c943ab89212022277c1e88419072226a212ac339073607547a44129825209521e2ce8f220e3902094d32306ee0d74094830d8c5227aa094ce3704ae40cc71b83770cca1d5c20a80a1061a1a2413d812912120eb42528793007e0ecc2a8813b073607540f586370266141a094c7691c6e092404f80a10a9a19943ab9051033a15f4037811d078a382488b812884fb09f422045078d2a18146088f4a87d700fc8e1425584aa26345cb425584aa0ddc6c9425584aa28641b08bb884ab2f9c12a83eb0f262f321f5c3eb0f262b2a1f5d0310f2630da12ac66f0e1628645dc82c526d22aba0d9c5690a0d069e37685e70c861c2c45988b110ba213c420899b1f4e168cabf85b3264a1cc425e83eb0366069a100c255181107560ea9145158107de0fb82008ceb0b3c38393cf07fd1896393843484cb024413246218afa532a290c6330c56038406743718a420dc22d7c6250aeb15d42c1c5830b0e16041d945978a5a011a291c70711b1006600c85228aef00642bb450980321422202c019080906ee00c81ba876700641d9400d8032003213cc01904f1086600c82188a73006429c455f803216ba032c01900c911f600c8aa688eb00647294417803211d21f3c01919d9050600c814087a700641f342b580320ad21afc01906bd0f1e00c83c6846f006411b43a9803220ba009c01900250abe00c82ae872300644be4387803225aa15ec01927390aae00c8960846700644af41f58032200a0e9c01912b9068600c894e82f700641d441378032251a039c0191285016600c841680af006415e4029803200a2023c01900e5011600c89610481010e3f7839080831bac322875f11462104452884f10ce164c33685e1121e471c38694b129ea01040fa869b023610243ce88530f5a09ac0d081d2808319b42f08e1726661a6a00dd32d08f90066473801b003201040218597008a04dc66f404582f615d402285971192015c00c917307a501160bd8579055625ec1c382ab00b21e640bd85750466165c2a888c9008e006c00c8041008619bc3898775115e22d485d879f0f9a04e42cd819b0706188402289c10262157a022c8c928ae244c02289348c4305ec2a888c902a625cc3d18958870f01644b24233870e0aac11983870556016431087988983020412783491c510f4e948904f01010e1eb2889508557165c00c801b02720104021817b0f12166a119c17b0aa2016446489a7133e26c44d681310a8a210a0bdc5970082010c33d405d82f63b1202cc59722e6016202dc1671b99016633c87910d1a2324020804311ce35bc2ba819b0a8a26e44e3868d119201040218233070e) (ReplayFast.packedGroup 6 0x55e93b81f280a71e3c0294095891206a404a40538f26003c0ce821101d603742c585870afa1e5c02986f72b7a24f438d821f1a4242e4a47813b02724b2c0ab808d09b6169c3678387014e0f641c9869280a708442c390b90b1603a4007819d291e0e7c15e80530831097608d8eaa80a703ac02985490a56100c263857d25ca0142029c797127a1c6c07580dd291e162c2c3857d0df2100c36784c706860e1c65a93b702760d14737893725ca0f1c8c6848900a508460ce80eb01ba523c1cf82bd001e03a42c381f30afa1a5c2c586f909b6100c36784c5055608cc1a195bd09320e049be9648801f161c0074053887a140a007c57d001e067407580dd291e0e7c15e83370d2e1e4c0f982d72a2e0c0493b875b291e014c20f830d0932120c6b383a707b107ce1be809505b9003e2be839f066e0974295819d01d60374062948f057a03a417c93b7217204ec1a4834b069a24f41cf948f0e861e3c2c380530f26107c1c0817b0c8e225412281c904b20de41ab967d03e640e41fa800e83e7242c10885cf001f12647378e9f0886402c800900d1e3207cc00742f9873e0cdc3a4858709b5097609d80e9073e0cdca4782bd0e8e0972138d19d0a8a375a12ed02704ba0c0418187970e36523c2be87490f2606a485c848904e24fac21e85031cc909c649e830c84bb04ec9a69023044e105a11cce6d1cc209c46cd4237843650a410d81a927a6513c071819d024a59d49bf834f046e0c7436586d9268108de47d889900fe0bec0d2847c835306a42958490835306a411c932704ba12441988236835306a41d9423983520ecc47d825d264e08de1cf86428353163422784910eb606a4a8283790922113c12e9327046e1bec17d42378922113c0d4821b046e12a412e932719ce54141ac9493047243644fa42378436113c24881a92a0a0d64a9b82f9264e0974ac4926913e906a622784912892086ca9b8ce7264e097449181a906a60e0c29c85b506020cd4a498237049e16622dac1a904360d4c181813c889f12443a388fb264e0974101821b2a6e0be42c6853919ce0bec22784da8403080461345738ae616d461d468d8e6e23046114491a892086ca9b84910f311a2e6708bfd17e22aec60488231835067ea5c8cab1b0e059c0cf467997222dec5b08b7122aa2e4a2fcc0d50bf22c02323d2ef1a5e22541de457397b2158c2aa8ac687870f0c2b085728c7324ec51446119a2a350c0b18d5880f30074011872700f117b61cd869129ce0c742e987d48bb317642f6855d0ac62caa2f6cb330aae2cba2ecca8314fe155453e45d5810a4edc23a45d3851e4e5a2dccea71cde39ec69c8ead109a0fbc0f8802b292116665158a251442288c50e86792569161632789ee84c71c4c25e91f3113a1d94308861323a90876333870723f6098c10e847484c7199c8fd8263013e015cabe41e3a5ce137426d81e30ba502e651b80b914d9160e2ec943f0ba9159e33787130ffd148638381fd074914660608683019d144627c8e0709a1142e47785ec8a0733dc5fe44f99b3e093a1f2c6ab07c9032600280c889db00146cd44af892a31e2249c3690a210d060928340875715141d544918eb613b2238c63b0a4111b63ab880c88cf130c28542db85b6008c07a8d5088c718f457440b58e2e02d2228c11b0a3111261c9886c85c7202c1714431800a1b6a18fc6cd0891091e123831e881747f423643878da21b7437286d909860d1418d4357898603e2199c6cb11e10b762cc8e848583199c3ac87d9028615b42c194c6811700146658c950116335c0ae82c0811715f42c68c951a1a05dc31c862f0eb6121c680845f01162b4a160c75b06650ae61c381b0800b001415c81430eb6125215cc0051996050a125c4990ae2159a112c47106ae14841124149880e080c4c040f389860b72069c4071391001604083671c66037469b8e1b005605240798e850b163aac4c3819d20be0e7c11f857d0b1a1a5c75284e901a60fbc49381ed03e2395c736824b000a0b0415c879511050e7e03494da86cf047422b42a19d2238d40b88e1c84ef3284720426b99820996132817702e636aa132cdbf02fa3afa117cca302be05a46dd4219875e2892108d47b1b5a074a0e1c197110a20620cad0ad143902e605c8a2b045e124451440b98f1e070c1178a710172154450d84af032a281c2b58a4d0432207485d821084331544205867108c60efc1e1901114cd06560ca856b149906563a78551081619c4323819514ce124c1e18463103e206c848887b211a09ac34f41958aa21c743438195109208468508a56838702e41178a1b095e070c50382110aa2102c10c8a6908a215ac52742198d1e1544205871d032a21242b58a5913d6293c2268218842312bc50d8551081619c4323856b13d60844452889d1042213c87084630d360efc2ed85e12a562924aeb8a5284231bac10842199342140a0e1c0b90aa2286c0e186eb13d602bc233881d0f3e0846b168a1e838708bc51440b9895e286c11780b9084228a4513893b0f5102e605c9321144502e6509868d144609a420586470e3a1a1c909838301720a841d78a29144e48bc37585b914222884382923903860eb42ed94e910fa20543cf84312c46024410840b984261d5420586710c8e42243e8887d10f61fec40a901b0fce1644a89827714420d7429d841d039e)) (q (ReplayFast.packedGroup 6 0x41e196832f008d040ea9785d681e70d0400040eb826238d204cc09915761e5c0798771156a040c2ac85d71562043c55b85750e0603ac90d410381e62af4083809915762ad408d8ab32582040a08dc0f3157a1c2c0838ab502362afc375923b025612bc3ad8abf13d603cc55a831324f22bc46ae8a86823702643ca8aba821f026455d8795157e041c0798ab50de2481cb0988a511462acc433884109861e5c2b4952f157a0ddc55c410793d6026455d8ab50a8a040a082d2fd23a503ce0798ac082071e5455f40f381321e4455d40eb81322aec0758791158103ae04c8abb0f2a2afc2958abd0dd6147c55980f31569026604c803f157e2ad40ab8abf01322ad428f852b1566000c55e92c11581026655a8105157e03ac5598099158219bc87688af2176040c55895bb13d5040e04c8ac1020a2afc55a80eb0bae14d45578ab321ce2adc37880f3936627aa04cc0990f1e2af2075c099157a1c6426180f3113a041455f8645020603ac3b24103820a040a079c10501e6040e55a8157157d03ce80a8099157a2ad40798ab32a8e040a079c099157a041455f8645156a03cc55890bf02071e3c56040f381322af438c84c31062405437c8105157e191455a87530f1e54bc0d98ac115720efc1e490cb0b8a21e41c181cf0bb6040c24290e7155e043c20681d5281e04dc348820b016e0a7a04cc10503b2227408d904721c2228c42088a5109e219c55f86eb0c8a2ad447288e101322a7c4f58e89095e1514017884b0aa20e0c9098ab90e1a178433685c3296253d48e381070445026608281d911462afc3948ab513d6151404c854901e62a5c0d18ab323562adc67884db075a44fa0d1c6eb0c8a2ad43a984bd05021c3c55882e321ce2ada079c099020a2afc55a89eb03b2227408d88a310821ca437586450e0e0b440798ab305021c3c55890e7156e33c42e84099820a2afc55a89eb0a8a076444e811b21c222943f18aaf081a02640d1870705a203cc5598635025643a4a5b8a8714f606fcaab41a3820a2afc0ec889d02362abc04c81a30aea19a2087c4c3021d068e55a8abf155e15040ec88a510ce2acc0d182e683b32afc3758645156a1d7c0abc54513d5046e560870b156a4054418954d2b9e15442eb8ab1098654bc55c83e109e104163c98757156a2af408284af02362abc2a793230f1a2b04094837b0626566c55985d7156e227c3b3840f075a2424558411b820a27ac55a8543095e1e3408d8ac0820b04142a58446820b04143c68ac0820b27ac09583eb2ca2216c0828ab282372ad45359651156504163378ab51a2e227c557840f1c6e2ac2075c9eb15e20904744400f8246003a04cc5510ad62ad48aa8ab280a7032c0f88052804f009c9be404f8b0e049469a858d013204ac08e89eb1a3a34cc1f7857d009e1a5a04cc09902e615f469c4099823a347204ad14d25464de4143865b056101de16c81d880c32e4c0578c5480a709cc154400784ca05fc0c081791b41000612180610b16014c0ce80eb01ba523c1cf82bd001e03a40008d3302aa052c7408e2f1cd23a8c6cb8e751e2e07c403b8e8b04e6060455e8a870fe21cb414a81dd0d2a18347544001848601842be85870b16055c0ce80eb01ba0314a47839f057a003c074800708be00040aa814b0856025411f8e771ce21f0c78b88251ce61ed40c093c6812b117c04a8e311d0639ac78b8e8d04e606045588a872a122aba04ac02b08be00e408d83ef0f86524441381f103ce07b48958e5b1c9e026411593548003090c074800f291e0e7c15e819d018a03740ab8061000e117c01c857d0b0e162c6938d351a5207c408d80011a3e05dc24f88e12945000669a811b1a4e07c401c90b90002139452e85e311c206046968f1719ba02549b282fa80030fbc22f803924d234740be84e9000223b408240079a1e162c015814b085636246cc8d8f1b1a046c0f883ef000e361cb3e84e514ba44944bc856511c9090e030857d0b0e162c0ce80eb01ba0314a47839f057a003c0748ea71b3a34e401c8e7b1cde07c434b90b9137a00ac2158ead0b72116474f8dc907a90186030857d0b0e3ac2030c58700c23a3c074800f291e0e7c15e819d018a0374075805302ae162c2c3857d00c2090c2eb84e505f203d48ec82590302366a12cce7904ba09646f38e031a3237fc0f883ef005623949b042599cf200e412c8fc91afe400c0f882730fd600ac54384510d2a0a540ee860d2011096612e8d3708be00e449e802b278e1ee43de87b5191e1fbc09d93b7259604e419c902306960c641868fcf1fa617cc2e48c93051609641c7430d84e60e3217cc72725660c6a121c4310bae13b47368e8f04e606043348ab12a122a1a030c57d0b0e162c0ab8053033a03ac06e80c5291e0e7c15e800f01d20184218823f1d5613b47368ea504ba00e40f883ef048612643348421292200ac69b42438b0e162c2be942d298a19a42eb41cd84861262030c57d0b0e162c07580dd073e523c85c8f17061a0be40308795012a38b2030c79926ca018448a82fb039a111496d8d050aca3712186ce792172031412e830d0d2a1e5404a8cdd1cca3f846f88fe303e200e433f430d8f324d9426d82fba6460ef217cc45907ae116a0abc57d02ae0e7c007813b276e084686a89290bf9055e3c6857d0b0e523c1cf82bd02ad07ce6e0817d1d85) (q (ReplayFast.packedGroup 6 0xbc339864500aa287c02e88a5113a411c93284ef083a0b0450c405d802e1e34b1191ef083a0b0431c405586d226544c7402f84522d3c5a8959d1695000e32280990e42000c339805500ba2efc5fc8beb2a5a084c1c280af0ac22e7401781130d0e131450f85832bee073cb17405d8dd6191404c805d177a2eec1408a1280bb191410983850cf60f2c50d405598162f1c33d8bf2800719143a78003013201546058bff16b22f1c5f985570d1e0e64a6580290ce2103c60e844d0b262124429820b1aed015600186eb00aa532c0148551005d01563228b4d169e2d441408a06805f1bac32280551786301c0178a2280ab1bac322866d0bc201545df895712a62fe45f580d92ad501562f086eb0c8a01545de802f14390156322809910462eec0178e7c808700f400180990e421e442ba878d0f1e30a40218b5b0732532ca698029183e178427940438f1a00f46008017179202642ba8673027612bc5148c0d0aae010c19f835d083a01545fa80af0f96054c06440558aea1e342b682c11eb6150c5f2404381321e3401e8c010aae005c5e4838504d21e443fd87fd0fd21e842a9850717ea2f943ec82c101564674957403d8132005c2ba878d0f1e1d642b594cb007a0c4c28f850f077e010c02a8c2916b62e941628c0d111a1fec4108867105613c45fa952f183d01562b5851f0a1e0efc02a8b59166a0b149fd8363114a2274433904709e22d549098383067a04d45a8405591762e8c375838504262e741e58a1080871d64189878d0aea1e4400b803d0ad6532c04c958f16ae2e84a9686510c962f848d58c12807b15aca6580990eb20c4c233851f142604ec000816a8053512c80880cd0e06445a00dc6450035005e3c68575072a005c191803d0fa60b5c3c8878f0eb2010c90986870af200a4a8b80f524d242e49658e4d00de018c1a980a723be19841c040298eb21f4c2fe81db10221c8438383ff00de16cc343802909b5010e3c68395002e0c8c01e85fd0fa60b5c390875900aa1e140218045121608641cb404385ae545c07a8043251239348df918d027e0e0202ac78d072a005c191803d0bfa1f4c39094cb24ee010e934806d114100f62fe87d3249a15ac08594812426435493b94772596084448586230c9a07e413084f680671804135805d1b85005e01982d1072a005c2be92130eb21c84089862124ee00f46a8801f20ad00f616881b12cf900ce00b857d0f221e343c7862121aa49dca3b8623073e52fca55838104221f4c2fe864d0355005e0198017072a026471e8e7302d2363a019c017072a00f4021856d0ad621848dd80330131010e03a9276807b532c93c924d002e15b471d91a68067369c79d8eef1ed1005e00b878f270a0b5c40880330182469c1cb4033802e1e3416b83952a2e005c3c787910086181c1ca80330f0a425c2b5857910220b5c390938309c607ec02a88a103b600a6390875923ce477ca9585a70b560a2c01e821f074600a202ac57509b5010e01987850ad615ec2bc87910f1e005c40882d70e424e149c183950aea1d6410d944906b642e48d3963109c60f5449f8ca9039e010c93d88592b5204fc4d08d23011a507c41a842106be015405889eb0dc603e665085e881631ebc71485ee80ab015461180b115ea38a453240b1816227ac52a8a3f0e2a292a058c7af080234ac07b85e50939010e2b5878f27061e4440882d7072a086c1ad90b907aa1c842719385234e52043c2875910ca52248ef8a050b2a3932019c01700861e3c1ca900f0c66188c90994cb24ee0b5c39082db270a4e0c09c93b700fe3544a8e81d10065010e00b94770f1a0e0200bc2230086005c05894cb072a480c3c885750f1e371415d89eb09a2521ca3593fd0b1e0f6c2668e9a816303e402240178086088c00b8075a99620448dd404585a20bda00bc04301f2088c16883950f2215d43c6804505ee0e5490992030e0e1e442ba878f0eb258c418394cb201e51dc0df832d0576188c1d9864d20421ab412a8016808b532c90181e6808703e4111839524061c1c19c87910aea1e343ac87710af61e042b5821f008a41d409c928900fe089c1178269008601d46508d8a80eb389c13b4043843e04e403f80c700ea27aca468d2b0162010c3de422f8576079c4f58dc509a1089eb1884f683cf0aec13781e70f0501163c0804481f3088c168839524061c1c3c885750f1e1d6407c92130d0e1c74b0390552c0a15e410f817b2596029c2d884da81f30e5411182191216089c3c0856b01f20902113c90b1e7a41d417785fc8433532c1ca92030f2208843479485037a15d42bc8781048205ec26d85b10505005e50382190d1a005a111c39505a20d6c1cb92030e0e1e442ba87590446089c4089204844f0aec144859b0656369411782191f65088e1688397057627ac6e2948a840b05cc0bb8db282d717ac1118c0d040a05dc0b0816b000a374a0b5c16b076508162f583b3040a05ae2a38bdb0a1244740b542238262156c10285450a862fd42848be4840b00143a28f2c83db020c25641e784e208620eec3ef2869076610282be837f13d431241b3924a47e20d1c7b32791059e0b38d3c819b1c743ac83992022077496d915d1bbe0ccca7180cd27e5055e35086a7014d041e08388fa826f1d6c8c880e105361462083c4b7096a041a08dc75b055e089c014410f95be) (ReplayFast.packedGroup 6 0x33e6c581471b1103363268d2a8193391c0a88d348183004c606405f8a8a017a05ecc99000102c60c99482814f0894275409382f61482048c20d0fc6108c11d407580260e0201fc9a1144500b682285068027004c03a87950aea000c3c980910dfe0adcad3802d1856303c591803f17ce10340538c190cba4d94515854301260e442a6946b1ad9029e601870f181e12f43a98ba70bce0b8c423887f10322d7493c85d72bb100fead38b23056e300c5d3866326460d741c893b70c3e561c60c87e11a9a2d7442b8531134220c4acc8bf6805b02442ba95a7056e004c03a80030f26111c095802d17362ffc58b803f17b2175caa688b3276e217430f8d4d17f500fe5fc85d703662872016c0750cde02443ca85752b4e0adc37f83390026000c3c98713007e2e74605895712a62c6437780a717b602c4ae58c052cde353444888bf0dae215c40585150a260c9424b901510fe1e9c84d954d10321fbc016838c81632c646058b9d0cba175c50f954d116615343f1955916a1029e04885752b4e2c643c98c0b00262e7422382b700ea000c2eb954d11664edc42e861f1b5d00fe2ba8091088e04ac03a866f2b4e004c3c990ed11662174304889f081e00fc0538be3163e2fcc87389090c6e305201fc6ff007e2e6405e8b96814f024437f80750aea111c09586090ea212f433790ed11621c4c17180a70aea4d949ef8bdc814f1d4425e80750cde43b445886ef0e2615d404884470256227c30d888b05920b1c17184130812184c30488411166213c43395a70dfe00fc009876b09720d240538689016202f671b885b268102c64a48945017a2f7a053c40f2c9a185c5f640918122029c0588bb8817b1bbc38585e109e21ec4a5894f52afe1cbc1e081e5064e554a058c07500062f2c3378bbf1426345c22040a78122004c03a857500061e4c05e80a718562e9c5158be7181e0b143778133081a0264b288c030e1e12f42ab8d62814f19bc058870b014e2e7450f82c526d2026205ec35d2b2619da058cba31816289c1b080a7a0620262048c01300ea15d4001866302520dec8094013859e000c4c680750f2a1e4c0538c2b1646192400983750b5e20b4ac38c19045a206443f82f3056e1c3c6014013814e000c60787930006029c61582f518061c3c5e5898d164625e44ba809905c201d43ca85750aae04d401f8a2b027610cc1b28be72b36561c60c80b10a26145404885eb00263d72048c6ed041e01d432480030af615c405e890901220eb47d3810510be1f94153947281631e542ba80030f263d5c7ac88c50af615c430283ad1d2e11b2053c099131a01d43ab80a70162030406488af205e0c4c5de8b1720762872064c70b213655341c4855d177d030605387930eae0302058c075131a1e542ba87930eae0dd438089d90b5e20b41c186230c8208b405880c186262ffa058c2cf0e164d8c45989c3109e2fec58d87271032177467040a780ea19bc04c82cf131a1c1c3ca85750f261c4c2b1877511661fa442780a706ea26dc38089d90b5e20b49ef812b0706190411680b113862c6c915886f10322fb40e785db25a63382058cbe30c12302a053c0a70e2601d433780990ac61dd4457902f131a1c1c05880c120762c549ef835d20622c62060c0750e0e286450f93df06ba159a058c0a71772284c04c856300ea15d40018793007e566c5df849503d6227c1d6840f12122eea053c0750cde029c6e58a12814f01d404c898d014e287c2578608814f1c4c33785630eea22bc817903b1a2e2c6203ac795144a1e5403a8bc50006309c04c80b117420d8405340b181321e5403a8bc50006309c4c68b1d06ca029e8188c0880eb0b5c2ba80a701621e540608be1144a01d45d080a723622c741b5800304020264613879318461c2c4b1812b18124edc06495450716083445988af10ba1f8c85d890d007e0adc30f8bfd1826072c0da864f230e409437a95ed1f520a8c1f68515193d03263ca80c117c2198c05391b100ea1e4c5ab851d134214c43b4854d056e1a2a060c795014e28940018201184e1e4c611870b0aea03040958c09013247e420685430f42482c45a838b0bed030616b80b187220d52053c795144a000c10080990f26308c613838324e622bc85d80a717c2141c60440a78aea029c1c89322814f1e5400182010f26308c613838324e622cc3f1839316ae01d45d085750692029c9918be0814f4d946098a25084a569c58e407580061e5461387510f26308c38585750e0e26341ba89d90b5e20b49ef8b1d0c82304c6b98be1013208042c8867d0a6e1034604406380c6195462684e718a9018e576828d160101763ad82d706b218ac319863d019e121a02ac0030f31010e8dd8004807b151409891b716c900be2c784dd0d8215c2014c6970afa020200bc43709b5004e48a94e30339000e01e80990e42005c3c885750f1e000c611958f178a2ff43758c09026a155c0178b570d1e0e64a6594d30af22fc4014840f0d16306c9a2801308d100be6048213070a0f2c5124003808600f404c8721002e1e442ba878f0006534c1c1802f18162ffc5e3855700aa1aec9118a26805f1e3c2ba8791002e00f402180030ada532c04c86eb005e19cc02a8bbd177e56745dc90e705821f642528bc11626398c22582a52a69015604c803d00861e3c3c685750f22005c001856d2996))))) (q (q (q (ReplayFast.packedGroup 6 0x57c2728a13143e18b40508a252a8e191429a88af14321e7c9fd8a11005e2d7c5109169240e0d7429f8523236a289a017c0030142287c5158a252a8e22bc3cf902f116619bc272862d02be284c017819b1406098c65385330b8102860018a1f1456284c050802f01a502860018a1f1456284c05080d3a06227aa050c15f000628ac50f82b3042e196c34284bd09ca18b43898a1306ba07ac929930504be2884378914b23ea286429f84b1043a0284ad285790a5a05240698cea822b47fc08a4223800628aa10fc7030776134c1d484d880ab1a5402a41b9835e06e210cc7430655084609391bb06b506ee2a481ba841f0b5407f420d8a56216c201405b82fa016a093c2212409011e2038127008d082e648852f1e85004e009822680c7004c0314201802617e20fdc0130c7107e6009867880c3004c03040b9802602e20f5c0130a75079e009848e83cb004c4b740d5802603520edc0130911076600984d483a3004c1d841cf8026545a0e5c013127106d600984428367004c8ce41b1802646120d5c01311a5015600980548337004c1bf418f80262f920c6c01316b5059e0098b3a82cb004c5384163802629620b0c013149d057e0098a2882bb004c534415b8026290a0a6c013146d051e0098c1e8283004c53a413380262e4a096c01318cd04a60098c40823f004c61241158026298a066c4e1019a05840b340cd9a8e056c6a940c580260df2055c0030f160a240a180cd0156031491a80311c2a3a42066c01307421e2c05580c5246a033438391b5074a047c18582df083a19d426482b909ae0152055c0ab022a05b40bc8f20822b3dc40b08f3e819b000c3c58289028600c421d40c58f160a240a18031002614ec2449293142502ae7ec8f4302be3dda021c39b0d0a085c1808298806b0c0c1d2402f80261072006c00d013100560218cc5029631f2006c013001a15a400a802f0aa24b1c0144015802600bc00a857b0afa15e42b4800d006a366c724815d1c6500d600984e50156051c0c7818d03ae03140678035036102ae05580c58a02337a055ce21026204bc8bb9279179d010e0a38042805f005405580cd002615a42618443084204ec110857b0afa15e42b5800d09ca1b3c26d811501ea00bc65483f5063e03dc0649125018a469c3014115802604ec09c807f09160152066c013027615f400680cd0c9a03d494484f91b3605a472440cd8026005409d857d001a15a4066839304dd033609d92c709f2386c0b28e488157004c006857d0af602ac00a813b217224f42bc85690e4e1fdc06c83130136428c9c183d68157140432680f5080203dc944845d0199010e0a88c7a802b0054004801316a215145ad40358156075c22e8deb22ed005600980090af615f42b58569001a15440218d9b006a066c667850103ae01ec1ae801508ba37ac7c4401580262d8c5b38b690262005201ac013001a15f42b480431b3600242bd856b0aa204ac09d80350a02193426f840101ee093c22e835d16c62d9c5b48dc7166d00d600993b7027604ac006857d0ad2010c6cd808b001215ac2a8826f0b7a0e0c78b84f900fe068401a80e5022a0dbc59e8d7b16710456009806116f2589c86e40e580262d9c1b78b36806b1c1c0fe81408013004c2b4800d006a010c6cd80130ad2003401a80430afa15ac2a880af001204ac09781310336313c6268bcf24b2137c4579629175102b686d92588013004c00680350afa392400980ad015e003401a857b0afa15e42a884e5031a05a40b1800901ca0fbc28b883d101e128434a8114811724f404541158026130c201805481cb171c788813b0c9a13e2004c0130ad2003401a80430afa15e459f8f1500120c4411c4035802615ec2be85790ad200342a884e502660e0c0949259116a1f3401a80e503560454095864d030a32a405780ad088610848928e46822b004c2b481ab258e03942a8800d0afa15ec099812924b222d43e68035115e1e7c1c1857909ca04b405780ad088610848d58115026205340c3411583063cac08a9124830f004c6269169189104b692c88b50f9a0e0c6db81871ba204b408a83ef227506ae009800d0aa200a4009800d0afa04cc1c181aa81cb004c09983830afa003407282fd035713e409d40e58026054c0c6818f028e154400685690afa15ec099812924b222d43e68035070615e427292c701ca06ac0808189015e06c62218421224a38c20d5c1530ad24b1c072857d19bd039678b864d2c2d00d6722814702a2054c01a81d71e2e094c32683f8806b4b1c8dd8d4e8033004c616400980260e0c2be85790ad615a4006839b0eb60b5c00484f921724edc393864d01ca01fca1381a1003214340d5803503b2215456f40358e4e1e5c15a9105079a00d20d5c06f24f6149c1eb86af07690026009856b07360b5c2be800d035600241ac80e51c5506ae009856b07361d6c2be800d010259cc07282510d4a102a099c0130afa15ac2b4800d026641640d583c50362033a0d5c0130afa15ac2b4800d027606acad584f91a5606c61c580af17ed06ae009857d001a513c2cf41358d4a1aac1454133802615f42b58569001a04d400981ab09be04cc288864d1ac106ae09d816b83aa0f1209ac0130ad215f4094838b001a09dc099d2c723760202094c0130ad630b42b5810b8a8a303a082c0050335036616b83930635) (ReplayFast.packedGroup 6 0x12cc2dd93a7084e2f6a073c0990166010402f80930452268410d902306ba154421787d703d609ca020c9a1016602643ad804104f600b6060855d028e063c016910c80830154052403d800600f45ae80410031029616b821b06b64edc811875b04a609cc12f82750516082405281388083268400180b3181e06c416b821b06b604ac811835d0132024c3ad82290a8a1d8c44e90e128fe0f445fb897912ea30ac6108c030d22010416a8050807b086c81180b3001a000c1918551181e0b5c1ad812b06ba0264049875b01ce03e413d801904521914370803d17b103e60998b9116e2059c11240e7843602cc0068003064615443ad81eb04da09cc0fc40b380060b5c10d835b01324edc85c81370aa215dc0fe8055145615ec2bc857d04a609cc5038e5d0cfa496445988b50fd21f3407380b30ae2046c12e80fd25ce05140f182da8167281c2a882d704360d6c85c93b70256408c1ae80990eb61c9c2b4941f016609646a882db020204240c481e1015e1ba451d815b0dc228b2073c27304a60b5c10d835b276e408c04c875b0456108413680e70ae204e439381a101ea0c8416d839d0a1a09642e6830701f209e410a83f12b5649b430841fd826e01540f5c2d704360d6c9448577276e1d6c12981fd0612029209bc2d704360d6c85c9023012604dca478213010a4d1ca038457027207ac09280fd04124872109c137073e024ca5f82d704360d6c9db8a110256408c1ae800301321d6c02a82091456094c1398a070426390c4658246826f0b5c10d835b276e000c0498a110256408c1ae80990eb604dc02a82091456094c1398a071cba232c02d80f5048f193409c8295058a10ec51d815b1abe28b202dcc8700b6384a09bc2d704360d6c9db902301261d6c0a18085027203d402a820904a604dc2c789e103fa18c42df8253063237e417140a58c62094c3ad81430126086c8ca80a505e609849d3829a83fb086c3ad82b704ea084204ed44f0aea514c10d94290eb6094c140821b058e091c13c809311d24e9c059817b0eb60d3c2df809c8127086c1b9805501260b1c47d94b704360dcc83a87070eb6216c0fe409380aa0994059821b06e641d4a5b875b276e024a196c30311f50c66294852d0565035e91294051056035c1f19076803719b42f0801a85bb0e8404c40c5827603120d3c1a72919033e0678d9a83cf02646678d9a818b03140f383190aea01ea0f3c1e70afa031474381e70632026416e82970653047400042dd83ce0c641948cc71b7a050c2c382dc8653079c18c809902e6000408e8e10852f05dc0be8ebc8493049400040258cd24874012933a832309240c8842d19760a5a191c00d0ae10c660018a130132057c2498628861b14ac1d941bd837a0f4a0a4c5eb0d2e0e7ca4782bd02460522185c54501150a3603a902684e320843f4828d04e20efc8e28306817b015411740ad817a02b2071c0e301590c1e8a980ac85ff18fc0564043808602b209ac135015903c607880ac85fb19ac05642fb8d2a52aa083c1070159055e0ab80ac8237046c0564137826e02b217ac51901590bceae180ac81731a5405c42e7aa7a02b2171c665015902ce05980ac81cf039c05642df89f602b216cc5cb01590b562b780ac85a7114c05642cd89ae02b2165c4cf01590b2623180ac858f54dc05642c5891602b2160c91d01590afe1f280ac8577446405642b988ca02b215bc43f01590ad657b80ac85670ad405642b185fe02b2157d64f01590aa69f880ac854f0b4c05642a58bf602b2151d16301590a7e92980ac85375694056429991c602b214ac2af01590a36aaa80ac8507129c056427584ea02b2140d455015909b613680ac84ff50bc0564279a7c602b213bc69524f5028e05180ac83671a540d94273a23602b2138c5f5015909be3cb80ac84d71abc05642658d4a02b2131c6a30159097e34280ac84bb1a0c05642598d0202b2129c65b0159090e32c80ac8483195c056423f8d2a0aea11dc2b3015908e625880ac845f12ac056422d896e02b2114c6eb1af9059e37786eb02cd089e1ca81cf85ae073a112c6450079083e2ac8844821f0b3c08740e78cce039a104c58704f103260648eaa8407000c61541ab8a9217fa02dc17f00b5002e00581aa837b131c10740478412011a08fc3730935039e0108404815b02b40018c26815b02b4604811f013228941d58c23026215142ae945721b61e84886827e815b02646048a250262047c2a2855d0159016681981bd2326080c1dd865f0d62136c263840700b246a422a80e70b2d084e07a80fd193a0c5c5cf90c4840b1c2c3898bfe83ef0ca40fb8e1883e7050c018407d80fa06a20f7c62f0c765982071c0e308fd02f600684c30cd2486c97384b10e0e02f41d941eb8eb6409c13d807480cb01940e740518e4e014426580f500f209044f041b78336090403a400b80162332048c673012100be0178a1c82930b3c0ec83a481a7275c10281f2814302847968dd302ee3e5a050c77312d100be0018a1302be28ac0178a070142277450140a1800613943168a1f005e281c509815f000628ac3898941115e40bc45c8a110f3e42ec459885d116208ac33e82131186231c3aa84bd214228645af8a210b22192c378920710a62464445853f0826104450d82cd05961e6cb1c87db075a16842d281ef036d00be0018a2b0e26)) (q (ReplayFast.packedGroup 6 0xa1c06f805c80a3031403a830d000100c6025800b018a050c04c8051015600c418783590436076c001805b829e3a1a028c0c500ea00042af83710b1d012e00580c50e8200cc857804b06b2029c3119191018a01d42bf8001140a02fc29584db18ea100a025c2d70189002e0a187070aea0204017800b0b1e012c00b846b008a137402880a707cd014626e84db07464e7a00bc58f0286020404c82dd01de029c311862b002e07ea025c5750016163c8c88143010200bc38384dd0556015415c400b8aea050c040802f05a21c1c02580b124f21c9418a8cb300160d6a025c57502860204295802f296e026416e80cd01de280c025806901c2037c0cc823504160d1c02a81fb058209b416282f30be2142c061404b81020264077805503f622f4169403b82261c1c6f7831103dd002e319863d00164812019c6330c7a049c110800b88e21202003c007006500261378001801600241c9838300060264049800102560d248dd803b0096016c2ae805080b70184049800300120e4c0058001069246ec1c1812b0076012c191809900b6437445a87cd00be02bc0c481850202062c0a985750efd017e0c6836f00be2ce202dc0610126000c0048393001600041a491bb070604ac01d804b01ca495445a87cd00b6000c2ba800b012600241c18393000204ac01d83231d61016e001857500aa0184005809300120e0c1c9800102560d2401d83232376026410d815502a606d40c18101033e016c69c40618126000c0048393001600041a48383025600ec1918e8680b7092411b8265063d012e0f28c0f0646026402a857500d63f9c6f9854500c100ee04c8a07087628ac5088a2724b222c442088b31042016c50d870b24b222d43e680af031200eca02811924b222bc85d88b31042287c461840f01ae4d14025405b8dde1c2c3998a1b143e230c4638327064a035a01ec0af1435000616b821b06b2002c00483930706000c0498575007a0c8c000849901e613e428f83fd2b3e19a2000c75b01260b5c00180090726002c10d835906ba0e0c01e805b064615d402a80990bd64a3c1248001023a1a5c069825700c6151460784db0ef2020c0f688af02ae09643cf8ddd22d2061c63492e721e6479c1e18c5680c70c8c04c80eb0181016e191805504a615d402d80630bd600041a0820504061c3c096405b8aea015404c805b0e16303c098892d00d7126428f80ac80b70c8c02a809918561c4402f8c6f18962ddc12c80af0aca02246ce403d80aa094c1ae8a070876088c92a867d116622bc3cf803d0d6a08c4385871102ca295c5208a670ec245a4207861504e2298201ec22308764954457879f11622104508835d1436289c0af86ef1ad645a40fd81bb1441008e17d8236801701540054019981e15142a18128801700642be80990016086c00c875b04a60c242bb82cd04da15e466f800901260d2482b891f03fd002e00c857904361d6c136825d0aee002416b831100160a9c03580228017002418180190af2045c188821b0eb6094c184822f0aee0e0c16b80c709f2002c011c21b0eb60adc20d826d04a6006c26d829513324eba005c0090726281c04c80190aa2088c92c88b310ba024c10d875b04a60c2415b84730622025c18a83030af2106c117826d0aee15a422c806f00e20f7c9cc810d07fe008c0a287030392002c0fd8c81228e3a9200cc055045e00f41d9852900060154117803d0766097410d875b04da0b5c00483930032048418a83110aea094c04c82b3013a09e478b805b0142050c17a820705ce01a417e860b133216b40c9829480b715d428f802783f617ac10085470ae5006600183b30aea094c00480990126086c3ad805b0286006407d80ef019a0b9c13c80270a3e07ec4b3814b02a210a42b9405b801202646b783490632027201ec0090726015410d875b04da15d4117825d04a612ec071858b090600f4173827f19b2136a01ec0090726015410d875b056e162c12e82530976523c20d82cd04d603a42338575045e1d6c13682df079e006e263921c80330d243ad814300f90026004801b04d20b5c10d835b0eb60064393952f05b604e402a82cc8033006400480b305ae086c1ad902301321d6c01e8577276e42e402d80550af2094c15b825d04da07ac0bd8e2909b6487412883b90569016e004801b04d202cc16b821b06b61d6c07a92690c9a3934944851104ee0ada01ec01900120b5c10d835b007a4e8c05e83b2807b006400480b305ae086c1ad90230006024c3ad8055041208bc85c858f13c21c94ae282a3028610e200cc01b04d202cc04994bf073e000408e803c8013024c00180b305ae006c04c821b20460d6c00c8009053a0e2c74880b30083000c191403da902390a004c09907160b5c1348211007a002410482550c9a016a01ec727297e0004084831a8033000c00c803d0006042c059403d8126000c16b821b06b602645fb82290256408c1ae8763113a4384a3f8c0e803700f400d818d007a006c059809900be2d4200dc0b30436408c1ae809901262684020822900be006c21780a50fae01462b28bea80371a4407380990166010402f80930452268410d902306ba0b5c1ad842f01f21f5c2598051180e302c246801a81f30b5c10d835b276e1a443ad827b01ce0264059804100be2684811809305aa0adc13980f10476082402883dd0286) (ReplayFast.packedGroup 6 0x2842018c223005603141378707144e1c2c3758099095e157491d851f0a7e486a015c003005600c450e857500aa0264017815f029e00d4a5b8a0300760164111866f0e2628842c2835d04664a5a01dc0310132053c0af8a19145614d450f4035806a07ec09580310132053c0158a1d02be15d402c82232b7e22bc3cf88b30cde0154295802f144245a4378835d143e227c204840f1436129401d8a032a22235201dc21d18ca047a01ac12b006202640a7815f1456210c50f403180aa28ac018809b0a3500c601580550a4a1bec2ed8331145619bc04c815f01360b3c5098049143e18a4501855d06ba46e43bd82f103722882015c0c5006a00f4503802b0062058401d815d02c6000c0a095471166219c01f80b902b6576c08a8992807f000c0a0875b04f60534a7c860880770314001802b028200c40b08713007a281c0b195470aaa12f44588833089100c6062803500620002015c03d140e031401a875b005609ec1118a19143e00ec29a402b818a00d40008031142200ac652889d202a088c0ca8a1a807b00ac508822302be329444e9015013212fc92c403580aa057c5088035140e00ac65288a5109e1f8c3a78a0300ea0ebc4548819032e329c51085db035e0244a818a18806b0a34062402b806a088c015815e8077157404c403580aa00c62ba86ce805715d40158a1d0e2603140ed821b00aa19bc3a8835d00061d6c50885d7143e1dd42958535097a22c44578a192176199c10f90631442286c403840f058649c2015ca11143a1c4c0ed80030aea0154379866f1446175c50f87750a5614d413e88b314320b9442e821f2a1e2882013c09924b2443401f8a06804b097c11d8d7104e5008609d8004802f09d423b82728017026c0624005800e0154005813d00060012005c02b0016026400b8329097e088a00bc00b002e15d42c58026800f002c01087070b1615d4012921b000d00960158021006215d400b809901a60c4c01240318006002c06e819d024a0d9c00285751c1100160028031005500861378099000a00ac0bb800b006a0d9c0104035818a000403a81db1b2100c604c814f09665992015c00b00560474a47839f057a00c450f800b000628ac0af948f005604741cf82bd06ce30c401a809924f2281c92c909d143236742a492e5295e00f201ac4af000900ae04c82a10056001404c8d9d02de3872015c00b002e050c01580318b0e1a5a015c00b002e050c00280dd033a013c1cf80950e9600c401a858d1cf639bc70e81f101a200ac7588ea7085607740d140358b0e002a018cead0b16002a002c0051c69009600180990066053a002c00b073e523c04c8005023a0d9c4bb82bd0b1615d400180310652053c21d8483285a13f4a628024806315d4005858b000a005c013c313000f1c1c005801725ce0d12002c00b0b0e009c003800b073e523c04c803101ba000c002814f0876043ca9785d2800b002c06e819d000600141a0803381320804259810a8063009c01882cf0e0e005c04c86190006053a018c09901a6009c1678707002e1864259803100060062018c0030685009e06280990042009c0008227027a175a013c07503b60a5c6de4021818a0b5c93c8227000e002c1cf80dd0e964a3c05d808706b201d4000871b063a040c2e94007800e073c062400780160264003874b01ba067409282f9062e000c00b82cf074a38640fb9071034a49e414886d9033603fc12280730931005e0138cd10042005c3ac86df0daa1d6c0058099291e0e7c018806719360474091849901aa12cc2f68c0f0afe0c2a018c75b018a1b7404c80e9033a037401d8c8902fa32f2013c0170eb603143ac800b0132177c098812f004e15d40a440278eb60264259856519362f3c618819d01ba33ea010c00b0132008467e8cd102ea05c464b8367198500860058099004205e40bb8173197e0d9c646402180160264664817f030232f41b38c88802f1d6c3ac8099143e28ac257855d19a1002e04c800b0aea1e1c447862f0f16189c07d80170eb6031436f8027002a0edc01080db26d659c411c82790766011c17b40278132002c2ba888f0c4e005c3ac875b005e009ca63843b095e3342013c1ab258d008604c800b0aea1e1c4478017002a4b1c252830d00a9005e2ba888f277a1e1c00a81fa8017008429c83b3001619a436780550471002e01085390132002c6b78289004e100c00b80350466031200bc09900160a246b78303004214e4871801703b20204017401786ba009c37c80210a72026400592e7051235bc181874d0bb609bc00183b3091a49e400b94b70062175c2f54031844628443378cb902bd005e1ae8099001635bc010853925ce009c37c828906061d342ed80a104de000c1d9801700ea12644d285eb035e280c0e18a06804f026400580210a72000c05083b300aa098c1168239045e0a9c12581fa804302640058d6f051200840628581000614ac28f800100ea076c03d805a8043048438381bf062a0ffa00bc4a5004d002e0058017018a1c1c01085392435008628f800a802f00c42bf80210b12005a010c00b006215fc8c882d7004200cc15c86cf00a900868c885050382099c23780650042021c88e828f05260fdc15c92370e7e0152018c00b0a3e0eca005c1430132002c062804b00620b740668051041607cc02e8199035208d4501405d85d2))) (q (q (ReplayFast.packedGroup 5 0x15dc006857b000201542bc857d00124edc0008099049e01d40e8834d0e0e002c2ea8e28801724f493480f5002601b414a8241038d002612e90b9127a4daca3594270c9a4634136828305360d4416483fb0b6d000600580190016000409d9027002a005c0118008802f15f400ac00b027614ac29c86f900160004656885b049d002e001800129420004005800503aa0e6c00a861d1e7d0056005839b03aa001425785750afa3d1c0a98f228017000493c80c5001646d402a400b800a000400582ff07320c8a005c25f000208ec93c80c5042e002c15d955f06020e92005c00b00020a7c93c80c528c2001423d81bd2779002e000829f24f2005400592c6802b08ec43280248017085c129800500020d9c1848577076d00060058001018a0b3c02a801d000a15442bd8577000600840788323002a0094014899d016e10b40ec832f03e9005600e8005001601540018021064608ec13485770af215f42bd82530002031416782e10132041400b801505da07a40218111055a274200ac005051e00dc36a8015063a028c9de401780160074002857d013215dc082805500060084191825f047615ec0788001018a40e400b80b7002a327419781908043002c00e8005000615dc2be8001005500760058019800204ea005c0190afa0064005800500420d24b3e8373001e342a00cc71b0aea000c00c82cf06e60cc4010813b064600ac00e808b03b20052015c39b02d5007621a8373059e51840ec808f00ad0066062821b05ae03b42ba8099005600141ad9279010215e412882570286096ca4580190df211d40d6831119bd00662ba8081028609bc002857b03ae1a6400183230af21ca400f801d047a027c0e9847902b200bc04b80310606045c6d2801908c2448a00cc099003235a4016403199be0262017c0990622599c08287cf05d500ae06282d701da15d4005871b01320d24271802f00fe02140158579034d00be9db8416805715d4064948d276e09bc001800b045602640d38d2b1c5215ec1918219007205a493480f501ee045c6d1836d00e60fbc02984d104ee0a1409f400b80160dcc09d800d0009009e8bc816d02fe3832003c15f005600c401780090062088c307802f0eb61dc401580350442009c45790bb143e427450e8a19097a0ac413684090ae214f40958006806b00ac503826f044602641c5867d1406194c018860f005e1dc401588eb24ba50ac4598a1110ba289c37593f91642287c50e835d0a7e07ec25e8107006a15c450d80070256083a01ac02b04861d6c12e90e7298e105451082bf053100c650f8031005609bc0008a03044602642ae8027006222bc3cf902d07e6) (ReplayFast.packedGroup 4 0x142bb80090002002c001826f002a49e411f948b0023000404c81b32caa0044b2540158002066c03d400b8afa0012004c009000a15f400480050aee000403d819b0eb601d4383800b0656369493c8081008a0934a4581f126d6033c065800d00aa15e42bd81d7002a079c1e2831507fe01b403380a9209e108400f82cb038e3acc2ce84a30e5a3aaa00ac0050aee15ec0eb800100f6066c3ad80750e0e0cac2bc811724f20204022824d29163694170801508b2072c02684ff1051005602080048017000400480050aee02049b58030801304ec00485750016004e04c8013002a19340cf401584aa093a009c001013202149b5813909f203d4013400b827615d42c5800b06ce02143a595d125ce0362005c58b000204ec2ba8055127a002c09a85a30272409c07e957d00e9002e2c5858d00024ffc1cf813b000615d402a8009055e002c1a480130272023416c8017002a0cb419440179d623a1c0aa8d38802b162c001857500120732009d3b7127a000407e80790a42076c0e28e651d0e00cc7d285d88017162c2c6800127fe523c09d857521720b5c0058353259644c400d400b800204ec2ba8055127a01d400583132cf9002e00080750e0e0d342c593ff291e0e7c9db90b9127a390c1778475011a0b140ab82a90831002609d80030646)) (q (ReplayFast.packedGroup 2 0x34005808526d604e407e81b7049d0036004871b000a04ec001893d00020e4c8138075036e0cc497b92dd00ee0dc4022833b002605ec37d85a9060a0c8a005c00b0012001409d8099041a1302005c0050276004c0008009000a09bc11f813b00060264006926900ce4ff4268851119ee06cc1f49654800b) (q (ReplayFast.packedGroup 1 0x4edc000800b073e002438d813b00060b5c81391b50b460924007832903b6399418e81df001a0044152400d8df202d2005c0090abe0014004871b0002) (ReplayFast.packedGroup 0 0x7000a000400580090e36000c03a81d1036e0cc41c34003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29441 : (runProg 6 (evenMask 217) (s29441,get4 s29441 0) p29441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h10 h32 h64 h74 h78 h79 h91 h96 h106 h109 h112 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7827,(R u1 Z5 1)⟩,⟨(R u68 Z1010 68),(R Z4751 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z7025,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,(R Z4919 u79 79),Z1160,Z1160⟩,⟨Z2024,Z6006,Z2024,Z2024⟩,⟨(R u117 Z2833 117),(R (R Z7131 u10 10) u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z4112 u79 79),Z493,Z493⟩,⟨(R u91 Z1372 91),(R Z5056 u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2233,Z6660,Z2233,Z2233⟩,⟨(R u121 Z2979 121),Z7253,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z725,(R Z4482 u109 109),Z725,Z725⟩,⟨(R (R Z1552 u78 78) u96 96),Z5300,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6871,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨(R u128 Z3243 128),Z7459,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R (R Z5646 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2736 53),(R (R Z7053 u10 10) u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1182,(R Z4967 u79 79),Z1182,Z1182⟩,⟨(R Z2055 u48 48),(R (R Z6118 u10 10) u74 74),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u128 Z2890 128),(R (R Z7156 u10 10) u74 74),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4202 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1393 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2271 106),(R (R Z6733 u10 10) u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7297,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5348 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,⟨Z3337,Z7509,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3732,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R Z4856 u78 78),Z1104,Z1104⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨Z2753,(R (R Z7073 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R Z332 u79 79),(R Z3988 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1234 u96 96),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2102 57),Z6206,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),Z7182,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4369 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1472,Z5226,Z1472,Z1472⟩,⟨Z2356,Z6752,Z2356,Z2356⟩,⟨(R u128 Z3090 128),Z7358,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z903,(R Z4644 u109 109),Z903,Z903⟩,⟨Z1779,(R (R Z5515 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2634,Z6928,Z2634,Z2634⟩,⟨Z3422,Z7658,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,(R Z4891 u78 78),Z1125,Z1125⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,⟨(R u117 Z2786 117),(R (R Z7103 u10 10) u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,(R Z5026 u79 79),Z1288,Z1288⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6358,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 Z2942 121),Z7227,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z709,(R (R Z4454 u32 32) u96 96),Z709,Z709⟩,⟨Z1506,Z5257,Z1506,Z1506⟩,⟨Z2419,Z6791,Z2419,Z2419⟩,⟨(R Z3180 u64 64),Z7424,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z970,Z4730,Z970,Z970⟩,⟨(R u4 Z1822 4),(R (R Z5594 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2671,Z6968,Z2671,Z2671⟩,⟨Z3530,Z7755,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,Z7838,(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z4776 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1871,Z1871⟩,⟨Z2715,Z7034,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,(R Z4928 u79 79),Z1164,Z1164⟩,⟨Z2028,Z6040,Z2028,Z2028⟩,⟨(R u117 Z2844 117),(R (R Z7135 u10 10) u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z529 91),Z4126,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1376 91),Z5069,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2237,Z6682,Z2237,Z2237⟩,⟨Z2999,Z7262,Z2999,Z2999⟩⟩,⟨⟨Z731,Z4498,Z731,Z731⟩,⟨Z1569,Z5305,Z1569,Z1569⟩,⟨(R u128 (R u112 Z2497 112) 128),(R (R Z6885 u10 10) u74 74),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨(R u128 Z3247 128),Z7470,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1937,(R (R Z5650 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z7058 u10 10) u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3879,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),(R Z4976 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2061 112),(R (R Z6130 u10 10) u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u128 Z2899 128),(R (R Z7161 u10 10) u74 74),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z595 u74 74),Z4250,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5140 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R (R Z6737 u10 10) u74 74),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3052,Z7301,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),Z4610,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5365 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6907,Z2599,Z2599⟩,⟨Z3353,Z7534,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3738,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,(R Z4871 u78 78),Z1110,Z1110⟩,⟨Z1969,(R Z5726 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2757 53),(R (R Z7078 u10 10) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1245 57),(R Z4997 u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),Z6260,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z7190,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,(R (R Z4423 u32 32) u96 96),Z660,Z660⟩,⟨Z1476,Z5234,Z1476,Z1476⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6764,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u128 Z3097 128),Z7367,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z914,Z4678,Z914,Z914⟩,⟨Z1796,(R (R Z5519 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2646,Z6935,Z2646,Z2646⟩,⟨Z3458,Z7674,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3791,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R Z4896 u78 78),Z1129,Z1129⟩,⟨Z2003,(R Z5823 u109 109),Z2003,Z2003⟩,⟨Z2805,(R (R Z7112 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨(R u68 Z377 68),(R Z4078 u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,(R (R Z5032 u79 79) u109 109),Z1315,Z1315⟩,⟨Z2196,Z6440,Z2196,Z2196⟩,⟨Z2946,Z7232,Z2946,Z2946⟩⟩,⟨⟨Z713,(R (R Z4458 u32 32) u96 96),Z713,Z713⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u112 Z2432 112),Z6821,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u128 Z3197 128),Z7435,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4737 u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R Z5599 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6979,Z2678,Z2678⟩,⟨Z3540,Z7764,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1036 53),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1888 53),(R (R Z5638 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),(R (R Z7043 u10 10) u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3859,Z228,Z228⟩,⟨Z1174,(R Z4934 u79 79),Z1174,Z1174⟩,⟨Z2036,Z6078,Z2036,Z2036⟩,⟨(R u117 Z2848 117),(R (R Z7142 u10 10) u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4154,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1384 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,Z6714,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7279,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z779 u32 32),Z4518,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1579 u27 27),Z5311,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6891 u10 10) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u112 Z3298 112) 128),Z7477,(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R (R Z4841 u78 78) u109 109),Z1087,Z1087⟩,⟨Z1947,Z5661,Z1947,Z1947⟩,⟨(R u117 Z2744 117),(R (R Z7063 u10 10) u74 74),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z302,Z3883,Z302,Z302⟩,⟨Z1209,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1209,Z1209⟩,⟨(R u112 Z2070 112),(R (R Z6145 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2904,(R (R Z7167 u10 10) u74 74),Z2904,Z2904⟩⟩,⟨⟨Z603,Z4278,Z603,Z603⟩,⟨(R u91 Z1424 91),(R Z5170 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2299,(R (R Z6741 u10 10) u74 74),Z2299,Z2299⟩,⟨(R Z3074 u64 64),Z7305,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z873,Z4620,Z873,Z873⟩,⟨(R Z1738 u42 42),(R Z5394 u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,Z6912,Z2605,Z2605⟩,⟨Z3373,Z7586,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3754,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,(R Z4875 u78 78),Z1116,Z1116⟩,⟨Z1973,Z5743,Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R (R Z7084 u10 10) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4038 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z5003 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2173 106),Z6284,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2933 121),Z7194,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z667,(R (R Z4436 u32 32) u96 96),Z667,Z667⟩,⟨Z1487,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1487,Z1487⟩,⟨Z2401,Z6775,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7380,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨Z1805,(R Z5564 u109 109),Z1805,Z1805⟩,⟨Z2659,Z6941,Z2659,Z2659⟩,⟨Z3470,Z7682,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3801,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R Z4901 u78 78),Z1135,Z1135⟩,⟨Z2013,(R Z5836 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2809 53),(R (R Z7118 u10 10) u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z387,(R Z4088 u79 79),Z387,Z387⟩,⟨(R Z1335 u74 74),(R Z5042 u79 79),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2212,Z6514,Z2212,Z2212⟩,⟨(R u57 Z2951 57),Z7242,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,(R (R Z4463 u32 32) u96 96),Z717,Z717⟩,⟨Z1520,Z5284,Z1520,Z1520⟩,⟨(R (R Z2453 u79 79) u109 109),Z6833,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3211,Z7444,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4742 u78 78) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5604 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6997,Z2690,Z2690⟩,⟨Z3583,Z7803,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R (R Z7048 u10 10) u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3866,Z251,Z251⟩,⟨Z1178,(R Z4948 u79 79),Z1178,Z1178⟩,⟨(R Z2051 u48 48),(R (R Z6102 u10 10) u74 74),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2878,(R (R Z7149 u10 10) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),Z4174,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1389 91),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2266 u42 42),Z6727,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),Z7287,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4534,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u91 Z1597 91),(R (R Z5341 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6896 u10 10) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7484,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R Z4848 u78 78),Z1098,Z1098⟩,⟨Z1954,(R Z5685 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2749 117),(R (R Z7069 u10 10) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z323,(R Z3978 u78 78),Z323,Z323⟩,⟨(R Z1229 u96 96),(R (R (R Z4986 u32 32) u79 79) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2079,(R (R Z6158 u10 10) u74 74),Z2079,Z2079⟩,⟨(R u57 Z2917 57),Z7176,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4294,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1447,(R Z5200 u109 109),Z1447,Z1447⟩,⟨Z2319,(R (R Z6745 u10 10) u74 74),Z2319,Z2319⟩,⟨(R u128 Z3083 128),Z7340,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z895,(R Z4632 u109 109),Z895,Z895⟩,⟨(R u106 Z1752 106),(R (R Z5509 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2610,Z6920,Z2610,Z2610⟩,⟨Z3385,Z7639,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1120,(R (R Z4881 u78 78) u109 109),Z1120,Z1120⟩,⟨Z1977,(R Z5791 u109 109),Z1977,Z1977⟩,⟨(R u117 Z2782 117),(R (R Z7093 u10 10) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4050 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5011 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2183 106),Z6338,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2937 121),Z7199,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1498,(R (R Z5244 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2415,Z6784,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7390,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4714,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1815,(R (R Z5589 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2665,Z6956,Z2665,Z2665⟩,⟨Z3486,Z7738,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R Z4907 u79 79),Z1153,Z1153⟩,⟨Z2020,(R (R Z5958 u10 10) u74 74),Z2020,Z2020⟩,⟨(R u53 Z2819 53),(R (R Z7124 u10 10) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4100 u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u74 74),(R Z5049 u79 79),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2226,Z6577,Z2226,Z2226⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7248,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z721,(R (R Z4467 u32 32) u96 96),Z721,Z721⟩,⟨Z1544,(R Z5290 u109 109),Z1544,Z1544⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6857,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨(R Z3234 u64 64),Z7451,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4747 u78 78) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,Z7006,Z2696,Z2696⟩,⟨Z3591,Z7812,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7833,(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2707,Z7027,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,(R Z4920 u79 79),Z1161,Z1161⟩,⟨Z2025,Z6010,Z2025,Z2025⟩,⟨(R u117 Z2835 117),(R (R Z7132 u10 10) u74 74),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4118 u79 79),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1373 91),Z5059,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2234,Z6664,Z2234,Z2234⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7254,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z728,Z4489,Z728,Z728⟩,⟨Z1553,Z5301,Z1553,Z1553⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6878,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨(R u128 Z3244 128),Z7461,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R (R Z5647 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u117 Z2737 117),(R (R Z7055 u10 10) u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3876,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1183,(R Z4968 u79 79),Z1183,Z1183⟩,⟨(R Z2056 u48 48),(R (R Z6122 u10 10) u74 74),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u128 Z2893 128),(R (R Z7158 u10 10) u74 74),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4203 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1394,(R (R Z5126 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u106 Z2272 106),(R (R Z6734 u10 10) u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),Z7298,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z833,Z4602,Z833,Z833⟩,⟨(R u65 Z1694 65),(R (R Z5349 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,⟨Z3341,Z7518,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3733,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z4857 u78 78),Z1105,Z1105⟩,⟨Z1963,Z5722,Z1963,Z1963⟩,⟨(R u53 Z2754 53),(R (R Z7075 u10 10) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1235,(R Z4991 u79 79),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6224,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z7184,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z654,(R (R Z4370 u32 32) u96 96),Z654,Z654⟩,⟨Z1473,(R Z5227 u109 109),Z1473,Z1473⟩,⟨Z2357,Z6755,Z2357,Z2357⟩,⟨(R u128 Z3091 128),Z7359,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z908,(R Z4646 u109 109),Z908,Z908⟩,⟨Z1782,(R (R Z5516 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2635,Z6929,Z2635,Z2635⟩,⟨Z3425,Z7661,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,(R Z4892 u78 78),Z1126,Z1126⟩,⟨Z1998,Z5814,Z1998,Z1998⟩,⟨(R u117 Z2787 117),(R (R Z7107 u10 10) u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,(R Z5027 u79 79),Z1290,Z1290⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6394,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u121 Z2943 121),Z7228,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z710,(R (R Z4455 u32 32) u96 96),Z710,Z710⟩,⟨Z1507,(R Z5260 u109 109),Z1507,Z1507⟩,⟨Z2420,Z6796,Z2420,Z2420⟩,⟨(R Z3181 u64 64),Z7425,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4733 u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z5595 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2672,Z6973,Z2672,Z2672⟩,⟨Z3531,Z7759,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7843,(R u1 Z12 1)⟩,⟨Z1023,(R Z4780 u78 78),Z1023,Z1023⟩,⟨(R u53 Z1874 53),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,(R (R Z7037 u10 10) u74 74),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z4929 u79 79) u109 109),Z1165,Z1165⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨(R u117 Z2845 117),(R (R Z7139 u10 10) u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4137 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1377 91),Z5070,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2238,Z6690,Z2238,Z2238⟩,⟨(R u57 Z3000 57),Z7263,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨Z1573,Z5308,Z1573,Z1573⟩,⟨(R u128 (R u112 Z2499 112) 128),(R (R Z6886 u10 10) u74 74),(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3263,Z7472,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨Z1939,(R (R Z5651 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u117 Z2741 117),(R (R Z7059 u10 10) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨(R Z1206 u32 32),(R Z4977 u79 79),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 Z2064 112),(R (R Z6134 u10 10) u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u128 Z2900 128),(R (R Z7163 u10 10) u74 74),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z599,(R (R Z4261 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5157 u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z6738 u10 10) u74 74),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3066,Z7302,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z849 65),Z4614,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5372,Z1706,Z1706⟩,⟨Z2600,Z6908,Z2600,Z2600⟩,⟨Z3355,Z7562,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,(R Z4872 u78 78),Z1113,Z1113⟩,⟨Z1970,(R Z5729 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2758 53),(R (R Z7079 u10 10) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4018 u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R Z4999 u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z6280,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),Z7191,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z661,(R (R Z4424 u32 32) u96 96),Z661,Z661⟩,⟨Z1479,(R (R Z5235 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6767,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3098,Z7368,Z3098,Z3098⟩⟩,⟨⟨Z915,Z4681,Z915,Z915⟩,⟨Z1797,(R (R Z5520 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2647,Z6936,Z2647,Z2647⟩,⟨Z3462,Z7675,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3792,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1130,(R Z4898 u78 78),Z1130,Z1130⟩,⟨Z2007,(R Z5826 u109 109),Z2007,Z2007⟩,⟨Z2806,(R (R Z7113 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z378 68),(R Z4080 u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R (R Z5033 u79 79) u109 109),Z1316,Z1316⟩,⟨Z2197,Z6442,Z2197,Z2197⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z714,(R (R Z4459 u32 32) u96 96),Z714,Z714⟩,⟨Z1517,(R Z5277 u109 109),Z1517,Z1517⟩,⟨(R u112 Z2433 112),Z6823,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u128 Z3199 128),Z7438,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2679,Z6980,Z2679,Z2679⟩,⟨Z3545,Z7787,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R (R Z5639 u32 32) u96 96),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),(R (R Z7044 u10 10) u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,Z3860,Z248,Z248⟩,⟨Z1175,(R Z4935 u79 79),Z1175,Z1175⟩,⟨Z2040,Z6082,Z2040,Z2040⟩,⟨Z2857,(R (R Z7143 u10 10) u74 74),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z554 4),(R Z4158 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1385 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2250,Z6716,Z2250,Z2250⟩,⟨(R u57 Z3011 57),Z7280,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z780 u48 48),Z4520,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u91 Z1590 91),Z5312,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6892 u10 10) u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7479,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z4845 u78 78),Z1088,Z1088⟩,⟨Z1948,(R Z5672 u109 109),Z1948,Z1948⟩,⟨(R u117 Z2745 117),(R (R Z7064 u10 10) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z303,Z3884,Z303,Z303⟩,⟨Z1212,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1212,Z1212⟩,⟨(R u112 Z2071 112),(R (R Z6146 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2908,(R (R Z7168 u10 10) u74 74),Z2908,Z2908⟩⟩,⟨⟨Z609,(R Z4282 u109 109),Z609,Z609⟩,⟨(R u91 Z1429 91),(R Z5171 u109 109),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2304,(R (R Z6742 u10 10) u74 74),Z2304,Z2304⟩,⟨(R Z3075 u64 64),Z7334,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z879,(R Z4626 u109 109),Z879,Z879⟩,⟨(R u106 Z1743 106),(R Z5395 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,Z6913,Z2607,Z2607⟩,⟨Z3375,Z7634,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,(R (R Z4878 u78 78) u109 109),Z1117,Z1117⟩,⟨Z1974,Z5751,Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R (R Z7085 u10 10) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4041 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z5004 u79 79) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2174 106),Z6312,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2934 121),Z7196,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z668,(R (R (R Z4437 u32 32) u96 96) u109 109),Z668,Z668⟩,⟨Z1495,(R (R Z5241 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2412,Z6776,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7384,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z938 u27 27),Z4692,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1808,(R Z5565 u109 109),Z1808,Z1808⟩,⟨Z2660,Z6942,Z2660,Z2660⟩,⟨Z3471,Z7683,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3803,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R Z4902 u78 78),Z1137,Z1137⟩,⟨Z2014,(R Z5837 u109 109),Z2014,Z2014⟩,⟨(R u53 Z2810 53),(R (R Z7119 u10 10) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4090 u79 79) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,(R Z5044 u79 79),Z1336,Z1336⟩,⟨Z2215,Z6524,Z2215,Z2215⟩,⟨(R u57 Z2953 57),Z7243,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,(R (R Z4464 u32 32) u96 96),Z718,Z718⟩,⟨Z1531,(R Z5286 u109 109),Z1531,Z1531⟩,⟨(R u112 Z2481 112),Z6842,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3231,Z7447,Z3231,Z3231⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R Z5605 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2692,Z6998,Z2692,Z2692⟩,⟨Z3585,Z7805,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),(R (R Z7049 u10 10) u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z254,Z3868,Z254,Z254⟩,⟨Z1179,(R Z4949 u79 79),Z1179,Z1179⟩,⟨(R Z2052 u48 48),(R (R Z6106 u10 10) u74 74),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2880 u64 64),(R (R Z7152 u10 10) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4178,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1390 91),(R (R Z5121 u32 32) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2267 u48 48),Z6728,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7290,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4550,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6897 u10 10) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,Z7486,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R Z4851 u78 78) u109 109),Z1100,Z1100⟩,⟨Z1957,(R Z5686 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2750 117),(R (R Z7070 u10 10) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z3982 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1230 u96 96),(R (R (R Z4987 u32 32) u79 79) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2083,(R (R Z6162 u10 10) u74 74),Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z7177,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4298,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1469,Z5206,Z1469,Z1469⟩,⟨Z2320,(R (R Z6746 u10 10) u74 74),Z2320,Z2320⟩,⟨(R u128 Z3084 128),Z7344,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z897,(R Z4634 u109 109),Z897,Z897⟩,⟨(R u106 Z1755 106),(R (R Z5510 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,⟨Z3386,Z7641,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1122,(R (R Z4882 u78 78) u109 109),Z1122,Z1122⟩,⟨Z1982,(R Z5793 u109 109),Z1982,Z1982⟩,⟨(R u117 Z2783 117),(R (R Z7095 u10 10) u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4052 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5021 u79 79) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6340,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2938 121),Z7200,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z706,(R (R Z4445 u32 32) u96 96),Z706,Z706⟩,⟨Z1499,(R (R Z5245 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2416,Z6787,Z2416,Z2416⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7392,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4718,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1816,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1816,Z1816⟩,⟨Z2666,Z6961,Z2666,Z2666⟩,⟨Z3488,Z7743,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3826,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1155,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1155,Z1155⟩,⟨Z2021,Z5968,Z2021,Z2021⟩,⟨(R u53 Z2820 53),(R (R Z7125 u10 10) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4102 u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u74 74),(R Z5052 u79 79),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2228,Z6589,Z2228,Z2228⟩,⟨(R u121 Z2976 121),Z7250,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z722,(R (R Z4468 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5291 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6860,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨(R Z3235 u64 64),Z7455,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4748 u78 78) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2697,Z7018,Z2697,Z2697⟩,⟨Z3594,Z7819,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z7835,(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),(R Z4763 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2713,Z7028,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z212 65),Z3832,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,(R Z4923 u79 79),Z1162,Z1162⟩,⟨Z2026,Z6018,Z2026,Z2026⟩,⟨(R u117 Z2836 117),(R (R Z7133 u10 10) u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z515,(R Z4120 u79 79),Z515,Z515⟩,⟨(R u91 Z1374 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2235,Z6666,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7259,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z729,Z4490,Z729,Z729⟩,⟨Z1567,Z5302,Z1567,Z1567⟩,⟨(R u112 Z2495 112),Z6879,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R u128 Z3245 128),Z7462,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z5648 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2738 117),(R (R Z7056 u10 10) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3877,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1186,(R Z4970 u79 79),Z1186,Z1186⟩,⟨(R u112 Z2058 112),(R (R Z6126 u10 10) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u128 Z2894 128),(R (R Z7159 u10 10) u74 74),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,Z5134,Z1409,Z1409⟩,⟨(R u112 Z2274 112),(R (R Z6735 u10 10) u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7299,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4606,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5350 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,⟨Z3351,Z7527,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3735,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z4858 u78 78),Z1107,Z1107⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R (R Z7076 u10 10) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,(R (R (R Z3998 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z4993 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6236,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z7185,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z655,(R (R Z4421 u32 32) u96 96),Z655,Z655⟩,⟨Z1474,Z5231,Z1474,Z1474⟩,⟨Z2358,Z6757,Z2358,Z2358⟩,⟨(R u128 Z3095 128),Z7360,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z911,(R Z4647 u109 109),Z911,Z911⟩,⟨Z1787,(R (R Z5517 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2639,Z6930,Z2639,Z2639⟩,⟨Z3427,Z7663,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R Z4894 u78 78),Z1127,Z1127⟩,⟨Z2000,Z5815,Z2000,Z2000⟩,⟨(R u117 Z2788 117),(R (R Z7108 u10 10) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1293,(R Z5028 u79 79),Z1293,Z1293⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7229,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z711,(R (R Z4456 u32 32) u96 96),Z711,Z711⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨Z2421,Z6803,Z2421,Z2421⟩,⟨(R Z3182 u64 64),Z7428,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4734 u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R (R Z5596 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z6976,Z2675,Z2675⟩,⟨Z3534,Z7760,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7849,(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),(R Z4782 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2717,(R (R Z7038 u10 10) u74 74),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z219 65),Z3854,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,(R Z4931 u79 79),Z1169,Z1169⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨(R u117 Z2846 117),(R (R Z7140 u10 10) u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4138 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1378 91),Z5071,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2239,Z6692,Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z7272,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z759,Z4506,Z759,Z759⟩,⟨(R (R Z1574 u27 27) u32 32),Z5309,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R (R Z6889 u10 10) u74 74),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7475,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3694,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R Z4838 u78 78),Z1077,Z1077⟩,⟨Z1942,(R (R Z5652 u32 32) u96 96),Z1942,Z1942⟩,⟨(R u117 Z2742 117),(R (R Z7061 u10 10) u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R Z1207 u32 32),(R Z4978 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u112 Z2065 112),(R (R Z6138 u10 10) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u128 Z2902 128),(R (R Z7164 u10 10) u74 74),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z600,(R (R Z4262 u32 32) u96 96),Z600,Z600⟩,⟨(R u91 Z1422 91),Z5159,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z6739 u10 10) u74 74),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3072,Z7303,Z3072,Z3072⟩⟩,⟨⟨Z859,Z4616,Z859,Z859⟩,⟨Z1712,(R Z5382 u109 109),Z1712,Z1712⟩,⟨Z2601,Z6910,Z2601,Z2601⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z4873 u78 78),Z1114,Z1114⟩,⟨Z1971,(R Z5730 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2759 53),(R (R Z7080 u10 10) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4025 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),(R Z5000 u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2164 106),Z6281,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2931 121),Z7192,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z662,(R (R Z4426 u32 32) u96 96),Z662,Z662⟩,⟨Z1481,(R (R Z5236 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u112 Z2388 112),Z6769,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3102,Z7371,Z3102,Z3102⟩⟩,⟨⟨Z916,Z4682,Z916,Z916⟩,⟨Z1799,Z5529,Z1799,Z1799⟩,⟨Z2649,Z6937,Z2649,Z2649⟩,⟨Z3465,Z7676,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3794,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1131,(R Z4899 u78 78),Z1131,Z1131⟩,⟨Z2008,(R Z5827 u109 109),Z2008,Z2008⟩,⟨(R u53 Z2807 53),(R (R Z7114 u10 10) u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4085 u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,(R (R Z5034 u79 79) u109 109),Z1319,Z1319⟩,⟨Z2198,Z6450,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7236,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z715,(R (R Z4461 u32 32) u96 96),Z715,Z715⟩,⟨Z1518,Z5282,Z1518,Z1518⟩,⟨(R u112 Z2435 112),Z6825,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u128 Z3200 128),Z7439,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4739 u78 78) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5602 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,Z6989,Z2681,Z2681⟩,⟨Z3547,Z7797,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1039 53),(R Z4824 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1900 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R (R Z7046 u10 10) u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1176,(R Z4936 u79 79),Z1176,Z1176⟩,⟨Z2042,Z6088,Z2042,Z2042⟩,⟨Z2859,(R (R Z7146 u10 10) u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1386 91),(R (R Z5115 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2252,Z6722,Z2252,Z2252⟩,⟨(R u57 Z3013 57),Z7283,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z4522 u109 109),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,⟨(R u91 Z1592 91),(R (R Z5327 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6893 u10 10) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 (R u112 Z3304 112) 128),Z7480,(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z4846 u78 78),Z1090,Z1090⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨(R u117 Z2747 117),(R (R Z7065 u10 10) u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z311,Z3885,Z311,Z311⟩,⟨Z1221,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1221,Z1221⟩,⟨(R u112 Z2073 112),(R (R Z6150 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2914 57),(R (R Z7170 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z615,(R Z4284 u109 109),Z615,Z615⟩,⟨(R u91 Z1430 91),(R (R Z5195 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2316,(R (R Z6743 u10 10) u74 74),Z2316,Z2316⟩,⟨(R Z3077 u64 64),Z7335,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z882,(R Z4628 u109 109),Z882,Z882⟩,⟨Z1744,Z5411,Z1744,Z1744⟩,⟨Z2608,Z6914,Z2608,Z2608⟩,⟨Z3382,Z7635,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R (R Z4879 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R (R Z7089 u10 10) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4042 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R Z5009 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2176 106),Z6316,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2935 121),Z7197,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,(R (R (R Z4438 u32 32) u96 96) u109 109),Z672,Z672⟩,⟨Z1496,(R (R Z5242 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2413,Z6781,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7385,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z940,Z4694,Z940,Z940⟩,⟨Z1813,Z5583,Z1813,Z1813⟩,⟨Z2661,Z6943,Z2661,Z2661⟩,⟨Z3472,Z7728,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,Z3806,Z175,Z175⟩,⟨Z1146,(R Z4903 u78 78),Z1146,Z1146⟩,⟨Z2016,Z5854,Z2016,Z2016⟩,⟨(R u53 Z2817 53),(R (R Z7122 u10 10) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4092 u79 79) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u74 74),(R Z5047 u79 79),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2219,Z6526,Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z7245,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,(R (R Z4465 u32 32) u96 96),Z719,Z719⟩,⟨Z1533,(R Z5288 u109 109),Z1533,Z1533⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6844,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨(R Z3232 u64 64),Z7449,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4745 u78 78) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2693,Z7003,Z2693,Z2693⟩,⟨Z3586,Z7806,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),(R (R Z7050 u10 10) u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z257,Z3873,Z257,Z257⟩,⟨Z1180,(R Z4951 u79 79),Z1180,Z1180⟩,⟨Z2053,(R (R Z6110 u10 10) u74 74),Z2053,Z2053⟩,⟨(R Z2881 u64 64),(R (R Z7154 u10 10) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4190,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1391 91),(R (R Z5123 u32 32) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6731 u10 10) u74 74),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3036 121),Z7295,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4590 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R (R Z6898 u10 10) u74 74),Z2560,Z2560⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z4854 u78 78),Z1101,Z1101⟩,⟨Z1959,Z5696,Z1959,Z1959⟩,⟨(R u117 Z2751 117),(R (R Z7071 u10 10) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3984 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1232 u96 96),(R (R (R Z4988 u32 32) u79 79) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z7178,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4302,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1470,Z5207,Z1470,Z1470⟩,⟨Z2321,Z6748,Z2321,Z2321⟩,⟨(R u128 Z3085 128),Z7347,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z899,(R Z4638 u109 109),Z899,Z899⟩,⟨Z1761,(R (R Z5512 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2613,Z6922,Z2613,Z2613⟩,⟨Z3388,Z7648,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R Z4889 u78 78),Z1123,Z1123⟩,⟨Z1984,(R Z5794 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2784 117),(R (R Z7096 u10 10) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4056 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z5024 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6350,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 Z2940 121),Z7212,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,(R (R Z4446 u32 32) u96 96),Z707,Z707⟩,⟨Z1500,(R (R Z5246 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2417,Z6789,Z2417,Z2417⟩,⟨Z3158,Z7395,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z961 91),Z4722,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1817,(R (R Z5592 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2667,Z6964,Z2667,Z2667⟩,⟨Z3498,Z7749,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3827,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,(R Z4912 u79 79),Z1157,Z1157⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨(R u53 Z2821 53),(R (R Z7126 u10 10) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4104 u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),(R Z5053 u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2230,Z6592,Z2230,Z2230⟩,⟨(R u121 Z2977 121),Z7251,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z723,Z4470,Z723,Z723⟩,⟨(R (R Z1549 u78 78) u96 96),Z5298,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2490 112) 128),Z6861,(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3237,Z7457,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4749 u78 78) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R (R Z5621 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,Z7019,Z2703,Z2703⟩,⟨Z3595,Z7821,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7837,(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2714,Z7031,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨Z2027,(R (R Z6030 u10 10) u74 74),Z2027,Z2027⟩,⟨(R u117 Z2843 117),(R (R Z7134 u10 10) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z517 u27 27),Z4122,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1375 91),(R Z5065 u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7261,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z730,Z4494,Z730,Z730⟩,⟨Z1568,Z5304,Z1568,Z1568⟩,⟨(R u128 (R u112 Z2496 112) 128),(R (R Z6884 u10 10) u74 74),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨(R u128 Z3246 128),Z7468,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R (R Z5649 u32 32) u96 96),Z1935,Z1935⟩,⟨(R u117 Z2739 117),(R (R Z7057 u10 10) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3878,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1198,(R Z4975 u79 79),Z1198,Z1198⟩,⟨Z2059,(R (R Z6129 u10 10) u74 74),Z2059,Z2059⟩,⟨(R u128 Z2896 128),(R (R Z7160 u10 10) u74 74),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4236,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,Z5135,Z1410,Z1410⟩,⟨(R u112 Z2275 112),(R (R Z6736 u10 10) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7300,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5351 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6906,Z2598,Z2598⟩,⟨Z3352,Z7528,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3737,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R Z4868 u78 78) u109 109),Z1108,Z1108⟩,⟨Z1968,Z5724,Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R (R Z7077 u10 10) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1244 57),(R (R Z4994 u79 79) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6256,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z7186,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z656,(R (R Z4422 u32 32) u96 96),Z656,Z656⟩,⟨Z1475,Z5233,Z1475,Z1475⟩,⟨Z2368,Z6761,Z2368,Z2368⟩,⟨(R u128 Z3096 128),Z7366,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z913,(R Z4648 u109 109),Z913,Z913⟩,⟨Z1788,(R (R Z5518 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2645,Z6934,Z2645,Z2645⟩,⟨Z3456,Z7665,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R Z4895 u78 78),Z1128,Z1128⟩,⟨Z2001,Z5816,Z2001,Z2001⟩,⟨(R u117 Z2789 117),(R (R Z7109 u10 10) u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,(R (R Z5031 u79 79) u109 109),Z1299,Z1299⟩,⟨Z2194,Z6422,Z2194,Z2194⟩,⟨(R u121 Z2945 121),Z7230,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z712,(R (R Z4457 u32 32) u96 96),Z712,Z712⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨(R Z2425 u48 48),Z6818,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3183,Z7431,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4735 u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5597 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6978,Z2677,Z2677⟩,⟨Z3536,Z7763,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z4783 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,(R (R Z7042 u10 10) u74 74),Z2718,Z2718⟩⟩,⟨⟨Z225,Z3858,Z225,Z225⟩,⟨Z1172,(R Z4933 u79 79),Z1172,Z1172⟩,⟨Z2033,Z6077,Z2033,Z2033⟩,⟨(R u117 Z2847 117),(R (R Z7141 u10 10) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2240,(R (R Z6713 u10 10) u74 74),Z2240,Z2240⟩,⟨(R u57 Z3002 57),Z7275,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z760,Z4510,Z760,Z760⟩,⟨(R (R Z1576 u27 27) u32 32),Z5310,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R u112 Z2502 112),(R (R Z6890 u10 10) u74 74),(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨(R u128 (R u112 Z3296 112) 128),Z7476,(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1081,(R Z4840 u78 78),Z1081,Z1081⟩,⟨Z1945,(R Z5655 u109 109),Z1945,Z1945⟩,⟨(R u117 Z2743 117),(R (R Z7062 u10 10) u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z301,Z3882,Z301,Z301⟩,⟨(R Z1208 u32 32),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 Z2067 112),(R (R Z6142 u10 10) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u128 Z2903 128),(R (R Z7165 u10 10) u74 74),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z602,Z4266,Z602,Z602⟩,⟨(R u91 Z1423 91),Z5164,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u106 Z2284 106),(R (R Z6740 u10 10) u74 74),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3073 u64 64),Z7304,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,Z4618,Z864,Z864⟩,⟨(R Z1734 u42 42),Z5389,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,Z6911,Z2602,Z2602⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3750,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R Z4874 u78 78),Z1115,Z1115⟩,⟨Z1972,(R Z5731 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2760 53),(R (R Z7083 u10 10) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4026 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5001 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2167 106),Z6282,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2932 121),Z7193,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,(R (R Z4434 u32 32) u96 96),Z666,Z666⟩,⟨Z1485,(R (R Z5238 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u106 Z2391 106),Z6773,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7375,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z917,Z4686,Z917,Z917⟩,⟨Z1803,(R Z5534 u109 109),Z1803,Z1803⟩,⟨Z2658,Z6940,Z2658,Z2658⟩,⟨Z3469,Z7678,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3799,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,(R Z4900 u78 78),Z1132,Z1132⟩,⟨Z2010,(R Z5829 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R (R Z7115 u10 10) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z384,(R Z4086 u79 79),Z384,Z384⟩,⟨Z1325,(R (R Z5035 u79 79) u109 109),Z1325,Z1325⟩,⟨Z2207,Z6486,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z7239,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,(R (R Z4462 u32 32) u96 96),Z716,Z716⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨Z2444,Z6826,Z2444,Z2444⟩,⟨Z3209,Z7441,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4740 u78 78) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5603 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,Z6995,Z2683,Z2683⟩,⟨Z3550,Z7801,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z4825 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R (R Z7047 u10 10) u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z250,Z3862,Z250,Z250⟩,⟨Z1177,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1177,Z1177⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,⟨Z2869,(R (R Z7148 u10 10) u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z563 4),Z4170,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1388 91),(R (R Z5118 u32 32) u96 96),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6725,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z3027 121),Z7284,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4529,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1594,(R (R Z5340 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6895 u10 10) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7483,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z1093,(R Z4847 u78 78),Z1093,Z1093⟩,⟨Z1951,(R Z5684 u109 109),Z1951,Z1951⟩,⟨(R u117 Z2748 117),(R (R Z7066 u10 10) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1224,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1224,Z1224⟩,⟨(R u112 Z2076 112),(R (R Z6154 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2916 57),Z7173,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4290,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1446 u96 96),Z5197,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2318,(R (R Z6744 u10 10) u74 74),Z2318,Z2318⟩,⟨(R Z3078 u64 64),Z7339,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z885,(R Z4630 u109 109),Z885,Z885⟩,⟨(R u106 Z1746 106),Z5416,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,Z6917,Z2609,Z2609⟩,⟨Z3384,Z7637,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,(R (R Z4880 u78 78) u109 109),Z1119,Z1119⟩,⟨Z1976,(R Z5790 u109 109),Z1976,Z1976⟩,⟨(R u117 Z2780 117),(R (R Z7091 u10 10) u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4046 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5010 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2179 106),Z6336,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2936 121),Z7198,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z676,(R (R (R Z4439 u32 32) u96 96) u109 109),Z676,Z676⟩,⟨Z1497,(R (R Z5243 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2414,Z6783,Z2414,Z2414⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7389,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4697,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1814,(R (R Z5587 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2662,Z6944,Z2662,Z2662⟩,⟨Z3475,Z7737,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R Z4904 u79 79),Z1151,Z1151⟩,⟨Z2018,Z5872,Z2018,Z2018⟩,⟨(R u53 Z2818 53),(R (R Z7123 u10 10) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4098 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u74 74),(R Z5048 u79 79),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2224,Z6556,Z2224,Z2224⟩,⟨(R u121 Z2974 121),Z7246,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z720,(R (R Z4466 u32 32) u96 96),Z720,Z720⟩,⟨Z1535,(R Z5289 u109 109),Z1535,Z1535⟩,⟨(R u112 Z2484 112),Z6845,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R Z3233 u64 64),Z7450,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4746 u78 78) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,Z7005,Z2694,Z2694⟩,⟨Z3589,Z7810,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),(R (R Z5645 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),(R (R Z7051 u10 10) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨Z1181,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1181,Z1181⟩,⟨(R Z2054 u48 48),(R (R Z6114 u10 10) u74 74),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2883 u64 64),(R (R Z7155 u10 10) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4201 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1392 91),(R (R Z5124 u32 32) u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z6732 u10 10) u74 74),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3037 121),Z7296,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4592 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5346 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R (R Z6899 u10 10) u74 74),Z2576,Z2576⟩,⟨Z3331,Z7508,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3730,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z4855 u78 78),Z1103,Z1103⟩,⟨Z1961,Z5706,Z1961,Z1961⟩,⟨(R u117 Z2752 117),(R (R Z7072 u10 10) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,(R Z3986 u78 78),Z330,Z330⟩,⟨(R Z1233 u96 96),(R (R (R Z4989 u32 32) u79 79) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2100 57),Z6200,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),Z7179,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4306,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1471,(R (R Z5222 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2348,Z6749,Z2348,Z2348⟩,⟨(R u128 Z3089 128),Z7353,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z901,(R Z4642 u109 109),Z901,Z901⟩,⟨Z1765,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1765,Z1765⟩,⟨Z2623,Z6923,Z2623,Z2623⟩,⟨Z3390,Z7649,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,(R Z4890 u78 78),Z1124,Z1124⟩,⟨Z1986,(R Z5795 u109 109),Z1986,Z1986⟩,⟨(R u117 Z2785 117),(R (R Z7097 u10 10) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4068 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R Z5025 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6354,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2941 121),Z7220,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z708,(R (R Z4450 u32 32) u96 96),Z708,Z708⟩,⟨Z1505,(R Z5250 u109 109),Z1505,Z1505⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,⟨(R Z3179 u64 64),Z7408,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z966,Z4726,Z966,Z966⟩,⟨Z1818,(R (R Z5593 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,⟨Z3501,Z7751,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R (R Z4913 u79 79) u109 109),Z1158,Z1158⟩,⟨Z2023,Z6002,Z2023,Z2023⟩,⟨(R u53 Z2822 53),(R (R Z7128 u10 10) u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4110 u79 79),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1370 91),(R Z5055 u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2232,Z6654,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7252,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R (R Z1550 u78 78) u96 96),Z5299,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2491 112),Z6870,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨(R u128 Z3242 128),Z7458,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4750 u78 78) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z7023,Z2704,Z2704⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29441 ok29441)
