import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s43894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523817079) (lf 7010456384819777716246) (lf 90117)) (node (lf 34636696870927) (lf 3309943) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524816023607) (lf 1116994970222854202) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726246480931749908) (lf 1022431475360464928) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 756688309946728580) (lf 3227907) (lf 792718202986954778) (lf 756688309946728580)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356211743) (lf 116561923440716) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 1022425979681292348) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 14026940557) (lf 3309863) (lf 8560181054193896308774) (lf 14026940557)) (node (lf 90673421238059478307651596) (lf 9150611968144450551838) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 8486529214475047567450) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 7969714092754625363980) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5973155865) (lf 3244369) (lf 5973155865) (lf 5973155865)) (node (lf 12148170899) (lf 12080119860) (lf 12148170899) (lf 12148170899)) (node (lf 1062962225558880396) (lf 1022435872199081998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389533805) (lf 6936768483318561112078) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1335431) (lf 8121032761) (lf 8191075027137100775446) (lf 1335431)) (node (lf 105014166282383) (lf 126452897726469) (lf 105014166282383) (lf 105014166282383)) (node (lf 9150418326558640242840) (lf 12483166266) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907527) (lf 1022439172210409508) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 9887652990688889487364) (lf 3244301) (lf 7969732118148251156512) (lf 9887652990688889487364)) (node (lf 15503532199) (lf 1144052852743716988) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 1035940071998275660) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451407) (lf 1044959920871243838) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 12013723795) (lf 3408183) (lf 7674737344151785357360) (lf 12013723795)) (node (lf 130303739076749) (lf 9297969755648862617644) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575865442438) (lf 139654620758136) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 891789698207891468) (lf 1908841) (lf 1908841))) (node (node (lf 10404368998033136959498) (lf 3277145) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025196665124454420) (lf 963869283820683316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609573945487) (lf 1022431474555158548) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211047) (lf 7674728318260832927758) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1613957) (lf 2056379) (lf 7674674279463350894614) (lf 1613957)) (node (lf 8191210140627843072142) (lf 1144013270325116980) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911211163) (lf 113257214492736) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917878962176150) (lf 1022418282294476848) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 9961376916589078724614) (lf 3162391) (lf 7674701306558673305632) (lf 9961376916589078724614)) (node (lf 7046897705) (lf 837756396404949022) (lf 7046897705) (lf 7046897705)) (node (lf 4362575905) (lf 9298185947122674466894) (lf 4362575905) (lf 4362575905)) (node (lf 140202699579599) (lf 1022439175163199568) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14295670933) (lf 3309885) (lf 8560172056890246201400) (lf 14295670933)) (node (lf 12819194023) (lf 112161729380396) (lf 12819194023) (lf 12819194023)) (node (lf 6107521091) (lf 1022399588180606988) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899561) (lf 6936651389728249266190) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 120409073868939) (lf 3514795) (lf 120409073868939) (lf 120409073868939)) (node (lf 1499191) (lf 9372062981116543303732) (lf 1499191) (lf 1499191)) (node (lf 12396576851988690042896) (lf 882787998591647766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7584161841) (lf 6493974571253223391252) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 204817) (lf 140204511707326) (lf 8560262110191096102934) (lf 204817)) (node (lf 12013838499) (lf 1144026463994478599) (lf 12013838499) (lf 12013838499)) (node (lf 11658900736126696718380) (lf 17046683712) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 136903762043033) (lf 1022421581366280248) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1140973581) (lf 3244321) (lf 6936804524210208047140) (lf 1140973581)) (node (lf 12550774955) (lf 113260301500446) (lf 12550774955) (lf 12550774955)) (node (lf 55531042054213) (lf 981902374027870294) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 5903624713299868942348) (lf 1859779) (lf 1859779))) (node (node (lf 118209782210711) (lf 3211591) (lf 1044949469739319376) (lf 118209782210711)) (node (lf 62126769446929) (lf 1026915280557473836) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132727140365) (lf 1044959917515800588) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958125) (lf 8191048001141289992206) (lf 1958125) (lf 1958125))) (node (node (lf 103364428988556) (lf 3359083) (lf 103364428988556) (lf 103364428988556)) (node (lf 105015642841255) (lf 12214730806) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150867) (lf 1022425977399590938) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8560117993903508357140) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 90119) (lf 8523800679) (lf 8191048005539336503318) (lf 90119)) (node (lf 52228882882575) (lf 3375485) (lf 52228882882575) (lf 52228882882575)) (node (lf 94300641405253634983526424) (lf 9298077849736501100602) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311307415701) (lf 1044959918857977888) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 2885787659) (lf 3416479) (lf 7674701303260138422298) (lf 2885787659)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 9298140910026889052236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126020317460381850) (lf 1022435875286089788) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 7674638256168252850316) (lf 3457325) (lf 7305739412282139934768) (lf 7674638256168252850316)) (node (lf 97318390292621) (lf 1144001175227334686) (lf 97318390292621) (lf 97318390292621)) (node (lf 98530627489893313900199942) (lf 15301738596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 8560036924712169029644) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14563877015) (lf 3375445) (lf 14563877015) (lf 14563877015)) (node (lf 12550824099) (lf 1144013269854847028) (lf 12550824099) (lf 12550824099)) (node (lf 44535523106831) (lf 1022399588717477908) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 7674638246268285353998) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597579) (lf 16712007896) (lf 6936723451720333836310) (lf 1597579)) (node (lf 105014032031895) (lf 86870479208478) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638710399003) (lf 8486529196882861523002) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038389123694614) (lf 1022418281623388198) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9887797121270329483268) (lf 3162383) (lf 6936768493214165762080) (lf 9887797121270329483268)) (node (lf 15503646887) (lf 774706001621647390) (lf 15503646887) (lf 15503646887)) (node (lf 35738356260897) (lf 9372062994310682837068) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232641437727) (lf 124807723843652) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 7748434236364146507923) (lf 3211577) (lf 8560226095687728234544) (lf 7748434236364146507923)) (node (lf 8707655931444491223180) (lf 9371765739143089799212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286983) (lf 9298194966416557129828) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 8560262104693537964044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10671579275) (lf 3391835) (lf 10671579275) (lf 10671579275)) (node (lf 103915996995749) (lf 12080513076) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439662223) (lf 1044959918052671508) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 8560226076996030562318) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 319495) (lf 8389369917) (lf 7231970436092025864214) (lf 319495)) (node (lf 1297054836638023696) (lf 1144014369366392839) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227823600260169882) (lf 116555749425216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 1022424879364341808) (lf 1777753) (lf 1777753))) (node (node (lf 9961593097067773902854) (lf 3293463) (lf 8560172043696106668064) (lf 9961593097067773902854)) (node (lf 15637749927) (lf 9371783745845017919518) (lf 15637749927) (lf 15637749927)) (node (lf 4362477601) (lf 8412679184486756958292) (lf 4362477601) (lf 4362477601)) (node (lf 1144036915530088654) (lf 1022439175700070488) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 47832447049751) (lf 3408193) (lf 882808887232200764) (lf 47832447049751)) (node (lf 16040583311) (lf 8486430109994477797420) (lf 16040583311) (lf 16040583311)) (node (lf 14698520779) (lf 1022408384273760268) (lf 14698520779) (lf 14698520779)) (node (lf 136355080093864) (lf 7674521152677973508110) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 12684894363) (lf 3457381) (lf 12684894363) (lf 12684894363)) (node (lf 31339772698647) (lf 963870381587300406) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858316945) (lf 1022435872735952918) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 8560009907512451268628) (lf 974965) (lf 974965)))) (node (node (node (lf 598041) (lf 8523849841) (lf 6936696432321592819738) (lf 598041)) (node (lf 8338730055520019054755) (lf 14228168788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 1135032458745249856) (lf 12685107373) (lf 12685107373)) (node (lf 1117012018962530456) (lf 972878681226281016) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 2214731789) (lf 3359011) (lf 8560145024297365651492) (lf 2214731789)) (node (lf 1400971) (lf 8412670147600688250910) (lf 1400971) (lf 1400971)) (node (lf 97926681115941660810297348) (lf 138552827412566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 8559955859918876213260) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7896026205551489900678) (lf 3342663) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494649641645356941328) (lf 9372062976718496792620) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100344827939107644646129676) (lf 1022401787338113038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 6936696425724523053070) (lf 1941675) (lf 1941675))) (node (node (lf 18144022454287) (lf 3539307) (lf 18144022454287) (lf 18144022454287)) (node (lf 855785096552530086) (lf 8486529194683838267446) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14698602707) (lf 1044959918455324698) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674728321559367811092) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 286731) (lf 7986798647) (lf 6789122477532624715798) (lf 286731)) (node (lf 86441664369572614550765582) (lf 3506557) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 136901614297269) (lf 9371873833230728282170) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112082825364) (lf 846766896543399972) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 11476770955) (lf 3178761) (lf 7969930273233320935450) (lf 11476770955)) (node (lf 1368103) (lf 17046683655) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 13691125836) (lf 105015911309471) (lf 105015911309471)) (node (lf 68725718605901) (lf 1022439173821022268) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 3422724115) (lf 3260721) (lf 7674692308155511570480) (lf 3422724115)) (node (lf 103915728511141) (lf 810742495222071340) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 15435956326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563297027211302) (lf 792710506405560332) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12416458905) (lf 3408215) (lf 12416458905) (lf 12416458905)) (node (lf 31339638579221) (lf 8486430114392524308532) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 1022408384810631188) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 6936804512115580141582) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 7158066364012550996100) (lf 136904768684216) (lf 7010555464011580047382) (lf 7158066364012550996100)) (node (lf 122608365592731) (lf 94567060209708) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178115550791936065562) (lf 954875276826345536) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881991) (lf 1022424878693253158) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 112711552835723) (lf 3293455) (lf 8191147090228696973344) (lf 112711552835723)) (node (lf 3288670247) (lf 6862999530218191224862) (lf 3288670247) (lf 3288670247)) (node (lf 35738356162593) (lf 8412679181188222074958) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382577635358) (lf 1022435875957178438) (lf 12913288357382577635358) (lf 12913288357382577635358))) (node (node (lf 10182836929063844724740) (lf 3359035) (lf 7010609525898806263864) (lf 10182836929063844724740)) (node (lf 12819243179) (lf 9297996777246626889772) (lf 12819243179) (lf 12819243179)) (node (lf 7047028805) (lf 9372081023002843512934) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 6493920524759159963662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14698111123) (lf 3539291) (lf 14698111123) (lf 14698111123)) (node (lf 103916265447573) (lf 8486529193584326639668) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781587041621250719886) (lf 1022407285433204758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958119) (lf 6493929535256949604372) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1368199) (lf 16980590780) (lf 7674701301061115166742) (lf 1368199)) (node (lf 1297071879269580816) (lf 1089600) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 68723839311931) (lf 1144031961552699456) (lf 68723839311931) (lf 68723839311931)) (node (lf 12691900403601495457864) (lf 1022435874480783408) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 113810124972175) (lf 3244315) (lf 7969930276531855818784) (lf 113810124972175)) (node (lf 12416589993) (lf 1026907583170478110) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 125358553464916) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915261587614) (lf 1044959923018727518) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 84023517546408279848181766) (lf 3490115) (lf 7674737355146901635140) (lf 84023517546408279848181766)) (node (lf 1071961176731369614) (lf 9298122878036193493036) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 13893197963) (lf 1022420478901846028) (lf 13893197963) (lf 13893197963)) (node (lf 892971) (lf 5903651735997144842254) (lf 892971) (lf 892971))) (node (node (lf 10805747853) (lf 3408231) (lf 10805747853) (lf 10805747853)) (node (lf 93696104730989123407855654) (lf 9371864823832450269238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027440272) (lf 1022405086678351898) (lf 14027440272) (lf 14027440272)) (node (lf 1007735) (lf 8560036929110215540756) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1253511) (lf 8523751489) (lf 720660608948895770) (lf 1253511)) (node (lf 55528894308389) (lf 14362402902) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 1135033558256894016) (lf 139100905971885) (lf 139100905971885)) (node (lf 52233044189211) (lf 1022439173552586808) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 5436088337) (lf 3227941) (lf 6789194543922755797030) (lf 5436088337)) (node (lf 26941055131661) (lf 119857371365406) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840311491) (lf 1144031961552912470) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598382910851810972958756) (lf 8559964867118130970636) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 2214797335) (lf 3490125) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 9297978767246163886132) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1022413881966198798) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859787) (lf 720654011879129102) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121431) (lf 3482023) (lf 34636831121431) (lf 34636831121431)) (node (lf 855784546461073558) (lf 1144014369366868022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569875) (lf 1022413883174158368) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8560226080294565445652) (lf 8121131093) (lf 8121131093))))) (node (node (node (node (lf 1138821) (lf 8121147497) (lf 7305631311597431685142) (lf 1138821)) (node (lf 122606352326811) (lf 3473791) (lf 122606352326811) (lf 122606352326811)) (node (lf 136901614280857) (lf 119859250413626) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232775721031) (lf 1022425978070679588) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 11476885643) (lf 3293449) (lf 6125057710773940551712) (lf 11476885643)) (node (lf 88859811120682653817520134) (lf 1144039658604183652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866527) (lf 8486529206778466173004) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 1022431477373730878) (lf 1826911) (lf 1826911))) (node (node (lf 10403094675) (lf 3424565) (lf 7674701315354766327856) (lf 10403094675)) (node (lf 130304812916909) (lf 8043591158634331406380) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023109831) (lf 16643981424) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999238) (lf 7674692288364302270476) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 50031738740763) (lf 3539287) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638464533) (lf 116560312827956) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858300559) (lf 1022420479438716948) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 7674692289463813898254) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 565253) (lf 1007675) (lf 8191147084731138834454) (lf 565253)) (node (lf 122608365592719) (lf 1144008872412823596) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 1135019264605519936) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631447) (lf 124805710577702) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 7527046280383705464964) (lf 3227925) (lf 8560118000500578123808) (lf 7527046280383705464964)) (node (lf 3825541157) (lf 9371756724247253647390) (lf 3825541157) (lf 3825541157)) (node (lf 35738222010401) (lf 136353267253326) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245099679) (lf 1022435876628267088) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10182981059645284720644) (lf 3506491) (lf 8560145035292481929272) (lf 10182981059645284720644)) (node (lf 16040468647) (lf 94565516705836) (lf 16040468647) (lf 16040468647)) (node (lf 1663051) (lf 124807724097604) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 5903633721598635327502) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 102815008776339) (lf 3162463) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 9150620987438333214772) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1712209) (lf 846759199962005526) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 8559964871516177481748) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 139269) (lf 69826975227999) (lf 7969930271034297679894) (lf 139269)) (node (lf 2617548835) (lf 139646903238720) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977645) (lf 15435874368) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900403601495359512) (lf 1044959919931719728) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 13892706443) (lf 3490079) (lf 8560262115688654241824) (lf 13892706443)) (node (lf 3020251171) (lf 1144001175226941470) (lf 3020251171) (lf 3020251171)) (node (lf 14161600707) (lf 138552693194836) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 6789041407241773760524) (lf 811075) (lf 811075))) (node (node (lf 118209782161559) (lf 3260741) (lf 8560226106682844512324) (lf 118209782161559)) (node (lf 35737416605713) (lf 11543642156) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 7010456380421731205134) (lf 811083) (lf 811083))) (node (node (lf 846764701211852940) (lf 3228009) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101717107957911) (lf 117659958689846) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107603027) (lf 1022418280818081818) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 792714904452071444) (lf 811091) (lf 811091)))) (node (node (node (lf 1384581) (lf 8121098305) (lf 8560027925209495666714) (lf 1384581)) (node (lf 88255274414891845003001860) (lf 14630838362) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 1144052852273938496) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 1022421581634715708) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 11879456911) (lf 3162407) (lf 7674674288259443916838) (lf 11879456911)) (node (lf 26941055082509) (lf 138549069316126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026932878448541828) (lf 14630649946) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 7674539165976971395084) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3825410069) (lf 3457359) (lf 3825410069) (lf 3825410069)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (node (lf 1062963875027697860) (lf 1022421578547707918) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1663147) (lf 7674584203072756809742) (lf 1663147) (lf 1663147))) (node (node (lf 52231030448159) (lf 3473779) (lf 52231030448159) (lf 52231030448159)) (node (lf 31339772813337) (lf 927843783054721082) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133264076821) (lf 1022420480244023328) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 5903651740395191353366) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155653) (lf 8121147495) (lf 7231817313704694988822) (lf 155653)) (node (lf 52228882915343) (lf 3449251) (lf 52228882915343) (lf 52228882915343)) (node (lf 35737953542185) (lf 1135009369000771642) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307530437) (lf 1022435873407041568) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 1138699) (lf 3260675) (lf 8560081968405024210970) (lf 1138699)) (node (lf 125905692598437) (lf 1089648) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956063) (lf 9371900864724097204300) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021967331868874) (lf 936852083230507068) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 11879587985) (lf 3326247) (lf 936839988132839462) (lf 11879587985)) (node (lf 90673421238057828838834188) (lf 9298185920734395400222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834058006599) (lf 1144034160576168026) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062975421309026468) (lf 8560009903114404757516) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10268893333) (lf 3260753) (lf 10268893333) (lf 10268893333)) (node (lf 12550856883) (lf 1026919677798383668) (lf 12550856883) (lf 12550856883)) (node (lf 1062963875027648652) (lf 124804099964942) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584194637) (lf 7010555459613533536270) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1597575) (lf 8120901689) (lf 8560009908611962896406) (lf 1597575)) (node (lf 122606352326799) (lf 774706006386376734) (lf 122606352326799) (lf 122606352326799)) (node (lf 1116994424628641944) (lf 136351925076026) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 52232641372183) (lf 1044959919126413348) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 9887797105876965343236) (lf 3260685) (lf 8560027928508030550048) (lf 9887797105876965343236)) (node (lf 12282290339) (lf 1144052852273938439) (lf 12282290339) (lf 12282290339)) (node (lf 1144019321196298398) (lf 9150621000632472748108) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52232909873183) (lf 1022425980218163268) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 14161207443) (lf 3424567) (lf 891809489417191472) (lf 14161207443)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486466157489704943750) (lf 139654889193596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 8560181039900245147660) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10404369013426501148690) (lf 3293529) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447603) (lf 9150548929844295155764) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609439695047) (lf 1022435872601735188) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 7969930266636251168782) (lf 8523751535) (lf 8523751535)))) (node (node (node (lf 1105927) (lf 2072701) (lf 7969822184643240591382) (lf 1105927)) (node (lf 1318945) (lf 1144013270459334708) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 1144027563506122816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 972895731106496662) (lf 846773493613166640) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 81605370651179753903570950) (lf 3211543) (lf 8560145022098342395936) (lf 81605370651179753903570950)) (node (lf 11342766245) (lf 102265185058846) (lf 11342766245) (lf 11342766245)) (node (lf 35737953509409) (lf 9298194954321929224270) (lf 35737953509409) (lf 35737953509409)) (node (lf 122609976598687) (lf 1044959922079203408) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7822230218758660702340) (lf 3309887) (lf 936849883737489464) (lf 7822230218758660702340)) (node (lf 12819193999) (lf 9371864818334892130348) (lf 12819193999) (lf 12819193999)) (node (lf 6107521035) (lf 1022401787203895308) (lf 6107521035) (lf 6107521035)) (node (lf 136355080093924) (lf 7010438366023221690382) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 8043618172539877081226) (lf 3375461) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638441930791) (lf 9372080995515052818484) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901283135817486237712) (lf 1022425977131155478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 6789122476433113088020) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 335889) (lf 140204511576254) (lf 8560289131788860375062) (lf 335889)) (node (lf 11476983971) (lf 963883578881130574) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 1035953265466703936) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762026649) (lf 1022424879901212728) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 2214731791) (lf 3277089) (lf 7674674287159932289060) (lf 2214731791)) (node (lf 11611234443) (lf 8486430102297896402974) (lf 11611234443) (lf 11611234443)) (node (lf 55531042086981) (lf 125358687682646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 6051198665889813790732) (lf 1859747) (lf 1859747))) (node (node (lf 6715326495144419672198) (lf 3227975) (lf 8560289163674697580624) (lf 6715326495144419672198)) (node (lf 11215908654132547092496) (lf 1035922479812231212) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 51132458639373) (lf 1130531059214909452) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941731) (lf 8559982882616152113166) (lf 1941731) (lf 1941731))) (node (node (lf 103364831641740) (lf 3391851) (lf 103364831641740) (lf 103364831641740)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 1022431474957811738) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 7674692292762348781588) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 155655) (lf 8523800663) (lf 8559982887014198624278) (lf 155655)) (node (lf 52231030431767) (lf 3416479) (lf 52231030431767) (lf 52231030431767)) (node (lf 94300641436780481776779288) (lf 9371864826031473524794) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 118761551708356) (lf 1022408385884373028) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 1812062219) (lf 3514795) (lf 8560145018799807512602) (lf 1812062219)) (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216672799) (lf 9371927886321861476428) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956382669815962) (lf 103360737542204) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1204243) (lf 3178801) (lf 7674674293757002055728) (lf 1204243)) (node (lf 103915460059301) (lf 9372062969021915398174) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 136354743648356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 6936768482219049484300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805780629) (lf 3424597) (lf 10805780629) (lf 10805780629)) (node (lf 12550824083) (lf 112162266251316) (lf 12550824083) (lf 12550824083)) (node (lf 61029271347279) (lf 1022401787740766228) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693613) (lf 792711605917188110) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1335443) (lf 16712007864) (lf 7305658333195195957270) (lf 1335443)) (node (lf 122606218076311) (lf 810742499852582956) (lf 122606218076311) (lf 122606218076311)) (node (lf 94905178124558541550665770) (lf 1144016568390123578) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 846767996055027750) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 9731940491) (lf 3211535) (lf 7231916398394055458848) (lf 9731940491)) (node (lf 8486322021408760414342) (lf 94568603549726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 9372081008709192351820) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364418591) (lf 1022439174357893188) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1220629) (lf 3227961) (lf 999895880608481328) (lf 1220629)) (node (lf 8707709976289488486540) (lf 837764092986343468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028807) (lf 1144039658134306916) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 5534689832924518449166) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12550660251) (lf 3440987) (lf 12550660251) (lf 12550660251)) (node (lf 103915996995733) (lf 136351522422836) (lf 103915996995733) (lf 103915996995733)) (node (lf 131406606491791) (lf 1130531059751780372) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735119) (lf 8560289127390813863950) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 581639) (lf 114852565098911132447113276) (lf 7674692293861860409366) (lf 581639)) (node (lf 1297071879269629976) (lf 12483354682) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1548349) (lf 1135023662652096576) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 1022425978875985968) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 87420906365067) (lf 3326231) (lf 7674737335355692335136) (lf 87420906365067)) (node (lf 11879653541) (lf 918821190502973470) (lf 11879653541) (lf 11879653541)) (node (lf 96716463925156082222497824) (lf 119860995244116) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1004422578034032798) (lf 1044959922616074328) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 84022336846697872777953286) (lf 3522881) (lf 8560226102284798001212) (lf 84022336846697872777953286)) (node (lf 855780697633505422) (lf 9371873825534146887724) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13758980235) (lf 1022413881831981068) (lf 13758980235) (lf 13758980235)) (node (lf 136355080077480) (lf 675618015605342222) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 10403094669) (lf 3506533) (lf 10403094669) (lf 10403094669)) (node (lf 34638307581975) (lf 12214337590) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027440332) (lf 124804636835862) (lf 14027440332) (lf 14027440332)) (node (lf 958563) (lf 7231862348601457147924) (lf 958563) (lf 958563)))) (node (node (node (lf 598057) (lf 8523849793) (lf 7010483408616565243930) (lf 598057)) (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1144039658134208576) (lf 139100906021037) (lf 139100906021037)) (node (lf 136354006220952) (lf 1022435875017654328) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 3288473613) (lf 3424547) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 12550758563) (lf 9298113863140357341214) (lf 12550758563) (lf 12550758563)) (node (lf 97926681115943859833552900) (lf 139652339056726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731139018789) (lf 5903633720499123699724) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7896026205551422750854) (lf 3375437) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 114912724082885) (lf 1022405085873045518) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 7010483402019495477262) (lf 1958115) (lf 1958115))) (node (node (lf 34636831121435) (lf 3285391) (lf 34636831121435) (lf 34636831121435)) (node (lf 855785096552530070) (lf 9150611981338590085174) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14430134467) (lf 1130531060154433562) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8560172037099036901396) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 548875) (lf 7986667575) (lf 6936696430122569564182) (lf 548875)) (node (lf 88521357615255) (lf 3383707) (lf 88521357615255) (lf 88521357615255)) (node (lf 136901614297257) (lf 116560715481146) (lf 136901614297257) (lf 136901614297257)) (node (lf 118761551593620) (lf 1022420480512458788) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 13624254603) (lf 3211529) (lf 936833391063072794) (lf 13624254603)) (node (lf 30239321546787) (lf 17046757502) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200551866551) (lf 136353133035596) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718556749) (lf 1044938474623098940) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 5570207763) (lf 3309873) (lf 7969840213335401267248) (lf 5570207763)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211393151171) (lf 136354877866086) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14563942553) (lf 3424599) (lf 14563942553) (lf 14563942553)) (node (lf 33538661834773) (lf 9150512901047276126260) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 1022413882368851988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 7231952417295469838350) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 106501) (lf 1024123) (lf 7305703369191469744150) (lf 106501)) (node (lf 105014031999119) (lf 11543830572) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 981896874993221696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 1022425978204897318) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 11611021453) (lf 3326223) (lf 8560081971703559094304) (lf 11611021453)) (node (lf 3825541159) (lf 810734798640676894) (lf 3825541159) (lf 3825541159)) (node (lf 4362592305) (lf 119860592590926) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357382309134366) (lf 124807858061382) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 10182981044251920580612) (lf 3391803) (lf 7674692312553558081592) (lf 10182981044251920580612)) (node (lf 11879669903) (lf 9371783753541599313964) (lf 11879669903) (lf 11879669903)) (node (lf 5973352521) (lf 1144052852273938544) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 7674512145478718750734) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12550627467) (lf 3195229) (lf 12550627467) (lf 12550627467)) (node (lf 101716973625493) (lf 1026919678603984948) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125297806) (lf 1022408384944848918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 6789077440436839301140) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1630343) (lf 139105000063164) (lf 7674728322658879438870) (lf 1630343)) (node (lf 10805829785) (lf 524295) (lf 10805829785) (lf 10805829785)) (node (lf 33539064504365) (lf 14630469696) (lf 33539064504365) (lf 33539064504365)) (node (lf 12691760790363645214744) (lf 124806381666352) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13892722831) (lf 3277083) (lf 936836689597956128) (lf 13892722831)) (node (lf 15637815465) (lf 86868935311390) (lf 15637815465) (lf 15637815465)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 5682236762817187397644) (lf 1859683) (lf 1859683))) (node (node (lf 84023517546408279781031942) (lf 3178821) (lf 891820484533469252) (lf 84023517546408279781031942)) (node (lf 1071961176731336846) (lf 119858310889516) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14698504387) (lf 1022421578413490188) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411))) (node (node (lf 12684894357) (lf 3457383) (lf 12684894357) (lf 12684894357)) (node (lf 93696104730989123407855638) (lf 9371873831031705026614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027423888) (lf 1022407285701640218) (lf 14027423888) (lf 14027423888)) (node (lf 974947) (lf 6936768486617095995412) (lf 974947) (lf 974947)))) (node (node (node (lf 1384583) (lf 8389599345) (lf 8191075029336124031002) (lf 1384583)) (node (lf 55528894341157) (lf 1026938371845161046) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091061) (lf 1144040757645852736) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 1044959920468590648) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 5436219409) (lf 3260709) (lf 6936768496512700645414) (lf 5436219409)) (node (lf 24741897609229) (lf 125354929586206) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377182403) (lf 9372062999808240975958) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 6493947545257412608012) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3825410071) (lf 3359055) (lf 3825410071) (lf 3825410071)) (node (lf 3691421747) (lf 837768491032854580) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1022418280012775438) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 8191075022739054264334) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165847) (lf 3359091) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515577) (lf 9372062982216054931510) (lf 1515577) (lf 1515577)) (node (lf 8043744303020015894674) (lf 1130500274231050272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8560262109091584475156) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1204357) (lf 66528440295513) (lf 7674566193072293806102) (lf 1204357)) (node (lf 88521357582479) (lf 3506559) (lf 88521357582479) (lf 88521357582479)) (node (lf 833265998702641304) (lf 9298140900131284402234) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65427317923927) (lf 1022431475628900388) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 13624369291) (lf 3326217) (lf 6493992592248802672672) (lf 13624369291)) (node (lf 10847144912192706764806) (lf 1144040758115811430) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819292319) (lf 1026932872743518284) (lf 12819292319) (lf 12819292319)) (node (lf 52232909938767) (lf 972881979761164350) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 12013707411) (lf 3473717) (lf 7305793455477668479024) (lf 12013707411)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 963883583311200390) (lf 16912449648) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071984270166999206) (lf 8560136003903971360780) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 50031738707987) (lf 3178841) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 8412670159695316156468) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945543) (lf 1022421578950361108) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484269) (lf 8191201123528620867598) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1155205) (lf 2072827) (lf 8560081966206000955414) (lf 1155205)) (node (lf 7010483411371519295630) (lf 98965106720820) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399648923) (lf 1144026463994478656) (lf 103916399648923) (lf 103916399648923)) (node (lf 118211661586583) (lf 1022439172344627238) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1171471) (lf 3277077) (lf 7674692299359418548256) (lf 1171471)) (node (lf 7046766629) (lf 100066161770526) (lf 7046766629) (lf 7046766629)) (node (lf 4362575929) (lf 138552290541646) (lf 4362575929) (lf 4362575929)) (node (lf 140202699612367) (lf 124808529150032) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 12147925139) (lf 3522875) (lf 7305793459875714990136) (lf 12147925139)) (node (lf 12819243151) (lf 1135001672419377196) (lf 12819243151) (lf 12819243151)) (node (lf 5302231115) (lf 124808529403984) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 6124994650483552600078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 102815008776331) (lf 3244383) (lf 102815008776331) (lf 102815008776331)) (node (lf 828761849185206420) (lf 9371981916323250487348) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62127843434573) (lf 1022420479572934678) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 5903651739295679725588) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 204805) (lf 115457101795695841518534718) (lf 936831192039817238) (lf 204805)) (node (lf 87650737709102135901454371) (lf 927853682484691020) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311925) (lf 917568) (lf 68723839311925) (lf 68723839311925)) (node (lf 12691900403601361141784) (lf 1130531061630828592) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 13892837519) (lf 3522847) (lf 8560289137286418513952) (lf 13892837519)) (node (lf 3959791659) (lf 112160789856286) (lf 3959791659) (lf 3959791659)) (node (lf 8338874188302428700867) (lf 139652204838996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 7305550241306580729868) (lf 811043) (lf 811043))) (node (node (lf 100615985488019) (lf 3293509) (lf 936857580318883910) (lf 100615985488019)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 42336231399437) (lf 1022435872064864268) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 7231817309306648477710) (lf 811051) (lf 811051))) (node (node (lf 87971266199692) (lf 3260777) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015777091751) (lf 8486466144289054965814) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 846761398985261082) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 8191147083631627206676) (lf 811059) (lf 811059)))) (node (node (node (lf 1253521) (lf 1729451534465302592) (lf 8560036932408750424090) (lf 1253521)) (node (lf 88255274414894044227608580) (lf 15301910628) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356244535) (lf 113263388508236) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 882808887701962812) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 14026940559) (lf 3211559) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 33538393350157) (lf 139648580960286) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026937276495052932) (lf 136354072559706) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 6493974566855176880140) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5972893717) (lf 3539279) (lf 5972893717) (lf 5972893717)) (node (lf 12282405043) (lf 9371783757939645825076) (lf 12282405043) (lf 12282405043)) (node (lf 936861435992506508) (lf 1022424877082640398) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023323630321834) (lf 8560027918612425900046) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 17044242358287) (lf 3506547) (lf 17044242358287) (lf 17044242358287)) (node (lf 66524279136309) (lf 963872580610555962) (lf 66524279136309) (lf 66524279136309)) (node (lf 48933972254741) (lf 1022421579755667488) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 6493947550754970746902) (lf 7852564565) (lf 7852564565)))))) (node (node (node (node (node (lf 286725) (lf 8121147479) (lf 7674539171474529533974) (lf 286725)) (node (lf 52231030431771) (lf 3187075) (lf 52231030431771) (lf 52231030431771)) (node (lf 66524816023605) (lf 1144016568389730362) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530389) (lf 124805307924512) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 1006739467) (lf 3293443) (lf 7674674281662374150170) (lf 1006739467)) (node (lf 125906229502117) (lf 1106032) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 117661435084876) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967331868826) (lf 1022431477239513148) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 14027071633) (lf 3375405) (lf 8560226090190170095654) (lf 14027071633)) (node (lf 97318390292645) (lf 9371972897029367824414) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687899719) (lf 9372063002007264231514) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455))) (node (node (lf 10805780631) (lf 3293521) (lf 10805780631) (lf 10805780631)) (node (lf 12282388643) (lf 98963563216948) (lf 12282388643) (lf 12282388643)) (node (lf 1695823) (lf 1022439170734014478) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7231916388498450808846) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1204363) (lf 66527500640313) (lf 7231862349700968775702) (lf 1204363)) (node (lf 122608365609119) (lf 10604290078) (lf 122608365609119) (lf 122608365609119)) (node (lf 1116994424494424216) (lf 138550948364346) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103367511432038939215151174) (lf 1130531060825522212) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 81000834017446539126980612) (lf 3293453) (lf 8560036935707285307424) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 1144052852877934716) (lf 15503515811) (lf 15503515811)) (node (lf 35738356260921) (lf 9371981929517390020684) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364451359) (lf 1022431477776384068) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 12013756563) (lf 3522871) (lf 936845485690978352) (lf 12013756563)) (node (lf 6936768500368374268044) (lf 100067101294636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528773) (lf 1035953266137808996) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 936825694481678348) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10404369013426501148682) (lf 3342681) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101716973740197) (lf 119858847760436) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609439694991) (lf 124804502618132) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 936826793993306126) (lf 7584211023) (lf 7584211023)))) (node (node (node (lf 122887) (lf 8389566557) (lf 8560117995003019984918) (lf 122887)) (node (lf 35736342749201) (lf 12214919222) (lf 35736342749201) (lf 35736342749201)) (node (lf 9224227824150619963546) (lf 981901273039798336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962077846) (lf 1022420481317765168) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 9961593089371192508422) (lf 3227927) (lf 7305793446681575456800) (lf 9961593089371192508422)) (node (lf 11879653543) (lf 837756399626174494) (lf 11879653543) (lf 11879653543)) (node (lf 4362543153) (lf 1144027563506401358) (lf 4362543153) (lf 4362543153)) (node (lf 140202699579551) (lf 1130531063778312272) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1237015) (lf 3350935) (lf 8560226100085774745656) (lf 1237015)) (node (lf 12819161231) (lf 113261241024556) (lf 12819161231) (lf 12819161231)) (node (lf 13893214411) (lf 1022405085738827788) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542568) (lf 7231799294908138962958) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10805797013) (lf 3391845) (lf 10805797013) (lf 10805797013)) (node (lf 34638441930775) (lf 7896044233139708969014) (lf 34638441930775) (lf 34638441930775)) (node (lf 12396716465226540187664) (lf 936831192509579286) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7583965233) (lf 7674566191972782178324) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 598033) (lf 1148555359906676926) (lf 6493974574551758274586) (lf 598033)) (node (lf 12013854883) (lf 1035941173053407310) (lf 12013854883) (lf 12013854883)) (node (lf 12685107381) (lf 125351842578496) (lf 12685107381) (lf 12685107381)) (node (lf 136354006221012) (lf 1022425979412856888) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 3288473615) (lf 3293473) (lf 7231970443788607258660) (lf 3288473615)) (node (lf 1400995) (lf 8043735266125826129950) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 14362214486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069))) (node (node (lf 7895918115861830975622) (lf 3260743) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914660876304) (lf 1144008871808729132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100344827939109294114947140) (lf 1022398488803180558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 1302559) (lf 3441003) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916739) (lf 124804905271322) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 8560136008302017871892) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 548871) (lf 8523800631) (lf 6051252714582900473878) (lf 548871)) (node (lf 52231030431759) (lf 3441021) (lf 52231030431759) (lf 52231030431759)) (node (lf 94300641436780481642561560) (lf 113262180548666) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 118761551708308) (lf 1022413883442593828) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 9597722763) (lf 3547567) (lf 7674728324857902694426) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 16912539772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11732417495893935570974) (lf 125358016593996) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 51133398294605) (lf 124807186972732) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1543675923) (lf 3211569) (lf 8560118009296671146032) (lf 1543675923)) (node (lf 95119232770189) (lf 6715425585324827770924) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 138553766936676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 7231916387398939181068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12416393365) (lf 3473749) (lf 12416393365) (lf 12416393365)) (node (lf 6863008549520194945170) (lf 113261777895476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232238784527) (lf 1022405086275698708) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389501005) (lf 8191147080333092323342) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 1597587) (lf 16711876792) (lf 6789194535126662774806) (lf 1597587)) (node (lf 105014032031887) (lf 810742494416699399) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 9372062984415078187066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 1022420480646676518) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11610988683) (lf 3244303) (lf 7674638256163890004000) (lf 11610988683)) (node (lf 1384489) (lf 774706004842872862) (lf 1384489) (lf 1384489)) (node (lf 35738356228129) (lf 116562057658446) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364353055) (lf 1044959921273897028) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 46732801122323) (lf 3277113) (lf 1044931877553274928) (lf 46732801122323)) (node (lf 8707709974640019669132) (lf 7822257251347178405932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 1144040757645934694) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 5682263785514463297550) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14698143899) (lf 3473755) (lf 14698143899) (lf 14698143899)) (node (lf 99517816152213) (lf 138550545711156) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125297862) (lf 1022401787874983958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 5682272796012252938260) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1171591) (lf 16980590828) (lf 8191201127926667378710) (lf 1171591)) (node (lf 1297071879269629968) (lf 1144016568994218042) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738222026805) (lf 14362001472) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526426882133) (lf 1022431476434206768) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 9731956875) (lf 3162395) (lf 7969885240535582031904) (lf 9731956875)) (node (lf 12416524453) (lf 954849988058808350) (lf 12416524453) (lf 12416524453)) (node (lf 4765294659) (lf 8412697198885266473044) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530088606) (lf 124809468690524) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 84023517438318590189256710) (lf 3547567) (lf 8191291221909447508030) (lf 84023517438318590189256710)) (node (lf 1071961176731369638) (lf 116559775957036) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 13893198019) (lf 1022418279878557708) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 8191029986742780477454) (lf 893027) (lf 893027))) (node (node (lf 12684845205) (lf 3539301) (lf 12684845205) (lf 12684845205)) (node (lf 65425170161703) (lf 100063074844726) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912791199888) (lf 1022439171270885398) (lf 114912791199888) (lf 114912791199888)) (node (lf 958547) (lf 7674584206371291693076) (lf 958547) (lf 958547)))) (node (node (node (lf 79791760605869320014184452) (lf 8523817073) (lf 7231844337501482516506) (lf 79791760605869320014184452)) (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980091067) (lf 126451354222656) (lf 16980091067) (lf 16980091067)) (node (lf 136354006204568) (lf 972878682836893752) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 5435957261) (lf 3178789) (lf 936838888621211684) (lf 5435957261)) (node (lf 12550758539) (lf 117658348077086) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115943860034904068) (lf 8486529212276024311894) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 6493929530858903093260) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1253401) (lf 3440973) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 7822239241346715402292) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082829) (lf 1022407284896333838) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958091) (lf 7231844330904412749838) (lf 1958091) (lf 1958091))) (node (node (lf 52229017165851) (lf 3408241) (lf 52229017165851) (lf 52229017165851)) (node (lf 828762948696850582) (lf 9150620988537844842550) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14430134419) (lf 1022407286104293408) (lf 14430134419) (lf 14430134419)) (node (lf 137454121795762) (lf 8560181044298291658772) (lf 137454121795762) (lf 137454121795762))))) (node (node (node (node (lf 286739) (lf 113039213253971785714155574) (lf 7010483406417541988374) (lf 286739)) (node (lf 88521357615247) (lf 3408255) (lf 88521357615247) (lf 88521357615247)) (node (lf 136901614297241) (lf 8412670162993851039802) (lf 136901614297241) (lf 136901614297241)) (node (lf 1761367) (lf 1022421580024102948) (lf 1761367) (lf 1761367))) (node (node (lf 10403045515) (lf 3227913) (lf 8191291202118238208026) (lf 10403045515)) (node (lf 10846928731713944436742) (lf 1035953267547095140) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12819325087) (lf 138552156323916) (lf 12819325087) (lf 12819325087)) (node (lf 1567303803656110156) (lf 1044959920737026108) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1812127763) (lf 3375413) (lf 846773493143404592) (lf 1812127763)) (node (lf 130304007577765) (lf 7600869300864496861228) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007486173379) (lf 138553901154406) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777063) (lf 7674674273965792755724) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14564139161) (lf 3473751) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286629) (lf 9298086853637220974644) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 1022418280415428628) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676941) (lf 7674674275065304383502) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 172037) (lf 1040507) (lf 7674638250666331865110) (lf 172037)) (node (lf 122606218043535) (lf 1135001673158066220) (lf 122606218043535) (lf 122606218043535)) (node (lf 105016045559987) (lf 13690830912) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311441649815) (lf 1022431475763118118) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13758505101) (lf 3178773) (lf 6936804522011184791584) (lf 13758505101)) (node (lf 7046766631) (lf 98966650126366) (lf 7046766631) (lf 7046766631)) (node (lf 4362592289) (lf 125358150811726) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099727) (lf 1022439174492110918) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 83418980840614172431630340) (lf 3440955) (lf 8560136028093227171896) (lf 83418980840614172431630340)) (node (lf 12819243175) (lf 918828887084367916) (lf 12819243175) (lf 12819243175)) (node (lf 7047094345) (lf 9372081032898448162936) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 8559955861018387841038) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14698111115) (lf 3244381) (lf 14698111115) (lf 14698111115)) (node (lf 103915996881045) (lf 9150611980239078457396) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125265038) (lf 1022413882503069718) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2089199) (lf 7674521155976508391444) (lf 2089199) (lf 2089199)))) (node (node (node (lf 139271) (lf 2089087) (lf 7674737329858134196246) (lf 139271)) (node (lf 10805829777) (lf 1105984) (lf 10805829777) (lf 10805829777)) (node (lf 68723570860085) (lf 1135026961187029056) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691900403601495457816) (lf 138000521199664) (lf 12691900403601495457816) (lf 12691900403601495457816))) (node (node (lf 10671480971) (lf 3326235) (lf 8191291205416773091360) (lf 10671480971)) (node (lf 15637881001) (lf 1116979577060065310) (lf 15637881001) (lf 15637881001)) (node (lf 14161584323) (lf 14227996756) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 5903597691702104670220) (lf 827491) (lf 827491))) (node (node (lf 118207768879251) (lf 3195205) (lf 8560181070686570725444) (lf 118207768879251)) (node (lf 1071961176328683662) (lf 9298140892434703007788) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 1007727) (lf 6789095451536813932558) (lf 1007727) (lf 1007727))) (node (node (lf 12684894349) (lf 3178857) (lf 12684894349) (lf 12684894349)) (node (lf 93696104730988573316399126) (lf 8043735279319965663286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728595) (lf 1022408385213284378) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7305703368091958116372) (lf 974931) (lf 974931)))) (node (node (node (lf 1187973) (lf 8389599297) (lf 8560009910810986151962) (lf 1187973)) (node (lf 88253503491431971867082756) (lf 1117010363385823237) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 138546787516480) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961290) (lf 1130531062167699512) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 9731956877) (lf 3309861) (lf 8560081975002093977638) (lf 9731956877)) (node (lf 33538124898317) (lf 10604118046) (lf 33538124898317) (lf 33538124898317)) (node (lf 125908377247941) (lf 125358956118106) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 6789095450437302304780) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5972893719) (lf 3408207) (lf 5972893719) (lf 5972893719)) (node (lf 3959857203) (lf 7600896326860307644468) (lf 3959857203) (lf 3959857203)) (node (lf 130306155323533) (lf 846754801915494414) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 8560009904213916385294) (lf 2056395) (lf 2056395))) (node (node (lf 34636831121423) (lf 3391859) (lf 34636831121423) (lf 34636831121423)) (node (lf 35737953558581) (lf 9372080996614564446262) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 1022418281220735008) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 1044916484390486036) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1138823) (lf 66528440295481) (lf 7969714098252183502870) (lf 1138823)) (node (lf 105014166282391) (lf 3539327) (lf 105014166282391) (lf 105014166282391)) (node (lf 1116994424628740264) (lf 125356808634426) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232775720983) (lf 1022435873675477028) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 7453250302387237781643) (lf 3178765) (lf 6789140497428692369440) (lf 7453250302387237781643)) (node (lf 10847144912192639614982) (lf 1144040757645852679) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 9150611993433217990732) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 1022435875420307518) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 14161191059) (lf 3522869) (lf 7674728336952530599984) (lf 14161191059)) (node (lf 103915460010125) (lf 8412526040109193527340) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035941177349128326) (lf 17046683760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1044962122311188646) (lf 8560145011103226118156) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 50031738707979) (lf 3211609) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593337380) (lf 9298113875234985246772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405666967751) (lf 1022424877485293588) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906480301) (lf 8560136005003482988558) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1220741) (lf 2089211) (lf 6936804516513626652694) (lf 1220741)) (node (lf 8191075032088930599054) (lf 927840488345157684) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276715) (lf 963883575726948416) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976533143) (lf 1044959919260631078) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 43432789811215) (lf 3293461) (lf 8191201133424225517600) (lf 43432789811215)) (node (lf 3825606697) (lf 8412535039611866890270) (lf 3825606697) (lf 3825606697)) (node (lf 35738221944865) (lf 139651802185806) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610245034143) (lf 138002668683344) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14295408787) (lf 3244349) (lf 7674728341350577111096) (lf 14295408787)) (node (lf 16040583345) (lf 1144008871808335916) (lf 16040583345) (lf 16040583345)) (node (lf 6107537483) (lf 1022395190134030348) (lf 6107537483) (lf 6107537483)) (node (lf 128108608659625) (lf 6493929531958414721038) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 1116991671688364084) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 44535523155985) (lf 1022421579084578838) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584194609) (lf 8559982885914686996500) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 335877) (lf 140203773386943) (lf 8191291199919214952470) (lf 335877)) (node (lf 11208532131) (lf 13691314252) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 16643981376) (lf 68723839311917) (lf 68723839311917)) (node (lf 136903762043093) (lf 846777891659677752) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 7600770206283894702214) (lf 3178785) (lf 7674638258362913259556) (lf 7600770206283894702214)) (node (lf 1417387) (lf 9298077834343338311710) (lf 1417387) (lf 1417387)) (node (lf 1613893) (lf 9298185950421209350228) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 7674485122781442850828) (lf 1876195) (lf 1876195))) (node (node (lf 118208171532435) (lf 3342661) (lf 8560226107782356140102) (lf 118208171532435)) (node (lf 62125695672337) (lf 138550008840236) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132727140421) (lf 124803965747212) (lf 51132727140421) (lf 51132727140421)) (node (lf 614443) (lf 7674539167076483022862) (lf 614443) (lf 614443))) (node (node (lf 103364831690900) (lf 3309929) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586627) (lf 1022420479841370138) (lf 6107586627) (lf 6107586627)) (node (lf 679987) (lf 8560081965106489327636) (lf 679987) (lf 679987)))) (node (node (node (lf 1384593) (lf 3162371) (lf 7305703371390492999706) (lf 1384593)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244511) (lf 9371873843126332932172) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825607806998102042) (lf 1022424880169648188) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 10805715085) (lf 3227943) (lf 7010609516003201613862) (lf 10805715085)) (node (lf 33538124849165) (lf 8486529181489698734110) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 138553095848026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040516) (lf 6789122472035066576908) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3825475609) (lf 3178833) (lf 3825475609) (lf 3825475609)) (node (lf 12550840499) (lf 918833285130879028) (lf 12550840499) (lf 12550840499)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 6494001589552452780046) (lf 1941613) (lf 1941613))) (node (node (lf 34636696870935) (lf 3539315) (lf 34636696870935) (lf 34636696870935)) (node (lf 35737953558569) (lf 12482773050) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995510293) (lf 1022424878290599968) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 6789095455934860443670) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 548869) (lf 8121147447) (lf 693636812161368086) (lf 548869)) (node (lf 34636696838159) (lf 3219847) (lf 34636696838159) (lf 34636696838159)) (node (lf 94298575369917379513745432) (lf 112162668904506) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 117112149942421) (lf 1022439171941974048) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1812045835) (lf 3326211) (lf 8560117997202043240474) (lf 1812045835)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 119860458373196) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021967331803290) (lf 972880880249536572) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 14027202705) (lf 3440941) (lf 6936804530807277813808) (lf 14027202705)) (node (lf 103915728511147) (lf 1035914783230836766) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127239) (lf 7674584201973245181964) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 12416393367) (lf 3342673) (lf 12416393367) (lf 12416393367)) (node (lf 12282388627) (lf 1135006070465888308) (lf 12282388627) (lf 12282388627)) (node (lf 52232238784583) (lf 1044959917650018318) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 7305703364793423233038) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1335435) (lf 136904835801273) (lf 8560027923010472411158) (lf 1335435)) (node (lf 87421577519247) (lf 1035914784774340638) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 1022413883576811558) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9887797121270128132100) (lf 3326221) (lf 6789194540624220913696) (lf 9887797121270128132100)) (node (lf 127005875298467) (lf 6641602572536254922782) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356260913) (lf 1144026463994773580) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364418639) (lf 1022435875822960708) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14161240211) (lf 3178809) (lf 8191291214212866113584) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 9297978762848117375020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416071) (lf 9150621013826612281444) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 8560226075896518934540) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10671579283) (lf 3359067) (lf 10671579283) (lf 10671579283)) (node (lf 101716973740181) (lf 126455917625396) (lf 101716973740181) (lf 101716973740181)) (node (lf 131406606491847) (lf 1022439171136667668) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735143) (lf 8191291195521168441358) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 188423) (lf 8389566525) (lf 7010609507207108591638) (lf 188423)) (node (lf 10625612834976808763408) (lf 1026920779524898870) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9224218816401005428890) (lf 14227767360) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917328870719638) (lf 1022421580829409328) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 9961593097067841052678) (lf 3277079) (lf 7674728328156437577760) (lf 9961593097067841052678)) (node (lf 12416524455) (lf 9150422816960100646942) (lf 12416524455) (lf 12416524455)) (node (lf 4362543137) (lf 117661971955796) (lf 4362543137) (lf 4362543137)) (node (lf 140202699514015) (lf 124809066020952) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 30238650343447) (lf 3375425) (lf 1044936275599786040) (lf 30238650343447)) (node (lf 16040386703) (lf 8412643133699505373228) (lf 16040386703) (lf 16040386703)) (node (lf 13758980291) (lf 1022407284762116108) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425576) (lf 7305586271203111387150) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10805797005) (lf 3424613) (lf 10805797005) (lf 10805797005)) (node (lf 65425170178103) (lf 102266795671606) (lf 65425170178103) (lf 65425170178103)) (node (lf 12396716465226405969936) (lf 1022431474689376278) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 111225344864161882050265136) (lf 7969714097152671875092) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 335897) (lf 8523849849) (lf 6789122479731647971354) (lf 335897)) (node (lf 12013887651) (lf 1144027563506122759) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 1117018059967332416) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311374647448) (lf 1022431476971077688) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 5435957263) (lf 3326241) (lf 7674692301558441803812) (lf 5435957263)) (node (lf 1532075) (lf 116558836432926) (lf 1532075) (lf 1532075)) (node (lf 97926681079912863791333380) (lf 136353804124246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 7674512144379207122956) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7896026202252887867526) (lf 3293511) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11216124835161333628944) (lf 9298276000423524368428) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100344827939109294114947084) (lf 1022399588314824718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707))) (node (node (lf 18144022454295) (lf 3457387) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 1022439171539320858) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8560145015501272629268) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 155659) (lf 7986798679) (lf 6493974572352735019030) (lf 155659)) (node (lf 86441664369572614550798358) (lf 3473789) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107974313) (lf 8412643141396086767674) (lf 101717107974313) (lf 101717107974313)) (node (lf 972894631594852500) (lf 1022418281489170468) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10403029131) (lf 3383707) (lf 7674737332057157451802) (lf 10403029131)) (node (lf 8412526040113757855876) (lf 17046741118) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325111) (lf 126457528238156) (lf 12819325111) (lf 12819325111)) (node (lf 68725718605909) (lf 999902478013808700) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1812111379) (lf 3244337) (lf 7305757426680649449520) (lf 1812111379)) (node (lf 103915460059277) (lf 6862999537914772619308) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217821735768226848774) (lf 139653278580836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108202919607636519910162470) (lf 7674638245168773726220) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 14563877013) (lf 3490133) (lf 14563877013) (lf 14563877013)) (node (lf 1482805) (lf 8412643138097551884340) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 1022407285298987028) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 8560081961807954444302) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1597603) (lf 136904768684216) (lf 6936768487716607623190) (lf 1597603)) (node (lf 122606218076303) (lf 810742499986800684) (lf 122606218076303) (lf 122606218076303)) (node (lf 94905178124558541550600218) (lf 9372080998813587701818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1022421580158320678) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13758472331) (lf 3260687) (lf 792721501521838112) (lf 13758472331)) (node (lf 2751782949) (lf 9371720695450234617886) (lf 2751782949) (lf 2751782949)) (node (lf 4362592313) (lf 117661569302606) (lf 4362592313) (lf 4362592313)) (node (lf 12913148743045081579550) (lf 1022431477910601798) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 46732801155093) (lf 3309881) (lf 8560289146082511536176) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973286981) (lf 9372063008604333998182) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 5903624714399380570126) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12550627475) (lf 3490139) (lf 12550627475) (lf 12550627475)) (node (lf 103916265447589) (lf 139650057355316) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191291231262545068174) (lf 1022405086409916438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 5903633724897170210836) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1237127) (lf 139105000063164) (lf 8560136009401529499670) (lf 1237127)) (node (lf 10625612834976808763408) (lf 524293) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738222026797) (lf 117655261069376) (lf 35738222026797) (lf 35738222026797)) (node (lf 48934106603545) (lf 1130517867491098672) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 10671497359) (lf 3195163) (lf 8560181050895361425440) (lf 10671497359)) (node (lf 15637749925) (lf 10603724830) (lf 15637749925) (lf 15637749925)) (node (lf 97322144410151951708749891) (lf 9298140914424935563348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144036915530023070) (lf 127558583386204) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 84023517546404981246148614) (lf 3359043) (lf 8560226103384309628990) (lf 84023517546404981246148614)) (node (lf 1071953479747289230) (lf 117659287601196) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14698537163) (lf 846753702403866636) (lf 14698537163) (lf 14698537163)) (node (lf 893003) (lf 8559964868217642598414) (lf 893003) (lf 893003))) (node (node (lf 12684845197) (lf 3359079) (lf 12684845197) (lf 12684845197)) (node (lf 93694038668630720082395158) (lf 112162400469046) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912791199888) (lf 1044959918186889238) (lf 114912791199888) (lf 114912791199888)) (node (lf 958515) (lf 8560027921910960783380) (lf 958515) (lf 958515)))) (node (node (node (lf 1187975) (lf 8523817025) (lf 7674566195271317061658) (lf 1187975)) (node (lf 55528357437477) (lf 1026937272333533268) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685058221) (lf 1117019159478976576) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 124806918537272) (lf 1794139) (lf 1794139))) (node (node (lf 3288604689) (lf 3195173) (lf 8560226089090658467876) (lf 3288604689)) (node (lf 1417261) (lf 8412679154799943008286) (lf 1417261) (lf 1417261)) (node (lf 117111747289283) (lf 9150611998930776129622) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280612) (lf 7674521151578461880332) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1677910037) (lf 3457357) (lf 1677910037) (lf 1677910037)) (node (lf 97318323159184) (lf 100067638165556) (lf 97318323159184) (lf 97318323159184)) (node (lf 112713566560397) (lf 1022408384407977998) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 7674566188674247294990) (lf 1958059) (lf 1958059))) (node (node (lf 18144022421519) (lf 3441009) (lf 18144022421519) (lf 18144022421519)) (node (lf 855785096552431766) (lf 9371981917422762115126) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14698569923) (lf 1022408385615937568) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 936830092528189460) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2039929) (lf 7231844335302459260950) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 3441023) (lf 105014166282395) (lf 105014166282395)) (node (lf 136901614280873) (lf 117660227125306) (lf 136901614280873) (lf 136901614280873)) (node (lf 48934106587207) (lf 1022424878559035428) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 13624270987) (lf 3260681) (lf 8560226083593100328986) (lf 13624270987)) (node (lf 10847144904496058220550) (lf 1035953267681312868) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325179) (lf 139651667968076) (lf 17114325179) (lf 17114325179)) (node (lf 1567320846287667276) (lf 1022424880303865918) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 10134659219) (lf 3391797) (lf 8560136023695180660784) (lf 10134659219)) (node (lf 103915728511117) (lf 7822230229749414133804) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044291) (lf 139653412798566) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 8560117989505461846028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 8043735278220454035508) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609573945547) (lf 846758100450377748) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676909) (lf 8560117990604973473806) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 303109) (lf 1007707) (lf 792716003963699222) (lf 303109)) (node (lf 122608365592727) (lf 1144008872278605868) (lf 122608365592727) (lf 122608365592727)) (node (lf 105016045559979) (lf 1026932871938015296) (lf 105016045559979) (lf 105016045559979)) (node (lf 122609976631495) (lf 1022435873809694758) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 13758734477) (lf 3195157) (lf 7674674284960909033504) (lf 13758734477)) (node (lf 3288670245) (lf 810734801861902366) (lf 3288670245) (lf 3288670245)) (node (lf 35738222010417) (lf 13825343566) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202699612375) (lf 1044959921408114758) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10182981059645083369476) (lf 3473723) (lf 7674701319752812838968) (lf 10182981059645083369476)) (node (lf 11879637135) (lf 11543248940) (lf 11879637135) (lf 11879637135)) (node (lf 7047159881) (lf 138001326563388) (lf 7047159881) (lf 7047159881)) (node (lf 108807751488355205487591464) (lf 5682272792713718054926) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14698373275) (lf 3342685) (lf 14698373275) (lf 14698373275)) (node (lf 846777897163571364) (lf 9371972909123995729972) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8781650092016033906830) (lf 1022418280549646358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 7969669061156398088212) (lf 1958095) (lf 1958095)))) (node (node (node (lf 204807) (lf 8523604031) (lf 8560181045397803286550) (lf 204807)) (node (lf 88521290481808) (lf 125353386082368) (lf 88521290481808) (lf 88521290481808)) (node (lf 68723570860077) (lf 15301640256) (lf 68723570860077) (lf 68723570860077)) (node (lf 103972048106303450790821912) (lf 1022439173015715888) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 113810124955787) (lf 3408159) (lf 8560226086891635212320) (lf 113810124955787)) (node (lf 1400875) (lf 1134993975837982750) (lf 1400875) (lf 1400875)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 6493893502061884063756) (lf 843875) (lf 843875))) (node (node (lf 118208171548823) (lf 3227973) (lf 936856480807256132) (lf 118208171548823)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 8043708269824413548682) (lf 1022425976460066828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 6936669404126758780942) (lf 909387) (lf 909387))) (node (node (lf 12684796045) (lf 3211625) (lf 12684796045) (lf 12684796045)) (node (lf 105015777091763) (lf 116560447045686) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 1022413882771505178) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899)))) (node (node (node (lf 1253509) (lf 8389533761) (lf 7674584209669826576410) (lf 1253509)) (node (lf 88255274378863047984037892) (lf 1144031961552699399) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 139646433361984) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 104576584825608357357961242) (lf 855787289937690684) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 10805715087) (lf 3326245) (lf 6936804525309719674918) (lf 10805715087)) (node (lf 33538393350181) (lf 136350046027806) (lf 33538393350181) (lf 33538393350181)) (node (lf 954875284410613892) (lf 126458467762266) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307766132901) (lf 7231817308207136849932) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214797333) (lf 3440975) (lf 2214797333) (lf 2214797333)) (node (lf 3557187619) (lf 7822257255745224917044) (lf 3557187619) (lf 3557187619)) (node (lf 130305886822541) (lf 1022420479036063758) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 7305649321597894688782) (lf 2056363) (lf 2056363))) (node (node (lf 52229017165839) (lf 3424627) (lf 52229017165839) (lf 52229017165839)) (node (lf 31339772813353) (lf 918836583665762362) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133264076869) (lf 846764697520144416) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 8560289130689348747284) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1204359) (lf 8121032793) (lf 720658409925640214) (lf 1204359)) (node (lf 122606352326807) (lf 3309953) (lf 122606352326807) (lf 122606352326807)) (node (lf 1116994424628740248) (lf 126456320278586) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 48934106488855) (lf 124805576359972) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1155085) (lf 3195149) (lf 7674584212968361459744) (lf 1155085)) (node (lf 12282306727) (lf 1144040758250029158) (lf 12282306727) (lf 12282306727)) (node (lf 140200551833759) (lf 9298185946023162839116) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909938719) (lf 1022439173955239998) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10403111059) (lf 3359031) (lf 882802290162434096) (lf 10403111059)) (node (lf 130304812884133) (lf 8486313016404165951532) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575395639430) (lf 138555109113976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071983720075411622) (lf 7305793435686459179020) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10404224882845061103626) (lf 3227993) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025198314593337364) (lf 117659824472116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858267791) (lf 1022425976996937748) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413527748780) (lf 7674701296663068655630) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1351813) (lf 2056411) (lf 7231952421693516349462) (lf 1351813)) (node (lf 8191210140627843104910) (lf 954862086109429812) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911276699) (lf 13825065024) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917878962176198) (lf 1130531060959739942) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 43432789794827) (lf 3326229) (lf 8560136014899087638560) (lf 43432789794827)) (node (lf 7046832169) (lf 9371765731446508404766) (lf 7046832169) (lf 7046832169)) (node (lf 4362575921) (lf 9150611994532729618510) (lf 4362575921) (lf 4362575921)) (node (lf 140202699612319) (lf 999913473130086480) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14295441557) (lf 3277117) (lf 882806688208945208) (lf 14295441557)) (node (lf 16040468623) (lf 7822338316140471222316) (lf 16040468623) (lf 16040468623)) (node (lf 6107553867) (lf 1022398488668962828) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 6789077437138304417806) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 1144013269855240244) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 62127843418185) (lf 1022424877619511318) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 6051252713483388846100) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 598021) (lf 140204511707358) (lf 8560226081394077073430) (lf 598021)) (node (lf 11476967587) (lf 1144026463994478597) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 16912449600) (lf 68723570810925) (lf 68723570810925)) (node (lf 119311441764505) (lf 1022420481854636088) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1187857) (lf 3211553) (lf 792723700545093668) (lf 1187857)) (node (lf 11611234467) (lf 9371864810638310735902) (lf 11611234467) (lf 11611234467)) (node (lf 55531042021443) (lf 119861129461846) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 8559928838321111941132) (lf 1892579) (lf 1892579))) (node (node (lf 118209782145171) (lf 3162439) (lf 999913472794525776) (lf 118209782145171)) (node (lf 62126769446953) (lf 139649520484396) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133264657432618) (lf 693632414114856974) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 103364831690892) (lf 3342697) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586579) (lf 1022424877887946778) (lf 6107586579) (lf 6107586579)) (node (lf 111830139851395718072385586) (lf 7674674278363839266836) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1384601) (lf 3195139) (lf 7674638252865355120666) (lf 1384601)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823350956091) (lf 7896161338824648720460) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 891816086956720188) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11879456909) (lf 3260711) (lf 8560136018197622521894) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 1026907583976079390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026937276964839556) (lf 139652607492186) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1062977070778040484) (lf 7674566187574735667212) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5972959257) (lf 3211601) (lf 5972959257) (lf 5972959257)) (node (lf 12148170915) (lf 954862082686713908) (lf 12148170915) (lf 12148170915)) (node (lf 1062963875027697804) (lf 1022431474152505358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194661) (lf 6789194530728616263694) (lf 7584194661) (lf 7584194661))) (node (node (lf 52228882915351) (lf 3252619) (lf 52228882915351) (lf 52228882915351)) (node (lf 35737953558553) (lf 102262098100282) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 1022425977802244128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852433461) (lf 6936669408524805292054) (lf 7852433461) (lf 7852433461)))))))
set_option maxRecDepth 524288 in
private def p43894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95c0ed52d3923624264f88908a2e314fc8b852d1807a00fc6cc8e130732397a967c3070ef54b3616091e292f327c44bc52cb807a00ec0f152c98c5a1fb2961c27325854b1e1ba839ca58b0e343f652c38f161b543fe845906e60fd437792c1873a27264e489f1123548d616d844f24694afe4e38a03120d46368c687dea57b09cc70952bb855e38f295cc33306761122949c06d252602a295bd187128d4ad62f18610a567197431f52b193e22722454c045140a22a406140c5808a0312063c045018d22564ff889500d94abe4c38249128a239a92ed25d00d94996036926504e94ab64e38a0314194aae0c38080a55318c431a8240a54f49bc936882ca54b266c460ca05118149b60c8926c93eb282c4fa87dea547115422b8a2e96574a84595845516214a8622b845f16e549d6124927511894a7e0778250a53b267445bca07116d4a6e2718c34a5332c8c22a8b32a52f14bc32d529580da0284949d27111254a464708250a51f332c3498c86a51b1a443478c80a5170134028834ea51304340a65287a50e32f434d8ceaa50f1a743508caea50b32cc3538cdea507314c3478c46a50333f464a868d19b1475e0c48162913f475c44f4b7186ea0de45b849239406248a93fc7fd13ef280c4fb87de922f282c48b499f93fe267a93ec8dd24f728144545279849249de4cf927593fe2382939c8e1049125fe4bf9271940e227a937c19324db040c040526b820a0202934c1951055499e02388c3029932c634e86a1196129ee53d8a7d010149964778892a4c703ec1a852619266248292fc65b112f01b444b89a0a4bb22544ff8980a4b701341aa48f193fe23c292cc0fb0101495e0ca8080a4ab0b6c22b842e90a720ec4295253885e24ec33e525187e20fa408f818702c9493e91686890ef617c42f782e305be00c2926c4d909a2182a925c1050ba149260d5917588d245d2923c38b071247f2902c83d0f6a481249dc93b129a26c2922c83d0f5a2182915c8132455213641f884ca48720ec42652418206095a4c9ca03132548fe2f1868293c71e942dd875f13c6164291ec107010148ee4a6893a93a727c44e951ed9072121c8f6523990720de4242842aa46f461c5045235907211ec8f65233820e174a918d1fb0ef525ce5098972a45f03e406e522d8ee21f9c344522b82920f52386c5070e1948a62778030a44f0b4421252258a92178c344516b908245ac223916d07120e2c90048cd940a2332911c8e32443225c036516b90821de417582ed22d5487e470892b93fe24aa4f1c9e3141625d2497c9bd125d48762ed8626911f223c48249e793ce1d7a8ffc8410fd60e241c591ff0d15486e173877aa433036c2d9521789ea15e2909c79d242548561708469242702dc19549a79426269a908c51922d1483e08f816aa41b17942f380308933210424c8862a3f321040de91f8a41705841f852098aa2153401852078a321c7c1a285b68e231b5c38851f78a8a47da902c49710c1480e24e886093c30b2416186fe935f223c4f0875e9117222c4d749a9941626a2900c55523ff154c01851fd8a96151c0184889911226a28fdc6e10dc600c28fcc5e90d721a2a4b7c9f112dd47de3ce91b6a3eb17643468674a3e71b743c986fea3e3036c173849506a1107e20f875ea3df274c4f88994a3db0de421545678cea159c4d38a1312d544be3e287bf225d47ae4d38a13141147a608b8142a3cf1ec48c951e58956101a8f1c40b00da24b444bc9eb112d4786268851ca3bf00fc161825d051547761ee841aa3b705dc08781310496476645b91d7940e237a0d2c5e90d09068e0d2800f0345475607482468237047408d87eca3a70df422151d186f60faa8e7c62b0fd947363e285c4a397049c301867f0be5472601e91c7831a02028d4c7172351471612e8288a3870b3c3a351c180a6135c2a2851aa37f1b7437084f8a18b43142938525218d4316865852d218946f63ca8744a37737fc2938e00a19346ec8678525219146ee2958531218946e62d184d70a35459e8b385210a3e166c2688578a2cf168c8b351b790820b843bd51b5832a46c28d9c5450ef5469e16e91a6a133426485282af2145426615a82bb213146a602891a8a36301441638080a35f1ed425151ad857a12dc20351ab85ba1e742a4877aa3530aac017851ea34f1ec41a751a580a6020286bc7c10f8a435a8d1c31706dd468636f919f907a1fb28cec3bd0835466e0e281c9077946661d7841aa32f07440ea83bc91df281c47751938586464a8cac19104ad464e028825d0555257e502895ea32320cc4988939111e222c50489af0cee19e43e6874f1095213e41d8793109d463e41a880d0916216a3a6c74d10962824447893113e610ac3ad87de8e9b1d343a887df085646364fb8a031269462e03d8666a3131edc2db5187942624c2444c889142945de36a87fd0f1645da37ec6dd0df9461641f85490d11252e41d879910a52236446894aa3070664219420f8292083a8c0c4f1006145fe41f85e90d6a153c341517d907e17a435a854f0d1545ee36e84f50e0545e650a8933941624ca8bbc2730de545d61708444a2e722a4502897c883f282c4f1441d883e01fc20e5171906e17643478674a2df20dc0cc842ea2db1a243f58446a2d71a242f785f1006145a636f87b105521c7a8b3c4d70a45459603d807f06dd) (q (ReplayFast.packedGroup 6 0x182a996c18d08354cae272895d00d94ca63c986fca3eb138c8fa5327823e4c960c38162a6470654336532185aa1d1298fc2e1088d4c762328446a6370b4420d531991264c5e4808294a62b0b9c2215313a61a19e2988c273230547363c491cca3eb1a348fa89e6a61f28544d489e6a61b47ac425530b8f1e212a984c5e309ea182a983c87f1155485e3ca9216a60b025406e530385b6287a980c79324854b7e3da885ea5b71bb495cc5ff2543263c4e552938f2a13d437e52898c6219aa936c2d3010149563cc9242a4a7176c348853d0ce949463b6885ea3c70af48f1524f85a61d12903c5d9240714fc33a51f58bfe262c4d551e5823e058a1b4c89312260da28eec5e90d05473627186eca3971ecc42f45af8eda16ba8d1c4d10a3d466643e888693cf14f44f351838ffa4b6a8b6c7af240d459e0199292a03f20fc9274a1f9072494a4f1c53b13c5159e41b85668e9b20cc3a64a13a03e4942386c80f0e19282e15e91e4940f014c8b34a058a664732501c84122d9280641c918293ff117495049fd907e4b7a4fdc83d240527e642092b893e7011c94449f185a249b24f5c83924a927a60c391dc93cf20dc8fa49df8c56472a4edc2cd2331276607f91a28e1f1b5c387442f907210ba376c6d50dd904c601a813084ef00dc13b4279806e09e213ac03704e913ae01c84ea89cf00e427344e580721392274c03909d1029601980a4814f00cc05340a180660282051c033014502a601980a8829f011c0a7414d808e05320a9c04702a5054602381508297011c0a54135806a04d2060c0450181030e02280c281930114064429780920a5a14cc04905310a560248294853b012414e4139806a04e2276c03909d909ee01b827a8537012414d4137806a04da099c0350265142e025850a8a1b012c286450980961422288c04b0a21143e025850e938b282c4e248eb942623aa44dca13113522665098898939f284c4e7491f9426247a441c9eb110525664f5895891ff27ac47f48f393d623ca451c9eb114527064f589da922327ac48848af93d622ba4c1c9eb130525964f58964910327fc440496393fe27624abc9ff12ad23f64ff88fc918b27fc46248b993fe22e24a6c9ff12c524964a68924923b253448e48db929a236a267c9c1099d265e4e08996931f27044c74971938225c246cc9c111b1271e4f889e684b7280c12d4919940624624c5ca03131526fe50189c6928b25144df49b7928a26da4aec94512b926f64a289de934b25144d24987928a261a4b4c94512d120564de881493bb26f44ee4943937a250a4a0c9bd1281244e4de8912920326f448048f5937a23d24f2c9bd143d21fe503887e9367281c4d94955940e2552467ca07119d21f6502887c937328144dc48f9940a23e240aca0110291f7e4fe87de92a327ec3ef494f93f21f7a475c9f30fbd1d7e4f4875e91d327943af44cf92a2133a44dc94f099d096e475825a913323a412d406d913601b2449c89900d92246449806c910f22440364017910e005a441c883002d221644280169103220400b487f90fe005a97fc4e30f121fec2b4809f065a09ac37952fd943a216a215c839085510ce41c8432885b20e42164431907210c2425c8331095216e41a885a8cf320dc33c467d906e19f233ac8370ce919de41b86768cf720dc33d46ef8daa1bba378c6d50de11bce36a86f28b2b014c2ca52ef809a4bba8ebc04f23ad48be026922ea42b1e7490a5175908245d2924c8412491278636e89e0a3d300f48f451e180a647828f8c7b723e1483e027920e834b20fc0d251d39082474a8dcc0532371471616191c4a3530b248d442ab80a20aaa28fc0530a3d148e02985228a3b014c28e451b80a6146a290c0530a41218e41e886290c320f4430485f907a217a432c83d10c90a2601f82888d0f20fc3434685907e1a12224c84108911a2e41f868a8d0720fc3414689907e1a2291fc83f247d214641d885084d31b8c13444db8dc2136a38fc6df0e3d0596027816482cf013c0b3416b809e05aa0b4c04f02d1037602680dc817300ec05c4143807a050a0b1c04f02c51bfe36e86fe8e031b74380471d8dbe1c7238dc6df0e351c6636f8718850f00fc143428f807e0a3a145c03f05150a3601f828c89f3010427c44f7808213da27ec04109f913ee02084fa89ff010427f44439082110a222c8410889111e42084468e071b743814599809a166260dc8331835489641f9224a0db00fc836522d907e48b28dfc041237d21f643e8016812f025c3bd52fb8a3e1b8426c87eca5f31fb409492f2a5ef1dcc17682eb0fda4bd62f585ed00614bce3b98771220f02748fd50f3a1e6441c1e4902ea16b4bcc85a84c521514bce26384c9220d4bc60f181dd011e02e22ccc0fb0b324bba2cac59509ae1472977c09701b9306e41b883918354bb63c5827305fd4bae36a86d71a5141c6331882c882b105483852e98cba20b2973c5e10c1d4b962a880d701394b8e0c4818710594b86414882b032a106a96fc5e30fd9056680f83f107d249440ac907188260202836c07300420a2a80fc04f00a20fc27b6cf6d202e07ec8364f71a0e2407c0fd8f70926305e48f1488f911e24c296ec62f10594b6e36a89c3122a1bbc1ce872125b30fcc41552d78fea1e1c36a88331386245450486f3074217f442552d5838601dc03a803d0076) (ReplayFast.packedGroup 6 0x542e27a8610aa13063c33355078bd246129c6c79727194eae42093aaaa0b53b40c4816523ae540e317950187c61fb2a7fc165093e059aa7ecb4d16a61a3c5ae54fb8b96174c07d85b6a9f307eca1f54f780d201ac20494d7026953d607184b903d2091aa79c39904e94fe628f851b23824fe2a78c187104e1c6c1ef94ef82ce53b609181210fd953ae2a287b7277553a628494e792d222caa72c2e5054a1ec41a654e3831218d40b254e18e3e1d122c1c5830ece15ea957c0f1255e1702a6fc37f070a106aa6ec38905d6111aa6dc13129b3101ca6bc92f1179535629284cd0266528427254d38e160a5aa68c027005e13e405c827f299f1e5c37f54cd81e223844c082490b8207942c2943aa997002405154c98e160a5c2878969120546ce27d84f70f2a46caa63c8f90529531601980ed110d530e37a857109f15186a308890a9831da43bc857ea97f064407b9428a97b130412854bb8766050aa5cc969119516d609583990bf6183c1dd8b9a8b5f16bc2da54b78f5a21921b2c89312260d92a5ad48d11d952ce03f866aa96301ec33554af820217422b6c56d0ba552b60a58015052952aea508132a47f152491f54a98f6a529e2508864a94b1d843b6857ea7771e749dd54a3a4e2029aa50c95d117d527e03e85d0a93b209c3a448a9811622a2a4dc52b112952661bd83e8a92f1ec4154871a8adb15b42ba877aa92b01440c1811701020a7c0b1549382f6043430f814ea92309640308063120224bc47a829908121c9413c548f8c061fb2a44c16f021a082409994890185523647c8296a9171f142628c5aa84703d4a115489917222b2a43c6f909f5521609287eca9070434099548184c20a2aa3fc6f90e9551f6034806500d609d447a88bd114a51ee0989479801e0282a37c06900ca004400a946ea8ef0f643f6547587ca1fb2a39c4c5081951c647a88a4a8df0284a36d3f1026551ae12f8288a8d3043c09954678b3618f428d546593e6518e4619461916e04caa2fc67111a1517600780a2a8b701a4035827928a604e2a2cc27928af0a64a2ac8f911d9514e47a88bca8a30f2412c8298a89f188c6728ce910d233aaa26c4d123461cec27d543f810a50faa25d2711155219e4338c5ea89304c49fd814ca88f0e04018544587922f2aa21c08501895106032806b05f612dc1b1543f818650fc45548d1822a06840a688c511a150fe93880a2a87b021c05081a1119a2272a1dc08d01ea0372a1cc7e907d950de165828aa86b0504a19c3b9077a50c61668288a85f0dcc1fa839ca85b040c8ca542b83de05c4a0b8115115a23140a6542980820202a13c6f909fd50965c38b3b08a6300aa11c08d01715086669868f19ed507e2f987eca83b04540a5541b81ca038c8565419831a0ec421254178116030aa0ac0f101ce3d92a09c8c502953f2e01a8039006e3f2aa08c2b10535503e7588e370e163b2aa06c5f90265502e47a88928e73224c4ee8738a81325144655407a5ea1902595c25904e92c3e189828893ff2cac4ff845108b62c3aa02cd1b2807500c68e53d390824f4aa01c86b18b54fb61c193eca8030aac1a753ff830a05a29fec13127f722dc46153f98f5e1dea7b5c1fb1ed54f9e24093e6a7ef0dcc9c453978fee4e5a9fac5d727294c2e3fb930aa7e71e249d753f1914622ea9f7c375089a10b29f6c48f05ce11229f5c53d0ad14fa65d48d0904e62d629f3c14910264f7a235c79b08d6214a9f2c2a907e146460cc9190a7c7047c0b253e190d634729efc3f506e60f4a9eec41127894f6e4358d1aa7b305241e9519188a211f48c853d7892621829eac79b10a54f4e1c187eca68319249a053d189ba1c0a9e7c7af0a321c629e6c2730ffa1bba9e5c37313ed4f263ae8432a78f1f5c42d53c586f60ee24fdc7b513f54f0e40189f6a783104441653bf86f610441db53bd85ba0caa9ddc2dd0ef54ee607480a8a76f066421853b58bc21fb29d9c27307394ec62ec8676a75f138c37953ad850a0ef29d5c37d25ee474a9d4c14107714cb641482d526594e9e3d6871ea74b10ec3f653a3924a1f7a9d0c90f125610329cfd2f7088d4e763ac8674a7171fe43c7938aa73702340185399850a0efa9cbc78d10954e560a4864d0c4d4e4e3c6930ca72305242838628a71f060c0b1538d850a1bfa9c5c45f10954e2636b881113ed4e1e68c88671a394e1616d84572471488e9118246a7072254456522b86f248aa9c0c07f0cd94dfe4a88626a6fb1de4195521d8292204c90e537b86f210b28c8d19108594de60c48168a6ef24743ef52318a8a1b2a0e0c7b510c106fe0e081bf088248c29bac1410c194dce3ae867ca6e31784306536f8322108a9b6c4ef0c154dae03d85d2a6d30df41dc531f88d24c7a9b3c31f0ef54d960c28162a6c70a149b0c7970e054d7e03d866ca6bb1e5427d535b8a924d129acc79b08ea214a9abc44f05b610ba9aac7b70ef54d4e0c9866aa6a30df43f6525da4ba170a9a7c2e123a54d360c88080a69703ec2e9534989aa13da9a3c7ad10bd4d163ce80b70afd4d0e3ff89f6a60714f40cc9302a6831c84414533f8e764cf28b5c1b722d54cf63d88718a6770984143533989a2146a914c14106fe48a4308533789c617fc2b2899792de26324a8c99712a14cd63d6871f0e324cce164874aa663178430540cd85d203341a8532f89f2))) (q (ReplayFast.packedGroup 6 0x45c1198164ad330f5c3f65697859e4692b4ac5e30d09109616a8424ad27012ca4d56918036007c040568f84c20e32b46c019003a0202b45c3a50fd959b6115966ca8f749c4a3d54d7a9ae04e2b44c56301455a1e03d807d07ae0e8c20d563fa9da58fab42c1050b995a0e26984f8ad03166c318851aacff012c266932aacfb0b748b2567b80d60be4a37827711e223cc45088bb0142003c0995679874a0a2ab3bcc8d19ea1a44686567582860e9c3f6567383e656d2b38c4d12346146cb37c7af0e35024e0bb946881230244049877aacdb18ccb2a566b831218cc3335669806a094446f88e1116e599e44a800b0265599637c84f8acc716340fb80c2acc3212434b555185865542b2fc589018559760fd80c0acb701f405c802909ed59660fd9416a8c300d4a305657899a1c2c28540a5810a157c052565583124f8ab29c5e10c8d594601d80fd0101593e29284cd0a121394b26c95512c14a3e3d98864a51b15143db85aca5031b048e5447188e24f5227ec4d509f90cfe19f928f25010cfe946928086670ccc19f877aac97043cb24c5fd29a9591e11593e2ac8b187c0a65471814e51c45955643821e0e64098564185f20292afcc2b32bf149de12492770ca558fe0c4863302c958f612c8049263158ee4808298ac7305c408a81e724ea052ab1bc10f02f617e494ec133253a194a31cc63902460592977c5a525dd58d608f91d6ac6716a428d5631855e096413c562f8b524c12b16c5e10cba183ab15c16f021a07fca32400792ca48840038508ac5309248ec8132ac4f16a499c562581160302b11d61d095a39e24e8cd910e16367a4e2c9c513a1588625884a91c89587eb0f8e450986397ab0fc4b9097a3902b0ec4b909523982b0dc09523f550ae071942aac0b1dccb02561988225602b0bc04f00a250e2b0ac0d50139584eb078bfcac23121456c560f890e11fc5e5560d809e047c8fd81a902c5582e23f848915655826af28e0f1cbe0e6c6ca560781c635fab02c32d2bd60caab01c70b1a2158063858b90abff05bcafec10d029557ee3f4822104360fc2afcc3c3080d57de3958c6299471c8c6514bb58dba1b7c5d88bb50e562ecaafac12923f5578eaef8ead0a5a3b0a95dd5e32576388aaf9c39b165557c645d8132abdf03a4af6c087014157ae36e86e3286d57a607980e51afd2ee6111835497072e0c5dc55e787362e6a5b6c3c916d95796af28d99072a363aaf2c3970732384aaf1c2bb056a382aaf0c039006e385aaefc5350a623a92932c25924c956162c29584abbb03a40788d58a8f722dca3d55db806a00e46ce55d987665602aebc049008a35ba1b2c7c306c95756aea8e59056238f2aeac2bf056a389aae9cd9f0c3e3622ae4c0e9010e5722ae8c07d00f61092ae7cebb0f86394a637c14d254a194a5dec72318dd2e0e3918bbc96ff2dfc5c184e316f9573693d80c0ab9703a404381e72b930284ae3c89f0491571646e88c10295570e2938890ab8310045b755bf85aa1d1aac0c6dd0dc65602aded5bd1a0e1cb468855bd8e4a1cac68455bba30e24526eccdd91ba60e646c555b98b3e1472adbc6eb1bf956d60b8814cab67256446355b1832a1092ad7c04b008e370aad6c7e70dbe1b8432186410b361472ad5c5fd173556a6ad4881f104239aaad4ce7310463b2aad3c7e90dbe1b8c155849d07d556963ae867aab471b7437182cf051556861678328a5b71e2427192daab3f1684a1d559da4aa46faacdc6dd0dbe4c84927957aab331b7c37086310a3d565e1e48daeaaef00f4abb55958fd2126c1f555939c4636a41cc8e72ab2304042b985d2ab1f1b7436f80730e89563673984c31cb1562e36e86df150229f43918a84ab133b0c3e28e5893df27bc3e35587832a020416882cd0651561608085ccab071a9c5704caf8d5a32baac0c2cd051555fe3fe86eb07394a1642a9287250955f66fa8ded07323632abdd57b1bea13146f8557b898e13247204ec99d6a3b2430f8dccaaf321c461055778232023c8fd55758dba1b7cab9c07f0e8955c64d8923b085955be08385d0aadb06d40d88030aad71ecc3638864912f225c32955698ec21da41a8556792ca2682ab2c7970df9558e0c4863502cd55860c486350cd1557e26884faaabb25644d0555b8a9e16caaacc63b0fd9555e46f88b702615556470824eaaa70b1c1555475a8ea058a8f4c18323d1554612e8286aa9f0a2c8ef82cf0e35110e1c482eb0885553638182cf0df9552e3ce832ca3ff1fac8ff55498bb619f2a95c4e32a55551e2a48682aa8b00ac14555438dbe4ed2aa0c46710a54e4e9298691272554fe13993768e1b1b5c386553d830a0592a9dc373102623aaa9cd0ad218212ac85b5537830e05a28ffc68b0aaa47fa948c895252147e68fc81bd0ef21122a23c2df05c6511aa9ac0eb06c60284938890caa670e0408d83bcaa630d6c17f52c7880a4b1aa97c3830885253e4e3894ea6ef50bc1b99376aa5b4ac44d6552b8dda1594a94c9711395549e167828eaa4b0dcc47555238bca13e2a90c73b105d1f3e0cc93ee8f931f3c3e487cd1246264c1e986272a3f0fcc324882caa3b20f4a8dc37b0fd9546616d842aaa2f13d43ca8703076a1842a8ac10504ad544e1c0813b077154463ca85790b021bf408087410101543e197832b04fa0b8c018550d8bc64dd28e8c41123a1) (q (ReplayFast.packedGroup 6 0xaa4aa583f107d200b40c38164af7f045c0b257bd86f206642ed918d26f548063f5838124021a2abddd7b92ada1a1434385f10aaa00c2bdcc5ef0aa61a0abdbc79d0b015ed601f8079007a01dc8ce83beaf670b543a557b1889a09cca8c95bb258d54be226877f2f62223ca8c53d7a7ae1dbca9757b184e60b6ca98554b8a3645a2a1bc79d2a9650dc19553138a7a1a44989551986ea114ca8c46ef8ffa24dc49a92b112321bbc410839cacd305dcb34456d820215b2bd7c6df0fd94e7e420939e837f21040df516d8dbe45b2bd0c7752f415d9e0bb97668fa307d43e8569f82e25a7abd6d5990fd959fe292967eae1f05ccb875471855e51c2b3ac18d2ce9001e0258006ac5305dcb1454db82f2536aa78c6df29e14e564099394a5ef210497b52fb80a64bea4f1c78313c5159e29e8566aeef14ccbbb57758a6e5dd2bb8c5292ee15d960709764ad770454b5d57ab856a5baab7dc0e72df556ce29495b2acbb022cb2e56e982e25ba2a7cc0e129f153d60be94f4a7eb204c9fa5495807a52528fac7fb23e9476e01a91daaf1314a4bc4465b8a6e196abb4c1792ed149ae027926aac8705e4b2156fd81ce5bf2b20c0eb2c81597e073965eacc7039cb3156578a62595abd4c6dd2a351c561648714ac8b05d4b2240a581ce0292af9c2af2be5572e0b895caac470fccb1157a782ee04caa1fc0e1287d52fe16a94bea9a70ad4a6954f3857253caa4ec2d52939219e4378866a7c321dc9f0489b8db2226a12dc6db04b5226636d8898899f1b642674a0581e62812bcac0ff2f295de61679778af4b11cc4295679859a59e2b4dc1832d3551fe167947eadbf0b54b6f56db85925b6a595c2af165558163b19604ac5f08bcb1754bb831a52eaa4cc41129311c363d4870ca8870384a214b0f85962c3aa0dc0e728355056079941493e705bc4f949df89aa277a4ecc2d113b1573607283672b9a242a8e2c03f23895e8e3db80db06a95e86a42809b038554be249952eae8f0e04ba35247a3fa491c0d78446af3f21c466d579d9272222c33d52c78fe64b1a94ec17b2539094e12a825301015e6e2a48686af3324ec218525785a2495abcbc4f9005202e2bcac2cb06260dbabc9c2d30e955c164fa892107a1195627b970509f5194632880690ca95e4629980f3110d5e3e2cd8520af1b181c3f6578b8f6e50eaab3d5670ca55e2630c85870a115e1e023817511295e1637e8288af07096413b434785d20d1c04b57818e2e1472bbfc0fb0b425df61179304aef71edc2d857798df20a2aa06c10f02f65032bbbc58d0b815dd6160977383022252bb8c6190cb1196e0c0865a801b00e44ab8895001a13928b9d1730b815dbe3b787790b6d5db6b84944b01895dae2638246a8df51bca3e5769873204e2bb3c5fd2c515d962b1943eaec74cd43a1576189920942bafc1e92c495d762638250aeb723d4472567b80d20194b3d4023804613e2bacc91111c55d5e0c9810528515d562b886f509fd5c560809714aea70b4c91e5751813602643bd574f85ca00c2ba6c1050ba51676389859d0a395d2e1a1877aa96b0964a5a9630ae930e643e28ba8ae8f0dfc0185745820a078aba1d27b01895d06ae688dcae7f1684b9ec0fb0b995cee3c6853d0d221592935c18524d50f561bc83d524c210aa9a8c84126a15ce63da84a110c15cde1bf8381241146de98f91b72e6b06cc0d791faae6714ec2b257318dc21b7c3f3851d0c7d1f4607188ad018d0d4e93d88c10186003c0a5434b86a61dbc1a5475f8fa61f443af572f8dae1e844d7572d90da346a9aed35d0afd15ee2bd857f0f2a557a98ac38326295cae37086dd09f55ca607b9304ae4f17a435b8682ae4b1a2410c8682a8c70434a3157238a5a13342c3969ca90705bca415721830e0f740b1571fa4425c764d08658a38316bc8d196cd23821ebc2d9571b89ee5b3426985acae3322d493d80c899931bac6644ba3904a0e645d15717a91e199ab8ac57301715c4e03f807d04ad5c4644a88ad0181532606e858529915c3e20495fd02955c3628d966f0a3d5c2e2b09709810a5c228bdc79522f55c2607080a2ae0f04f43365317a62e2322b82c7950dfd5c0e186877aad7f161cb5f570184b20a52ae3d5c701455bfe00f801b031e0202b7ec08b2cbd5bee100965eab3f08d4acf465b904a196ab7cc59f0a355bde2d4822328755bd64b4806cade70d043bd56f1903e1962b77c11f03b15bb691088e304915bae385829aadd3079c124432f8c6a19aa192c3250ed20cbaa42c12729095b9e0c996d0adcb053cb71d4b90a1956ce2fd84cd292656cc27456e18326594238ac7150e915576aae8652adbf06544138420adbb1434b2684e8adb71c5c1555557aaae0922b6cc1950cd55b5e143956505155b560ca8666ada706544138668ab8b571412356d1803e006c93556cf8262476412356cd89a213dab65c19301ee5b261118256ad8f064c33356c5810e028ab61c17703e65a7ab60c6c1251d5afe2938508ad7b19c457856bb82e2079c93a814cad730b5404056b78bc61a22b5ac19301ee095ab59c19304ad57f649788c8a8c705bca3195fcad63018406056af81c2157c2c6943ea7c7084c9f156ad8432095ab55c0852d530384061548981c25222b53c1e504ad5a96a768164ad4716142e056a191be0942b4fc10d2c515a763118508ad37) (ReplayFast.packedGroup 6 0x26640d6920f31062c945558b4f029219348214999a27e49443434925ab8244fc34c86bf31162b0c5bc8c17178e12040a493f506e620141e989251331622e89f86bf0d32206422587f131062c945558b4f100e11ec1bc93f50bae560c4c85883902e17d4332881908ee570420e989b0fe24c04c4185d70c9a39a4c45982716de4b1c5ee588397b211ecc4158afb15e2062c59c3a90fd91d6e499875b083d20664288818b16317a435b868ab12b5c9c3b6988090336284902886f1031622e5e78c853113175cc13587d807e00f41de481990f2347443c988513f630844278879227e626c3f8883916b22f846488d090f220de491a84e31032175c67288530ec26202c33d1872a315efe0c197bea27f21bc43c8d1d240a21bc89f520381b60d2a89fd13f240560ae9808d0e90331b5449b8935256227dc40c86eca78711f4c15513fb10a61f49e1989b30ce205c2398b79080a27ec20e8c070bea4c0427f8c1d09c644fa9e1d87d310a1fc441c98b113f6622c2ec98b331120dd443c8be108ea2d6491a893512724f0c4458d11312a279ac59d89b10f23242c58d87d315f11ccc4258ad82e2571ac3ed885311e214c3cd8761109e1fc441c987d10f22f845ac8cf91a12201c1bc92350bb21b548c6587db136218424f887916b261f467c58ab96b261f6648979d15e94e764d4939cab0720e4499987c995f32bc3559582995f32bc576520390f23472444c889240562a649d867cb147628cc53d8a70d5a1a9465958a799fe1a8c65e58a5b14a2eb422c8b5cb14b116c22e8b1ab1472bec57886a115c1628643388751a45627e0d38128b13b075c2bf521b907a1ed490d589b90f221d492a8d1ab1331adc43151ab907a1ed48d558978d76472ac4ac699268d624e3628862b12306ac365588f90f23082c46c87915e9622e43c8cf8b11321e45d458878f325e92c42c87510f2346ac41cb9f19c65ec45a758818d6e217ac3fc49f10c161f63ad89f48f9f11f43e7587b83564fb2c3cc6bf30ef06b4bcd574f8a92461491685ef0be25d3c3bd4a1f8a7e066423e86a3143d61d624f8864b0cb0664bf453fd821a05bc9fe4b638c9a6192313c1450c4d2d865b0872516c561ce23d97b0b0e311b498a5815b02a19b2a92c8072a4961be3d68718a4cf21fc0b79266b0db1ed4a53586b8d8a2192bcec2db089e11f4bce54b789421b1ca5b54a78d8a529abfec47316f14e7e36e935106fa17ac9cf97fd03660a0497a55c1880a57028fac5d923e961a605981e2b0cf301c3468c18b0cb141c31258638a9215fac30c1b708ca077ac2fc15f0bda04a29e1c6d72785617602992f52ab204a2c2dc8b91301322e349868f1915480690098598ee21fb2c23c3790fee611a97bc37d25ee4c72900c37f2401615e3d78718b0ab5d1c3f658538fee20cc2eb98108eb71d6c3ed842ab08f175cc23585190fa2272222c6eb09cd10ee1738449088a0e241c5843b0eda15542a997cb00a200c29d8c68f27615f4634797d0b09f079cae3531d86fa4c729ecc81327b1613629a85c0b0971254222582989c660a2c24c8fd0531611e409874cb08b0fd41cf584391fe238ac20c05100a61c7ac1fc77906515d6ebad8278b07b1a8c903497f92fe1702c1dd7e903da279ac1cc0c3306f49f412455c7810e03a4ae358358f2a1bf29fed3fd0295555e08781772aad60ce01a80390c0160c635989b912f960be0cc97eeb0231b5cc08582d92022212c15c1992fd224ec9f752c5805a00bc962574f85d25d3ab99c5bb2e654a8695086f2b05318049f5812b013e0762c13c83906f248d4409918cb04b138c3fd86d50a7a1a343c192b112de271c8e687b90ac94f9624d93e4b0470ca42a39486819f033c084582188de02dca609212b03f11ec9bd5529aa524faa963c791089a1fc413984e3258e2724379581d8bd21fb29f5c68d27d5606e1c38030b03355441c2920a885f19ec3ae842eb01f1fc4c07581787b60d4285fc4b7098642fac0ac07f0e955f4e07f97d2af335e64bf45813926a19ec3ac89f6b023203c4fb580f8dae200caa6580d8f5a1c6ac05c839135626c44fb923b0eb610cabf4c68d2fd160260cc8a1ea99b2254a665807a1b63dd41049022b00b1354bfd5803a876077ac00c2e5054a09a2be2d7c503855ffe3da849d10c95e762ec81990d1a14f4bce916eaffb13dc38157a9a6c64d24bd457fb89ee4d8a64fc7830efe327abfcc5450afd5fde01681c2afeb52140e157f3864a072c1df57e58d1a5f929e5c80727955fc607f80b8a69f1e444e3427d84fa0cb285ecf692026082485e504d823e5c827cdcf9b209a07dc7a04f9b83e607bc7cd446388c64d3abf7c5d90d4614fc33e57ed83ee3cf2bf5c49705ce11122b7c56f0aee1deabf2c7fb09c65f94bf4c5d92fd14bfe958896f25fd5fa629e867aafcf23ac4e157e5aa5a1bcabf1c2d108455f8639d871aa3031e5437e91810dfd4c562479314afbf134c27b57dd83ce42babedc73b267e5f6637f870109a21e5427b57d7831e050a28bc0530a2e00c2beac18902c95f4e169836eafa3176433d57cf809e013412057cd820e0dba21dc7eb08761a22be5c34d245e0d52be4c02901b95f1e3c28300af8b00a42f9554d906e17644fa5181850246024e9c7032a9a0a1a388c9d30e215f0e1c18491089148663db9218af830b9c24a8448aa97)))) (q (q (ReplayFast.packedGroup 6 0x9ac9f9595b890a65664fd8be2b2af11f462e5955807e00f41dd44998d8a1262636c72d0e4a31b2932c04924c9138627087310dd9654e2ed81990cf965463268cdaae530854b94594f860603ac17f594d82fa094490fd21f080d652e351917085e71d741795949a50232e2ca3c69f19cd45c68b8868f2619651649d982ea3f3204c8fc59438bb2138c3468600a78f20d43d5853b138e24dc50c93c7085554a6271952927e56506479892c8e23051414887110c51463641a8379231a47b2444c80d111164fe43b8d18b27b1c8c386537f90720de40a4881326fd494e34f9252b2770664bf489ad256225bc2b458298d264734956884aae771764c14456989c647343df973a85e70bcc2b4593993ce54b49f9454f8a9e1aec34159378cba1b2abfad7512fe964d6081836eb2674fc4a415931812a070ac97c6c7239564b624f8862b257099c1c659298bc219743205265855e4992a56c8c511fa52b2c93c08501816496a768162b143628468f886b1a41648e020804d01f2495ac90c62f0fd9647e9f08d22b23b03fc1b758eba39a138ca9458d788b254fac39c88311a6067ac25c2e70356612a9c9d38b08be09ccc6b8a0ca6d311940a09368a6ab0b9c9aa4c7798de000c44b4bb38d364e4a3f7d8eb18c26284c39887918ee1fcc3f78bb2b0e762d4c50544788de05049b19873275a13cca23591b821a5182c8ad1f32aa21c6ac87c45508a22e22a5ac2af29694ebe3fd93ae888b14c4222577781ce5ddab7dc08b2df5642e072965cb1c3202cc7053f38ff64fca8e6c7fb2399327e3c08c9ea79b1e2c9e654bf809a52fab3cc2612cf116d61f985b4a9930ad4a64563d806e58f263bd8eb06f24d644289301089611ccc8a990f321631dc39692c110f22cf2c39c79708de05049b18285065a4eb427980ad2e8d31dec758c77177e61cc5b252c18f164f3413992c0b23305dca3059178ec2217a474d38911d1645663588791a55644e3499846b2230ab414b590f88020fec5c4590d90ca1d84429590b977e21e45c459098f82390ac83d5831241641616783beb207217c8d78862932f265c2b4590181b646229cac485272951260869448b1ff11341ce539982824e62c7ec4d109f14f2649989a927912ee61128bb8b1f75d641234c6f82ea31ba9e4d3c90cf963e612e9778b1ef1db42c058f590720b6c3c289c6a61f4c3c42d4889b1c61a8444458f389ba1842c77c7b731dd2cee59d8b86b1e323240a64b3b88de2cea468c61511a163be06d834eb1db4c0463258eb90da63a64378c5a97674c045d958e7a6023422c72d1ff126d638e3d586a110b563863d586a710b5637e16e834e862b0c1418a877ab13702bc0d481deb01702bc2a5857e8d7b1e548fe86bd00614d3e0c181668d7b13c42bc464d8d7a626c5e586bd0c9a4d3cc054e699cd26202326c6bd30161934433849718c1602ec6f844b30161af45fe83790c9a11e43f8847508e62cdc5c083fb2a3224d448c839d04e662dac6fc851301506fe34081beb0271b7cc0e539586f220dc0cc954130264e52c6ec8dd049548de91b842ab1b71b746875237a46e212a8fcc69f23f1636616f9778b1af24641ce58d589a25deac69c2d123915cb628984daa70f4e1cb968d22b0331e8c3d58cb6b01f1c943c598c8932b17642eb8cde849b0b241a5424b8496018412647118e222652ad2c1ad0d0d4e1e40b8873270d4e56ad28432a69f109cc61464d8c9a6304c0551ff90720b6c29d934e8c9b1af43268c6110da316a74dd86d18992d8e34c94a88c9b1af45fe8e9b0d7a19348ff86bd31362f2c1bc85d9248a3164c07899129521af4c4d8bcb100e1b143638c4d16c630fa8ffc6bd31362f2c40387f1159e47e4326cc53313220e435e88170bea19943268c4ca3f312141bc88390bb20664aa0867d0eb31d743ac918d140106f60de86b923fe47e274dc69910c5193635e989b1796193440c8ace8c9b0de432685d7100e1fc424293951d362542c05c6bd18be21cc62d5541890a0de40cc980aa3a71c0cc0c89d288cf119c8e987692a8163468e283ecb19f4afc97658cd90da3182c65d897187d632613993cd318f27241d055bb86ea0b6c13984312b760e82c62c4892a31630e5fe98c188da2142c5fcb370ddf1e2c377467593ee26ac33a58bb81b61edc90c877906a11bbe1ba84532a3209cc377589bb13621b4c5d58bd906a1b5c3d3894eb1771af462d58b9a30e270ac5bd30118ad62d62398850b15f213c62b492588ae2494985589b8d7a27ec630588b90c2218c3d986cab10b1fac89f85530d15620e27884dab03706d42aa868aae4f0a8cbe54d078e5a341aae0c5492e4d4ede8c393b6a81307740f1808f03854fd607b80dca58f325465d85bb1a3526664cc8b8aa4a31adcbff46bd8d7a4d64c42513f870a606a821c1ad13d520164029881035a39a2736d899310210e4734c76d316126665d485bb1719206635f94a88d5f50243574805b13246bcc4046878a9e1a1a35ec819313620144cc846d08e621bc9808c2716be325c5d792c71a1d1a1e35e868693d71ae40d24999900a6282492d23713d52016402881908da6212402c819089644fc3f888170bea27ecc57841d2b8211dcc4a8665124a2cbc5bc8c17178e175c32688051cda39a49bb827326023072492c9fb315e44fc40b95c1312a24942fa8665083a) (q (ReplayFast.packedGroup 6 0x37fad02c58523c1680e29585291d956806761870b1c6967fe6f7870b1c1167f61188354b3f714c429b8ea6b3f3385cb188e30b3ef0634c2a59f5b31a47a2aa9c6df0dc6554acf9c51d1d4567c675186eb1c3167be6aa8d5b0bf634facf6c1b92f8167ae970841cb36f1b8c36e99b7059a67ac144591fb23e3182cf4c2d12f9966de68e99b718c20b44cf099930ec621dc43c8d230d0e5e9497059b798c267a4cf099b71a3a672e1ad8b5eb36f1b7472c99b71a1d06eeadb8e08837306e40dd91fab3371dcc3f48763088e072cce558298ff660a2cbfd99b1ca134ae695997f177d670e3b987e9338567ae63099e9a6b2647acf3c1872d225c82cf2c2212329678ecc98be6b3c31b74cefc6df264162e69e698b92a3167769ac8b5eb3b70b4ccb559d98ec6490acc1c6dd0dc6660acebce1b1a8e157c70b59d59aaa158475259d39be20bdc6fc5299a532117c22b8b7ab3a30c5c0e793ed08ed46de3b587710fd21d8c5bd8a43236e2c8ace7cd511cfa157c74258298f0e60a2ce6cd451be20be46f659cb865a28e451b9734b39336b46b481ef1ba1671e056832cb21f2e2452c876b0ee21fa43b1990f08be30148db8b3cb38b37b46fa83951bf166ee26099bab3875cd422359c1830a65f2cdfce131c8a0be46a859bd85720af470659bb898e397acdccd6b1ae612e46bb59b79c1a1bac72459b58ae613e2cd9c6df0dc218d428f59b1820665f2705ce0b0dd638c2cd7c6092e554af622f92bc87d71fa41f58335287156deadb8decb35b07440e292f2b35708cc97959a98ec6214ab1ec0eb2c79669e01b82b9252162863b887633141669616794b729c1664637186e13321668e077994cb34303d4040599f86ea11541ce599d86ea23aaccdcd930bf63922cccc76303aa214acc9d9930dbe1b74ccc87432c321044cad82d518c234746878baf10ee348c9ac8b5f06de0d6c1398e0cb3333184cc98d1d0dba1b7c6878d170e4621dc43c8d230d0e4d64208961916be2ebc1398e22b32f09cc59e59938fd2664caba995b32ea0fa41f6997d2b363182ccac7e70fd21f8410e821725f1480636f9200b3271d8c921998ab32355b4916598f8dba1b7c635872318e55636ac68e08b31b073409e81d725e5662e4158d20b3131fa419d833707d1661eb0f8df91bea12dc6f859858dba1b8c188998385960a22ae7d5cf1d9d66061f38350b2ff09cc5b2597d843a095acbdc3750ffa0b6c13992ed25a60e72cbcce1f0dd63aa2cbbc00f2f4d56a641795a90d0d586e08f961ab2eb1b7436f996d85921d12cb2cd7103ee37c2cadc6dd0dbe654603e8744853f0a7c1a7587db2a21a1a433c8670d0d2f065e08bb70e4a2eea9d5d87d2755655e074994982ee091aca3cff710ae3f9a690d3871a415f0e3268c4685db0bb40dd97c2b27f193434358e398b621a462f58b18f2e1cec37f58598cba20a2c2ac3b1083560e62f49342b0270fbc1c657058f5a6102b4bc51f320155ae5ff8c0310e63002a5bc03f2d2d4ebeab18635005a146a09ac135002a09e29c7cce50d3a33e29a1c04f00a6191a983d307018548ae2f4883f0fda604c900c6e10a3915062a0867ca3db0214c1c517987920a6268fc117271d342e1149634943328544998a171232286448492b10f160b6c1ba84532a321ff413993cd23da0bfc1ce994f074211fc3798531057e24c267dc3f52e09335e1f4822907d9324e242922a98bb403c2629010984759342864be38bc6153a5adc83f0ee21554c2a468b907e61643454af7907e17a435b920131611a1e5f18cfb32da308c3438af718ba64fc68f935926022d6c685878b22f24d0c64994b706ea1ff4a8c8273126e24d49588919275e1bcc1d08cd709ba04ac95a54b7b27e652468f5343b27e495468f517988962142673c80910b532e626383d298bb65b4cab8c22975748b441f86890aa61554421d13f0fd91f6e9a981da8d0f1a1c5d58843316a347a343cbe319f6317434388191a411a1e5f18cfb035a65b4611885508fe1f6c68f904326b21a1c6738b5b19723466a8c917931c1344e2ec934297c734645f199651a412f8ec9f8d1f32da308cc71879b0f261e645ad8d0b1a32324c36a853d17c632e4689994715ee55aca5b98f5126e5464ca4d8b51755344eca48be3b27e347cc718799192614f43c98d0b0daa65b4611879b16b60b6c68c876117c6222c3d291ff126e344c67394a715ee0664351867d0fba656c2194d13b1c664fc68f87931a161b543cc8c9332da308c41c879b16b60b6c68c869b13c6140428393351a25651e67385db17c6222ccb68c230332651c33e58e3b27e490c68f54b78f4a1e8465c94b71a256286057858090873174b9c87db908662823afc75f31c51d363ec87cb0fa61f6c3a6593fb27e3172cb5c6df0dba1d1acacca0f25624f325f1cc5d17c664fc68f4be3b2da308c5f182db32e92f8ecac8d2117c624e4cb68c2318ba11fc215844d089e65ac5d55959b2b224e462e996d184648d4cbad35916b565ae2388b5a97c765b4611837917c665ac4fd8d20b2e71a4442544d78e3e135c28d556b88f255aacb8c2d5084165be167828885d70e241758448b2db4814690996b98ba21c468c5969a05e07bc7c04f919f2207bc81e596789e21602cb2c87118b9658e2798610b2c3175433e525f8bae497acafc08f0061607641f981cb2bb) (ReplayFast.packedGroup 6 0x23ec47c88ef124e67e4203840906b2660444387311d5912961c795eb1c2e0e6425243ff82060d641ff926cb303205cced59558e163ab2936cea5056601242048927125a23e414a800504b2488470b8527007e0b2c202d1a51d450ffe08182b300920f241ff990f1b7e006c00f810b022e3674aed81311176488493695e286b30acc2028e1704b2131472484c706b237f447c95e5052a36fc1e1818533623a5a1acc4c71bfa0d646bd80e11aaa12ecb0e590f87820f241e18dbf1d2e061410e8162894b0e546ce81d31cf90d662638dfd11da0d6449384051c2e0184159833b1d2e0f0c25284091cfa0e640e98d9c86b310141ac58fb867635eaba0c21b248110162028e4901de03ac25b8dfd1aaa58760ea8e7c880b661425d8e7c86b3101470b8b2b06b2460c72455978ee21d8c8eac5792845460e40b86dd2f26208475651078dba1b7c3a1490b917205f40f286dd0dc635ecacb890b1c620acc8838d9d02620e3c1cc8e172bd60a3472482ef0986460a485c0e92c46242c93d9926a20f35ec04280e903ca5d040be81e5220e63ec7245107806605f40748d7b008a00f447e809f03ca1dc43b991d5095a12e474b8e7d330a385c12c961d1b7e013c1148117220d63ee26191d4b1b7660c17780a0ac471b7c37182ab2326554c5e082ad1c2e398c72482f92b9b130c1b155979af60384042809f008a079400a95972c2208a411882171b7e3aac6fe810d02e23674b5488ad115649c447e96232b9a38c2b54c0850dbe1b84b5485850b1e67cab11c0332c3a398c0e695d91cfa385c17e80a0ac3b23143f487e10dbe0acc1e48299112a054430a85052c2b4bec75156118216377c08781151b3a36fc01e804f25e5579615983c9052957360f28d7b01c2649c45889132b2e042c04f86df0dc6014415591932aa62f0403c82ad1c2e398c72492f305f2085c1b184c31bf9565e3b5877306aa2f041a852d1835247ea92dceab246f21948dbc8570371460e0be80ef31f60d8a73cc76b0ee6660454d4e5f81c603bc6b84e0f8ee61d8cce34d05ac3a588c72f4b3d807a66b2582c03d33e92b26cba882a955f1c943434a9983de35a2520cb3d1473079c0f48d66946f36d408b8d92896b1dac3b98495809a01441aa41b98372647a1fcc3f92c2230121fcc48108f62b220dcc3f933c606e425a847b18c106e69ac99e307f211e4cdb87e90dba1b8c233828d18c212040dc8a41092a2ae225ac3f9096a12bc60244b5b3c60fe423c99b733261dac3b98c05090212d42598ac91bea39045e083551c52086c1e58db683731dcc3f483f908f21124cf199b709022a64d058a39155e28dc0dc4a998dba2a6424a8b0487f30fe4cf14c6b8dba1b7c927882a97831b7c37182c5055512565e0805109292eee5dd8df4892b1dac3b9849524b62f063f499ec948365545204b3d9b5e07ec6b54aa5807a1b8c3708095023200c21fcc3f9323d2a8616d9236949b461c8c143f987f211cccee86dd26b266dc371828d1542383c5d78a4d3416636a550cc6107ea2eba54dc6df0dc6290e16482aa87f32a6c52183f91cf129365c4999718d50fe6cdb8e5f149a0fe455092d133852a86cc999b71542397c5268a4133852a863f48773088e397c52686df32aa0edc1dc81b92326683a1fcd9b71cbe2934cc987e9154236ec55283f932aa0ee468f811703ca087411991fb1bf235dc041817d1647038c52c80c087f30fe45d74aa5b36e397ccc984a3043a131c6fc4aa187f266dc72f99930fd21b7436f86e3079238b4155919305920edc74a882b17810fe6cdb8e5f149a664c36f86e307ea0fdc1fc8aa51c5a0aac1a28335232601fc1648d771c8a384cb048e95154236ec5918ddd2aee354417c8b33810a54d2591c08b03f6663cae64aa1822e2a82552d9b71cbe0fec1fc83f5071e664c36e86e3079236ec5528aa100fe060c14595e4954b0e3ccdb8e5f0dbe1b8408b811f2bca3774ad18e950e163a0428e851f336605748be882f161634140cc8c2c9543058c0f28229043a08cc6ee8df91aee038c54fd62514b349ec46e8246949b013c0289a08948766dc36e8763153e29648368a432c12214c552845f08aa666c5264a59953e2a849ac8b2314b22e2459e845333863012591cb3314822c8c22799c316f52cce22c844d146e670c5994aa1ab2e46dc5508bc3089a670c61751b788b611742288a41236d565ec878c78953f2a7c630531d9b66373c3858dc2953f664c36f99b70fd20edc8c9876b0ee61b743718a9f00e60134144834f26b2493ccc54a9f8fd21dcc54f8447263a114443b8c2aa63b1fa43b98a9f088e664c36f99b7076e464c3b5931d185e4d64cc19987069e0d3411084a2a63b2a7c3b1844f10a666dc3f499552a2647eccc986df076e464c1dc87710ee61d8c5b580ad25e60cacb0a833b1a3e398471783c91b792eeeacb8dee953f66dc3f49955077204648fd99930dbe0edc8c9809533261dac3b997350352128c1aa4a9b8ee61b7c54f8a9b335234c46398bbb08a2683422d8c1f236e5cd498e4bbb8dbe31cc54d8a9f336e664c3f486dd0dc6397c73c83f517760edc1dc91931c5a0f246dd8d1f022e08a410e8233330e2c3c9795a0f9a3e6822d06c6df15362a7c22799c3183d682e1fa82731c1d68266dd83c91c5927464e88da8b36f647cace99b6b40f680475759ffb3fe))) (q (q (ReplayFast.packedGroup 6 0x37f46ef8e1701ee58bc01f8ea3236a524c753401f825600d43b587e70ee6230c00f955307be0f6c8c183c10e4e36fc4868e971c9257fc1a8816f021a082c0f881fd029e3aac6fe8ddf0c2a03dcbbf962f1d4a3a8c30880f32926224475382bf2da63ab200fce31081236fc0b784a5006a0124461890d1122037c231812b003e35548ce8ae31d4946763f486dd0dc603cc0788e491bfa0b4458781d503224672571c01f1aaa00ec71884091b7e05bc25280350092230c4868891021a04ac3f387e90fc21b7c5718ea72b5a4bec75194932c8a0f2c74b94bd1c9203bc0728dfd1af6013404681c72be92b8e71884091b7e05bc25280350092230c486889102561f9c0ca8ae30c2a496e308866695c70654086816f13e6053c0f283cb1d2e52f4b758e48921b36fc36f86e10a0614142918ead0a563a8c28e851f0b36167c30a8eab1af608244f9452385aa209ccb545058fd21f8436f85231d4d007e71884091b7e05bc2528049006a1fa43f086df0a0a007c0ca81911d4e37f407488910a06148e29495ad2c29141645580df1122140c07d81051af637f40f799268a071b7436f85231d49007e71884091b7e05bc252810d009200d43b58773003e39241a6925b1af603ac44888c30fd21f8436f890d029a1854aef92fb1d563a8c11c85270a0a140c75285a115c52436075890d2bb63aac0ff81f31bbe37f40e48e7d05f612fc1b1525b81d622acc9382092bb63aaa00fc4091b7e22ac00f8d7b01c24c64c93401f803e101619d8e96803f38c42048dbf02de129402488fb118600d41e582952bfe09640fe820b1c2e377c755803f080a5dfc00f8890881322ac92d8e9708123924ae182d1030e013ccf3808103ca0874119803b1bfa35ec6aa998b324d570e36f86e101f2041c07f8d7b1d4a3554a2185850b1267ca204d25b1d2e061c7188049006a1dac3b986df0dc20d5c158834f04665d0420480d301ee03ec28e8dfd1d4a3a8c0bb95c28813061c92d8e970ee61dac1ab834f04665d0471882b1009200d4bb88dfd02ee10244485771830e496c74b87730ed60d5c1a7823304ad5d0606f96eb81de095c6fe44098dba1b7c1ff84088a4714ccaf185231d4d12ce07984b30f8a0d9a92dd25b0ed61dcc23c834ca823086c12b525b88f21dac92d88610371496e42b8eab05a2061c2318e310092275c01a841b08465044752925b2dd63a9c0bd8533094a2242b75cea5102e56644138ea31d5a578c38582b50f7e1cdaa08c18705a2108ccf0810710525a443198166a4b71fa436e86e301e203b46fe8d55161e465a231ce310ed650441ee8e9708c6496aadfc0f10491118e1e088fb0fce1fa43f086dd0dbe118c033817b1d4e5eb475196eb1d5a148e41395be88c70f7474b83c111f600d436e86e3094a5d0475683ff0e620a5412c8e17007e56041668289075e118c73e85231af6039407097b48a47013c36f86e12c36377c2148c1f0e163a8c2d4863d0a455d06bb88187009e0f0447d974105aa00fc04057b59aaa2c3c72444a58dba1b8c03182af05620ad470b8e491d5a661458784a51aa95dc636e86df2ee20ad4204577181be0f0402488fb0dba1b7c44883ff1d5a56fcb0c9741ae02385aa08c3c11c62012447d88c3006a1fa43f086df1b7e0fc40b7810d2bfe053c30a94bd1c920ac4aef8eab2e82576c06f92fb11223a8c2829410abb70794aed82571af607bc6fe574182de04340a786150fd21f8436f819525f63a9ca498ea2abb7079412b8dfd01de079c4488ddf2efe3a94b1795daabbf185436f86e10c46147c75154bda63263ea9c1d1951bf94c660f281ef285a37f28c1c2d10dbe1b8c155833507be0cdc1e08e971b7e35ec10395fe8e63012415a88908e4f01240238e3107be36fa252c12b1cfa129416888df013e52f46fe81030e4e58141b747278dba1b7c2088742894b0b444ce88df1cfa1fa4a5e8dfd0322040c20d919d2f6a5f8ca5b8405102e209c7518ea72ee23aac32c86150c3e36fc10f8168880b1b7416686df080a10269908eac880b577c29581070809007e0768ea4800b0acc02486dd0dc6007c01e87270e62460c98c93831bfa040c0c584a50812249c49688f9052a001412c92211c2e0b2c5878d5501c235ec0268080a707007c398931923061c9c15980490dba1b8c263840b124e24b447c8295000a09649108e1701d22c3c6aa531982da05f40b98dfd1b7e045c027974116792fae0248e172bc2096498c47318e4e007c01e82b300921dc43b986dd0dc60f041e483c31b7e3a5c02781171a3e47ecc8781e5046608a404e8dfd1af6377c587817d33165894af093828e4f007c1f982910dba1b7c8c187311b7e50e41e499811d5a20ac5f5872717d9660636e86df249d1cc601e804f03060ffc75699db2ea66604416401f87e61b7436f926d0e620f246df801f07fe493c7565981b3663a94aedc5271d45007e1f9926d0e620f0c74b801f1bfa662ccc08d9d1c2e0e640bc95db05660124910892d331f460c206598b81c663eacc0c01f098e37f21ffd9fb0a560d66cd98ea2803f0fcc9368731079236fc6ce8e17073209640bc95db05660a44024990f0036007c0858185230604c445a88bb117a23e4479892f052e67e4206835907fe4884ba987271d5949b63f49985077257aa398cd9d02f2576c15982910092385c12c8399052a) (ReplayFast.packedGroup 6 0x1fc60898ddf021e007c731817909c204c445e892f1176228c231812b0dba1b8c93695a3051a392475682ef0a06355418e8e7d096e20842064503810e03ac05044e18226377c00f8e6308c605e409580350fce1fa43f086dd0dbe1b8c3708399072e385c73e803f24da568c836828d23be0c747248ead05de38c46aa80eb009257b445088952d260ffc75195b925f1044e00f8e63022637f42708397039239f2270c01f02561dc43f387e90ec61b8c37084e11aaa1fc470b83bb0a0639f4b0282fd145e28acab68ea90c22160458c8b170d1a2c4a3f8c1131bfa138400f812b0ee61b743b186e324da1fc414681c906551fc600f87e902560ee4281c1130a05138608981c71bf9044e00f8e6302f204ac08980ef01d2038c7248d551af649b401d81cf009a5dfcb0d96091d5636fcaef81f32891044e00f8e63098e044a231c6dd0dbe0ab416087451d59044e00f8e6302f2044c1284405806a0be4050947b145a0044a3e88908227007c7318179025634e436986dd0dbe2384471892b1222044470b926d1c920af4089838f081a205c41091c31d59044e00f8e63025649b472482bd0dba1b8c14682ef06c50446470892b11be23bc45b8179006a0ae41cc976902621034203800b002a044c08888070fe2225413a827911d61e2c4e184e0803f1014724801f1bfa118c09584c90fce1d8c37186e11d5218449218a55188e294462f956d0d1e314a486c5850a111c9e07797608a0b0afcb494409810a028200fc4051c92118c204801f24e204ac3b887e70ec607240e38e7d1aaa1604754861110a60bec07580a1010a35ecbbf8683067d1016231801f116e1b7437184051aaa00ec0478b0f039e385c73e839b038e37f40bb8131021604348fd804f1b7d1016231801f24e224342828d7b010a028417799831c2e0bf42024505921a1414cf08ead08c6007c45b804d15c6025470b82bb0e4e37f40bb8131021604348fd8dbf00ee089c1ff8163066e0f045f58e30921b118c07480e11bfa35ec393c191042a4902282c463071e560470b839b080b39f420280e90a0707246fe44058812118c00f92710ed6140c05080851af65dfc755885f0372215c20245038a0a1022231c7270a0637f400f92711bbe118c6aa890d1c9206440878409116e1dac3b88131026e01840bd816f0bea5b147538dbf2cd61564b4299b30b6e036c9204727803e49c46ef84631aaa24343938e48921b03ac25995ec8e4f140c6fe838f081206446ef84631aaa007c93882d108361c9c0708d7b03220cdcafd92408e4f57b4282c2ef33d1140e6ef84631aaa102400f92712bde0bbc25999e91c91118e6ef810f0e4e007c45b85031bfa05dc098838f2b02385c282846305766784756450588121b7c37080650a0a148c75683ff0a5636fc4868ea3118e147445785850b3e59646bd4505820200ec75399fb0a0a14a475681871d460b548d2472780921c9caa98e308a07140c7248c752c3a043c00f88b702620e3c1cd95811c2d31d60c88409020200ec00f88ef02de36fc8d8926b1c620b3470b81d51cfa0bdcaf94503881200ec087801f116e0b44281813102de49ac6df45038dc61b745878e1707365872231cddf021e007c45b8dfd02ee04c41c795811c2e0e6c73e84631c920b44cf099eb33b26742231cdfd02ee377c01a80ef112a22b4231975f1af5118e01a8dfd02ee03bc6ef803b081204ac3f387e90dc61b84026808d006204a4acf8eab03da13249114409803e23bc01a84091c62012425284631c920ac463a8dfd02ee3a943e28503112a243c2648366a30715840544c7588c6392400f88ef081238c42528ea524e2460c6aa999903aa39f475484bf0f8a212463a5183813e12cc8ce80a889671b7437182ef05f250c470b4463803e23bc2048e31094a49c42318d7b2306355404294931bfa028417799830966385aa49c4631af6460c6aa8085003e23bc2048e31094a01242819271006a05dcc6d8e17055e2254470824903ea3a5c0f294bd03d236fc8268ddea307118c6bd801f11de102471884a50092140c01a86dd0dc62c3c70b82af2306073c6ef808b03aa37f40bb81e92e21460e37186dd161e385c23182d1081238c400f88ef116e04ac3b587730fd239f41de839b2be60bbc8c1808f1bbe043c098816f1b7e27a41aa51838ee21d8c2bc97f088c7007c47784091c62129445b804d15c6385c2318dfd02ee460c01d808d23f6042c8ea8e7d26330e6c09851d58ee21d8c18b91d4a3071024718801f11de129457184631bfa49c46aa918305de4ee48ced9d51d51460e07c82d106dd2b8e02682d1003e49c436e86e3007e56041448b0f071e0bbc6aa947b2bda05bc6ef961b1b7d118e00f88ef081238c470b84631aaa12ce2598e7d05fa57ca259cd55003e23bc2048e31094a49c40e48ddf1d526754b62446383aa565c2318e7c894b3a9436e86e301e6039c07680f11c9235ec6aa8dfd03aa2c3cacb8e7d1c2e118e17795f28813140c752840901e6039c72483371af51026204955307be36fc0b783db1d2e1c9c01a88952442243c463918309663922204d55307b63a5c1ef8dbf0812231c45784631c920cdc6bd8207018e16142c492011d45118eaa986dd0dbe0adc15f8e171d5a58643a14409aaa60f6c74b83df1b7e0f043b58773230657fc7248351041607c40fe82b71d56)) (q (ReplayFast.packedGroup 6 0x3a8a552c0051b3a00f4cc8490baf7e1dac366890b121f0f6c430490bab4e0b24259c82b0cd50bb606580051b3a00f43b887e70ee61b743b186df0dc612cc0278183022e087cb238167046e08d48fd8dfd1bbe0f041768e971af6027405781d7015a3aa43448e7d10a610a4254833f183e0504305828d2b32385c751890b07be398c0be94f505720e5490f490b8fd21b7c71883e90e16527475644b3800a367436f86e30dc236fc25a8ddf096601fc0c6818f0a3e398caca8ea71d460aac30f8e3107922f6225ac0cb000a367401e8119035208c425a91fa89672a9406580051b3a00f43b887730fd21d8c0cb84b303a2074c11182251d52160473e844710a63a5c19f8429027a292c97944b3832e2a940f280cb000a367401e87710fce1dcc3f487630dc61b846fe81711d5212cc0eb8e7d088e214c485890f1d4a15e419f8249027a182c46e959924f63a8cb7e8d7b15c701349cd490fac720f040b880cb000a367436f978f1d460924b5d88e10c3e24ac7538a2f102e118c73195d92aa6209caf092bb2d263ab2231c3c102e21b7c1e484b908c638c42069193072a385a485c0051b3a00f436f80f101de038c7528e491af65e3c02682391d465d4c74b83371d5a10a4718870b183d12ce6fe8197019635540ef80e915c658e407483c10966398c1e4890b1c62243cb1144b3800a36742598e4905a26152485c3c1078a242c11c8e9695c7572c6aa4aa5835a48b2517c18f0cd528ae0028d9d03ce07bc6ef83691af524b636e86df2b7923fe08b91fa89c305cc1e495e5081623fc49644a58fce1b3c36482350c85032e7558ea9094a377c33887710fce1a0c36e87630dc6032c9ac97a51455032e3b8876309c216047558ea9094a377c33887e70d0600146ce86dd0dc60cfc0a080cb14570a3470b8cf5174a09cc5a940cb8fce182c0028d9d027a050475484a51bbe13846aa87710ec63aac3388683007a1dcc177960503a637f40f680e92b9250f453c8af102fa58448fd8e630196561a270ceab1d5212946ef86710ee21f9c34180051b3a1d8c0eb8e7d10a6212467e44a5800a367425281cb1aa912960028d9d06d235ec3b887e70d063aa47558763013e16040e681c51cfa214c6fe833f03ee5aa40a0927b2c0a6294c6e43ff82e209221b4c04d15490d9636f86e10a3d0d6693895ec84eb0bbc089c2fd05f6385ccc18e48803f194c3268658800b001400f8e6302560af415c8e4924da385a002c1131d4a007c7318179000a36fc08683591aaa0d9409888bb04ea23cc07984a51c9238c41f58bc086cb007c73186dd0dc60e3c1cc83971c2e39f418e828c86b300146df810d008e044c752801f1cc605e409580350dba1b8c076827502620e3c1cc8e1724da568c1468e491d5a578c17787c3098a0da213ac10d008e3a9400f8e6302f200d436f86e1116a22ec46092212bc6149c751851f0c2a053c1e083c9153638c2002c1131d4a007c7318179006a013c1ac83ff1176001413a8d7b008a224493883651c2e0e64b2181311bbe042c27087f18dc61b8401d995e86cb044c7528005006a0d6400f8e6302f209d46bd8045112249c41ff88bb009e1b8c370803f06ca0e3c098810b021e00c46ef808f09c335548ce970886cb007c095926d1c9201147318179006a1b7437195a3051a3ab4177836484eb044c752800507fe22ec1ac804f003e398c0bc80350dba1b8c2708e4904ea385c01f961b1bbe043c098838f072e477cad1828d1cfa38c475682ef063a1cc46aa92710a0509d61ff88bb09c239240898ea5000a0d64027801f1cc605e401a83992c8604c46ef800b002a586c448803b11de355417c827489c3013c00f8e6302f204ac9368e170732590c0988ddf0216586c11380773312058a002c01f1cc603cc0738e491af6001427043ff82263a9447983ff01e6039c2528e491af6138619b8e3087ff00d40898ea506b2007c73181792442012c751800b0dbe1b8428f99b30c2a3a9c94e85f91d510d66299852706b23a9a089c01f1cc605e409580350fd2118c0898ddf021e13841c783bb026249b445a88bb117a392493d892f0fe235ec02280e5244213142068817321636fc88383ff1d591fc600f812b0fd213841dd926d1c92398c26280fb0226377c087801f1cc605e4270838f026222f4497812b0fd20eec23186df29b60f048c98e312bf20f2474b8dbf0fe267046fe47f18226377c087801f1cc613841c7812b0fd20eec0bc8131116e237c936929f1c9113860898ddf021e007c731846302f200d437084e1026222ec45b88df0fe237f45158e49098603bca6d8247078207940f681e703d23aac6df8d7b0b42519c07d80dd1d460094025816323ae4884aba9a0294571fc46fe801f1cc6131c00f81131bbe043c731817909c204c445e892f08c6663a3f8c1131bbe043c00f8e6302f2138409888b5119a1dac3b886df0dc204143f880051c622f041f581853312095c6bd81e5043e0584c3a808b03423aacb4b92868fe31fc470b81131bbe043c00f8e6302f2138409888bb114639245158d55145b0be42814a2b9c921fc470b81131bbe043c00f8e6302f2138409888bd125e22ec4798463145a28ac17b961c9457007c73181790dba1b7c58e8b1f165607545158e311cfa3ab48d683c1153528b63f887730ec607541934a2b803e398c0bc872528e5) (ReplayFast.packedGroup 6 0x1b7437084f9017632223a3c6dd0dc213e42ac8501008a02ec3b587710e8e0794a1f8c75161a34e2647d483022a34fcb228cf68e8f22e437086dd09f617d428080bb0fce1dcc3b186e333021d1c00780850116323c5868d43038a07243068d3f0656148c09b996f2c111d1e05d85010dba1b8427c855909f61b7c06288ab24e2028c6478105232a095c03f90710e8d34e645c86e10dba13ec2fa86df0e8a4c8415682cf1a9a351c01b976917d634fc67bd9af1ab5323e36e86e109f232263b5877118eb16c46ac87710ee61fa436e86e3268a071cccc81d503a265bc22383bd1d0a368458a8e1a97d714a4bb94bdf8dba1b847008b0d09f235142ac8b95810a0384bb64b7587be554a59ec52b11fa01143f386492eea18346fa95d91bda0aecbc38daf1a3e0f041ef97ab1bdd2c6658c8e05163200143b885010ed602ec2dc85b117b21dc43b987e90dba1b8c0e3999903aa07442238e8d1b4a46fc9a294330dba1b8c1468b151c3d2c663b885010ed602ec2dc85b10a4e00143b987e90dba1b8c58c8b3d17b2071cccc81d503a2111c6ee8d8b237e4d14b959435051a374c58ac39b16ea2e5422b8b1497b31dc436e87630dc215fc27c4b3d9ba22cf40738d45010a15844bf80a2967b1dc43b580bb0b7216c43b181cf10a632ec0e78b2b909237e258fc6330d952c6636e86e11632156427c4b198a4e039c04585c12e8625f2589c8230d0d22a607380bb0ed61dc436f91e1234616142d985c10c7a25f452088a8961b1b7437099b495bb3b3475986231b952a960dc87e70dbe47843239284948b3b042c48eb494573b2451586190c3a370a515ceb10c463722513c18527c52886027811f0fe109d670482751c05242e2c6858f1d5d12d6a2580a088c73224604819915b909d6414881f0d0d032e4cf801e800b00146ce8463022e060c13a80cb022600f43f38ea90c16664458c446384ea032c08987710fce1d8c6df8aa51d52182c2318853067e56b42bc446381963aa40028d9d04ea044c55287e70c162c5c6fe8615039a075c5898dde82271f9c02780530c85032e13a861501961b7cacc86331d4656bc6df8113009a01446bd8e3108c637f40b88a2b01c6242c756852b0e160ad45108a27110e12d44608ddf022a0532485c11300a238c40398275019618cc6df87e90dba1b7c3a388271cc60fb41e48a4488c7044c0288e3100e609d40658ea92b323a8c0028d9d0ee21f9c36f81c50d122c5c540865d0e1665ac756411381963aa40028d9d007a118c0a0813d23f662844858dfd03a2074c59e8d552c0a39f4b9f811333aa2d02485c0051b3a00f4231813d23f6050413a80cb0c6636fc30a8a2b1216377c5868b139aaa03a4b5d4b0d84ea032c3198dbf02e2185451580051b3a118c0a0803d027a47ec4858ddf022a053446388af31425664751808d1af65bf4a1595851d49242e0028d9d039a072c0d48e7d1aaa58140898aaa88c709d406586331b7e2a9475480051b3a063c30a8b1902162c5c6fe8a2b08c605c4c784463800a367413a80cb0c6636fc7548aa5162e37f40c78b1902762c3448595991d461dc43b186df125e6764511833f1626160473181d70cda39f440b8462962f1dc43b18b16963300f43b191fb02866284bd2833e961b242c13a80cb0c6636fc5528ea92b323a8c0028d9d031e00f43b886dd0ec61b7c37186e1163239f44298b0d14460cfc2bc98a10b0200c40e88101016e19b4085813b1bfa0204146881716262c7a586c275019618cc6df8b191cfa242cacc8ea3000a367401e86dd0dbe050409e865d23f62f7c5898e6316563ab43858e3123be2f0470b8e0f161a3922595ce7d0ee61d8cced95a31c920c9c70b8b0d85ee0e545864b13aaa65b7ccaa8e30921709d406586331b7e00146ce83c116322cac0a0890b16252cae3b18275019618cc6df83c11632214c73e8aa51d5200146ce818f007a1dc436e86e30dc20cfc2bc98a10b0200c40e88101016e19b4085813b1bfa02041468817082a2c7e51582ad1c2e398c1ca970e963300146ce81d3039a075c6fe8ddf1aaa03a4b1c4b139cfa1dcc3f486dd0ec6398c1f683eb23be39241938e1705ee0e5458d4a23a8423452485c2750cba1b7ca4e8ead05db24b43434275819600146ce86df05da5efc4858e31144656640c782751d4650e4a4e8ead0e162c4c5528667027a2c7a589c0cb14465664751890b1c6200146ce82ed2f7e063c13a94390dbe5274756870b1b7e01340378a271af607bc9c14a23800a367417697bf1b7e00f47538b13332248b402981c51d4637f430f8a2b15d909d60028d9d05da5efc6df803d1632664491681cd039607143338e7d1aaa37f40a08275145658145114b1981965664751890b1c621b7c3338b1915021c2cac78eac9633032cacc8ea3121638c40028d9d028204f458c96df1d5a1c2c58fc0051b3a00f48fd98a11d521d8c36f924319ee323c3488d14963300146ce82ed2f7e36fc01e813d23f6628406586cb2b32242c7188ea91cc60f2458c8a2f10562c76cad85d296331dac3b885b1011a67545e7490b800a367417680cb00a22a94589818f1216554c54d84b2962700146ce8ea90ee21f9c3b1860b162637f458bc1d103a61604429833e96271f9c0028d9d05da5efc6df860b1d4e3aa406587630dbe28ac5738af115da1a3430f8adb140e))))) (q (q (q (ReplayFast.packedGroup 6 0x561c58c841703c24b9423b803108922314cca490b8e8e0414202819326a6095c48587e70dbe088c10d8647171f167c8f04747880a66bc8df80410ee21d8c2bf874701fa1dac3b887e70fd21b8c3709353121601340468031171e03740e38129336618cc2d64b8f8fce1fa410d82150251231602687e70fd2095c58c821b02511d1e3b191bf0ee215fc07e81932e561dac36f865d171e2312202d1bf03265cac3b587710ec61b7c20291070e8e15fc32e80fd171f468c2d896c90b59101636e86df0e86148ccd79981161a0414b9585f52b3a064c02087730fd21b743b186df102e19748d1958f0e8a2b24cc882ad059e0eec19484052d9650443b9876306521fa41dd8b8f1b6e36c46da8d891a820be41cc8b1a971f1fa41f6876b10be2e3c5c98e65289e39c25c9c76b10be06e41e48b93079205cc6d38d5f1cae38841cc810d29ee58f25c9d38f10d22f925c7c76b10be38cca278e3a8b871b7436f85c326421b7436f882d0e85170e0028b8f0b852e0e36f8b8317692e3e08288290ba2242c2d088290d0e1dac42f80052b3a4e1a202cd651a7a35cc6b88d6d02f25da41cc80eb27e21012532c6df009a01446be8d871ade1c2c5404a458fce095c111821b0c8d242e1768d86918b1d8c8df87710afe03f40c986df23c2010441591b1118a35fc6be8d871ade1efcb0148c5832603f402091b10ed61dccc9188c48e8f1d8ccd791bf0ee215fc3b587730dba1b7c8838827249e1d14cba82cf0e8e2316a1d822106991d1e3f483bb1afe35946b98d712e9235b22e1c7e7118a5caa106c005041a170c002972b000a2e3c53287e70c1a1b7c2c291e11216291402087710dba1d8c37084f90afe071c3a34b919d86162475b47478fce1fa42c287710d121d1c09487630afe03f437186e1301600c4b5980510ed61dcc5dc4b8f820a2d262c285d0968f121c0dc4b3d90ce06e258fc16f28912c663948256962b16149424aa59aae163c6af4747843e2c7a32bc22510c1170e36f858523c237fc2c4858f1c02381c36e86e109f215645868d452e12228445c972b0bea1f9c2e18d8d0c1a076ca41966d1b5d170e4cf8b0d1a8a0384019972b0bea010436e86e3335e050470185290b8636bc30f978702ea0ab432b828b102e37b4cb582bb1c11170e0a0813d027e23f46a280e1006602ec36e86e3009e66348fd92f32c0a06a4b06828d167a0f046f68e09330239e46f88def056e5c02106c0bb000a01043f386dd0ec61b7c37186e10e8e170c6ff805323c2557c27c8559162a2c342cd85c91a8a381c5529709287e08241068729114236bc6fd892b3366047c701860d26ea5c8409f998d1a3e58141468df5010237e442983c1314a67140c082ad080d2c5636e86e109f21564aaf86df23c2014c05d876b0ee21f9c70085b32b32380c29989f10c1a55dc4548dd093e31dc43b1857e8b87001436e86e10b862c3427c855913e22e546ab49f18dba5cac58680bb00821f9c36f91e12346166c55281c513e2183432e8742954b014c3f387e90fc24bcc09e860d33664be24f8c5f50fce071430699b30cba27c404282ed1ac127c61768ed11ac236a4a448dce8e53069c96845c3817600143b587710fce1b7436f86e109f6170c4f891e08b8700142e180bb0ee21dac2d886dd0dc213e43b987e90dc629949a28bd91b3e65bc0e381d5333238648cb8e81088e2c522e1ca65154a02ec3b587710fce1dcc3f486dd0dbe2c642d88eb71b3e2f648df8559038e02dc0ea99990d12378474084470e52170c6618c1f08ae2d22394ccc1168e115c60745c3806a14d407380450e461ca42e1925d12fa05bc0bd927b1b863ac4a0b81e504062c7c75a4b198ed61dc43f386dd0dbe4784aaf85b32b321832552c0bb0ed61dc43f386dd0dbe3abc8f0955f13e316ccacc88c594ca18323a3c00516322f7c3a388c513e229960e88bd893e31d1c4628ec30a5614043b580bb0ee627c45328191154a040c1aa804123612a9605d876b0ee60d42532c7710a021dac05d85b10ee60d447338da11d8601043f486dd0dbe49b470d83bb07322e445c78a3d34021c941628b9324de20ba4f8cda10ee21dac05d85b10fd21b7c5528335340e27c4733926d1c360eec1cc8b9093e31b7c532804113e12a96761804501763934af482bf154a06443b886dd0ec61b84b9584f90bea15fc64780fd32fa371a552cec31cce1f042628c40918b1b7437084f90ab22e5458680451ac214ac5528d4b01ca0afc4628d39030a084ca8a4d39ae5617d45868d41038a34fc647c16f32352316072972b0bea2c340208d431a7235040fd9659115a22e44628c8e9a73350c04582bf01ca14ac08280450176013c935818525e6042c08b8d3f28c205e46a691b1059a35246a38259018a534c63ac90111612a96586972b0bea02ec0208aa51a86022c67b8d3900c2030c45688b9118a323c6a0804f25e627c408b8d4d02f234fa552cb0d0a021dac3b887e718ea5c941098219042e16dc6af8865154934e6b9585f5161a02ec0208d4319ee022c06488ad117223146478d41009e4bcc0858117026634fa67bc105040207ec6a999c11a8131d6b95810519ed1d1e280874701c2039463a8b0d3302352a3a3c6dd0dc213e42ac84fb0a021d1c45088ad2e1231d40828b0d018a031c04581e51a8633de3f38257038a32260c9860c98eb) (q (ReplayFast.packedGroup 6 0x14a49388dc311be572c12882491bc212f40f78369039a35da0acc20d019a00143b186dd0dc213e43b8857f330236743f384fb26ea568c607860d027e17d436f8d5b1a96351c0bf82b702b256b46a091a3008e355c485c52912150566cc08d4b2b46351c15b820d02fe3674607804f02b22c146a884bd05ee29c6128975906c50566106817f000a66046a58d9d0dbe03ec5c794291aae0b5402585291a9a044e2619290819b083400280410fce044c586972b0c1a04fc09e8a71009e0334252815901be03bc07480811a7a352c168998882b300140208113161a1f9cb95860d027e04f453884a50782033437086e3009e00c404186dd09f2156410686df02b2019c0bf8c411b02356caec83df171e028c70e8e37281e228412c984882b300140208113161a1f9cb95860d027e04f453884a5019a1b84371804f0062020ccc886dd09f215649ba85f502b234141b487291b0e360469e97bf0a6e028c30a8b950ca5341637080050082013c36e84f90ab21f9cb95860d161a08343b587730fd21b7c97980fb171e02046bd82ad1a0a52541f482d10699341636e81e51a0a477c60796ed00963784ae38d569a0b1fa41f495d9181e334cb7644a58dc21b8c02780312c1a058c0b392f301ae08d4b984159809e0014b95813d027e2c3402081592c1a66ac0b14159809e0014b95813d161a083412180410fce1b7c1e083dd07ce05649798b8f2d3618fc2d0849d094905661b481cd1b0e360469e8d733372575c29b8033104a4b32066c00502265cac3f3860d027a1b84371804114e2013c01880830dba13e42ac813f26ea17d4586820d04861d8c36f80bb160a4bcc42996053136583414697bf0c2a033469c8d7b23c217240408159209a56a20acc20d000a0104b6081b902b20b1c68298e282b306e43f4815910cd34e660780e3008a34e4b8488a1113a225493d817f1882413474e81f501810336027876b055a4aec04083e7020e033269ccc0f1ac2356c6a3817f1b6d29c600281132e561f9c306813d027e4dd436e86e109f22c3402087730dc629c405d8d39051a41b4cc694369a73083407186df000a56b48d18d7b1aaa56bcb9585f5161a303c69c8d611ab635046ab8d470c3e36de15d88969a7300145868c0f041a038c36e86e109f21564020876b0dbe1b8c04297091142227444a927b055a4aec02882ab006202040608107019a07bccde83db1b6d29c636f8005022656b48d1972b0fce183409e813f26ea17d4586820d0dba1b8c69c8369039a29c4b02828c9a7308340028b0d2e5617d43f3860d0dbe56b48d18d7b1b7e010436e8d3914e241b49794d39841a03a401986df000a56b48d195af0dba1b8427c8559161a0104371804d01f600c40408083055a34e26dfcd3d1ab635046ab83690c3e350c32dc1e70cb5367607780e91a9534e66aa8d389af7680c75885371d6d35560bf81711b9134e6910889111c649c412480a31a82079c6a14a71981e56bc6c38d811ada34f46b38d7d0a6e05fc15d80e91217187c44b4113800a1dc43f386dd0ec61b84089972b09f262743064113800a34e43b1885312161b7c027805100a62a045198a5502262a34a07931d14e2117430f8e809217242c0024d398ee21b74370934509f1334e02580491c65330e66a887319b13306039890a988305fc0be8e6a981f00dc0198d4697d707a4c1b975e97bf03c4b034bd99aca367c6d08b938b124aba5c1c035006e363a58cccd30e4a3342485c0410fce1b743b186e12e5613e4306980b027a47ea462cdcf0a56370a32dc11518dd10166fd8ded066e37bc12c810b1b1a1f9c3f48daf02520f2c0e794c71bf222d498c4275809a01043b886dd0ec61b840ca84f9334215fa106c20d000a1f9c36e86e1080a35ac02688c5161a03ecb9584f91a8a17d42ac890b1c1209d45c182ef1632380c30683692bb237446fa80871726196a5cac8a313412c665c18e0900821dcc3b1958716312e0e70486dd0dc60a241668b1884eb23144858e09161a1fa46f68275335e2e54ce699231bea20acabe83bb10422e0a5cad9af1b1a1b7437084f90ab25cac2fa8d4500822e5445d88a311e602a405380eb002237c4a7999231be92e566c6804d290636bcb0d81da84eb231448582749727528c4ce490b961a351401986dd0dc213e42ac972b0bea381407d804d0fce1b7ccc08df101d6242c5c98e030c1a0da46e895ed1142229c4db96610d2a37e43388e070b4247846ff804b172a37b415b8beb1bea2ed616a91c8972b0ed4ad14b93961a66044858d451be203ac36e86e109f21564b9585f5335e148c6c68df502f202a445088b902720e3cad1957c92171b7437182ef32de6732462c04d00821dc436e87630dbe1b8c3708e01121613ec88388c509f217d432e8663104e66bc8d18df51b1a15fc6ff91bb02f203d4046804b010200c492782ad021637c407994609217380402680410ee21d8c37186e11c1209d43df99af2e5636348df857f0bea03d404680310216242c6f89923163337d4532c82b10421a1a485c5591c02382429a86df01e6171c4c088b90266520c0b681791b5e02046fa99b3058e67fc68848c58dba441c36f932110591d1e3df95888b874b948fd4405800a01043b987e90ec61b7c37186e10b8666bcb9581932b3a10143a38105161a242c32e882b2346174412b8a650102) (ReplayFast.packedGroup 6 0x22cc45088b9290628e410681770266042c93888df049266bc3b88159048601043b586e30dc2562c49681db00621a1c04a865d0cc616dcb2388a91acd28e600280cd33025cac36f91a3336619741768dce9167001406681592e561b7c5c18a3d1166355c462d1a30cba0bb2459cb83147a28e41068177000a03343b191bf0ee205642bf99810ab25cac2fa804111665c2405180830012003ca308d392d86231402799b323f6047c6f048c58dbe23145c78d669a73033400286df1af62e3c69c8de09af735f4acc8d849a731b7c5c7977f1d692e0e0028763237e1dc40ac857f33021564b9585f5041a01046b088b32e1237a46c3804d2efe586c54cced12d86373a51ec04b041a05dc01a8763000a03348df877102b215fc08385592e5617d4020852b1472323c4489461116e003c09c80a3071e3504af5804f1a8e495cbb48d4c94731d8c00280cd237e1dc40ac857f020e010416082bb056a28e46a691b51a9128e600291bf33021564106970927720bbccc192bb066e35b247fc005019a66bc8df815933021564b9585f5041a36946ae8ecf11fe05dc0748eb3009614ac51c970901464ee46c1800f05de0cdca309983257528e600280cd335e0564cc08ecf11fe3acc295820d1aba03a46d28177006a5cac2fa88a124e222e4b4988df0e62520c160824904a2372c69c8e6e91ff001406681591aba1d8c8df87710afe156436f91e1171e5664cd985851b063b346e58209287d22ce074809327e25b12454c20d01c605dc01a8005237e0564cc0855903de07d46a088c51b9e36f4b84833524e21cc46d94159947a073c07f86e30dba2c3c0028b0d019a66bc8df85592e5617d410680410fce1fa40ac80f117be3aec6d08e1b1bc6013404683373246024c8fd8e351cce22f445f8129073226dc0c48695010219c41698ec11d8618cc11a9491078205a20acca3d039e001458680cd335e46fc2ac820d048623fc6d08d8b147235940f48159116649ec4c388dd049201a42e088a90b12367a0acc20d03d2001406699af0dbe0564a0b9a051b3d28e637186dd161e001406699af11fe363c5868da1147a073c5c191bf0ab2083402087e70fd201340468337324647ec6c88d9502520124157817d3366367c29394cc91ff28f40e780ff000a2c34066972b0bea66bc10680410ed61dc43f387e911fe0134046992323f6042c0949629031266cc0f280dd0b5a6624319816891ff28f40e780ff0dc61b745878005161a0334b9585f5041a010447f925714722a645ec8dad0dc61b745878005019a66bc07f804124ae28f40e78dd9161a378c3f483bb0ed61dc436f8189336602042d882d3058a37546f08de90b1258025ecc10f03d258a254cc20d02ee0014066972b0bea35cc6b48d7f1ada359c15c99b31afa012c2938c4094730014b9585f5041a051451c48ff841a05dc002972b0bea013c0298dc911fe28e6086962914722a6247fc005237e15641068dc31ace36b429388fe947b03fc37186dd161e001458680cd335e0834020876b0ee21fa41de8bd91af6648c92b8bdf009e014402985b11b9237746e18d671b6236ec2c4839b147937761068177000a46fc2ac972b0bea0434a419629117622fc45b81ef11e626dc46f8d831ada35bc6bb95f30d2e11741284dc9841a2f7c002972b0bea35fc6e381ef2d3d36fe29392209b3314ac9104d7b800a0334b9585f517b208340bb86e30dba2c3ccd79609027222f44978b0d1b32018c0788bdf1cce35ec19b84071c6a0f0c6dbc33b1d31366600280cd2e5617d45ec820d02ee1b8c36e8b0f335e582409c88b711be66ec1284d7b9cce12e47424bd9800a0334cd786e30dba2c3c5c180ff161a08340208da11b3203c45ec804f031266cc92b80811b3e3654156804b0a4e05f425c929097b3083400280cd335e2c346d080f11b321b8c36e8b0f1b1e36245ec83eb2c1236545e082b9097236441e4994c97b308340b88005019a66bc5868da101fe46fc2ac80413246495c6b2805303de367c2938bd89aab1b7437195d5161e4aea69ccb752576661471684a91c5e079419a904d1baa07a419d8d6e9a0b23741244cc181f25df2620c10f28c1303e261825097270b54a14490b8ed61dcc36f86e3058e0aac8d883db020e498a47fc1e91725229602788fe894b1ff4c64415983d25bf2066c0050dba1b7c0668159161a33043a24159819a1f9c37080050dba13ec9ba95a30c1a04f409f84f9041a1dc43b1857f181e66046ce8159114a3944706817f12162a6c25282af1c4d242ecf08c40894b660472886e10dba13ec2fa80410dbe2a6c2528e272b5a36d402491a31216392a620c0050dba1b8427c9981041a367427d813d0ab2090c02086e32c2e00c404180a324e22e5646f957b04a122960ac820d019a001436e86e109f266046ce87e709f64dd4306813d0ab204fc2fa80410dc63414452804f094a00c404180a3114249c4495899f11be678462083c133022e5402787e90dba1b7c3a287430592205c1f482512c3e2c1432886152d352e5636e86df33c239ac261840b102e1d0a452c005019a1b7437084f90fce13ec30693752b461d8c3b8857f1a0a056410699811b3a303c2ac85f50dbe56b46aa91a3172a387417c80a9114a244ccf095cd1cd5341636e86df055a1d125cad5af172a0be46d8890b1c312e56ad791670152))) (q (ReplayFast.packedGroup 6 0x16142d0859f1cae392c33886230d5e0532106c0ef01e2393406f85d082b3367472f804d007602348fd800509ba1f9c0ac813d0c2105660778d9d1cbe03c4726811104ea0564106427583ca07cca1d85a11cad08360888145009a00ec04691fb02161dac3f387730fd22b341068e572efe08e46eb81290892391c1a687730dba1d8c0eb813b1c8a477c2148e0d064e2ddc60a82731659083612588dd118256d430a862306ca392a0acc0ef1cbe36740788e4d022209145738145009a00ec04691fb0ee21f9c3f4876302b2391c11682391bae04a43448e570ce2075c09d88531c8a2e5c22d8cce82b358840ac81d71b2505660a287e70fd204acc4f4111809a00ec04691fb000a13743f387e9146e36d40958a212b3e375c3458e5703da044404988b5116e233446f824b0c22394c3388ae50346056c1198bd508f6391a088c04d007602348fd8a37000a17f472940cd9bd2361cbbf8ed0800b08341b38177006a056400291bf0ab25cac2fa8111161a367429188b3019a237c47082751a9614146ab40cd841a00140888b0d02b236741b38177237e1564b9585f504a209240f280cd116e09d409994831a961b4c0858d4109625c846a940cd841a0d9c0bb8005019a044458681591b3a092412880411152065448584c90e6122ce2918005019a5cac36f88c48e63148c1068159000a04445868d9d06ce05dc01a80cd04861b7c71387310a56392cacc8b8f32ca395a454c20d06ce05dc0028111161a05646ce8251041a090c0ac957a8da705641068d4b09863532291c20d000a044458681591b3a0d9c0bb82430a461b4c5ca820d000a05646ce836702ee46fc2ac972b0bea22dc13a81391a9a0e3c1cc95a31a8d1b4e291820d000a044458681591b3a0d9c0bb91bf0ab25cac2fa82431ac2563413a96a08a47083400280cd02222c340ac8d9d06ce05dc8df85592e5617d42918d611cb209d446f976084eb49c445b9977014504460ac8005237e1dc43b1857f1166044413a86d31d86396449682bd1ce51b4e13a815911521b4c16082bf1c8122a613a80050dbe14d429588ff1d5e238402988a923c11b4e13a8159116600141b3972b0bea0834121957b2cd109d63b18111116600148df87710afe244c13a86d3125b26040258527125909d60ac80cd000a1dac3b986df0dc60ab4aea8275302e0aaa496c20d06ce05dc002972b0bea31046478de91442373a369c9130da6149c02580cd032a1d8c0ac8111116600148df87710afe08341b381770ab25cac2fa8041016a46c46aa8c41191e24b46eb8a211b691b4e369811111660bb44c0c367000a0334b9585f5041a3adcacc99b3153124b601a85350f86171c4c088b92ccd244e369811105da3b0a369c11111660d9c0ac8005019a5cac2fa820d0dbe19748d186d31c9a3b0c75784c9057e14acb3446d38dbe0014066972b0cba1d8c921819502b204448df87710afe083402086d30dba1d1c6728d111a12346c542880f0fea20cc05a80b73322020420a8cf9082e2f8462d85db09822ea49f493768223033429188b3000a0334106972b04861b7436f87430e8a197415682cf2b36468c088820d06ce05dc002972b0bea0944b3488df0a4e22dc489411191660d9c3698d3b1cce386c08888fe92270d9c002972b0bea3864bb48e6491ff22cc106836702ee05647268c0f1ccd22ce0ac820d01e203bc72648a991721d8c00280cd237e1dc42bf820d06ce05dcb9585f500821dacacc85b3011a47ec085813286cf0014066972b0dba1b7c1b391a30cba1d0c00280cd2e561b7c1b391a30cba66bc343892d1b510d9e00280cd335e46fc2ac820d02b2364c0778d9f1152368429388b30b8e261c4738985122623fc128806706cd23fe00280cd335e08340ac84c91b2522ce0ac8005019a66bc3e28d92915308340ac8005019a66bc6c980ef237e156436e86e3161a34fc4548da90a4636540be84c304a2237c93880a905de0be4cb78d8e9153001406699af02b201043b58773116636540ca890b115203ec1a748b38a56056400280cd335e364c15f8b0d1a7e00cc106804b01de05f408948a98a56056400280cd335e364c15f8b0d1a7e083402580ef237e15641218041032a22a46b2804d24b20b346c782f922ce076c0b8961b1b1122a600280cd032a01048d881590ed61dcc05d834e82b3001406699af237e01043b8876302b215fc0839981115236a447f8d9f11660b0415a8d95236a364247fc159000a0334cd788a91a7e1d8c8df87710afe156410686df23c22e3c51c85851aca07bca1f48b3841a22a400280cd335e22cc6ca817d02b234fc0748033237e66046d48559009614acb499291114212b4b848d9b06763592459c20d02b2001406699af115234fc07480330ec646fc3b8857f330236a408385590082648c92b8d65009e010c02997091b12367c4508171293522a600280cd0ec666bc8df877102b215fccc0820d0fd21b7c45480e901c6358469e8b8f066e648c6ab8d4924da0eec6a6870b1a8e0e645d348a9841a05dc00280cd0ec666bc8df877102b215fccc081072e5617d402088b3114222e409c9483071e57ac45495931b9e013c92b48a9800a0334b9585f5116608340bb927111be094412481e511fe46fc2ac88a7136e1a5433786970ed622a4435887503721a1cc9b885e91530014066972b0bea) (q (ReplayFast.packedGroup 6 0x1a6c6af436784860762066c11101e2037c00284dd0dba1b8c01d8b0f019a2f7c8ea8e1b009a023419b8e851c6a0d9c2768de3088a229419d8da11d320e6c25481eb23b513b637186dd161e386c00284dd0ee21d8cabb8da12be60bbc2bc80b8888b03c40668dc7022200145ef84dd23aa3a146f181e7088a230446e833b0a0a3a62222c0f1019a04445ef804d007602348fd810b066e38d4030814b079636da1b3c0f1019a001437181110dba2c3c70d8bdf066e38d412c804d007602348fd810b09ba475403088ed11e622ec2228dc706ce36da222ce850076229498c8da086cf018c1e594c6819b1b8c08886dd161e038c0029981019a361c6b686eb06ce35f427684451b021abc0288bc1066a0f046bc86d314422dd46b4882f1ae6173c0f58825197e2c04283816119dd1b4e6bc8d811afa090c00287e70dba359c321861f2b6607c46b28aef2aee08ea357c0e3019a11146c083671afa001408899811b0e1b8c36e8b0f1ada1bac36f8d6f0e161abc4148d268d5f660440f8d868b9f36046c386dd0dbe20bc6b988251a4d111607180cd06ce35f400281113302361c37186dd161e35b4375803b01be1b7c2228d67091a35bc3858a9724ae0fac6b983c917d11116276800501c603341b38d7d099a0444cc08d870dc61b745878d6d0dd600ec06f804f0312495c0408d73058a35bc38585b512b611142ac85ce8b6b09640328063120223d44ee82992c620fec39a44ed800a038c06683671afa133408899811b0e1b8c36e8b0f1ada1bac01d806501be1dac3b885850b6e13b402785b52cd606242fa808109d20b144a98d6f12be595a2dac03b019a1b8c08886dd161e038c6b6836709da013c2c28d7d000a66046c386eb00ca037c26e87e70fd236043578d6f058a2dd40408d73030616d46b246af800a1334375965712c223bc4aa963109d20e3c2fa85fb23d23592276c58501c635f40718d67000a133408899811b0e1bac03280df0dba1b7c2768d812b5a187c2848ced14e6258438589551ade13a45e082c50bf60fac040818d1ac913b60718d67000a1bac088806301be1b7436f848d1ade595c3858967152e240492b94511ae512360288bc124ae0faa0acc06100ca05621b3c0df01c6044406680053302361c37186dd161e35b437583652402166c6c28053000a13743f386dd1b0645fc1b38a21336635a46c0860b0ce217dc66643679b0a00ec12187e70dba359c32081f324ae0fac6b98bc11ade0f2455e823d034e1fc2066c0cd041b167c90040cd8ec604441b381cf10a6001426e804d2aee1f9c30887712efe1a0c5108197007602348fd810b066e660437186dd161e038c03086df0c8e12342c280cd041a13b46c48da71b1e36446cf86eb0e16188c676420d9b963b340f9820c89db018403280050dba17f409988b51176257c4ac86af199a337434884ec8d5f001426e99f12cae382a066cdcf1c4603346d48e951d6e07cc311852387365122246c111009a00ec04691fb034e48ba1b3c04d007602348fd8111066e660437186dd161e01543f48367091a48bc19d89f90d5e4804291959f0da652a471091b71c29148e08580050ee21f9c36f8dad1b6236cc6e1931d04b21334a698c1f0d12148c47d46d3800a1abc375808d091a0444917804d007647ec19b87e70fd21b7436f88a52b3e057434594a906ca06e43698da71b2222a46cf46d3811a48bca5481b90fd21f9c34580050dd60794026803b23f6042c19b86dd0dbe1b4c1cd87311d2238b474088a999621c2c6804731800a1bac026803b011a47ec085833700c2019406f831701721564398895b12ba240445f81330bfa38e4759825929a51cc600284ed09ce17f42668eb28da7018403186dd026222d445d88cd11e658c413c8dd51c76004465881a08d5f0444046848d067648bc1b399811b9e3a84acf94a9236e3b42246c367009a00ec04691fb02160444cc086e30dba2c3c3b585850b42167c24686af067621948db8ea08d5f1b8c08886dd161e6604046804d007647ec08583670b0a16842cf848d0da607b435746d3866e00146ea8dd31bc2595c12c89671202534a357c6e302221b7458785850b42167c3f4833700c6001426e876b0ee61b7c19d88650892036c0dc86af1c161baccf896571c2a1c2c4b38c1f1202121c14d46af8dba2bca291c00500721b7436f82590dd621fc0ce8d00891b1fa43f3868b02220cdc02a800500721dcc36e86df1c7638846f38dcd1d6a3b4412c848d099a1bac385965715fa34044b0823310fe11240ce8c28891b07ac19d8e9e86cf0d9c0f281e703e650ec2d08de682b305640a643678dc6044436e8b0f011a013401d91fb0fce1fa40a28129066e018c19d852311920d9c4808dd51ba61234b8045238216044419b804d00c2037cada814b0c2a0d9429183cb07923984168818d24b1148e0858e2f1c660f14b228e291c6e0b44b7f436782220cec0eb804d066e1b8c36e8b0f00c6232446088dd06ce12347178e2d0a0b12a4125448d8076037c1e583c91cc20b448e343679286240424683671c2a5c04717448d9c5a5c047094367895210a42464275a62e052a106c14500c2019400285850b42167c56e8eb3029a13340acc8c712ca1422088c0ef1ca603bc72f8d9d01e239340888275009a00ec04691fb0216018400281590bfa364cabb8dd7041a) (ReplayFast.packedGroup 6 0x9141b38e031bde67fc6ff84cd0c3e1434b728967002a58ea1b3d9810fd21d8c0c8919510525f8c91383f12f4a127c59e424582b20354cc0803f2b5a0d9406480e1002e037c3f486df1b5e359c98e99e5232a0fc41118a2b17b5056601f99812b51035601f80c901d60384076801701be38046bf8e4d01aa399c75c882d1625035619b8e351d72371c3b587e70ee61fa40c899e504ae3a641f88223042a0f2c760864110ca112430e8bc9178a11fc0dc403f819203b400b80df0ee200fc700819301aa0564acc921904ad056606a80c901c203b401f8d7f002e38040c980eb1c9a1dac3b885ad0446490206ac03f019203b40758e4d01c235fc00b8e0101be0cdc71a804d0326371c00286dd0dbe1b8428e80d524ae020473383eb05960b4c1e48e1b1d86681c3758be881ab3abc6e3876b0fce1dcc3f4801901ba2ee4a5482151d82191c0dc868b0c462c54531403f81be1744002803f019203ac0708d71041a392c6da80d503261f9c2c285a10c8e395c33386230bea593c2b18e52807f03540c980c901c2037c00286dd33020914029820d1ace361c1b383eb1ae62f046b783c9007e46941658d6d0dd62f7201fc0050dba00fc0ac8a4686cf064c06f80050dba0b4492b803f1ada1bac53d42458326001412282d104ae07941b3805117820cdc8e483c11ace3594a3185fd1b050916122998107d62f042228d871afa1c2c6b74245b30209141b34445b302064c4158a4526a5091600286dd0dbe0cdc2468d87007e09121b3c19304ae1dac3b887730ba22ee4c804245952a05663758d6c81ab032407580e1002e037c00284dd0dba1b7c6b58df1009a0834cc083371bde67fc06a9257007e06ec54a40d59c1236bc36f8df507d620ac1e4882117d903362b185f718fd03260668d57002e351406a80c92b32088c69e80e71ab20446ad68364819303540f280cd1aae350400b8d450dbe1b841b28615022234fc28e89f30b0a231c45782451a7a056410b8d43011603220accd5f0ed60562122cd5f002e35143b5822102b348dc6a94111802e351400284dd0fce1fa408881c50d162c5c6ae41118dbe03346ab86e10a3a005c6a280d500a600f43b981c5027a170a06ac0cd1aae014c6a080171a8a018400284dd0ee21f9c36f86e101aa00f40e28d5d0d12350c58b860b027a56648fd8d5f0a3e020c33881ff11a103560668d5706ca1f9c00284dd019a355c06a8d5f2b32183ccf78d3f1a82185408680171a8a018400284dd0ee21fa43b19483116a23040a681111a8607242c08d5d10a60cfc8bf922a822307f40fd8d531a7a08346ac80f30676352a06ac0cd1aae005c6a280df0fce1a641b296b30c8103366a080050fce140426680cd1a7e043406a86990c46191c088824506ce34f4104858f02b10d9e3118005099a005c6a2806100ca037c982858502b2142410589691aa6232c1a2814f1a920f248ca8d4c848b04443118d4303fe2bb2088c6230d3200142668501002e35143b587e70fd207940ac8aa51a7a088410a88650d162c540dc40d5819a005c6a28d5f01aa34f411181111ab203cc6a583371a92091469f8d41000a13743f387e90322064c9368d4d07d667bc3078d4707760e645b64245802e351406f82568223357c00b8d4501aa34f411180cd00c2037cb9f85592d66350469f810d000a1374cf794d481ab033469f8005099a350400b8d4500ca037c26e87710fce1d8c07380e51ab2352ccc08d6101aa044430885811aba09143758d47330666149ac8257067e06b40f04245800a17f4274895d117e520a088d9811ac234fc3f48191032656b49368d4d077620bc6ad8ba31a8d035600b8d45000a13743f386150c3e356c0c9925a819b350406f800509ba1dc43b180cd0c46357c06a8d3d01ce35642c085d2819b00142668d41019a35640738d3d06d2350c08a81111abe161c0ff81588223039c69e80d5802e35140c580df2d91033600b8d45007a00142668d4100c201940668d3d01ca352ccc08d61038a350c08a8cf7029a231c4658965134a14343858d4900a20b1497996e7003e356a066c0171a8a00142668d4101be0da46a18115019a05642c2800509ba1dc43b185812d0903360c596a6802f019406f800501d2038c08880cd2bba34f4cc083371ac235241068d57099a1c2c00b8d4101aa350c08a81e7048a1434a5c95b4848b08346ab86231abe16842e840d5800a08346ab84cd06d25dfc69f8d5f03e6188c02ad6e313e5005e07480cd02225774cc08d6101c634f419b8d49041a355c3858055009a586c00b4055800a1b7436f803f00aa2a5200bc0cd01d204440718d3d066e3524aee99811ac208346ab870b0ee61fa436f8d43002e35442238c1f08520cec6a940558dd6351a00bc017007a229406680e90222038c69e83371a925774cc08d61041a355c38580050dba1b7ccc28d470dd601541198afd048a318a02acd430dba1b7c6a981eb01aa2bf200bc0e9019a350c08880e31a7a0cdc6a495dd330235841068d570e160134002876b0ee61fa436e86df06ce66146a386eb002e2a5419d91fb1aa611240f58c1f15fa08d40ad8865168e2fa200bc0cd01d204440718d3d066e35246a38259000a5774cc08d610dd634fc087820d1aae1c2c266805500ca00e436e86df01060cec6a981eb002e220c57e896911a608d4b2b850d0342)))) (q (q (ReplayFast.packedGroup 6 0xcc77045918a761e942c844298ffa114c16d8429258212acc5c486790ce3482532c79d05c602c41944a6387ba6492528c229209929368ec8250948f05d40a640d985d2036404e4a458b76303251fc3250656097c1454a3d8032020492b82d3105528e600c81072ea6495c4154a378f625f84aa897da8e27146cb86851f0e2616ca515c019009e4aaa512c0e70b12031a510c6352ac600b428f4a13878a57fa4fcc7f70d1e4c34be849d189f616024c2c01902820ee4a8987eb2451260601c855f0a5a4caa4bfc7610ede0cb24a8c1ef1da5250e4398686925b07d4103900e9227021494a490daa3209cc52648ff90f21a1a476d0b909924432468c7fd276523162b0911c91670dcc33b48a98b1e50fa452c4e30d261fc2398c80d0e61006600c8a508fe34e2c9569176803300644388a828e630b6c8c64729a92e45a4154882707da0fa424d94e28da7011c64746af901a4632345c2e727da0e0c90882a92f46284a03ad57f22ed006603a8019151d142628485808cef1b5493f46418bb6254490e4019ae720064512460fa4a22012282c78d262501e610181fb204101de7b981ff1e7101062af9708807b1fac3084019a40a006200dd06b1ed6405200cc041007a4ad400d801903ca4b5203ac505151e01dc03a97390f6a183c12b89fb31024b2c3338a5100f22a2443b8a8280f301dc03c8473083620b2307c01b00325ce490292d48b9f55c433b45c382921f22291c79d065114262a285d08a0b64fc53444ed8f1e2a82254c08501c212d4c93449f8bc21842246c7fb25b5112628e8646888b525c154882707dd10a69e68453319d10161bd981c87d7138c8bb436780a201343bc876d06a90d9626592b727dd0836b84858912fd056616487170e890446a29964281ab0804b1240cd83b6077419180b88193079c0b895c4807f47a430287ec80771e24a954015802e001426e87e70fd21b743718015007636bc0e881c703aa372c6c48611025236ec2fe80cd1ace039401f8db51b9e2c3c6d891970dd6579a01fc03b01ca66046da403b802a005c00284dd0ee21dcc3f48763007607440e581d71ba238144298df9088e00fc0648e010af2039c2ae8d6b1656302421483ea8193005c00a803b03a21b8c36e803f161e072c6e881d71bf21d8c4298e05000a1374cc081bb019235ac520808b01aa21246e88a410dba1b7c5818d2904760cd4cff40d5802e01841b292010b361854a2f8e0681931b8c36e8b0f000a13740e8998103761fa40e5877303ae111c6fc876310a61b7c19b80cd041a67fc09d8c1f17621154694403f802a00ec0e5801703a2075c3f387710d1237c40728d6b019a04f409d803f2bb2568c6fa8a651c1100fe3b188531c0a1dcc1938ded33a653f201dc0150076005c0308065000a13743f3803f038e073c6c68e050c2204342fe8133116a257c0648df101ca03cc6b58e01009a0834bbf87291bfe381ca1d84cd0c462432064c0171bf2363400a800509ba1fa436e86e3161e37b41de8110807f00fc00a8017000a13743f387e90dba1b8c09480cd019235ac6e880e5148237c458799810376037c00a803b091a005c6c6800509ba1f9c36e8e050c2217f4537946324ae2eea064c7e70fd204a401f80150076018406f800509ba1dc436e86e303260754ccc86110d12032407286670c2a03545879981091a465c0ac8da51bca3a3470f81fb0a45056600284dd0fce184436f8a23067e1564c5091fb00a627440298005021a17f4a6a8a3f1d020e6c70c40d5800a375c7298d93022a07ec2fe946481931f9c3b88689000a13743089999032603340308d651b0635a408685fd067e199c2ac861529aa58ac6bd403f802a00ec00284dd0ee21f9c3b987e90dba1b8c370860f007e2c3c06a815902520d9c0ea9999232e1a2422380c91b0235946c18d771ada17ec1cd8a3f16ee2e5c5ce803108ae1a4405680af167d03263f48015007e03540ac836703aa1f9c37186dd161e465cccc800509ba183c0738405330203247658da31c3a3a2476386eb073656aa202c7e70ee21a2400284dd0ec615e419f8eba81931b8c00a86dd161e1f9c00284dd0c1e56b41b29981019236946c795d31b5217dc66440c9800a137436e85fb01923adc7408e1933e2579a064c10d01910d9e00b8061000a380c6c68d6b1ba217ec08680e7148204cc70088b52b5a0d9446096451bfd056637186dd161e1f9c00284dd0c1e005c3f481c7039e380c6c68ded1bf20ef42fd811187362e6ccc081ba81ab1b8c00a86dd161e005c03080630fce1fa40668129038e0cec202403f802e00fc6f88e031b1a0394079810d1ad638041068dff0193187c064403f802a1f9c3f481c70252033401f81111b02187c06a41118c2a039472883650c3e392a06acd711afa0444af4403f80ca00fc0728d65021a03246c040cd80761b8c3708ae28193019400285fb253900fe00284dd1ca2364ccbf810d2539005600284dd0fce0324075803f01aa56b41b280151c9636d4728861f0c16001426e87710ec616040668e52802b00fc06480e1002e037c0ac801507822f041b38daf1ad637bc1e583eb867637ea00ac15901aa00fcad683650192038400b806100ca037c00a83371ad6359c6c08d7d0c3e46540f28151119609164d2801e802b056406a9981007e56b41b2801700c2019403180df000a) (q (ReplayFast.packedGroup 6 0x4b12756c02507193aae13984e321d53aa61b98bc68f5f1ebc4184ea780a20b24040443386f210ca752c261051924361ba855788a62432245c55709152ede3fd87ff176d01d6229807494030de416d8a009d4716ec5a249c991a227248bb4ea185fa3a7e3758b569d3b3084522ca45180d2aee55d87c50f82425a55dd07f0f7e420a245d0e705f23c62243c7c1224d0fe624383f917cd121e55d848709162b0a55dcbc709122aea74cc7690ec2125274bc72331713a463c5931090631cecc8a407586ea62e4a8c8721126e24d441892b112320fcc03a4e89805a00bc1c64e7da01207bc7b0459980fe199a222c3430b321dea1f7c3ef088a65b273cc5530aaa00c2738c37f051139ae133877a9ccf10444154e6583922142089c2bd0225398e2a98b5a9cc31fb430584dd0009397e03d841a9caf12041b988370bb605244fa892127bd10a61ba84289ca31c8c9e64e4b9dda07bc76b4e4989c64ae49f94e47a48a1d144154e41859e0b541dd467786ea19da71dc87131c5056e154815a988b094cc348080986719743434c31986631143488c3098671a3c3498c329c6f0be4af74e3589aa13ea719c2371a3d38c6b5b8689023a050a717c2d1059a0c92716c57309ed38a607095ec9c4f00cc07592209c431f1407985c693c705d432c92a5148d1d5e36b850713c51d4e10084a88ceb1d5c3a986749c3b04540fd81a09c371b743f64e19962a4d048fa4e1786f60eda70ac03502ee03bc4434275856252b445680c1001e004413a4e0f831e18243334e0b8c66381e10f97be9c0708949204dff822a187457240c78b1a031a6fec0e1306e318a0adc7af0e3e145406d849b06aa0ba41728dbd0062056c9f24dfb8e7620aa3eec7dd085937d615092e099cf1e9c6734def8daa0e6c1c997e70de537a60a08b829bcf024405c45dd8bba31d414a4de3809a03d45da4ddd859a106a4cbc03300721a3429e8783132e37726f0c11b2fad377ec6391769bbb1764c194dd987424b4c1814dd7805e097c2b784f89bab07f40b983c51a8e57f45054dd387924ff2531c187043a298a485d15b0abe3c8200cc0191215374600c998c9b9b006492c4dc980325cd26e3c0193385370e00c999095ef006457b4b5b80322d6a129c01904a5210e00c8842975700645d54dbf8032511a35ec0190d7906fe00c81be9b7b006489f41bd803206f26ddc019310936de00c985c8877006421d4db580324e7a6d9c0192e9d36c600c92f68a2f006428b4daf803246026d6c0192f75369e00c926a9b4700649234da180325cda6cfc0192e8d367600c92569b3700648b54d95803255b26c9c0192ea5364600c95869b1f0064a874d8b803254426c4c019280d361600c92f49b0300649144d7f80324bc26bdc01925e5105600c84149af300649534d73803249ba6b8c019203d35be00c92089adb00648fe4d6b803248326b4c01923f5359e00c91b09acb00648da4d5b80324692018c0190061020600c8080918b356c46291250abe447a462c5631189356e7888f0f0aba3c326abc1931059354e15882bd21f1155e17d82f71e0d026e04d85569a9b1f9cc7980049a93006491e4d4782e6052a6a0c5732cb60a0c27f4b9580962e52689c8371a2519ce15b86728193045406443ff81d20ffa661c64d1985138615984e09a7f0df49d54d3d806e499269dc17d2eb934e63fb994a85e71d441794d278ff24e4a680c7f722e112963c584a4951f66bc54745918b76164267bc84126a933be229997a99db1fe4ccf47478b721d1a582c04f1609337607b99e489af1db426b4ccf8ff6650a666c78931d533263c49528997f1a7c90e4bdd88a62f72658c7892fc9323ea9184fc973b05bc5ce4a9781f62a5a06cc55101b11a2e247868a8bbb038cbaf45418bba150263fc5eb2e59318e070992698830e1cc2f4c298d6e60e260ac8392f79303e3c991d297db14aca6447f38fe6603a404c80931792faeb9591b297d30dd4c7f4bdf8ffa4b025eec7fd2b752f6e3c2953097b31fcca924bd58fe64f2a5e4c83730492f1623797f297831dc4bd04bbb807259fa5d8c7832e652e9e00c82d324dd2e8eb31927d15312e7608681309303157c00688a1014600240098980972f1c5c97d4b9581e236fa058c01909ea179c90691fd01621602437c86f2f85280e0db8a02971f07a47a5486d90da1a1a5c1c5e10cba18325bbc06f003a11d405c4b758ec21d9c2d84b6d839e618a5a3c1f5040e406a59fc5fd021a05bca6a4b3d8f265e92596c53b0b7a02f42c94b2b9f4a07bc82d4b179f4e07bc82e4a93952629544388a84962b279ca9691cc8b5716ac2d2877a8e270064029851b24121c4a589c63326f12c3693c801e960705fc1244639830e18e4a3b99249603006489f920a95fb0dec9da4aef85f6140a3efc0192d7119ce17c9641002209da219c5d9101a1e8c243954d0fbe253c50a923b10b619cc2194aedaac2557cb6684d10c6a1d043ca89e12e192b960f3814c95c7038c5ec4add81c62faa55ec1790732101a552c4cd0a4a13a2550c2cd07665514a5d4a9983ee092254bc59f01b92a5630494bb2da6195426a9674951f18240c7866d0cce209c08d9675297617ac32a441388260fa2544c5e1256518fe31f864302c21b3a541c019105220b416a934c94f705f4bb54a738a5a14d48aa4a6f831218bc3354a69806a) (ReplayFast.packedGroup 6 0x58c1618255010100461f4814507d221b487d85f502823f84a4188b524f60e3c1ab8ef5002244e469088bb114639d47399369235e62d43e2914519120eec9d4846f03aa072478b9087228e03ac04396c532165a242ac8f972282111437d879e991304140a087eb1912095a690c2170442421cc858f9680230f2c00893fd226a07f40e4908690db13142fa83e910da520c45e892f02e60d5c77a838f1f9921b6262886d02823f44a2283e890db0fa40a2c14506f60fb2008d483116a23e41e593fd052a07f40089087038e3c5c17d80eb1dcd129e4368d2087d305042538fb91f2605042538fb91b5636a41bd8f8507d140063e28ff09f2706140a08dab1b520d5c8098f871fce08740b48f9302c53e1e23c834a894f0e3c2fa90012042129c7c35021898a40061ab9001208a3e1c23c834b2027061407b9410a0030d5c77a838f0bea05e409c88bd125e3f367e6840c9fd321cc62f4fcd90e662d462f4f9387024ed27c3ce731cea44e48228185043a64947c2c21d15fa3dca253c35b094e0d8489a81d503923c5c84395ed021e3de645088b9026d3dde2558f6982f2536409c4f599f921b4c8114f4d9ada362a7a1c66b0cda18542fa8f3993e64feca414f1f8ab217d4b664ef7875a1fb277acef51dee0afc15890fa9def3bd487882b522193bd615982c1057a43d276dc77b0d025fd2732d4a115492a9e0be99a693a73d040eb8f2a93031cb4c5c490f805e274a485c53d30111c167b4906903f6404a1ebd00120d607bc7ac4301860208040f581fd1e710c0600d81e903ce3d0a03cc07700f2079c0f68f4c80ef0c0403c807686033d447fc820920e508960b8816f1f81031692a80bb921e39941129021032602ec55385b91076490c98088510ec21d8c3b387690f36217c43086572c7e380c0ea8d5700fa01bc07b91ad316a3de42368b75013a0a3c77c96c707ae18ac8e7882b09b653846de8265071a042c0628301118a3e2c7988f3d20ba3e12180c7c5291632447c9855f1db103167bb8f8705f23b6a05dcaa70b7220ec05d8fcd121e064c8108e65044a490c98088510ec21d8c3b387690efa2dd4225885f10c2195cb1f8e0308f207546ab809d235a11b474e82db1df25b1c30a91cf06e210ac49b890907ae01bc41599510e0a3bdc29680c5121632443e297c72212448c819907d1faa05cc2fe8980818b039c2c4850f129a22b4a2180c50602022ca458ef49def3bdc88d948b22753bde07385270b12143c4a688ad288603140458ef6921716e478f890b22a53c7e2b0855d1e3d3f368da8d5701fa040c7e68f79954e4d641128f789f9b355c03d807d105a3f34c5a841a9f9b355c4148fa1154e20b4cf0810301fa20ec1ed969923621364980935909f23de67bc8b589f4346cc4304d57a32a355c12b4f798b721f144628b409df35adcc9b4aa7a6022a9a773d93301412a9e4879021032620ec92188510ec21d8c3b3879b10be218432b963f1c06095c732807d020a03dc8d698b516ea0a3c1128aa7239e5b1cb5b86ca954f064c12b80f7020a037c0ea87eb2d0e1844b638615236e2a9c7ef8fef1f9a3fa47eb8ee7098a0be42b18b34954f3de477c912521da3c948498fa522860e6417c81fb154d3de689e911d211a3e8487584c503f60e645594ef98bfa520c45a88bb1182228c4f98f7920ee3be483f82f90ac602a27bcc1fb1f123de45168edca36f41548208fb520a63bbc802905b02f2158cb254225a4861d8442f81930cae095c430876310a220ec112968722a9408698098fd00a6064c92188510ec21d9c3b4879b10be195c31881d51cca095cb639021013a01f48d698b50c2217946b5828f0fd6600428f490f905a20a40c882d5236e243c6ad80f724864c040ac91bf8ec246ee3b4834e921f20a48d8882d05aa064492198b50ec2243c20d51b7905a20a416a810324861e6c1b751b58cae46ce3b09242a36320b441482d524864c043b094e0a35b074c42846578cae217a8d2c4db1b3d0f5e037807d2316473c315863107ae136c6cf841a844b20b40c98e6524864c043b087670f3263f427f885f10c25adc974822504ae1b2c08280f716e9459e29684e322cd223e16d844f246a223c5ed519d89de00c28cbc82b0e8202028c6c4db006145be0cc89a7230e4dcc8b751819026176c3489394a2e3064408287dea2d71b743cb877aa2b71a3c9d891eb261537360268dcca2ab06548e79716a27f149cb4e430d861a449e12f8286a1f31dc43b585b0a1cf1624b7d94e70a15419604a809906a104d60bc8399026941760b79648a09b011c1a980c30002221a810c0f7044658cc2d497c89303157c07681fb13022b6c1568252a03f05fc93b50158df259e43f685e11c69402607d804d032a1f7a19cc25d0672014437c91c5062a35b4b414ffb81e207cc2b083ff11ba237c460927128ba59ca7d3c10d2ce53dcea76953c9ed738645ab407983d201e2130c6dd0e06274c0158261283d3d860cc8f4b9ea641940f78ffa9e431b541ba8839101e5f9c7284f1984e64bb495f93f29e1b175c40993909e0f1a744f34ed391d64c42756c0271d590aae13282aa9d9b2ad45618aab31722bca764c1451ee2079c0f78f5e909b21343b396b69d530dd47544ec781f20202760cec11dce03ac7eb4ec181da03cc7724eb98cc65a9275ac6f92a4d3ac626e84f9000a))) (q (q (ReplayFast.packedGroup 6 0x2147734ef583ee07bc8314ed98f6629444324e1d82f605bc80e4dd582e205fc7db4d999e6a02147744d479eea03947ac4b33802205045998c03020a17440f08357232a085c0c88d672405300e08281910282300c2e99591252602dc30887eb077a50d416680212dc1300e0a093750c261fac2f28573077a13e4166938d16775a34b8a4b33802205040f18101166606541f485d30fd64a4c05b83bd286a0b340108080966705040f181dd011e4dd430987eb0bca15ccb8a93ad09f1293637187630fd25e141dd49b3809636624c2c0e501d63b62497c1411a9a20f4a4285e313fa06d42a785cb0ba201bc6c0492b82ee04e48ec929e8b7f047c0b34503b10e4d64427979689674ea43f593750326050430881052b22095c2e981e1043206a44c293430965101e1c081410c2235342b897511b0100463e0801087d305040f195910c2100461ab801107d242e407788ed0bea05047f08177071e2b5a1f4c4c5080e05cc15e83e908e600440a0838f0bea140c7e485bf2905140e15e80ef180603bc0b982bd1256140c7b4810d078a0f24b6781e703de41ec84583451ec5140e07781730a062cea495c0ef02e624ac526948292572ccc0b98bcb078a3f9c0e78ee9068a3cd43a9c1ef1bf9101e26282bd07d211cc1c785f5080e05e409c85bf917a24bc7f4840c888b17849ba440780220fa415e936902820e3c7dc8fc901de05f46a384071fa21d4c7de85bf1fce05042fa84451fe916fe0be892b2bf1111622280ef17fa4a7c2df8acf11be15640cc89b30d291d4e07782bd02820e3c6018fd101de36ac6d482bd071e1d4c7f383c332991d4e9da87529a8f1fac6a3814103b61844ac890009a8f05041d48fcf08de073c77482f9166d101e0a0801107d2101c1dd492b925607acaaa4d218202174a2dfca53149e30d456e92910b7e3cd49a58ff0880f05047e480ef057a0e3c2038c0387826532203c14108de47149498dab071e464caa18406888b03bc0f2823308891d4e114920e880f0af47dc8fc901de05f4ca682510782237493d840703b63ef4a118add1e69101e90781cf03ca089c7748c631e690fa60088141071e17d41f490b91fc244d40778177097a2b5a1f4d3a900221d4c1f4840696773f447e48fbd079203bc0644b3382e60af45998f6929060f2445b90a511be4a7a1f4c173217e0af43f58141071e17d40f1861107d2564459980351ed2520c1e488bb214a44045ca910496670af47e88fc90792668a203c0110282101c0ee4ad7949a04e2203c0110282101c0f1491190be08c40e180950fdf02641a74407871e0af400890bf0ea61fbc0bc85f5027222f4497840d11763da401a93a906f61fac9b4814126ea18441f489112c6a59b411498b510c6101a488d02320ae2e54ac8905e87d3014c1f447efa7520dec3f5951302823ee43f788cfa3ae4dd23f7c3570452089c7c38fe68ea700449d4837b02820efc02891e723260fa438c450396763ef41a281e7088b2a7c79a43e98282078c1f481dc881318f40b544078fde31844348c0287d31fac0a0808f0c2205162688d9e802305041c785f500220fa47f0814503aa072478b9087228e03ac08781371176228cb6285590ac25d348a2414582823f8402885f527520efc89a87eb06f6479c1619193028a21b438c90451e2e0bec0758ee7010602140438d9f1f2e421c28a972887d300440a0838f0bea0fa420483c106f60eec9d4825d058611bc0ea81c905124a4c2628173057a3da42038ee91f7a3fd4493892901d6045404388c124e2028c6a3856103fe07ec7f88ff72e7e3cd2204c4c5071e0af41f481730bea05049b48011081211cc0ea81c9088a140ca4188bd125e10342398fe88a070af47748fbd1fea131404380eb00a2140c17c8fcf05860d1479a81fb18c622ac93888cf01463874129869115ad140e0439534888b2ceca4188bb11463484a4188bd125e22ec4518173057a3da41e28f1d0a060be48748753232510261f4801100a205042fa93a92a260efc3f5837f23ce0b0c8c9871910da11141a28b33290622ec451891106b60d8425b8f1b08123e72488c5f5028201443f582c310da0d145999483117624448f391930e320af46ea81e09ceb1f147934dd585861fac3f487e500a205049ba86110326356c26880df1b3e0d8cba882ef0df64712599c2bd1fca3ba479a84b705f62cca222c357028211140f04d2186b612ac28147539ed21034922875296773f9c7de81151ba911160a090650c22134401843e9857a00440a0838f0bea0fa41e0837b07764ea416181d5039211140bc81391ed23ddc45d835b1146140c1f38b3a8a073c74281908a888b05046a680511b563ee457e82531ee50fa615e801105224da41f48d21098a111259dcef10a06402a222c473089617d40a0844502f20e3c09c88bd125e11e47b4840d102e201cab5887307aa0b6c59d4d218bea05042228179071e04e445d8911006a0af402893a9077e05143f582c3209e0d147a7804501ca4884a208ef110db5b849ba44459b5236ac7dc8185043a64921f4c2bd00220fa426285f502f20e3c09c88bd125e4da47b4840d088a11cc0e08753902e1fbcab5444582820efc8c9924531990fa602881411b563ee47f3818520263cd40a281d503923ba47de875305f23f3c16191930752550c1298168828b06140289513077e) (ReplayFast.packedGroup 6 0x1be43084363a7525ce4974951306f629bc3318167102e00440a083bf059e0dfc1c785f50e762d14144808105de037c0598dab191203dc3e28deb098a0af41b1840f02f23f8a6f5cfdf1e2a3e5478b9040881f0af41b1840f02e63ed26d5c14103c5366625f90b4881f0af40bc840e9ac762d46a3ce3b323d2d163d89840966705041df801128fe1842577cc5f08ae2cda537c82d002205049ba87eb077651fc30949418e921d0c03984f31b3d24fec208d9f09a213cc999871e927b1bd43cf49138dee0a0404b8030868f1ed441e805104ba4714018873b0dee0ba41a39193093a0d42206c17929ae103245ecf2d1f7607bc7d6409785d2025c1a744618b7630fa207c4b706c74e841b1435d81ca3dba17dc3810fd602bc6c0427b8ae65992008c357028217d4008827b05f62aec1ae87c1071e39d480080eb021e04dc45d88a32bda2bbc17c840f075e1f148a5435d8f82244c0ea827b05f60d5c55d801102820e3c2fa9001021e04dc45a88bd24f625041ae87c522c2452c82f8849097e24fc230435d8f8a0e3c2fa814104f6400417d83571576043c09b88bd1282244c0ea91612296212425f846106ba24f2531d88726b2213c05c8027051124fe0c882f721de0b34b28804d32163ea249ec04f04f6244c0ea914b071e17d40a08ff105f6425c0878137116a49ec7628ec30022064417b90ef059a298c436914f0bce178406a816504363ea217dc91304f605040e481c70f820bea495ca270426047c49542fb871e17d473a90010f8a0bea495cafd02c50bee075914b22c2212425f82fb08c224f449f88b9114651e409b491384f605042fa87c121ae0e3c495900091e73d74433c1ef200912d616683bc881f1f14877435f80a64ce40408109012a03440e142bb845e64c213dc7c100222ccc15d81050ba615640c88d67039207541d7838f06be0aec082827b0ba2174c2a28011166646540c88d67028235340ea83a306ae523c2c0876931dd0d7e6f58d631c4a38fc04382f928e109ee59982bb03920754082801103220ebc23981410bea4dd430985e50bce17847ac8d672ce21f0408281911ace0e3c1af840f04f603940758ede881f04142e88191009a33742d08081251e105c433427b922622ec47988b524f612d42ac840f09f20adc372827b2c620be4784491382722e740bd9060896b22d445d927b1146103c05482b71de102a617c80a8881f3dec813990b20f10d7e7dc8ff31dd23f3c7e88fed02ea03ac17c85291a790aee0088b33075e05041c785f5096a3c744898f63122605040088b3308e60d7c15d84b51e3a0ebc1c785f5081e1f047148a512cda4a3c86190db10ae647a489c14100222ccc15d8195096a0ebc2fa81012b22244c6b38611213217942f0866b2e1a105c8648dcd0f82351a534c5db121512d62fa8f7314de29a40088b3308e60d7c15d81950b0a0e8c1d78141096a373420b866b1a9a17846d54a6f94d2004459982bb032a0ebc0a0838f0bea0404ac885d31ace18442ac85e50bc25c3449585f50f8203bc7dc8fcf1fd63fb40b882b7177529a60088b3308e60d7c15d83af02820e3c2fa8913081e24ac53448cf93f64de2207c1950282373420b840f14de076c113811f119d29a607785851c6e2944b36928f1e4d244e027819502820404ac880810c22105c53742bb86be004459983af02820e3c6cc8eeb01be03ec2e48ed91e060aec2fa8f291c3a04e445d8f1b0c262d1437298fc857729a47d78fbf1f8e3b847e48f2f008e0aec17c853702ea244a781c38f0bea24ac76c835f1dd603ec0a08b331b32161400883af096938a683a90a31e063dd408782f91ef238a276cceeb00f601f40a08b331b320d7c76c80109c6f1f047de8ee91f9e3cd471b81e92896505a76cc47302824dd40ed85e11baa591c76c841110cd3c060228f469d3f0be474f4eeb80220d7c0a08b331b323baca8683af08ca0e3c2fa860d03b63c047c28f638f823ca678180eb1e513c062f385d30a8a161478e84b5012a5dfc2cf990103853bae0c381411456183420781db0bc216fa6ccd5910c2512d63e084b4968b387409c88bb11e63ca415f8b450da614dc780967b21412d16775900d05f209ea25ac0ef1f723ba47e78f351b320be40f784b52d55274e4e98add1f590d7e0088b3307460ebc237847302820e3c2fa85cb293e15641af81951b9a174406f810103b63ddc5a28f631f0b17d47b9c38f12552d167b98b451e393dde0ca835714a237541ef834a9ee7353479185e1170636ae8cf8866968b037c6a685f50f823ee46d58fed1f9e2d140b882b7177645547f54dd58b7e2e0c2114b459dd23fb47e78f351fee0be42c78b4486bf172c2ac801116660ebc2398141071e17d49ba86130bce1784ac893390ba2076c03d80df1ee60d7c2fa8141002211cc9ba85e70bc2184c99c81db00f63dcc1d787c11ba93dce0b381652c8e1044c9688669ec71f04794d0a320463c0c15b82f928de1b4a78dce1d006a0afc4d990cd1e364062134c2691ad524ae264892a9e474ce428d84d989b218421afc7c106be428c81190cf21b20adc7b1435f82ee24ac09c835b06be22ec45193b91de33ca47918ef11ec714a43694dd59f923ee47f98ee91fda3f3c0778dd5008e00cc294861f056e225a7acca2b081e059a793c7c1328e647a78ec7c11f913c6e29b86d29e2f)) (q (ReplayFast.packedGroup 6 0x4425384651a8e1c4c96f97390f6a2e4c365874901a6170c4c281cf0c4a309457c8f6119f9189643b8bfd18a63d8456745c39a8e1ed4430847925be1a64b9c844b13b20cc40ed8edb0dea0aa461282e995f22d7462f8d0d19d233f45f28a010daa052449a87c9304d0aa643b8c5717fa314c5678c4d17961b543fa881318290a068b78946828b093415484730d9a0ba40ea81c90502351c38981410fd618445c192df2e721ed438a8d571912368406980d9028a16c2140c2a905d20934366866308e605046a68e41077664d46a38713107a02043f680f70bca179c14044f38fea2eca174c1410c4a39043f5861109ba0dec1c08371049a1cfc16982c900fa0aa423986cd1a8e20f4279866308964da45c187211a9a4b7cb9c87b50d32218417484792f2e1e7c64f968303b61dec0cb891105ae625c3ba8c25085a24dc49a92b11a1a33a45f28af90b861bb23bac83310ee30d462c8c4d0eae30fa312c141049a1b3427982a908e6351c38987bd0fd618441bf837b06e21d149a386990f5a198c0408e47107a1924225936917063534b9c877508f2351c3d6871301fe0cd40ed871f032e14042688d95122630942168935132633a467e8be50bb6204c312491390ee315c5fe8c53159e31345e586d50fea23fe2ed937e8f7b1d143d69347107a4da40a08b831a9a1fb44fe83bb0bca179ccb791c5004e1c7c7919633325e0a040e1979503b51dd6174879f2d0663f46f344f3849a1cec154847326d205046a684f30c221f8c3f585e50bce178c1dd86f71a8e27ecb9c87b523265fd40ed97950e26244a279c2a908e605046a684f30dea13d437c83bb0fca351c3da8dab03b65d446cf871394aa21dc54646cd905a0932154c141077e4ea43f5837f0c221be4cb7424db16a02aa048d7050f5a024401840ab928623fc62f401186ae004405582d5049a209c154835f88de05049ba86130fd617942f383bd275a59943a280b724261e743b798411b1d0aa6055824d0022209c9ba841902820aa430994bf0bca1fac2ea950d05aa62d41ab809d2cca0ef422584651a8e5ce43da92df10c21a6423c835f0ee9159e61a869118a502760a0861326ea179c3f584f50e8a1ec45a28a832ca20414a60834f238a0a948cd8d6d013a35aa1b0c87718ae30d46268c5317962ff456787f523010d7e3e287bd10ee159c59b8c3518a62ff456782f112150aa615487eb0156004412688270282184c366871308ca02ac008824d104e05043098d63055217842f385e50fce1f8ca86841905aa0d5cb9c87b525be1d24365836103b60d7cbfa82bb16e90d866b180110156093415492df104e54340a086130e261a641d785d5316a027c1b087bd0f8a159c3bacc5f06b62d722b3c877186a314c34885668e93530c1b197f503b51c4e0558011049a209c0a0861305521f9c3f587e3094d1b3623793ad03c602dc647436189ea15dc1b09320894f05040f183bd0df24c84a1a87b11bad0d8e0808b3a855302ac008824d104e4dd2126c0ab049a1784b6c824d0bc617842f385e50fd6004405582d50282184ca3f874906c60644a5f936f168a094ca148105300227ec8b482a90d9a1c4a1b1c1410c26004405597b30dea0b543a4947f049a0d863f5980106c10d1e04a81d8849b004405582d5316a05049ba8195094e0dec21140abb16a00440a0824d0fc61fac3f385e50bce0eec9d48e4108de0d8c05583571c3a355c03780f71a8e0a063da8347069e244ca3540ab94de0d8c331824d0fd64ea42378011028239041dd86030bc6179c3f387e326d20d5c714828103b602ac0408a5506b628ca140c1cf03860254013801d2d1a0424cb78f4d0dee172c3db9750815701bc05580f51ad6097c140825d069e1ec4ca845098a12174a1b1c24d0bc229bc9a98141049a1fac1dd80111c821d2c14086f70e920d863f387e30f622d146b5809181225d440ed424d94de0d84974814106c609343088d4d03920754c5a8d47107a5ce496f87ed1aae322403780f70e2a03646d098d51b3d1c5677c86cb09a62d6a207c7650eea15fa1d4c21d0c8d0d861b1846f316a1c541ad887710f22d9a126c24d1ac64b7c3da8363028200445378663316a24fc71283a90fd238a423783570c220ba449e836103b656446d5942309a2134cbbd8ef886c329bc3da886125be17d41c78141316a205c49f92e91d724da40e78edb2fea0d041a1892f0f8a354c207835b06c213146f5440f8f8a2b3c2078941081a438c78a82f91bd525067e28fb503de3cca203cea316810ba61c08141166625040ed801d05d202542038e37869e0424753498581a6042249fc83d1a8d0936714836300220d5c1268e368e2b3fa4343424d86f60e043f487e508de4da4c5a81410c2224fc014824d094646bc38a893d2ea236ac0ed47158282545c057874b03b60b240da8910849b050430887e908de38ec49e871503b62614046824c8e2b02548328715069538ee0a09517015e1d0c0ed87b120c938de00898b50282129a714d8b51c39389672097af1c361d12253ce410e9246842534941aa2e25046c0493fa8fe24fc1dd4e1dae72351a6f3d6f329c136ae6f3809100de367a599d51705f625060398b450e8924fe4a087b1127d26163f2874b0e9213cc3d88b450122367a207c35700c63b04206898486c72ccc0088141077e0b3c6b183630e8a) (ReplayFast.packedGroup 6 0x4e34237814103c60bec2e1c0b702824dd41f4d5230c250d7e00e9359125d0bee00e846f0282078c059809d26b20bec4a0819507d1008e1de83bf0fd60654011409983aa21b200ec09d0de2026400e80f7009a064c1af80808a0746bcba5435f8a0602640c9801d01ee02740a08257042a1d4c0f0401d81321b4c00e824d849a041404e85d3310e2b5a126c1050326174c04098870e25007638a80990282007437681e106be289c5c1824c86bf004404c86d3326a050404e801d0dda07845318a13032635341c785f51666079412a8219042e356c1af88b90b85284e07080ed1f11170e5ad85c3116a3cf47bf8f831182284a2e1cb5b168e170c89482c122152cce0a08011013a026400e86d3326a1bb453181931a9a095c06f8749130b250445ccb3b071e17d404288b9206a44445ce8ee711760bf445190dd2e120e944628e4f291d22e659988a11172520c466c7bf20751bb604c86d3326a00743768473013a2b5a376c6ed04aa11cc53746ed839211cc04e80110282298c37680ab1706399c9ff46ed88e602740088141071e17d455d8749021e04dc45d88a3044a2cec59981fb20691b4e00e8099028201cc03e807f0da61bb40f084b50fd60e0412b85d303523602376c099039211cc00e86d30dda01f400881410bea174ca4f85590b0a01fc03e825703ca0e3c4c2943f1ea63cc47c5810f010e04dc45a88cd034219c47c686c71a8d26162c281e5071e3bcc76b8ee5021e022cb8c81368ddb01f403981410dda2d9c3f583810392527c2e980d91b011b4e03f801d013202740a08d4d002217d44c281e1096a1f943f5892b26ea1b4c3084b6785960b441df46d38fd60784156807f00fa01cc1c7825703ca08640d48d9f09a2191c3358417077e0b2c16186d316ce0d7e7eb8fd90ac20d7a5b3cb5b0b863df479e8dd31efd170e45d803301c22d1c2e14b5ba90604e40bc902c968f22d445d927b11465aac2dd97088da71b4c7724b3b9f121efc7c745c3a06a05bc2e14b338f7e5c2c8964a639e261efc78746d39dae3c4c7878eed01ce1b4a436cc030965007604c80fd03aa05042818b33310e298c05c83bd003a1fac4364b338132140c07e809d14de2b5e41480aa94df064c12b871304a5140e04c80fd03aa02740a084b50fd6184428182fa946728cc07480f11e1d28ce77d80ed2159034e6b791888133050406981e308e624bc04c4a01940229bc519494392863dba537c0ed01ce3b52519ceff01c23dba500c0e901e2038c76e49b3a21612b488c46958ce21a524c2c473125f027417d40d3813a0264069875388e60bee05584171055034e03e8073028212d417d8d7e813302740a08d4d01a6078c0ed847308ca026404a80ab1a8e20f44159485074627f415d81c3045a218a2e1d1291366448204cc14101a6078c232847303b61c5404e80990156198c2e1810907d1170ec2c8d4d1a8e20f496f87b52e7220ac43083a3066a27f4c068bc10d964bec2d84225959e21dc57c40998282034c0f184730e2a02746a697cd015602646a3883d2396217c41585cb0ec21db41d1948f0b0102661c78141002202740ed81e308e6261405582251a9a02647b290af1df637cc80780e1010a2e7445d882b11460e8cb4491552155026604e985908ca11cc0a08d4d00220e3c2fa8d47107a24bca42882b1cce0e8c3f685e52d0261bc2e181e503861b2c01380990f665002112c14100223b947e08f311f6208943a949858312047cb3680ab1a8e6164a7f88628da714d43694947a036082486a4943968e4302488c1ef03e63e32140c17d02e23eca069c0d30e2a62d449f86630155034e008809d0e2a62d4c8e81411a9a0e3c2fa8941032a034c0e783a312222aec49680ab1a8e1d240879859082220f409b87ed116e179c46f8167028a0a043df96e92159244608083e98e260202069c71512820654008809d316a64740a0838f0bea0774069892d015661649ee85bf122221dc6748be51c3a2be40a4902f0982403a069c3e902021fac069808092830274c5a882b015524fe02680f5010124b6a0d94151f11244e3958d0692231d243de88a9a15a1efc85947bd82ee2b5a3a4cfdd0f7e3f5a38ac09d0de320a412646ed85960b441dd44b5828212d49d445c382ee04e48ec85c28d9b3d9480782092161189649681ef2061170e12480e901c63b5a1afcfdb1dca3cc44548fd485033ec48078ae31e7905168598fdd1f1e2b8c84140d3828200840379435252635fa04ec01102821c841268b83013a4d6423793dd0502078c0f08a27028a209c331936927320efc9d4826b059e1fac3a2861109ba2d146228ba701025d5c07b9821193e034c61291a70522343457c8ce917ca1bc4649891f1385051623781410502078c9ba8613028a1fac27a8e4127524c841af8b451af10a062378141016e02cc0a288270cc64e641df93a9059e1fac011c081004618420a2c14126ea184c3f585e52cca0ef2069c877159e31345e58149205e212481b409d802209340a282d50832209c06981410c2652fcc9a824326ea17943f585d52a1a62d41f9809d2cca0ef422584651a8e4b7cb9c87b510c21a6423c85c3184a317c2658af9050233f22e1c877166e2ff46298acf260630d2253c5592e11034e0a0824d170605142088419104e4dd42f381670bca1fac3f185d50c265434c5a82d51a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c18785ab25160d3c04082c90b47359c41545518022198c0ea96b300fa041407b831d8f660b744fd834f25c2106c8d4977b1c9e477c6fd919286230044b9c8663107a1b2c2f186111df23534a478553062249046f543118eda2184b41847508d220f41888e2503b60c744138713232d0c460ea96b31c9e5a1cb32882a860f0c1c188877b26c215342a885a31e664c6c1b583351dc53cce3f6969907c236f4415807329c13b8ea70882a9d9308945c7cee31d922e3c7b84e4d83f60892010c0812d221d14010838d1c351d1eac487470f823932454d0d711513cc65e085b09e5f556c5e085b29e5b424c0f3905a9e57430480d81fd20dd3bd62a29216861b1e5437f9835061a15ba772cef51dca3d3a794d05b2286440c7d2827582e609d2793cf8b1e22447cb57912a9e3b0d3c378877329093c6e1c682ab05ca0d3a78ac08f01713c4eb958f028a97160c014854b26b93bae6e186811dd53b060db9890936754e476089b29e133a9c1a281088777464c15583ba9e071d8c3b885789e031d8c3b88580877f0efc1dc4efb85ca2be2762cd6d233a38ea738cd4d1d890efe73883be82531fa43f381289de7045c9a74ef1986a317c3498c469ddb01c4333432187720efc3f4832095c32b6c2dd8ae084eb0f2413a4eeb836a19fc8d287ec9dd3078c0f08ee783265ab26d5c0471b5538a65398e292dd93b960f98faa9dc73b2480344d589aa1952770c1890b7d3b7e18c92ce884306542104ea583123a9276ec2d306bd363eacc90f889731514bdb44b7897212da145d49f0ba2172ca57806f0f3a0c9464c832b0b02097ca4784ef05160e046c74ed9804e0a2a76bc7630ee60cb276accb50b763232763c7630ee60caa752c83d2d4932663b3937c8e5735ac75244b38e5a1cac64c4281850212ca185c30b26cd3b16a478582863b0c3c2b7831c9d83130c25891369d731e742bf4eb184ca1fb2752d9630061399eb48968d0385396e4ff98a518bd2be63da834e8c832be467e864119d1396681e9131079643da190c3212e05393e3b3983e9c97180c7584203a11245341018f9e9c8b062420e81610cd538fe0bb92229c7700c46b584da9c5314c42959150872b0e548564e2583b6077405984769c3b130c5534e0db29247640494df3a1da0e648a14deb83b60c5c0ee4de7977a05846a54dd78b0215e405a85d09bab57ac165831126761fb24c2d6d7290226126b1c1ab034e11dc13f8030946728cc6b14dd3a2ba14948ac400da18e434c77f90b72036003485b82b9213d153e41e80df1402374c2a7977c9ba7037c00a8a010fda5214026822f012a58bc15d838925de46326d5c04b1e0112ce2598faf02e63f0a6d0cd81218a432c86390d31dfe42dc80d84cd0ac60af40b9932a9b03012c023905498cf1d2cbb1807f25112ee65dc95f718cd35fe8b2866a9af31814b4c4395a22243741ca910a801b05cc2b1800c9adf40fc1cc9024946703bc5194d63946603cc0758efe9aa700d401b80331dc5352e01497f69a0f60348d08c9f84ca0f841c64c8f800a0c946a58e451cb23a8470642079eea081c8114c89a0be07c48a74207840e430a578c6310e3d008e56d8c8915e1006e011801a99131a4457c4947928e3dba622c5e70bc6502260acbbd0a39300e0b8817d208104a60948d68977b1b849624bb98e5a2ef25b3caab06b62b3a538c4c314e12d6eaa8956523bd244e0238912968f3d6c0f79002897b07dc79b44b9897244cc25e910a9667099401844b7a15a42dc25b90ba94e703c412488e111c622545ca8a7292a300e407889509257011c495492da0aa079c847430181de24b200dc01b06023d441038ff886bb0d744964a7181de29c2140c17705010c7626e8005063a0c8c18786ff2d061dea537c2b7057a42721ffc19508490d76079835c802707cc1ff400d801a29bc01c88951142158cb44801326552b5e2b38c5e94df2284a654a139d4a0a344c2c6e30fd92546296929085ef0bdc5ab440d85720e6420644b98972130c88849419d5a070a45cc30901fe21b43da836b2fd624fc0408355004222e21cac4b9072a27fc5c3492f907a1fb490d877b0662099cc09492b8096012481549138092011479d48bd83ce254245cc49d071921b602882c501011fbe0cc8cfc8ea7176c9ca4715a15a41fc0f390348833106420b80808de31fbc0e14099813222f2376d06f1ede597480d4613812a08b40e145c392261a1a25ac0852cc512ce0bc817702de404224ace4b1df50f5e29684e886bf0134763430581be2804026808085f71d245718b3a849b0144040409dae721ed4bfa4099813207a40f38f2a81333ebc0fd8f2e80470c041eb81f503e23cda008c09d003a11bc17d8011013212cc717824c80230bec04e801d271a11bc0a0801126ea184c2e187eb0bca12d41de93a90322008cc1084f88047050423781e124820c1410b8c45092a529427c401185f6064c04e801d271a11bc0a08d4d00220d7c01187490dda078453186f104ae037c07b894111723754b2a811f1256538c1ef871d1cb6244c61946f18022027401186ed14c6050400e846f03c21d2417d8d4d042a084c50989848ddb0d7c17d801d26b203f4537402386be0bec0c9809d003a4e3423793590282040c920802303c20864189d4a91a8d008e2378141016e0c4c01146d3977252a217dc09d003a) (q (ReplayFast.packedGroup 6 0x424c82d8e4d1f49300e3e28f4697ef5ce43318011003a21445bb81df03ba181441e8bf7004303fc51e920513f601ccb82802125c12fdebdf8d2100462b742a88de3127e48144fd874117ee12dc1b08c5e97ef2b5c85a87c5179f130425d90a696ef0074b9c859710ba198c7018b7696fb2974546869114f12dde2cb8011107a5ad4b59807d020a03f446781e1023618143f6920513f62cd664f838d04ce0d3a531c073147926064c087c52126416c0fd8fa493033e2c81b81fb2101233679491248193032470d471581fe28f22a8c8a91576079c2a887c51199154645487150f82154245ed43b0e032b7411240c9aaca1c041d282cd26750076064801d145d19ae53187c11ce9032600e80c926a652cc0ed8deb3239032600e80c90cc905165bb90d28193032400e82fb0bea490c3b0935310c24c04633814508f219ac0c492430f364c0400881db08da508c56e87498d0e2bcc5558ab513022b0a0a2c1e50472051217dd36b0cd5051655d88a9028a1f0417d414591520c0455d814509923834800459790c2622c3b696b6860f1d243e0900081930074055402982e2372a00ec029031e199c0148e0f0192063c41e860524660c1c062924326022d9c3b087630f36218408d87ed003a11e4a7f9739086a27ec19d931b10561c847668b47171e135e26b88bd0b2e32347968b8a917b15742b188bd1ddd165e5be8c3717ee62e459a44d78b4615745e78c8d171630d49618b40860f1814707818f107a050409e8dd5060e1aecb5b922d13fa1d9c3b685550aa646e438188611e6610d498d8c9f1056135c9274307828248cc3028e0f031e20f4b9c86cb31161ecc24b847706320c1a064d73900520324b9f85cb0b2e166c2e598973116063c33386051c1e1ecc2e9806f00fa20f40a0813d1ba21fb421a96871056300c64f94e123761c0a601c30b26752eae6188c4b18721a3462a4ac19e4a4494869905b212643b417c95ca91e73aec3f640c9819254240144567876220aa064c0292e725efc41e86051df2032442696b7245a1db44fe811b10c20eac21a81d303ae089438a8bab11e5032677c80290c0a18242fa97392f7e20f4365988b0f6611e40a0813d03a6075c51980c90ace490c980935908da1da43be8c0315821c543e084c91b43315c5c08b3731722ff2560cec909922b02601c8a91b4216a4472c159069d032618790d31d76449482d9093104e13243f680c9228610d41e083c9071a099488145678052074c0eb8a332e721b2c77c86090bea5efc40b885500461c5447987c10b5236842648551104e300c12888e513ca159c43d4ef980521824b9c97bf1df2625cc4584790282074c0eb8f091e1e3bfc980935908da2e2c61a8c8d1e5b2d04a978c069e1f02ec56d4eff8052182477c81d7312e3bfa784c7c511893bfe56b87c51e753be601486052e725efc41e86cb1df22b84426922d0eda27f408d88610756074c0eb84351eb62eae0268bab2d1e393c23b4d81867e0c3e6c0830e9dc711cc6f04ec9918a41fc78798ad2069368651988a9215a3bfc41380331b41341e4629081206e62b47884b778f8a42ba5a3cf6d168e07a40f38f4496cf03fc5bb8a3c95bb3d2c7ad88f2898b22a48568827098a42da479cf4d1e9e23ca2f9c8a9157607a47a945a5957607a459d44079fb23e2c857908102ee2b7205dcf090f8a3cb48694029ae7202ec2cc918b080e625cc45802906760dbcb5989fb26f211d419f8ec88a0720f42d289fb0a0500a605d918b0ba65ce4203989731161ecc5b380c5248611d4239846d03b61d9c3b480cd284616c401480250a3e17cc6838717069d2d9e05d8407312e0cfc2cc918b0ba6233cb9c988b107a5acc0ed8b67107a54147644d818f8a3b8a5b3d42306460b742d545518aa22aea496c7ed10560e8c97048cf8dbe1b743a28746880f5ce405d918b0b323d442038deb06dd101e05d97390d963d4491685cb0b32233c92193011d4a1d843b3877d0f3613fc430868908f217bc28d84071b02076c239846d28760a3c7ac8721104e2d9c1808f6109922b0479e892d168e421483b8525154d2b065598ad1155224345604f618e2a3b325b3d0ad0b462d9a7acc9fb25c1101e921879b0efa4c0476a847308da2664522890d080d233e05d97390d963d4491685cb119e209c75281db28763d847ac8f6309923bc47644f638e2a08927b0cae11eb71f147a54f59a15a434c85b84c51de1233e05d97391ea2172c4548abb03b650ec4678f5303d208927a9cf890f823ea2467d43b0b962b844678f3d9e9e3cf27a8d18b2d653b8e3df912c861f44943e091608177198cb9c830f1dc6625cc4580110176380c4fd931b10565f4c0ed4f4f83d2079c3e28f489e9b1f142d14f4b9e963cf67a681e903ce3cf27a6cf6503f6403a05dd739061e02eca118df5ad6a076a05dcee3061e02ec0ed8d2100221ecc41e920508ee490c980876916ea63f401e92fb13f60d3c38b8df48177004405d920508ed3d1e788903721023e2c46294f89e77231479bc87719293cd607c8a3c9e1340dcbee90809dc70c3cb9c86cb109a004477c8d4d0eda27f44308e25886a11da2d1d01b1ede07ec837430fae72198c18783172482076a183c3071b1e31ac02680f91b3915460f3905e8623042478485a2861f5ce418885510f6611d423480110cc620f46a68e2503b6) (ReplayFast.packedGroup 6 0x5ce48c596c7038210fc35d9305290a09a4ab9849522ca1d5c921876908e61dd664f8af88eaf11dca8e82250a06184e43b8c2519b234346748b5d17ca1b543fd98888a073bc40a284611655125642e883d290a11bc21f8c9f0e3e146c18fc9fb1d1109a600e8267107a0c74333957502b219fc3f681c1087e217435d86811dda1a64980873b0a420c7c23b8eeb0dea09a43bd431fa6021a0435d8699107a45ac134c2d70eea32ec68a8c25192a33a441c875682b3099c00e883d063a199caba94852e721b2cc4587b302b248145a897f50c261da43ce8b7522ca23920acd73931161b2c3d98267003a20f418e86672aea5214b6388272cda140c6a58bc116a25fd4309940909f616c43b4815904d245941a7431996622e2a134c91314020a04177935906320c7c5e2833f028a12545958268892b28047848adb0f8a233488f849521be32345c5827122cd0fb60928b20863b0c740e09739003a004428183ed086e495475c847703c52d4636e873b290a184c24943ed907a00740e0831d0a0600441f6867f0c222d444fd8e4a96a3099c1f681c110ba007441e8d4d063a140c008867f0c22078cb9c930132c61bd423b8edb05be1c4c6ca43ed863a078c2258267003a20f46a694850382140c008885d08f2198cb9c88270e4259b434c86490d96184c2498d4b2fea1cec39f8b7509f2399c0ac803d0c2204241f685d506322c9e7668da1164e2d445bc8b8b26062e925a8cb3116a262e49618bc696a333d49818c1c96633234c5c8c06964f2d5c36a8b25165e2d3c58d87fd26fd140e21c81e2863b0704b9c883d063a39c4a608502964300444a04503803a10fc41e8d4d290a198c701885d2d6a004405d431d838200746a686631c060314b9c8267107a140cb82873b0e7e020407b8011240a27ec725803d13fa1b2c04e831d0f3d23367ec90371e223c5c7c54503803a20f40e08d4d290a198c701885d2e7248144fd96b51dce01f400884931e3627f2249c6cb1a965fd428f8b7484d3008c466426797ee20ac249801d0a06023cb9c8267107a3534a4281c110ba073c13481c3188a00444fe86112d320e34172856e8927124c5fb4a73a40a3b6a249c82b003a5ce428181cf011e099c41e8d4d290a070413481c3002231144fe88b90c225a6403e8a7284d320f4415843f092611043f6801125c201cc16682c704d129cea68838c919f0e8c23b45038a06462c774850303820074467867f0b323bb441e8dc3145f20ac47fd6991259233e0e0801d0872140c8c5859910ba5ce441e86cb10562f040ca8d5b0b620cec3edc6130e8e5212281c50304ce078a188c83d290a1fb421f83108a0720ac33181c12e72099c00e883d087200446a69485062219fc35d89fd2d325a1c64f931b071a4c1477d43118cc6217436586131782352c2d8970d066a0c42133c01d0382099c8c58ee684cf007410c81c90326380c3a3885d107a00444158ee72d6a01f445c92e10bca19fc9eb83db2e1a3cc436540af94e65bb47148dd28133160c3cc93010afe151c27d401d803a099c2cc918b015e59ac2e886672d8e64bcc4b85a1031e140c2ba92432b2202dc1b7822501323d2c5c78b4729fa17f41ad8c468a07099c333818f2d8e076a21bc549246102beb9c82672316166400e96b313f64de492a8437016e0dbc05796d3180502be133918b0b32007421b80b706de02bc3da97390cca3bb441e85030d7646146d9943b0bde17c43b48795105600c457c82a50e89140e13385992316007421b80b706de233c92a87b510c25ce44fd9379240a5acc28186ca886f0074133973923165acc21b45038e0216a41a285030f2a53846014551907a31ac1b794eb23561b2a21ecc5f187e314c6808c46886f160c70781da84cf00746f19739003a4894c4587db016a02dc00886cb0f66495441e8d570aa2168421b81dd0c0a04f4bdf88ff148215b43f68267087a27ec1c648ffa4aa089221bc1d708ee353421b856c8aa35ce400e87db016a355c912988b08f202dc00886cb0f66495434c86491dea28bc2d4833b068a48144fd871f08ee4de41128551104e2c8461292eb11fe2c9c22790b4964f31c46348e97170d2c864ff82a8945f007491297390d961f6c05a8d570cc615143d992551b1e16c47528053147a1c023edcb21145e1f6a590c011003a4894b9c86cb24aa20f4c458e4d0c1218142c184b91e021fb42e48e2491ff2d5c5938b2116622d545a887fd11fd38966ab8e2503bd39362a281db03c25acc2e493451c4a39c2520ca41339138367f787c51fb130de61b81dc9bd71e741954de3a4aa02aa62ad8a52169312e5fe8c5918ae2cdc74b8b80986f076c05b847698631e7416f832886bb1d84c7b430186020d72433d125119a03947d245a38b4630c40f4886698633d740f38f4880430acc87f401dae7200848c596b3003a54240ee446188c230d2601c55104492fde9348666898b13242624b778f8a317c5e590f3166e117c5c048b990565a649704021804200742cbc85101550086b9c8021245a3a944fe96b70aaa1aec3318011003a21445bb81df03ba04f4a1d859711725fc22cbc5cb0e0102ee64f834e80435ce43318011003a21445fb859703be077430297bf1a4220f401080bb0449165e5fb97390d9616142cb8663003a380c42896b52d6601f408280fd119e078475286091806))) (q (ReplayFast.packedGroup 6 0x70421f93010dba07343a0873b10ba08c441385f5023259b40cb81c506c20d5c919836f0926153c03786bb036a148471d8385044a0d94006844105d227fca1244419f320eee0f7904a801b4314006436588f229144cc8e5b08c221dc174836507ea2f921b0c091003a070441e86051c3610fc08c8c9f0192182418e83110ed22be2188c7410e060eb499d40c981220504048882b031e03244fd931a8193024400e818f038a0c74415883d0c12181406481c110ba08c40e688510f3e0d8435d8311071a1dcc00c8af8871b1fb421f97f486231aec00e8231012218146c7831086c3024400e885d046220ac08c883d0b961b2c760874713fa3b6c6bc992a863b02440c7801d06c2209c1c6885d063a0eec3b1877332b631ac56499a506510eee00e809106c20e3418e8605031e20f43f683bb039a0c9492782d32e0a0db404043bb875a0b3ca40431d90ba007411880910c0a182408c883d0dba1cec9808e1b0f2e4d8421f975104fe070c35d86810a420c721c6c361104e181441e924513f621843b0876f0ed61ecc3f6838d1c8e493cad0438d8c1204649b193611d825a3a1b0c6050c1220f4ab2882b039a0d84430838d2bb23b5a1c6ce2f0c0a063c3f68d79074e106a1b0ce2f0ed625fc3f683b329010c6e893877a85f726dc45f409185f6024400e81cf0b2d0c2e25c847685f70bec0488de2840f0c6c10342fb8616024417d801d0cca52c42fa836126b23b9c6bf93011466319c4548fa108f20c1c343887918ae1ef4c5f8bfc86c3024405543219c96184218dc7c50f823222103c2070c4a2cea185c01d01220c2c0f1846d01550c2ea588ee686131efc3e2911685d3131c2608f90855333043ed428b9d9e1efc75d4267a5c24c6c1638f1c840f081c3df8942837f001494889510a4a3aba0accf09098a2312048c01d107a056404894af325e1ecc35d886104ce06543338d4d037d099e00e809102b252bcc9786bb0f66218469085752b2220f4133882b0e0606fc36f8d4d0b321d12133d4af0f662184c978d21107a20ac05b81bf0dc61b74cb741bf9a4215d42b684412fe902460ac80912316174c00e85d10d7664bc90292552efe166433381950aa227ec3d9886108f21a6441e831b089606fc23b882b1e3a0eec39d82a9184a33644ca82e8837f53acb9584b88123099c0ac801d107a0a2c184885d0616024433f86bb0c22172c2e8949f1a9a3c8c2b8806f29c206fc1a08eda81230c2c00e815904ce0a2c18484790e42024434c883d0c9248144fd83ed0022353418d87ed089611dc2ea9255164d0c6eba28ee88617056400e830b0cfe1aeca8585ca8617056404882670e825f3400e883d0dba521439d828b06122174bbf920513f6070c378802714850c26922988b10c21aec2e585d106ba13d4ca8428b84ce209c0ac801d0d8e08c42e5949f248a218472391bd0611099e00e815904ce0a2c18585c91dce078a185d24b03c50a2e2e9807d00223d62133c26702b2024400e8439002211dc92a831a84cf099c0ac882b0cc6007441e988b10c219fc35d876b0fda172c2e8949f06ba537c03784ef1b29099e0ac882b0cc6007441e86c70462172c2e8949f248a2184037978f0ed6521413394df03523b12133c76b22aa0d72048c267104e056400e8321012248cc08382d30aa1024600e815904ce209c41e83610cfe1aec34086110b96527c9258d4d0ae213d427794851c8e0a2c3a2885d061630c40484361803a05641338827064220f436587b306c20c9476382cf240a5214bfa81c300221e5c76c436182b20074133882706421b2c3d9988b0d3220f432484391a9a00449ac97f518361e743cb89fb06c230946748d0d16e22f945d688130daa1ff432043218d8e08c42e5949f10c2391c3ce83098eda13d46eb42679056198c0ac801d04ce0c24083956f05a25a34b4886bb09290c266a6801d02b220ac1338309107a0c841928e2f071a277c33f86cb09725d142e9438d90565a2c45c4321803a05644158267061220f4190867f0d76527c517432182b200744158267061210e441e885d2fea00443ce831b8ba601f47ac4309907a622c430867f0d761d843b7876b0fda18442e5956f065213d4b3c4267846207020acc1590612462c00e831b1e2a073cb9c8267107a199caba94850b323bb4047882722ca070442e838d0cfe1aec0db87ed287627ec59a837f0d7a0efa18dd73902b20074133883d0612199caba9485104e59b40e0885d039e0e3433f86bb0d0206dc3f6943b0642327cc6f831b125d0e3641e94850c250c2641e801d04ce0564b9c81c1039e217418481c7011e209c6a68851290a48140e18011188a1aec34089fd193e1844791871f071a5fc462a872a871b15bc90b84ef05ca3ccc1c6472b9a9a02e449e8a5532a21dec172872a861300740ac97390382217441e8d4d0eae0c6c1848a728eaf099c00e883d1a9a52140ac97390382073c42e88270eae1aec34089fd28760c8421f8c9f31bd1d5e00e883d1a9a52140ac97390c27023c24ad20503850c763898e3a84d319fcbe2415984ce007441e831d0cce55d4b6385992e72065c0ac867f0d021fb41b881c108f2217421f826924aa618c2bd8eb90f2a538414883e103c6112c112861317fa10b449a89231796324c6264269863a5b1c0f1801d04ce20f418e86672aea056433f87ed2cda) (q (ReplayFast.packedGroup 6 0x174a0aec01d02ba1974008841d062664b406943138d8a034a0aec01d032a19b400e815d03aa06544138313061e410c12a8d67080e0cfca5287da86275d34925823ba4aa0a020aec01d26460c74189801d032a209c3a3830f039e410c25b823b02ba36043de80b50102105c23b8841086a0d2a0aec23b10764954921847308da1d84066823d02c205744379920819b18ac8e796992d0e3ab4066434bb242473c11e431d803a065433681db0626042400e81951ace0d2c0d6801d104e0c3c1188229091636043de8583063a17aa245c01d032a359c203d1bf24850c4e203801d032a19b41108312880f1b1400e81950cda08846a343018b960a069408d468443209c41d99d9248649543b087670ba6172c03e86c30b6e18b447f92a8826302ac92a85f2803b007432e80ab0b320076c368d47003a075c00e81d524861d8400e92550be6169411d8131047a0584317815d0c2611cc43741318b4a007492a8d210be608ec110924306461d8498084ff33b220ec30a844b0c5618c431991cf086a11cc5098fcb1b560a0418081e509362cd40858131218a122c443927b11821bb40a68c5d08c104c60988e0d0d9a1f1420346cd9be61bc2098c2810602092446e88df118222dcada89d32ece35bc09845f388ea508a00ec01d0cba02ac2cc801c81a712cc619401d803a074c06943b58be63af2069c8cd01a61dac3ed40d38d9a16944f588cd067e034c0a2801d03ca219c3df873d1a0e351c3e2883d15820ed46f048cd803a22e6cec88af90763b8a366c0d3003a160ca5286090d9a1f6ea538d4681a700742d287db2e9a174c2e5806f01f61b0c11e81171af622bc32e80ab0d8608f431a862f022e20ec06987ec915f47a423988668fb7495439587da90df10d459a47db803a495435e88670fb6036c2cb4867a3d218bc1d5919f1a8d1f6e2d2801d24aa074c11e87bf8d8a351a3abc7ed07563782366c83b1dc61af6b958f00803b007432e80ab003a166632e92430ec2529c3b742218d8616bc31a823c803b007406d801d0d864a042d286bd03b500762cc801d0b4a076c11087568b3300742d2859903b60884c4986cc8b3300742d28661248620ac0ed822101ee3a9c1f6401d8f7e02ac3df85990b4a27ac0f2866110de007419f81db04aa3a9c6a387130d8a624c040821d0fb6219c3e28f2690df1efc2cc85a5294a076c32b8d468f7f1efcc3686cc8f7f16940ed8193248620ac3b0876904aa3a9c1a745998b4a1efc0ed9281020a16642e946bd83261af433647db90561d042f547bfa496076a2f5c4fb2abe17ac32347bd94da2a343478a788e7b4d24b6686468de33fbc58f905a847708ec319823e8b4b073c2d28227045e1bc43de925526021cf4b2946f18b4a085411687db01a21ef4c4986f10f7d1f6e2d28215045a624c2cb87bd0f7f1b34330924310561d843b480cf1d4e0d323dec5a5045a1d5ec498d468e7b1784c7e81cd0c2116962d2873d24861d8432e875710be1dbe25986868eaf08c4ab4473d8b4a1cae32e80aa8b4b61b42d246f78ba61e6428446f1a4aa174a2d2c5a50d9b1a1c437987c8b4b169436186bd9a8e1aee4159301248649543b087670b6616dc2e9851932a11a069418c5e8c8332544348c968b4b07242d2462590e2325a2d2c1cf0b4a19840848d471056490c75391be8c2720ec92187630fd917ce3e28e548b4b172c2ccd2551a8d165e07d85d08aeb16bc964856f8ee21dac2d9456d8d0e64fc43c8c468aa321049d2454f8f3a393c2c04547918e22bc63144c58972495423b44b7a6b202dc19f4487a25e121c8b14099a602026427f44b390f2633224ad12b0f8a457a249c5350e69122e537909b0572429a1a0c4b306810d2626e800506920d0c2b74441b1fa1cf48d143ed8ec21da41a6436b86da0dac04040d38f6e5dbc0698265069d0efe3388c5310e233fa1cac45f08a630221c6c43f09450a3e165828e870b39e4b5b42838506533a1b2c03512610d863bf878516ad0a3e1df828e8683328c64e42e985d20892048c8a9157617cc2d287c3012102ee6cc80ba863b069c0d487951b5e0c742a39966863b06ac23b81a70352358c618803085d30ba43e08ee5300d0c462c3913e85d31b3448897ed207102ee5e790b4812307b40f48faa803b172c6c0400da5be007404881cb0122063c333883d003a024400686090c0a3c041ae87ed10c210fc11880bb0d7627ec1f640bb801a0244304801d06ba218411884370b021da441e8f010c0a1fb421f85832efe0464ab7814101750326cb490a8801b0074048800d039a165a006c01d0122072c0489509003a024408c883d0c0a00341b487ed01921ecc35d8861087e0aea064c83d003a02440068369039a18143f6977f062204640c7966d2e525df4660807d240a27ec3da886102820d1420d968f064a032425b839509162cda064c3251cb642d45bb400d8122181441e801d06220c7406481c1001a08c442e879f05d21aec1c6995b0ba6363a174c31d107a00740488311001a1e7c0e0885d0462032441386050232063cb3685cb0d960ba434086df2e0a1cfc3bd8081038a05041a0892f02110c460e6885085d30244304801d038208c436586810c0a148426d80c9001a1d14039885d063a20f43cf8dc31b2a39ac3f6400d8122050406480910c120c7441e86051c360c4437b8767003a) (ReplayFast.packedGroup 6 0x276330992107b26492046c03d104e197400e883b24aa6764921930111721d9c27f808d0bd245fcc4a8683303a1a242e58a930c7218c4b3c81cf290a072418384db1aa606d401888a914660274421826502ee01f4156838d12564c1410380ae811b197401e9255260213fc92187670ec222e4cec883b104e007405a81a503aa17cc0e780910c7218ac31891cf09b61c645ba83a3011a11b40668860834b00f441380b524861d8432e88b933b220ec330801d034a0474239846d018a217c43081db0c565a641548266834b02d492187670ec200740d296b504432dd431885b2834b490c3b387610cba22e4cec883b003a06942d6831d0b65069632e88b92486676441d862b0c622dd418981da816b00f492a92430ece1d84cec883b104e174c03e80fb016a28bcab4414590e22bea05ac62b0c5a53ea04ec843125900f632e803d1172068c0a2865d007a22e40e9809d107a4a0405a87e90fce55ec7898461067e23ca0a2c65d007a22e405a882b32b60a042e840b5813a4b7c01e865d107a18ac3ab409d8cba00f445c8d46811b1b3c224403d807a073c110801d007a0754046865d034a02d404e833f028a0a04a1d8225092a07b40fb8f5e813b02d400e803d03aa023441d99d9248617cc04e8add2a0a55a204ec22124861d8442f803d016a17cc35d865d260213fc19187691056023400e81d508e611b4a93809d05d6128c14f8744816b088400e803d03aa023492a80b50fc61fac317862d117a15142ba978b0b5902d692a8221034a007401e81d5011a198432e934305024954789943b0122089456e80b501020c2c3f6992504760dec61b4091861e121c55d80912d79088601e862b04421adc0e786890ece490c6a34221807a073c00e808d007a18ac3188633044207541a5928111790d2e1108d46861721043f28e41186d08860ea9255248620ac98086130be61d84191872116ea2b74367886108f210d42398ecc807b00f411081a285771adc6a34221807a45fc2f4883f011a198432e8221312a6764921882b01324c043098a93290a1d843b386830c62136c18581c905750c2ebbe809500fa00c413294e08577490c3b487611c6d088601e85e90d1205663b39242807b08841408221007a049696f8d46807b00f4046865d04420cfc00e862b0c660c2c0e48713024a37242a84125867e08941da8d4b09ee0564281846105760494479415982b23cda185c1db2d6a26041124221811a007441d99d924861d843b3822106161aec2d696b5063b18b40ed94850aa264c2185c2212486676441d808d0c5618c45ba830b062752142a882ba861700749218221011a18c46fa8b74844320ac92187690ec20234cec883b0cc20074110830b290a11b40e481c3012a38da185d2430ec2217c9808661003a11b40ed82572d6a6544ab482eb8ed21d84251834f18820f843944221a4861da43b099d91076007436791cf018a218421a81db290a11cc15d877482bb128c06c8842813b2b844d98ab315962aa45688eab159900f6046803d30c65704110403d811a529432e801d013a5ad401e85450af616c201ec08d294a495401e863302b908ee9e99924807b495404694a5007a057642f8d46807b007404e81c9007a481404694a5003a02740e4803d10c211e4318862b0d324954330825700de5ad42c1840f0cba152c789844b1056473c11d84771b3e134cc418361044a26040ae843d10ee1fbc612423b8b06530475c879d304508863cc8d46823b1b3cc518486813b007432e808d1e2652942a5840f24aa076ca4281c308720472046c08d019e0234180808d0502023404e81a3b12a351a08ec8611a8d027600e86612a2a076c046811d1782027208ec65d0d7a076c2a884390c56218c6a3409d8cba0074330951503b6065c046844b023a02742c0835d0efa1e74430885f08f21a64112843d026321dc0988b5c82bb53f421e813190ee33646128cbb19fa5fbc49d9356813b0074330951503b6197435e883d10565d5404e411d811a351a067c281295d023600e86612a2a20ec98099d924aa490c4158d210ba6172c3b0876932a203ec8bf86bb0a321c7c31991cf011a11cc0ed94851282327c1f7408d886a0d4201ec62b230a1b3a00ec08d007a00740eb83b1032a506421295d1083a4c8c039987b0bc2182408e874702625a64067413190761d943bb8d9108ed0476a4f85d30dee0c2a046c03d003a075c0e689eb0762209c32e808d0e8e0c3c6f088af081e0cfa046c03d003a0ec432e97d7023a47a404685970d86167c323408d807a00741d8865d23d2074c0e6823d04421efa01ec01d02ba00f466e808d019f624c069408d803a0654336803d003a057407b821513d6088c66e81d5009a065441380813126105c166808d15760c3c1df8486811b088c10d8215009a5d342cb859f01ae191c6c284d505d6131201ec01d011a19740ae80112b62391420e82c7007a04c40ed403d8bc201340d4822f045a191c58083f109a200f2046c01d2646057400e819503ca1854413904304760c3c06781cf011a03d449f84b7157602e420b925508ee109c3df84870ce2068c62988d510e2251435840cf91520c1c0bb830f20860794519866b03b606ac11698930492237c93880cf08e6351a067c0cf067e11dc2ac82ef2771033e92187610ed2033c6b3834c847705742cb80fb0476)))) (q (q (ReplayFast.packedGroup 6 0x4c6098981d0bd208042a8843522fa06f421d420184420074098823108ea316c100860f1a390806821844b08e645fcab7820104c90886098801d1a36088473694028443007454281310462198411086b706d60aaa098c13108da04c400e824100ee34720acc2a7006104c600e8cf90cba3354098815908ea316c92a828a82b333e41918cd48263007432e8cd5066204c40ac8d1c866333e4191cc210896346c62d82bb280504c611887b525be21843158631260204c2100c79916da541a0acc23108e611d492a923302b20802155c5e9055611da118c231240a0c8a03bc01d0cba39b466a8d1b0932112c940846900ed0c8e118865d003a308462d8cd5250232dc191989519f10c8e225986d15ea0664c1789b113f648ecc0f8be0857717649408cb730da2bd469c8751143d0aae73191dc837b1ae4c1c81bc850305841014231803a08c4236940484cb308457a8c91196e2ea45ac847f0d5a0362118c2310cba0074a02883b050217a4821981d24864c043b384ff152647743448631036206d426d80311086099425183ec851762ac61042818cba007466a801d08e611d468e820118b633e423a84730bb230846488ba916b211fc29e83750ffe1e4416d8557101234243d78d108403007462d8cf9003a112c1008c21192232dc5d48b5908fe0362120d3db31c508c692a8221803a5012101c49b23a1080668e86a1196d01de5ac8cb715ea01dc67c41a98f1624320aec2db101103663d5879105b654649e3923b0fa64bf203bc78f1a71007603b99d90156007403b84390ee21d8c00284dd0af2351c36e86df249e19743b59881067e0a2a069d9172485026eb098c6080ef026c00e807701b20cec921876110c2034a06cc09b24861d9c3b084390442026c03b865d24861d9c3b0847308ea0074980979324aa4594236843902ba074c0e681d70c1238c406c86330c624cf40d486cf13f6218423c8749168e2e3c2e184d6835361b4069415d813601dc980925508e61784236883b0c22392c4fd80d281b301dc96f80d281332ae4b058ab080ef007404d8475090e20ec8b2847308da10e492a8b670132049403b87b72502056406c862b0c6618c435a8dd516ea16c4bfa97df0e0604c400d814481b31edc09285af0aea3cbc2d980530c5a146428980d90ef228f40ae8dbd00fa0aac1aa41598d86056490c4125809a3cd203bc01d013611d42438077013345940818a63326901de00e809b08ea121c8b2925516ce20ec7718439024a01dc3158631239e4c04921809903b61d843b3876909b604c474c835510c209946ca86ce826320ec232924f10560b445174077803a026c92a847522ca20ec21c92df084a051403b94852602490c54987610ece28f48ee807d026218bc31a947529c20f82098c94731462c5a03bc0770c5e0c8c1da820307de0d2c1008f6e824b007404d8475090e459492a8b6710763b8c21c81250c5618c48e781db0352069c118924301323a643b087670ed20d5426d8b32824b026c821801d08ea121c8b2925516ce20ec771847308da112c0ed81a9034e4c0492183610ec21da409282412f9e0d543178de71d6200c2092c19730da10941ab8479066a126c98d882b0e420b4ca70862d0fda0dc409289ed0f8e1e8c3d28cbc824b26a4499842d180e3064bf48c1281370a04395809b0576026c8ee876d3102351a04dc3ab003a112421c81250c5618cc367883d067e122c11287b5240a218423c833b06620cd45c781971a96026c76f877b090e11dc3cf88173166386c467813108c20d3c876825922050eae1d595c11a8d0eae22483aa8917064c92043ab8872007405587131a8e198496f920506d620f492084770e2a473c2a583ab1b3e352c0ed4487a2ca19b2232c33d066a1c7a224d86d1a8d10e600e923324aa10e221ec331067a1dea21cc01d050255ba212c46110e2024220bc52700a9103e29390e6880f1a1c3268c8087ff022c18943f1899a149428643efb14e42521a5c1ed06950ed6027883f303a0ed4c924145828a2b3a03cc95f0a1901de03c80771cfa07cc25e43e1905651dc49643bf91ba237c460927128ba0532175c11505d50ed6c0d8dba871b370c19f435199861a1a00ec01d0156007498083510e961d0cc0a82c924861d8438f8631268e034a1a8d30108e611d4236856d24861d84069886110be1a1c23c863110f261bc625434fa0b6450c270910286470624191434b83d64532191d4ed2a06058a18ec0e315310c4e0788ba2861f66bc54a40cd8a4e033205ac17701690c2e7cd90bc860f03b48c140a981d602a203cc19700f1031e07380c6860305fc6ff42eb82e22b92174c2b915790aa61579450853f363c2b74267904e0ffa11dc2af2f0508366148af6840f1d0414141a58a9a31fa0d1c7892e7504762328db4819f05d463b402b805636da066c0ed041902d607491ec815f20fc6d9409d8ef2368a048ccbd0b76325a046c8e11a7500f684e82f91df900760468281011a068c01e8827013a023400e80af03aa50ec0e780910c661c02057c09d007a209c32e808d1b021d1c33094a50b06103c057885f10c218ac8e7969913b60e8c21a8bbd0ca902be00e803d104e047404ec08d019e023432e809d0d7a0c0204ec01d0cc2545405792810b2e527c00e803d107a0274046882705d220f4413862b13f624b2057c08d1a8d) (q (ReplayFast.packedGroup 6 0xe3432e830515ae0ee40a095a2877304ac3b987e90ec60edc19383b8860b0c143a043b98ee21dcc36e922d1b86280c0cb8a4b14ae28ec5ee8a30875f1b745c08c5f18ae4af459b438d8e821b74413957b07f60012182ce050c82394a014c023087200a43a38d4d037108f61de874a825332446848ce51a3633e472d84f3196d00a63b1802310a61d0400284dd0fd21b74413959b07721d94b048b7f170a58b4006834e8047001426e85b3075e04a42d981d7000a13743b18023020e1422011c763248604a42d981d70e82063c03b876b060a20ac2b382d1039a4c6c9168125053e2c145208029004608f4c3f86c8805300a470243058dbe1b843a080770a3e174409485b303ae063c3859985104e0b4c76e8667060a0e341538a5d1ba10e367028e1f1cde0e34553402980521d0a2e8c0050a4a14b475745b382521d0403b8d4d33022fda1c6c4c71cdd06fe2e8973d00de3742094c741037e01dc00284dd025220acb6a8d4d075e4d2c2e98dd08253001426e8129071a0ebe0eb8f00871b2c740df41298e8201dc6a68eed0cce06241c6800509ba3c040e798a102510e363a080771a9a3bb43b19243071a394c36f86e10e8201dc28f8eb31c0a06fc00284dd0dba1dd43208ecf10561f040ca8019075e38e4cbc85b28c83001436f86e10a3e3acc292804b002e205c01c88271cde05f48f182bd0782488c54d81e51c724de41e48dca837f19040df800509ba3c0c3a381b91a9a075c38cc2a7192119060df95cf1d9e001426e86dd10560ebccbc8d08837306e466a41bf8e32001426e8f030dbe1b843a080770a3e1b743b188272af6490caba874532ea199c1568cd31a9a06fc0eb82a71922007432041bf800a00e47028e6f02fa06fa3bace050992394a0dcc0050dba06e23b2c6dd0dbe1d5e16787448e97001426e86dd19224fa4ceb455f800a137436e86df1922344468499d7340e1bac2af8d608e831d04416470b8e160cdc669474995de2ff23a1c0051c0a3aec6f28d5d1b96157cc2747039dae001436e8702875f001426e87e70fc21b7416683af13091d0636e99df10511cf6145996e8e73001436e8d511c263a7c74a472bb3b20cfa394c63d02d11c7e00284dd0ec61b8c16697848e33005c70080f31be11c4600284dd339e3a146a88d77019a3a02385c04b008a35f232bc657069d06ee00284dd0dba1b7c7028df933fe06ec4248d288e0737b46fc8d451d4238222e9c06f0ba51c06343864d16311bf63438a7d0e4a2a0237bc07332d51bc611b97be8ddb2bec561847f159d1956343856d0ca9088611086ed1ece07ec80846ed83d2079c79f46bda4aa1af2366cfff03de3d5a143d1f326520a1c01784f68d7b4c0499746bb857a0adc870401d803a003235ac32531b20caa2d5c3430b551ac64c38e208cc3201c33046a190a601dc416467790461962338c5732d9909960558264878b0f1472c9047079243f2335c58f282d18de31b8c1480430b04010460b8c8663f430543c59cb20f141e190288cc3200c5f74645831a65c2251c64500a63622067c047019d0c5e18b89d90946647232ac64d19a9171e3e185c68c8f0be413b462d979631846298889187d189e39d86fc8c27118462d45f38a6619622f5c07d1cbd170e0c294ee8b6f1e7451f431baa4e0b3c3ca831a8b671c2c69245b184e61e2c18145af8daa1ff47694515902622ca0acd8572cde14540ac45a58f4616922d6d3c123a2192431343b5901611fcc7083b514291696405869d261d166646e8a7a85430a8439f871a8af7267c32c415b968a056a2bcc5070add15d643b8c04854b1ec4152871e850b0a14c5840b18f3a02c22b7c80f29321c448e84557b1ca48d2217c7dd085d154668b826b2fb6343a282c7f90a0915362f2936c8a97039c8b994168a27285c50a939d1a25140e39693cc86cf15542a9836700610ed62eb83b489c3311c4388cd489b755e45fe44d9aaf2309a26bc4b30d0d09961328686896712ccc748d1c876b1ffc1da44d590260de44fb423f89ea362a11ec23f13d208f2269cf050abe439213ac0e504e909a628f91a309b104fe09f81410835049e0938268898b2ee46328c6d0d0d12f63f487e71cc112de268966489470b4c4174495892a3caa130c90f04c112666b3970c816b07dc05a4495892a07ac0f39050892b42240f89004891707a40f38f40890f0af45384353a4fa505a18acb411d462d62147c315051d000e1a9904d110e22b4001941288cb05c412344498f3a3264909858105c60b7c8ce443b8bc6183221ccd2103c510d63fb87f50ff22e6a212c28b067d0fee62b929b188d0fbe1798bc887db21441a743e18daa20e41ba97e722ed0ed61ba844d2b050eae41c867686f70dec20898d1277d02460488d1c87534f045c04361857e1ce21aac2df00610d3e6a3940486630cc4191c32317fa0d2e22a8b80866330945d6844d18bd0c8e228845b16f10aee36283a910c90aae3438bcd07f62e12153c0050ac615746ac428b800a137405b8f0084cb346c120c87518b508c66108c5b08fe3472110cffd1eaa07bc8334201831e18243364131800a14c42928eb680ef01dccec8130837b29b453e84e314b906e668484e3192101de098801d037a346c62d8077037106f60de8131003a2a146e141bd8cba04c400e844b19aa346c6108cf918b60aec0dcc86b0371) (ReplayFast.packedGroup 6 0x5a621a0c0032ce90cae0019558864f000c9da4305800654ca17ec00327f10bde00193ba85db000ca8e42ab800653b2153c00327a50a8600189fc8237000c08d429f80061dea145c0030fd9005e00b91ef0e190a26266850c84df144c8c7423db0621712107c16b02d2009403d80dc837f2704b8e41bd9a061a7c678401baf7e006a0ddc481041d06e62d1833b0929068e34384010555059629a85c6826b1ff41f0413190021982094c7b10541035e2b597de815b1fec0d140718ffa37ba028c17f1619013e4098e56809b1ff479040438eaa19d2011c0f104a100660be8486802f1aa47864015857204d2002c7fb1c91000e3b18771000a137400c8003002e01c400a866d1a9a08f40e981c503a2214c916858116f9005e6e18017000600540c9823d0032001426e87710ec619b46a6814103a60744b028dc70b02008a00bc003002a064c11e8019000a1d8c3368d4d0282074c0e8960510a6371c00b85631cb6354200bc00509ba1dc43b18019002a000c0c9866d1a9a07442c081d31b8e214c0a09605037a0b3cced8b8b16820e54cdf40158fc212f400c99d906a1000e00c86df002e014402986f7000667fc5404003802e006436e86df0dfa006400b86f700de3b3c0dc8b4900321bdc0278dcf009a361c0f7817100a238f4767805302620054038804300e60014bb28d611aaa000c1e083c9084639ca03cc079110d005e00c800509ba1b743b186e3037608f4056828b314235a406b8d4d002e4e043368d8d037a5e140ca85fd1c122934adb957d1735035e0c79706802f02b40dd8559047a006436e86df1a9a1c0400b8019000a35349c0866d037a06246d48dcf0bfa5b0c59f8ed12b323ada056c0ad051208f4094826f1a9a05046e18721000a05942b18d4501ae371cb02802281af1b8c3708d4d027a00c46e181bf1ba207342d080d71a86357c0f696bc851308f409480ad054e0592056c6e30dc208f4094826f1a9a04f401881411b861c840eb80ad1b8e008e37186dd051a1d8c4298e5b004659da137c0190dba1b7c3804129847a06ec00286e30dc20a242fa8d4d0252382400b813d028200c4041826f1ac2158c05188a1114e49c44ab89b711be0a7c00b80190d0e1a5c43a8250853f0014034817109ca373c26699b31d6d09be37186e100621d8c0eb80ad10a609bc74a4289847a06ec00c866526be4e040de82891d8617348bf872a85130064002855d080d09be6e38e5a847b04a4767801905d906f600c996a8377006436f87e1097a1b7438081290fc212f400280390dba1d8c36f8ecf1c123b2c00b852f0bee05fc6688a6b1b86332ccec8cd9067e109434894fd03765bb444b8bbb0d3e185475b8a071da106ee36e86e3055a09bc1448e228373013402990f9000a137478180190dee3b0c6c3855d1722296a0b2c0190dbe1b741a08c9b155e3282094c019220d04260838d9c805317ec57140198052006400284dd0ee21d8c92181290b0205940e2922d16fa04a4084816503720504b0286dd005241b43b987e9003207142238a4b0ec6490c7468d5d1c3e4a8c17e8a3483731dc4014800509ba04a43b18581037105963b88029000a13743b181290b021b746a681bc82531d0400c81090ec6490c014804d009e1b740e881c71a9a48b4b6387bd0c2a3a346f28dcb1b0636940fd8b1f071e0e6c8368e1e824b115c2764029821200640148193024a04143b18128805320b400c8125020a00a2094c8530251049600c8741024a2e9c4158019024a040c014c1090ec6214c014412582121d04092876310a600640c9882b32b604a63b5865704ad04966e181090e82209c00284dd1e061d8c42980190ee61b7409295d903a20c9c0b28c8f15ae12fc39c41258ec6214c00c812501fa00a2092c7730ec60cac4f887e9104e1c7c3a3823c82131d0403b801903a63534b6340298ed6195c8ca4023800a384c3758e94803300a4635802900461d04002803909ba1d8c0ca882705a2214c1b495d9024a041c00c8a391ab628ac95d8043026206ec00a812902e24884463810902823bb430a82eb03723c040e5922d0f7a37920dcc0050dba06f2094c6df06090496011876310a6001426e8f030212049403782f70e2606e2092c741104e0da4aec8023032a00a436f86e1024a1c5414f87030a3a001426e8f030ec6214c76b87110252212426082a718710da601180290fd21b743718109077a2c3c0f142f78832004454241098e821d8c014802310a6065498d89fb069d00a601187e90052042417b83b710561b74371873c85ef008c08482f6860b4c7454041098e821d8c3b581950052001426e8f031e02008c42986e3295e0d3cc97885f25020034acc85a12daa3534c50813d03963b140848a2885ef661c3b9876310a620acad18327075d05963b98763064e001426e86dd1d1a394c7678e1f32f20bda084c1e502ca2902014c0230ee61b743b1885300520c1441595d9064e042469085d3191e1ce425f8dc70e9104a600286dd1d9e387c7508d5c82131dcc3b1802300520c1441595d9064e1d040c788530fd21b7c37087470372197428f81290212111c002874919223a342ae8e8482131d1caec8369039604246b3855e82531d8c429874703721dcc19387e90dba1dd41c6942303960a7c9168447028204a21c6c7470e310c1601480230ec6214c3a088272af6))) (q (q (ReplayFast.packedGroup 6 0x252c42784f8807b490c3c9879903a600f441d860b084a4ba426b41d3807a197426b403d807a21420d1c1dd03c203f412b403d880a1b04c6085e11f42495498085cb07c618cc32e8631003a4cd4bb1847313f62f8434392430f364c0492a847908960dc441d841d1426392c26281a30c2204ac0e981d70dea088419d88ed16c21bdc264803c8def231464844c5a4861e6c98098ed170a2ffc59c84c531710f8e9b8860b07c638ca04bc09701b91bd65838ab7155a1fcc57f46ed8dda2b4c23d8ac48ddb12042428bfe8c17178430540438ffe1764406837300851b8e32e800c844b2bd411286f50dc62b0c37b8afb041a4d6400886ed26022aac55a81a915e51bde4388ace8ddb1b8c17686ec8deb2b3cc4686868dc7630411246e1823e4d921d6c6f9075a12fc1ca8e348a2f045c28b81668dbf399409946dd8a4e5bb2367c10d32311b26299818111251b0e2d393388d730eccaa846aba9d2505a33ad4b905d517061e481712839166e0bf85372dd915f62d085968a2f18bc1a0435381c60d4c18e43ff82ee0ffa278c5610b82616c099422da8da5c2a0d3c0950b3e478454b9339045a069ca728516892f166c99c44439a3e5efc21ec3d90c5e0a2a1dcc2d51ab5027604e846929ba06ac21e83b90886366c24b84f085f70beca4144f1a6b2217c1a74497892e1b3a21ec469013a485419e8442813b02740d7c38b035e4c7a04ec469013a48543ce884109e210f48ba44f1816e11a41709437013a48543ce8841036600c41d784f12ade15f2330c693272d170e40985c2886b1e3421a884a879704541e5814a8caf011407480332dd919060fa84b1164518fe37a84f9247e13ea31cc08105aa6412252c077109e20ac1698745066a1292112c22515e918ae0a086648adb204c3a942ab8556475a270c9ed0f8d12969a387ad15e111d6971849488e3046ca5d86fe888b04342fe8132816b163405a442d855605aa202c5e108090836b9c820c87c34f54326868716a618e470c8b40841b080cc608ac310a211cc23a8ab515560834176c47903810836326868703524c0457942038406304c623920509c1080e176856d04062f5cb9c8ae7090a0de466a84451732311c1068cc7001a204c0a4882d07e60f4c4908933246a18aa106c20317ae5ce4573848506f211c4106842d1272222c31f883d088a2e6421392813206129441683e1195a1a641d18ccb051614fccb04471988e11145cc8451089e33642388b4c8c7f335400e84a4841b5ce457384451732065c0cc820d199512966238cd510a21292315cb4d08e212922b6c56d19a91386bcf8cd48407080c176c4e119b5080e66a844517320bb4101862b0c7e4f04343462b8c56003231fc8170ca9080e66a84451732080c66c865508224f0442f800d0aa31d84350444599aa311c2708cdb088a129643b8cd8888b311cb9c8ae7088a24e444584a5195a472c94098970d32331c66585db033219f429e9255190112965739255190233543d284451272222c49a8923126e14ec4fd92df17ae1a649f38cc70d6e332c0cc867d0fb24d648ff8b4c888b11f4a8c9359169909be8c3819908fa1f748b74203988e21dc66a4043808609ba06cc73b267e18c441440918d86024432086c50d32080c2a880d918b6315c1a786871076495461a8e19188e00449ac885130b20c9c5c08b371706112c3908371094903664388cb71a1211fc34380d919aa178461993750889036623f886b1a3603645d498871c3232422a8c6b90122314c24dc87119f111165d4834f01b311349ac8b5901b249546484203a6020d3a048c6410d0e1b0c35c86c50d3233fc2228be7040615440488cdb0bc230cc998863f09a21af2048cd1d197a14fc92a8c9701221a344f387831c3226b4687896f109e159423a84dd0936303a2a8c6c5323d080e36286990d721b0c320844517ce05841018686888b318467f8cbd0d0e1984691844519b6154432b868d310e325a32bccbd240e26c491d92350cad154666d85d9197a14fc5d78cdb0ffe0de423d883926b234745af87a505b6223c3c2952f0b661542222ccff0a7e1a1c6198445175e11341bc8baf07ea4d645af8b83246a04ac68e8937126a1e94c7a89190f960e7a330cc6110ee347232bc47116bd190636284b28c73213c9ea8b56894b04ac25245d38ba630d20acc46d109d014ec2b805302b1174e4388c908ba3176c34f916e8b8f31d46314355835a5a52171c2e306a915c62b8856b053d06f62e381bc8a2711ec28945c78d4a1aac6704509a692386a279c50909e5013e36a87fd009d170e9d193e68b671b5c47445ab88a603622b3c1990fee0dd422a884b13f228243ae93b6871b36141c6426190761e4c130455f8f9226aa28ed2b107d5144e22898468a131aac3568c3c87c320b41d183e089e731443548c4289db03ec9824003800616aa18dc0030635139600185c2899b000ca8044bf80063bda25ec0032a350a3e001828e887b000c21e449580065a92186c0030619121e00194ee812f000c04b433980060ce2223c003202910e60018de0884b000c31c442380062bf220cc00319ed101e0019476880b000c8cf403f800600fa200c00308090f86001981c877b000cbfa43b9800647da015c00300550ede00191aa875f000ca75439580065e321c6c00326a10cce001833286d3000ca4243518006) (ReplayFast.packedGroup 6 0x96e36a88370bb2138c3468cb127e63324c9c88eb0ed6272c30d881b12e2263c2b2841901da0d642f9400586de2ebc1ba87fd0daa20dc0cf800511d5067e0388baf1386067c9f98cda847b1a4422a8434833f320c0cf8205a6b232aa0cfc37508aa4b5a002cbaf06ea01c400387fd0cde461c0028c8326b232ac22a8787191610ac425819f141a0f1c48c8cec800b269c00386d5106e14f43c489af19b6138c34693f3199264e4c328005139614dc30d89710aca03b43dc858b0479067e5e88721025f525c096cca50e46329a038c007175e1ff436a883700e2336c2ec819f14c2297c5a18c0b0f1609cc1ba845305b60a3412d92ed329e0c0c15f812d040a028c09788a107422f7447e891b122a066c958918711d61bcca8c84df110222641e6829a84b7114c1ba82730bb21c843fe890712320eac1ce83f3103a20ac654412d85b6114c1ba82730f1617643fe8895110e228447c8295025a0a9c1818907120a26fc48c83ab230e0e742189519033a0f1c14d86f304b6137c43e429b8e120a6a153c20501450a5616d845306ea09cc3c587fd17ba37640ce80a2851b1cbc653420588a6021c2a183e2833f01c466d8baf16be309c22983e918c101c60388c96815b09cc34683eb1962272c0cb8971131e02b2038c20318c22d7c34684e30f1214f45d787fd0dca229413983eb08b232c466489cb139a065c04f8971123a1594a17807127da2fd2038c46d29ba0a342698be709fa0a9a003c007192d00ee34f9952800f067c5d787fd0daa20dc29e8cdb0bb2265c271868d199a2c548e6848d1386272c4d3898f2fd2333c043812d000e1a7c30c861b099e23ac1ba8377152261ca003cbaf033e336c32688370bb2333458a868d091a1ff429e803b01da14cc8e689c3134e5fa44e5898f199e106427184c1025a021c2dd89970daa19644d1899b133a26944f2895f137249c435980a1307608140ff8071000e23ac1b9837707220a5428784cf10fa299c53b8a9d2422292214ad1cd139a22344e1877f2e5e0bc4265887a800f473432c89a313ca24044d089c3139e1dfc3eb8bdf05ea20543d0972f05b221ec2018007052a1c3a17ac3f705272a44b8f407192be247c3bf82f500e20e4c1cb972f102a143c1e784cf009221f4149806c8983138c3bf88a510e660a4af680711142186c2bd419f99b6067c64b442db2b24e2a0cfc5d9175e1ff436a88370a7a138c3468789199a2c548e6848d0076270c4e58533134e263cbf48ccf0832021c0968a91085a2684469801f0d3e186ccce819e885b03b4019898311461714050858b0b0e26bc26782d9110510662ec868d09c6333c0bd85fe87d30b6c1ba84e307d63c644e489c30956619a1f1c5d905b60dd45ee8431126e24e4958888b22ee17f433d438b8bce0e2c14543218dc620b20dcc5450831010e352804281b31a94112409787d2183200bc7b50ee6217c34c88612e7227ec41e8559002e305c112860f2502306406c8771184a1ddc3c983bd012d036606c8636812f03143da88612e72217c4fd883d25021a8474e85cb2f4a12940dc85a30bd60d1404b40178ee610b430a87b510c211e442f86992e7227ec1128bfd178e30840a4800d10ee20a4612873b0f26307c00b8c19106e176c1f189ab0f924fdcbd28b78802f1dcc216861518420034414873b183e1c84b9c89fb044a2f1cc4b8321181a005c101442d8c2a1dcc4fd85590ef62ff45e38c1d102605243cf83210406175c271878f183a080c3fd86d513f62f1c5fe9739107a03149ac842d09fe2cbc80b8dc109824124a9f97fc8f3f30744fd8bc717fa1dec60c804f16f262d43c7cc2510ee30823bdd73904491dde60e8e1904051dd6346820287c7494c9808c2481b3036432e83e3064d18de2f092e90cba0c9c25286430c6e47841d3962c8ee71a1cc478bfc8643178c41e85590ee62144c5a89fb109a4c040e6832108751dce6128771984221dc5fe42df85be2b542448c0085bf120c23f8ac684fb0b7c13e476b8ff64a842ff45d38ba6325a1b4c2031a1e32c464b411b82360da40ec476983be07840c5951486b30d644ce476583320dd422a95712a91124624892488ec705c493a81508eab06243a046398d7a0bda2a8c551017501be0378638813b01bc04e42e380de0b8a1c6c06f0719042603781088ea701bc8b8423f80de08fa3a5c06f31a51126037844886d701bc1b5438580de0e123a3c06f1d891d160378b92816301bc058474380de2a0a3a0c06f1a911cf60378ba68e7301bc3ef472b80de2ed238fc06f1cc5094e03782528e3301bc6df471580de36f208ec06f023902be03780ae8e2701bc6d8471180de36b2386c06f1b3d1c2e0378d9c8e0701bcb70470180de364a37fc06f1a7d1bf60379428882b01bc20a46f780de35ca37ac06f1ae11af60378d6c8c1701bc6b5440580de4722018c06f00610206037808086df176410140738f121012037ca93150a1c4c92187b500de01cc3b4879b06de4a2a2e7ccb90375164e3ca9862894b08dc21241b7836e5a5205dc0c5105a2184006801d094a02ea20ed80526c50c6e2a28011083a4a4c18d917a8adb146499f43558d7e0d52262c7a50a7616ec2c9401b8036077225cc3511059107605b84f5097110162ec853d266d095e0cc85db06f212142b688470b9d0886077811283af178492686bc83a7)) (q (ReplayFast.packedGroup 6 0x36e472e81c5022e0f641ef8ddb1c560a6447d9271025d04c61c783b3026104be69b81d11d16353c04380a32d12156473d839526920d02096c3c100b6015c03386db0db21b5c0968db902de365c0978e2b053223ec0e281a4825f04bc0968db902e639740b78d970782018402d80571a6e1b6c36c86d507b60b1c73b81c503a23a2c6ed8d4f03fa0454043887d1106227446388d32bda5a24051815303420bbc73d85590d22185434686b90c120c3c5758ae9060a5b4c143412f825a36e40b98e5d078204bc71582c704a504be0b78d9700b6015c03386db0db21b5c14c88fb11fa22b40978d75042a06966ed811510fe067e043819d83a2353a097c16f1b2e04bc0cdc08b02bf07146ed413184f23842097c1e52d6104b61e0806100ce1b6c36b812d03ca084c10d8ddb1aea022c0978e2b053231d4060412f825a058469b83df07ca39740bc8d97007e4ea4b63412d8782016c02b80670db61b6436b812d1aea04bc085811f022e376c6cb808b02f221fc72e88fb07be0a64715412f878201a40338d370db61b6436b953d29c618543178e7f097a14344b38901053204ba096c06900ce34dc36c86d701ee04b4a9e94e30c2a18bc73f84bd0a1a259c4808125025f38ac1ef83e51cba00fc0bc8d96825b01a4033816d0db61b6436b802d004a057c08b80dd1b2e16140bc8e5d07be38ac14b890312d2142c73f83b90931049636d86d7052d028607b8d64811321c45ac4073a4864c043cd8b5680e3227cadf4053a81609e2018c5f929050016002925500a600c46178575185500c6002809d1a461e1c0188baf19b601c40cb807301122d2a039c1970d1e1e1c22f938b13f2283c3ae853f12124bb4662835b188501c666d8d230d1e1e1c0188baf0dca2edc9f680731096283448c8b5f04e601c45e9942f188501c65d78cdb1a462d7c13986e5176e1e1c34780731096283448c8a0f25624fb42ec86d5106e34e405080710d0e2f545f84071a7da1b945db8071285e3182050c2730f0e212c506891927da028455f942f15b1028621687212f820dc496c8d26811314fc4fc807388be2d7a018cd23106e1b9466d8bb70bb22ebc018800500e61a3c9c58a0d141e4ac4044842d0e42345c5f393cf0a2a33aa044ce5127ee2fc2039c841075e2d7a018c073000a06e43be8841075e2ebc3728cdb176e4fb498a81970896348c347884b13f2283c504875d256224244d393b116be1a6498a844b0d16123c9f687b705ce19bc3f892ed09ba0d5c8f8834d20ca0a8c0448b09037a01dc0d284a302be00c2044c2731ca22f6c6394073908200141d78baf0dca336c5db8089024a1a2c039887310f231e2039cb691a6a01cc05041258bb21b5441b812516d234d45f9827308be1a3c1b992d7085a54ec3908073279e33ca092c5d90daa20dc396812517b2270c43993cd16d504965948bf501431a3c21640898bb21b5441b8b651a661a1c347938b085a1c945068d2d17aa1a2c5f840719652140c5f9405398c2014c66d80050112672c5d7800519b6014c03880a124aa2daa050c00519b6014c044952f095e33ba044c07124aa34ca038c4270dca2edc3c3868f2532212c507890910ee2efc5b28d2b06ea0b6c693812509560bfa029d359069d001e3478566800b336cc3e8071000a014c5d785d90d1a1ff4271800701124d042ff408988d20b849ac868d09c61e2429e85d905de1c843fe86d5106e26344c492b112de4bfc4d393f327d615943b097e904d609c404f808701da065c19280a1263e45d445083710706258c47583350e3604c4044872310222fc2044c7890a7a1a3427185650a6a34c42b4873680e72abc6974005800a309a029c00500e2001c5d78c0b025e01cc37586e7025e1ff49ac8cab00a6222c508808880a74d6465581af025e1c843fe8c3b08b6212c5068919285e2f441c18491263e2b7c0d9983d18fa014c096412f8d1e0812039c005181601c45d787fd00e6262c506812f26b20224655412f8f0e11ac65540738ffa4d64655878700e61bcc4df8a0d0113212c22d8c3a80e717643fe8601073611a437284ff229100160388007175e1ff433780050dd201cc504808919064d646558c8b08aa212a044c073141226244b58007000a1bac5d782710dd200dc1ba807105de1ff4372853d047a336c2ec868d27d6333c20c85ff0aca03b41cd8537025e224493895ed01420224bcc412fa6b22a8a039ccdb175e001c0388005192e14f44d386eb04da1ba401b837505de1ff437286d5106e176434689e72fd223ac0cd819d025e067c310861b113601cc2ff898d131625bc50693eb047a03b4af68aa330a1067e0978baf000e01c40028c97134e5fa40ce819b06ea1ff436a88370bb223ac4f3868d0a7a1bac13686e9006e0bbc372819f00e617fc29a898d131625bc50693eb047a03b4af68aa311422534440889b0b0e1c1c287419f975e001c1ba80050dd21bac64b89a713ce1ff436a88370bb223ac09798650d1a14f4372881b033e15944b78a0f04b5067e0038537175e001413880370ffa1b940cf84191316283412dc23d1a45067e32c899b13721acc2de8292825f4d640384005975e01c400387210ffa19bc0028751033e320c9ac8cab191611544258a0d123230eca17812f17a1067e0cf80050eba1d445d7837500e20bbc00387fd04b6336a146c8832be1) (ReplayFast.packedGroup 6 0x1b6436a808f8a5e13a401fc5f71d1500560058e871a6e1b6436b86d507be0f9472e803f0bea00540c183951cf614bc274895b12a625544ee895f11be04e4749828b0bc212545cb81e51cfe143430c8e8f1c0e08d46fb8d7501c62c0a00ac03f07ce39dc1ef8e5d07ca002c74383c100ae365c9e2808f1252275c00a8e7b02723a4c16498f91c220e641748a0b095a390c6fb81850206020209cc6d70daa209416085370e69005600583df07ca00fc9e2808f12c2365c01a85f51cba3a1c69b86db0db21b5c36a84dd0a5e13a44ad895312ba23d445f80151c2209745ad828b25ce178c3058b97010639fc025850d0a1621f430c8585021e3a3c6ed822b0d95023e6cb85f51cba34dc36a88b711de0054708825d0516182c2f08d971d0e3a2ca068ddb144e023c0f140698db21b542fd84e8807f19541ef882d0017062401f8069001638ac1ef8e5d278a0b0415c82bd1d2638447218ea706da5542005c069001634dc1598139087a397209cc2b3056a3974b698e9280d301a400581890ccd01a609c83c10db61b5c0348e2b0532240c4b4803f0db2185431981610c6a3a3c73f96bf0a223a0c2c2858f1aea50ec27681d882730f0436d86d700d238ac14c890312d21b6409c86150c6618d47478e7f2d7e144474185850b1e165c6ba413987821b6c36b80691c560a6447d88b70092002c01f8d97006a062469b86d9144e376c087887f0116021c6ba8d4f04365f54745816f005a0e1c2fe8e7b09ee19a449f8349082504de16286f6825b18d473f804b00ae04bc29596f4814303c40778e831c860b143a0406987ca002c69b828b031201a2005c03f1b2e0f0469b86db0dae17d40508df70016180c20384cd1cba4f1473b813b095a3da41cc8e11025a0a640b68e2b31f23a4a096c8fb11f222dc46e80931bb659b474781f90495002e0508df70bea00fc6cb83c10db61b5c36a8e7b025a002c1ef81391c5604dc14c88fb116e2554bd38aa50216538c73f400b9cba39ec005813b014237dc2fa83c11a6e1b6c36b84cd1cee12b40a9818900ae1b5447d88f912aa249c552840b1cfe205c197413b9a6e0acc09d400b814237dc2fa818900ae1b6436a81230c5e5f540f281391cba002c156806b057a13a472189550e82237cadf8e82801718bc09197d5027217943f580a11bee17d401f8d97006a015c36c86d502e213a44aa895d117e024cbd38ddb0016089c44880e31ae905c61e086db0a5a14c42928e831d2639fc13496f90e2e35d47158cd70bba376a09cc12d03ca02846fb85f5007e365c1e086db0db21b5c36a83df1c5604dc14c88fb11fa22dc4aa88ad01265e9c2748ddb001e019411380c11ae904de15a82671d2504b62fa803f1b2e0f0402b86db0db21b5c36a838f278a0f7c7158139116a22ec47c8959053201ac27440a1807e34dc05093dd025902862fa803f1b2e0f0402b8d370db61b5409b8e930e7a390c0b8895d00ce39ec30180a1080e133470886bb1cba39dc1cc82793282282a0b8c1371d2617d401f8d971a6e1b5445f88f702de376c513862f02e239ec05084071c22005472e4171823e084ca718e7f144e185436c86d700ce14946114137826e17d401f8d9702da39ec033895312ba22fc0b7895f1bb604bc513416f80ae51a20b6c3c11a6e1b6c36b8603080e39741608153853204ee71583e5051504de2fa803f1b2e015c69b86d511f6240c45b88ef12aa25a40338e7b0c06101c72e80151c220284749812f144e51a46ed412f8db21b5c30a86351cfe14ac28640a18e7a5de475a82cf005e097c3818deb2cc901be15882b51c861cf474940678db21b5427583d70ab25d34741403f878234dc36d86d90dae1b5403380a11bee3a2c03791e9007e07442fa86091c56353c73d82990ac623ec4aa84ea825b108c9a9406780ce39740c48d37055a0acc15c8e2b1c2200fc25f80810c0a18bc8c540a180ce397408b83c100ae34dc36d86d90dae1b5403791e90bea181430484cd1cf639dc256803f1c560a6447d88f912aa23742748aa500ca39fc12381e529c500fe1f2803e80df062469b84bd028201a6317866680cf34dc22183dd07b20f7c0b0803f293218aa02bcd370db61b5c03380571bee05dc0bf817d02e2365c7438e5d1b7201a41e083d907be00fc7159457026101a602b8df702e236e40bb8d97022e05f472e817f1d0e01a40b68d370db21b5c36a8ef30a2e558c30a85f50c1239fcb6e8e7a80af04b402b80611b7205bc0e28d9680c3084c3704057825a018403486d91bb6015c72e818102f205cc7438d971b72382c68f8ef31d1e079410d86150c6a35d473f805b8b1e1aaa02bcddb025e365c0b78db902f63a1c087812d00b6015c034806702da34dc36d86d90dae1b54050838f0556086c12a8d7500de022c749887f10fa275c45a87350c9a04da050cddb025e365c0bd8e87021e016c02b80670db61b6409d89d511f221f40458d7501420494715413b825a5b7c749806900ce1b5c36a87350e66205c0a98420825f04b4030805b00ae05b469b86db0db207447458d4f010e04bc09d8db902ea0454743887d113a5a245478e7a827707446a78d1f03ca086c6ba931b1bba390c70882f9095104be0308067074e04ec09888f1114204ba0a9c2d1321104c636d86d5026104b603080670db61b5c1e0812d1d0e05ec0ba81811b2e))))) (q (q (q (ReplayFast.packedGroup 6 0xd472e87451ace3a4c71585370092023470a8d7501ab022c43e4063802a390c00580570db61b640c28da700c204141568ddb00c64ffc9b28d1f0c2a009408581211b2e00d40158e5d0e8a359c7498e2b0a6e01240468d7501ca022c8cc408d8db62a5c5f68e7e8057365c36b86d500563a4c1678ea71c22054c715402b804a185469b86d90dae14dc09c89d512be14340158e7e80c7002c0308ddb055a061400a8e430db61b5c10e821b1cee35d407280d5115a23f44b182971c560b1c7538e5d02723a4a00ac00b0db61b5c00a8107011a39740318df7030a369c380886d055a0b2c7498e2b1c2203e4743813913aa275c47c88ef053205b41e18d971cee087468f40f99b4e0b2c708800b01f24de47799353043a5b1c6cb88171cee17d4257840c80c7005400580630486044209dc2b902da514cbb441119de656440f14063802a023472e80f900c63a1a07cc10703121d54380886d055a0b2c7498e2b02763842046c2d102e9018e00a80b50c2a018c06b85371d261c040ab81550119035e02b801e811b0fcc6cb80150016015c69b86db0daa01ac2948e7f0812134474794c3011a38440b6839911de516c46f85f5063a035c1998d74811b13442ce86f92cca15ac14740638c92005405a8d970c2a34dc4d1899b11ea27744af81391d261c04031806b0a5205b473f8e1109a21674b32967d0ae1018e6cb8243002a1b6436b808d0a1a018c0748e7f02da353c268827b1c2102d630a810700ae060c3a58701010221b472e8e93055a0b2c7158e1102763a1c010c8250a6e06fc09c4015802a397401080f9016a18546fb8e831d0e14cc078808d9d0e37dc02b801f133e023205ac0211bee3a0c078800b00ae1b6c36c8ef31b2e00d405a8d75008a05bc085811f1bb6022c0f4811082df02d46ba804500163bcc6cb8035004237dc74180f91d0e14cc07880151cba015c0b581e524e6015c69b9775112a3a4c15c82b31c220ce471540b580163bcc6cb80211bee3a0c07c8e870a6603c400a8e5d067639dc0b7816b016a39fc06d933882df12b401a811f066e376c71581eb00920acc71f4137813e5bba096c6db0db2059c0b4810b03ca044643e8d0481f300846fb80151cba3a0c0058d37031203e474982d31dba1bf46ba80ff1a9e121c36c86150c6618d47478e7f096a539cb5f40f9831203c400580570db61b64160853501f23844165808106be03fc6ba8d4f008a00cca628085025a21f4085816681f30b040058037025a3b847798ddb1b2e04440b64021802a397400586d70daa03e4743873d0dee04dc7498021059638ac708813b1de6365c0a9c399296904ee01b86d70daa04bc09685b512cd03e60818185002a397436d86d710da020471582ad05a63a4c09c948d13a900561688015145502d67438e8301e2079411a8e8f0c32014200ace830016015c36d86d901be040c07c80ff1bee35d46a78045010a00cc05a8e870a660054443887d0216195c0f29324816b061c0058d37016a365c3048516816b00cc0428045030e002c02b8d370db61b6436b83131d1e2c4cb368633046e376c0b38e77021e103c016828d1cfe147c2fa95610d8653c200ac06b01fe353c07c8d75010a040c6fb80df030e3a0c00580151b2e02d4747931b1a6e0e3c21281e50456555c6ed4015801634dc36c86d71a3e3bcc0f28615001e0e9c1958e7f0a1a539cb2f400f83ca47a42fa901e8017015c00a8e2b001e061c1ee8e77027639ec00582ad0562390c37e810301f203fc6fb8d751a9e07d46fe400b82a6365c01a800f030e0054715804900163a1c1e080570db61b6436b8299120623e4480896902de0b340b98e4302ea3a0c29994c51126353c06f80f101ce356c6fb8d751cfe086ca1d85850a1505d60838a2a82e7003c0b782cd07821b6c36b80151c560a6447c88dd02a6365c01a83dd1cee01240058e8700ae5e447418da7145637dc08080fb0962353c6ba81f532ad05be1e086db0dae0054715829911f623bc09d8e7b001e061c0058e870daa384411d82ef02de14cc29b8e831d261c0416a8e4306c60be46a7417191de49c436a86712d9a353c2ac867282df0f0436d86d7002a38ac14c86d5001e054c48189bd1202365c01a813b1cf6061c024800b1d0e015c44980df0e8a3a4c40f873482a704ec73d800f07b2005471583c11a6e1b6c36b86d5022e0e548f494bb071e384415794588277003c00a8e2b00163a1c1e086db0db21b5c36a852f02de365c08b813b055e3844a5d85f502a613a20b7c00b1d0e14bc00a8e2b07821b6c36b806902a7256c480829c801f0054715800b1d0e0f0436d86d71cba0acc14c88fb12aa054c6cb800f1cf6029e2978068801f397400a8e2b05660f0436d86d7053223ec47781531b2e05b470893c500163a1c48189bd02723a4c45b927100ae3ad437c977905de00bc27d96650bea156405b81331a9e003c053416d8db61b541cc827882a7002c7438e5d07821b6c36b80151c560acc14c8903137a04e474988f911ba23ec9388d37030604ec73d815323d2181c2668e7702da37dc0e281d11bb6353c019816f05a60b3c7218a2d1c2105be1e086db0dae005471582b305322404024800b1d0e02046d380df0d923a0a0b6c057095a4a7c1288e4301be0b4c37e4153875a385a09dc3c10db61b5c00a8e2b053223ec4aa800b1d0e) (q (ReplayFast.packedGroup 6 0x14a014c0011cf60094743852f001237dc00580570dae08d46ba80291b2e3bcc30a863d003f007c73f899b12be0a22012c0091bee000473d80390016015c0c480250b7e376c0258e8f046a35d402280e3011604b2025c189001600942df8ddb1bee3bcc6cb8167021600240f280011cf6015c0258e7f275e16141a980db1ae9012e02b86d50dbe17d43334025801207946fb80011cf61b6436b86d50c2a18cc31a8e8f1cfe14941448961129a255445689bb09ce156400a8ddb004a35d41198e770096215c359404b9cfe16142c3973d1d050096071866a802b000473d85250dae0a244a680091bee089c1148d751cee163c3e840099bee002c0048e872c6a2c4c6ed8e8f03da0892004c00b1a3e365c0008e7b00ae14bc2fd806912aa25744ce88bf0ca6024c30a920f1bb50006004800b00024d9409093ff1a6e17b41454001802a390c02b8df70002238c393400180120004741800b0db2259401293791626185431a8e8f2d7e39fa012c9650016002468f8d971bee00d40008e83002a390c02b86d90dae3a1c29980251cfe044c2868e5d0c2a54da012c0011d063a1c2998983004a002c0048d1f002a390c025861526721614502404b9d0e365c6ed8049ac6e3a2a012c00b0012347c6cb8035002a390c0008e8301e6015c03093272c6a483c6fb8e5d1d0e185415e853301ae268c4d088f513ba2e54910816d027239fc0248e111d2638ac12e96da8013005472180011d0603cc005805703ca00240308227045208ac6fb8d751cee3a3c2588a59018d00260f280151c86000474180f300ae376c0048e8f043e08d411b8df71aea39dc2588a9e8013376c0008e8300123a1c29981e50016015c69b80251cfe012c10d8d750b1a031c2a588ad0ab2267cb6685f50ca61854272404b9bb6009473f80011d06002474386990a66079400a8e4301e6002c02b8df7009608cc6ba83ff0b1a022c6cb80c31de622b430a80ca80973a0c29981e51c8603cc02b8e770962093c470899f003e1854c5d9338804b000474180091d0e14cc02b86d92f1218644af899b003d002600a8e4300023a0c079800b1a6e06240128df700c6376c0048d97022e3bcc30491e92ac618bc28b84bf1cfe3974708804b0a4e3872031c1e500023a0c00586d92cda047c77082271d1e558c30a8d751cfe5afca738a24801300d40128df70312079400a8e4300023a0c0798057021e018c004808b010e35d46a78233127e39dc15684b1244658a429385f515da39fa031c10f004a37dc01a818903ca005472180011d0603cc00580570db61b640318d752b7e58a446e85f510fa012c0248e7f1c564ebc57680d10499018e0008e83002a390c02b83ff0c823a3c11b8e76804b07940008e8300161b6c36c86d700c2087410f821b1bb639dc7478d75081e01140458e7f018e558c455810b022e21fc01a8d9680030054721800b1a6e000474380251bee369c03082ad1bb60aac0f2821b1aea039404580c1115a253447888fd024a38ac16382c3059239747088e9302da04bc7798d96804b0004743800b1a6e0aac0f280151c8603bc0008e870312002c02b8d370db61b540128d971de61824317851723d239741c784bf057a0924bad8e10804b07940128e7f0096005472180ef00023a1c0c4800b00ae00d412488dd12be23e403185f52cd63a3c03f81670b7e04b40168ddb1c5a021c6a7407f83121b6436b8615025e14342888e9300d6163c0928d751c560b246e6406380ae079412488df116e23744af818900161b6436b96290126042c6ed81672cda089c30a8e8f1aea163c288402580023a1c0058d372ac6288409181212f5d000600a8e430016015c0318df701de009403f80011a3e365c04681871cba0af426180f90ae6044c73f86710bea04ecb348e110a6e12dc749411381de012c294811281f300547218063004a01fc000808d030e397415e8df701de015c07c8d75026e39fc02580790c3215f4747413781f235d4031800b004a01fc0008d1f068e2a5a07ccd4f002a390c031802500fe000404681871cba0af46fb800b1a3e03bc02b8045026e05ac30a80791cfe1344a338e8f03ee089203cc6d90dae14a403c408d8016347c04091e50202076203fc0350066365c6a7818302020202000c0011d2614dc00a8e43057e079401280631bee03bc07c8e7f09a201fc0ab808101f635d4022859a80ff015cb7c8d75008a5bb2000c0631bee0054721800b1a6e01fc0008e2b005639fc04680f9057a0adc72e8e11030e111c243408d9a6e00d401b808d1b2e3844088c02f075a5de207cc04b03ca03bc00580570db21b5c910888711c6257c28686150c323bcc7478d97046e39dc2589948811b00dc0198e1104f6353a015c4d10b3a530c01540018562000203fc1e5002a390c0318df701de002c02b8d3700d614a473f84d10b3a530c0158e2b024a23e4682402badb61c5c1318595053d009600a8e4300c637dc07780570db61b5c03e807f055a00940f2808d1d260b547538e5d1c56130c015408d83ca0ab407780570a6e000471582c71cba130c09c89632aa900060f280ef00ae1b6c36b80011aea08cc73b84b100570a5cc21824e8003012436d86d7052e23e447e8887115a00040604025855a01fc03e80631bee0054721800b0db61b648f2816302d2347c6ed80250216048430a8d970056) (ReplayFast.packedGroup 6 0x23a00ac00f0db21b540228d9700520054274402980b63a0c01c8df70326041404082ad008a365c298852500523a4c73f88fb0ea652dc47780639cba05b4708403980b63a0c01c803f800200fc6dc4039808a365c02d8e83007200046dc804700ae1b540318e5d032a04247a18e43102e209c0778e930f8214c41b04063808a365c00780011b721b6436a8e8b0bfa13a455294631e7214c473f83c10792185474991a91c55016e0228d97001e1b6436a801507ad011600780390db21b540228e930a62139c0338df700b6397403180011b72011c02b86d70daa042472182bf01de01b44de80698f821cca02dc0671bee1b6436a800f008a3a4c29884e7031e00e40008db90dae0b0403f8e4300b63a0c083874110da0b2c7158e1110420aa439a89bd1205019e36a86d9001e0114749853109ce07440344045831e003c01c86d90daa0114273855900ce3a0c3808e4300de397403f974d1bed01fe0008db9008e015c110406f80ce3a0c36c86d5001e0114273818f0e720404034ce8b0ac6353a033c6d50db2003c022805b09cd018e741805b8aba3a2a022c18f0db61b5403580650a5a14947418e7f0e02390c0128df70052041447d94b711de384413b82f9033900960008db9004a00fe0f381ef03e6376c6ba977f1d1d00960128d75201203ec72e804111f21662012c18f0e02390c0008db9004a1cac7538e5d04ea38aa012c6db0dae04046a780251c56171c14b40258202353c04280011b72015c38b80250b0a030ca4e927b0b323972012c7172f02148401786152db60f042a38150801f00e40008db912b6254c4aa895d120249ec46f88bf001e37dc012806b00ca14bc29685310a4a3a1c7418e931cfe00fc6cb804101f604046ba8d4f03de318a01fc8c1000236e402386db0db2043401f887d03ca07bc0418a971ae901060008db90db61b5c0c7872b1d4e39748bc8e2a807f00046dc95ff173a65241e0838f07ea5b7c72e4025801e37dc4a988c112ba00e40008db9004a3a1c025805b1b2e063c02080ef01e2028401f8e431d0638ac6ed81090b823972020c05b1b2e00e44ae80251d0e00046dc804700ae01b415680411c860af415f82b71cba3a4c7088827076656c2020c0011b72011c02b895d007201b415680251d0e016c6cb818f0e823a0c020835f1ae901060128e8700b6365c0c789571142254c4af803900c239fc02280ff0082353a030c6d90dae1624285405b92ba22fc0008db900ae111474540539a6e0af415882bf056e39747158e931c225b7c12e96d3074a182c145404b800236e4023805703de07c46ba8e770676390c077806d05620d147154025801e37dc4ae88bf000236e40128d97021a17ecbd3403f81d2072c6a740258072254c4ae800f1bee00946ed800f1bee255c4da8955133a237c02b803f03963a2c6a7856301d2094434b8875252d009646080011b72011c02b86db0db20bac0f381150602185430f814b10fa3a3c73f83c10116021c6ba8d4f0b5250ec11c8e77079638ac19b91a91c863a4c07782bf00d9003e4a98039001e009474385fb0016365a012c95b120200a44ab88a112ba254c01c80011b72011c02b86db0db20094741804b01be040c07b80fd00da390c6ba8d4f00de0af415b80a5010a38ac72e8e1105de21f435c810d1b2d012e0128e830326256c480802912a6257c01c80011b72011473f97231d1e0024b59404592ba256c0008db9008e015c36b86d51ab60ab403680e701e635d47218edd10da1c2c1658e931c5639742da8e10804b064c4ad89010052003c2fa895312be27740008db90dae1b5408280810cda5b1c15688170c2a1cd41f88e93004a39fa014c0011b721b5c297852d0a6214947438e831d2639fc0c98105004b3a9c3a994b7003f38ac72e82a91c21003e4ae88bf000236e400794831b2d003e4a98039001700046dc80470db61b640e881c51a9e376c043811510f900260008db9008e1b6c36c82190446376c6ba811501a9000602b86d90daa002c0008e7b003e365c08b8ef30c2a002473f95631d0e14bc007955d09d1003e00f8d97022e002c0048e7f2ac63a1c000803f1cf50026004800b003e365c68f821b1aea3bcc30a81e5001e3a3c0308ddb000239ec36c852500b603840ce401f801600240308ddb000239ec01c86db0db2043c012821b1aea0114045887d12a6007a012c00b001201846ed810f000239ec02b86d727fe1854012896107e239fc31a8e870bf652ac05340258012000473d8955003f019c00ac5fd1d15003e0048185000239ec00586d7043e1ca468f93ff162639fc6cb86151d0e14a4144964d00d10026004800b003e376c114822b1cee3a3c0128d971de6003c30a80151cfd0096004801f1bb608ac74782271aea000473d80251d0e14bc6fb805700d2255446f831c803f000473d80251d0e14bc6fb801f1b2e17ec03494a10125007e0008e7b004a3a1c29780090016015c36b8ef30c2a00a46ba82331cee007c007c00b1de637dc00780ef01e2390c05a8e82801f002c779863b0c2a000473d80251d0e14bc00481e51bee015c69b86db0daa003c1c784bf065638441d38e5d095a0ae4bad824e8053002c779861500523a3c0008e7b004a3a1c297800903ca37dc01c80571a6e1b6c36c86d5008a038c007838f00b639fc31d832b097e0e9c7088e5d0572))) (q (ReplayFast.packedGroup 6 0x38446a7818f0c12072c6ed81e72d7656fc30a88e10cd2258c40b84931d260eb421c40039d0600246fb80f1002a3a1c0078e7b000236e402b86d9004600e474780031b2e0434b1482490bea237446f88e312be23044778983062256d473f861500a5000e74180091bee00e474780031a9e003c73d80151d0e00046dc8e8b1ff6011630a8e0e80730144022822f044a008e7458051008a00246fb80011b7207c473b833b1c860054743800f1cf607cc74789df0006353c74180570ac2008c6cb860902325f5c3938d3711be49c405484bf1c21008e0048df71a9e3a0c2b080f1001e39ec0008db900ae132401188df11c649c445b8983060e02a45ce816505de38441c78eb51d25000e02280511d0600246fb80f1001e39ec0008db9008e34dc0e580f51b2e00e40f281f103e650ec73b8e8f068a0cec1a480032c5e38ac7218f150f2e39fc15884ff0a4e17d436740399d0600246fb8045001e39ec02880151d0e072c6cb80011b72043404a80f100ae56fcb1488dd11be238c2fa88c111de260cada95ff0c2a00e473f805389a24ce4b6685850ab24abcc26806b1d26521cb69806280a301140048df71d0600046dc8d7503de01446cb810d00b602146a780011b7204340048df71aea07bc74180f1001e39ec00a8e8700ae34dcadf962911ba237c2fa895f118222dcada8b9d0c2a0e3c0308e7f00a61992030c52700c1014e99c91a32d9a557ca2691c10b4e59bc2bb89e1061901460048df7000236e40f78e8300ae072c6a78e8b00e25c2a022c0091bee00046dc8ddb1d0603c400a8e87001e39ecb5d86151c1e077201cce83001237dc02b83c101e2005474380011b72011c36e82ad00a624fc721819506760cdc1e24009801e39ec00a8e871d0600046dc804700ae1b6c36c81930072376c08a80091a9e00cc076808710fe21f445a889d00a235d407b8081055a01144488d970a4e5b14a348f1f1cfd01460008db9022a07ec02d40458db21b6c0008db90072376c08a80091a9e00cc023808710fe23ec74180ed002a3a1c02b807d055a224402085351d25002600481d11b2d00260078e7b002a3a1c745870301fa00046dc80391bb6045402380570db61b6401a80450bea04cc14688b5117e020c04589b71aea012c30a80091d1e188c34a8e7f0ab263f405c84410505002600496b4809700046dc804700ae1b6c08a80350db20a340458d75026622d44af80830dae3ce4b1581e51d1e4fd4b7b80498b0a144473f4045801e39ec7458039008a5f7c27f9349109e1a2419f4045801e39ec00a8e871d161c0c01c81930dae15dcb63866d2a0e214c0948a228073014400a8e8700723a2c2fa80011b7207146cb810d03263a0c02380570db61b5c076822d026635d445a80f711f20204156829728c238ac29a8ea71d2500e600a8e8700721854b634039800236e40078e7b038a365c08680351d06011c36d86d9007227cc461887f008a39fcaaf96cd0f2a071c6a797f9010a5ca46ba40458db21b5c20b40399d1600e40078e7b000236e469b8e8f0412082c6ba8e772e520d0c3db8beb2e3613449464039802a3a1c74186d90dae5b1c0e386311a9e39fc07685610a4e03342868d7512be5ca44be96a2802b00046dc80151bee00e4086811502be365a01cc0151bee01140338e830a6600046dc80470db61b6401c80491bb6012c6ba80d7133621f4042805080973a0c00a8df7008a00e40248ddb0096365c02b81c72e52353c2c28e8b01da14cc2fc84f08093012c6cb85330091012e0338533001e39ec0008db900ae07146ed81fb1aea002c4cd85f30cee012a033c035006606746cb4039808a00546fb8e83000236e401c8d7503f6376c7458057038a365c2fc822d00a3071c6a74045802a37dc74180451b2e00046dc8051022a057a028ce83002a37dc0228d9700a235d401c8067038a067c6ed4039800236e430e80391d1d019e0008db9008e1b6c36c8a471186019c43f40519d0600546fb80451b2e014402d80678066067202dc0e7001e39ec0008db9008e015c36d86d910fe015446185850b12053473f861526710146022819b1b2d01160078e7b000236e40238035021a014474780450c2a187c01c8e7f1aea4ce4073858500aa02140458d4f038e376a02ac6db0db24c1a022c0011b7214cc0224051800236e40868533001e39ec36c86d70c3a31bc4f989e300aa17d44638e7f2d9a260c2ac97771aea208c025c81f1cba52fc74940159d0614cc0008db901e200546cb804b1d1e18740f9805a809700d40288d4f0096019c2fc8e8a80cf0004b4f8db880b700046dc804593e60114465404b800236e40f281ef009635d44b4943b005216a473f4051800236e401a805100b607bc6ba80390089016e0008db9021a00d402380570db61b6412488dd118221f44f98085007235d2028c05711ce012c124404580ae091200ace830a6600046dc801503ce07bc0f88ddb1aea39dc19d8e8b1c86072c6a780330ac21ac40254039801e39ec0008db90c2a187cb138e7e802b005474140298db21b5c30f850c802b03c429980150052080c326868700a219240078e7b000236e469b86150c3e39fc8d1955f289a5484bec86fb08e100a6112800f1cf600046dc85f5203e185430f83ed1cfe1b1c99c401581e214cc0008db91d1e1874028400f802a3a1c36a86d9001e) (q (ReplayFast.packedGroup 6 0x490cc5a935908da4c043b08b81166e2ff462b86ef08f22182028c9bf2799012e23e952e80931b1406940478d3e204c4198257108a0102022c3790902176c34f81992792235c0dd400980121832020c379090a176c3ac803b0bb6550200dd803003500fe1d1828a807304641a0403792124ac436a82db08a645dc9e692ed0b621eec2ad98f480671b54271853d0f120b6c2ec883907d609cc09a89c3327221644d740318bf2080a016c94b09f100ae28484fe80533e043e28f98804b21dc4348b8880471b543fe837319f500862a4823f0cc64c2200fc83b107a0d3a00cc2db0031005641c84d4802702dc224400f90820e2a005c837086500263318080800720b439e882a8003000c0048d9700163a1c011800f007e37dc74585f90002353c0e3804b1bb500060058e870012365c74585f90006003c01f8df7020a004c01180011b72043400a804700ae1b6c36c86d700620a3445a8083010a257c6ba8a9700920372009c1e5001f00046dc80091b2e04340058e870046291c46180011b7200246cb88b700163a1c0188e8a8017003c0058d750b2e000a007c003001635d407d800f1cfe00046dc80091b2e1b6c36c86d70b0a168474786230a22259c4b48901119627cc7d3820b1bee39dc0c9834501026444715400b801e39fc0058d4f000236e40048d97021a005400180470db61b6436b80e1010a221443f890112c2004c2c280550a22007c285803f02923a4c0358df70532064c0828ea71c55004e36c86db000236e40048d97021a0054023800b1a9e021443f88ab18c6000c0008db9002a00246cb810d0016353c02386d90db6021444088a1007e37dc2539684801f002c6a780011b7200246cb810d002a000c0078e7b008e1b6c36c84d12d023a3c010851b0c2a004c6ba80850412499a009c025001e39ec268800b1a9e000cb408e8f0042146c30a80011b7203ec2e68559002607940ff84ed1bb500960058d4f0006003c73d84d12d023a3c01080e9249637da009c0091b2e00046dc805713e60efc461801324e237dcb6297291bb500860008db90012365c08680150006011c2c2859f1aea0384042820900a9007e36c86d70a56142a005c003001e564473d4009801e39ec00186db0daa00840c786090052002c6a785730202002471684ff01023844016965b2fae0bbc9c6827728aa0102005c00f1cf60084304818f000600046dc80570daa002c7218109020e1d0443682cb003e39747158e1111f624041e488ef119258c4333838f0c2a050c085814e80170094032800f1cf600843048015000600046dc835700563a4c2958e7f09a25b34b4085591d1e00cc44e92710016237c0098df68067000c0078e7b01465c240438d75034e376a015c0290042063c36d86d5005622c4019808100820b3c47d8e1111de191a015c02500ca00a40078e7b0042182400a8003000236e402386db0db2240447a8041020a03ec6fb8d75007e021401588dd006622b4440810b2fae04c472e84c308c900ce00181051bee00fc07d8c631ae900ae00180290042240402080fb1aea04146fb803f24f6318a012c029004200540078e7b000600046dc804700ae1b6436b802b12be23e400f8e4301d6224c4ee80331d2601040828df7004a39fc022850c806700a436b86d500d1007e010818f000600046dc86d70212041c3a0886d0596007a015c029004200540078e7b000236e402380570dae1b544ea888701d203ac6fb8e430e7a080474988170e6900a60078e7b004218240c78003055a1d0472182bd057e0adc72e8e931c221be455040219d0e00a40108d4e805300cc0118003001e39ec0008db90ce207440e58e7f1bee376c2948675005100860198003013e00ac7088021059a00da010c033005638440078e7b1a6e39740108e930222521a010c02300ae008201bc18d29760464b6881de8057000c01582b70572390c72e81070e9500ae011805700563a4c29b80211cba00dc4d096f0806f00540008db9008e015c9108e2701be1d2c721402b802a000c0008db9008e1b6c36c86d7006e39740158df7020a062c0e28ea71bb638ac08a8087305a0aa2015c023002a000c0078e7b000236e402380571a6e00fc07480790ec639fc1e083c9005638aa01bc033004600540078e7b000600046dc804700ae06343a9872b0e0237dc06f8e43007e01e41248e7f02e2237a019c0230006003c73d80011b72015c69b86db0dae1b542fa80371a9e00e46fb803f01d200cc80f8763049239fc03585370782237446f88e1077e1344749802b11f223bc4cf85592cca38ac3288e110552205c13c8e5d071e191201cc0371a9e057c0118015000600046dc80470db61b6408a808710fe230c52381ff03f63a3c2be8d74806f17d401180011b72072c6ed803703a237da011c615004500deb5d80650cb500ce29495670051008e001800f1cf600040118db8802b000c0078e7b000236e401a80370066017402f80591b2e38446a781d11bee00fc0048e87002a17d406786150047187430f8e8f092e39fa00ac00f1cf6000c01a8d97006e38440198d4f00123a1c08085730dae29fc0008db90ce235049a484ff284e39fc20286431d26187c72e9521104a29d2004c101031e18246a080808007003c73d80011b72015c69b86d70daa3a0c00a8e87001237dc0788003006a00dc019805d1b2e) (ReplayFast.packedGroup 6 0x794c45847924aa62d41018079010a113cbce8083171501f60268655041a185401981e5311611e4c5a935916a62e9467a81a9010901a601986990d3e1aa48e58cb280ab481403e404f93ce26b44b784e307de64e2026d8b500d201e49ac804f009a02245af404d809a0154039d8c11841015603c806901020134027887108b200cc67f8c27106e176c23681590002343c98a8be7102601c2026c07900d2013c04093590066109c039823108fa11ec23f822519fe2d7c5f385db2602343c02a804d1a2e056c65e407380f201a4027808126024d6402d887126b22d7c0d48d0e809f020492a92430ec2217c34c80850ef63e8423c885108964c049ac8033010627ec0398b53009e2c92042c85108da495403e408380660b6c0d48cf514d23232040d35900662ea458d8ba50bb601bc02f885110520c8492a924326023e8404b844b08da0b545c5876108f204fc5bc885f30fe0b6c34c890b044901be0378ba880d3014c343805d00d101e603580790caa004462d40798066314c0359887186a176c62d8011040601e4630880b1e0e169434e89ab08f2264c23385ad013501e6035847318b600441019887186a00cc629820d0d3e3864c5740718ffa635a036c2cb2901012e01b8b84806700cc0d6884d316a00cc8218071040601b4025806b00f221c465b407980d64d6403c8b1b076a2d3a03cc47f10e22ea468c8ce480e3630426d806d80662064c608c27009632f4630803326b2410c5af8ceb00da62d45d78d1d3056015621480550e42525c68b406da6b22d7c6308d1d00de318468e8be708f654bcc154051874620b2019c033006e01c2019d255316a01440198ba910e22eba019c05131824d64112803300964c0403c887100da309a03ccb59192234746108cb70d5a16aa028d8b500a201e4343805d175101e6029805180a2012cc609359316a089401988510896490cc4a93010ec21df403c800d017620a439082d500fa20e40408b1b00e62d3c1ba86d50ffa27eccfb8b250876170c2eb820281030b6c1ad808100fe0c62040cb8d035232d203fc8390f4a14ec3ad84e080fb005c603407998424c045ac8ba900eb06a46844051b1824d64c5a80330096266474e831500a201741ba95190d0e461c9808e911daa3422028ce9d089e0c52019c225318201d40198051006e11f42418c2680eb11e47d040338066012c368840107f101ae01b8b8080a3014404c4033806611e402598c100d60fe43888853004e0a8c17287612f9501ae0198479321900ce236803332060fe202cc6ed17c100cebff846d044a01d4019847300a3014402c806a80eb11e4025883b10c611b41fc8075044a1a0c1fc8479009617543f585e92a9601e403e8c4308fa304203ec47900fa11f4613407d89e63144639806b0a0e1ea42b7407988f2120c2448caf006e2fe45fd8b73183e1eac2bc40758ef21db42aa85532e4e1c541b385f1051501ae01b8b88809701ac0258071b16a2e0200ac5d70ff60052035d897009601ac037c871316a2eba035c04b00d362d45d4404b80c6012cc4b98c1184200dc980935900b734745ac805b1a11012ec4b806b2b4a4d6401b8069028a4c045af804b1a1d01b65af952f1a1d01aec608069312e309a034c871006d019e67388711a2101662448b7280a3016455c847d16f500ce02e803305be01445854061a5d2616416a813e80a3120c23e8c2c806f4d6459b8063006621449808fa118b611b400e8c5708f201d45fe403380c200cc1128c61260201a402880673186316c61a803718ad019ebdc879912965e6c2a4923f039e2742028cc610066089462d8c530d4a630c034930118c200cc11280513189015e3c980672d9a189a019cc61006601b4030837510724d6459b8c5305b661dc82195a5035a184c2e58c35189a30fcc0c96950d0a1e4440586a70a76080c2ea8ebf0ffe253a019c06d00c2018c630803300ae31640358c4d151219740eb406ba6b22cdc62d85db009a62da02bd359166e018c62d878508a60dd441c838f00ae313440585db0f6220c42d78c5680af4d6459b806318b61e142298a8900d61464b078057187d00ce101806f18c201b49ac8b3718b61e140389359166e0b6c2ec87ff06ea018c1c780330a7a315c40487af18b101be9ac8b3718c201b41ba806326b20e3c16d806f04061ffc2ec8c57187e316c29f8785101228dc62c406f80de01c692a8c3480df00cc101406d97fa11b4c25406b82c264a2030c06118c24c0434c806326b201745298a4f166e315cc608bfd06ea2864229806b18b2024462d8c4d0f46202c42d960f22d2056c92a8e910a0230fc61a89730b2101ae9ac8b3708a60b6c1ba878b0daa20d403187a724aa3a4461a89af0a7a14ec62995a5187d01a69ac8b3680cf1cec38e955123e5018663098c118b64c041128bfd0d32019c028c7a326b2017449a923b143a463c5298b3718ae01840284067a6b2631459b4065807a07345c1406380ba1a1a030c2730f161ff416d845306ea24dc49a92b1121224648bb92ed329e23441d08531057a0d9202ec4b32e72630402e8c5b26b22d641128c2108fa5ec4c73405f803a2142020c8370081017640b805280af1eac02b405b88fe06a201bd8c5006e24da02cc47f09062ac202bc2db0a7e20d4a8c875b247628543af4055b27a2714728405381561a1c43c84d710a2)))) (q (q (ReplayFast.packedGroup 6 0x6dc04383c100161adc05699290d6e6264c8182291cd102ce1aa800a814302845f040b18d5232da056c0a5040502ae038809716710266a1d8098800f0664003845506ea1d443a7843112765f42052c00b01563084052807118b627ecb9c92df17c2089434c851306f233948c886b719f102ae902800a814b002c4fd8c5b00e21a3c67c86931922002cae08ce50bae61e41128849014a11e42fa86550fee2f844098149240a0edc3da8c2116b20b6cc1383d50daa1b5c1488d092fc23442054d17b04fe02c4a8540a790aa002a052c1c10015028e006807c814327ec005409f966e025401e409b8e7620a204cc70509161b3204bc87716b102569f0920510ee1144610406180c22e0a00ac6d50029024e1c0837f0e1a13443a3409187521a1a047c6bd0b0100260598008811b2ff443b805a81170dccc224089808e339201fc83f30c200b41d8803f0cfe076a019c08900662cbc22e805a806711440194005800a1a02044c0050e91021e0028264810b00149634083800a0cc2040c005175501fe0028ef080fb00146a34079800a638a03bc00508c501d6002833e80e700146864071800a346a037c00518bd01ae0028cfc80d300145454067800a2a1a032c00517c9018e0028bac80bf001468a405d800a348a02dc0051849015e0028ce8809f001464a404d800a32ea025c00508ed01260028bc2808700145c3403d800a2d7201cc83f0bde2ef201bc1dd0322068a019c00516ba113c62f402d83be078c0938038805708bccfe400b869e00169ac800b000a2d62005c02d00ba1a1c005802b0066490c3b094a710be21440328202806749542fa802d006e002c002935900662d4c1068b4127864814597402d805a00149ac8b1a805b002cc43847300225e943b0885f0d32001401983e1040500ae015800526b22d3a005c00b000a4d640448b3680176774002d8b500560014005804b005a080c01e8ceb00861dbc5df803d19d6018c021c65d2662137441d832706e22e0c095844f175e010cc15403db182309a016c085009a012c015802d009e00f4029868700ba2e8201ec01119c900b6213804d1076178401e9887028211cc21197a5167a4dd424f876131fa00b432f80490d8a61ac15d96531a160772024c0331a96068a01ec04b009a00ac027868700ba109c019804901a600f46a58ba900be4cc49b881cd03a5013e4289243316a1d8442f804f294e0192027cfa108f24c04027835b06420fcc5cf8cef19c5013e03a8ba0809b0014101404b800a00ac026804b04060044035404d80a6316a025cc49009637a4627404384e61ff46ef400b801662d40358073175221549ac805d0d0e4c0402d400b800a080c008806e800b4954c9f800b000a17d401580331076314c66f8c87183233e43c8883905b6113c438835b19fe0834940855108fa32cc2e583f30a761e942dd807f0eb61c844a4897525be070441484cb0d32129403b83bb0989002e90280050066314c002800b0066126a005c03319fd001600598710009002e02180050bea00ac32a804f009a002c035404d809a0014021802b009e13642fa86552f3a089414093010bea19549ac806910e2016c5d4404f989a022c6754043800a01342fa802b041a010c626979d182d010e2fa8655001601acbce801680174d6441d84bd08225e9423992dd0f260dea002c04d0f2217d43ba853d0bb220dc9ac8655001601ac027806708b21ffc002806917ce1e4c02b83731a3a345c36b87a127ee20442d9937712da09ac9e882f2800b0134005804f000a01ac021846d10e217d40338ea90ffe1e4429e85d91a1201ac32a935900ae13640ae8d1080870134005804f00ce01ac043984b008501be438806a808717d43ba8225008621c45f0406780de01aa002c06b0bea0014033846d010209ccc9c984b01b1019e36a806b0bb220dc043844b00ce2de45e3880d00e1019e3fd86d507d20b6c3578b6e809f002c03585f50caa0134015820d018a5e740278c17173e11b442780ad19c5013e035979d2502013c033884f08da005a033d2051839013e0f285f50caa031470c86990d46640c5c6846d0159002e2fa804d0eea00ac2398067189a316c005820d2502213c61f8c570d46013a005cbcb0bea19542398c5b0f221dd42ec803318c21e8c406807917fa026c16d862d00fa002c3fd98ae80fb1b5436b8c570ada316203cc7130dfe06ac23c80d9261d019e2fa8473009a00ac03c8083010e0df404587130dfe01f40cb81ab036611e4bf480d9071a26b444592b11436019c438980132ba3422045c87119c9021e2ec884f10e234246108be10daa1fec2278730810717d432a84730f2214f441b8d1d19d62f9c0418c27089e0b6c91a8001126e271c5e487a50f42343c65e856d1a2d020e2fa8d1d0eea1c4c0cb97e9135a25bc03e8d0f06d22f2427182f280fb1e4c08e40798bea0134106979d00a901362ec85f50056321403c8c07186a113c16d804c80f330d464892050c4901366488871192e4a041068a1f18f500ae03c804d040662d4015930100d201f4040c871175101f601992550ba6126c9ac8f0710e226b45ac851d1a1101a60198cff000a343a015d8b5009a18549ac803310764954034884f04c211b427b831f005501a60268655041a01a492a820326b201f40408f6b1681020603e804d0caa083403486150066) (q (ReplayFast.packedGroup 6 0xc410184610b96013c29e80210102008c902806f0f02079401381992126352cc9d800713f2315c5c097fb006500c6011928100a6205c011992f044a4814037800d011a31341018047000e0244014402780aa008e03c8c60804301f4c65802100fe013c037820300fa07049028479011a009c330874d0046283a013c04f004201fc2c285cb0b76009c27f83fb22ad009e027802100fe01f4902806f010600cc029883f04064d8c14280312f52137462c828b100a2ec41b88c4d30a625b2011c04f004201fc03e9205011a070423c806f040614ec3d2896f31ea2ec459b84dd07f64d8cc4a89fb01063134c89802880430084c4a807c804301e4630800d0033178c008883f00a60704190843b06a24cb200bc0210e7637ecb6a8828802b017400a83c100910056013881900b601941bc8839002e015c013801b001a013c3c18225090a052401d85cb009a00d429d87a50d52010401b8dc5002a13147a4897712ea25ec19d88db1246107c81a821100324f6200ac0570292014c40b804d0d5212141bc881300d2019c00680bd00de005428093390b22414c4bb852f1246264c9ec862903020ff492f40158292014c35487a5090a204c41c90550c2e141c02f809b274e01cc14880150046080c008806280830034a9b882d00a500eec4b8026806b172c1129059241e4ffc107909121a207a47d1402780d6005c01380570d3e1a6c112992f0099009e00b805700ca013c3bd853d00b61214013401590260de436a87fb002a23ac2ab80a126fe27d44bb89c30c9e192c4908b2d27e634f464940279026052402080530abe00ea00bd281312a013c00b986d00de00bc02680690b960214112805100d601ec01380350022014c03a820321265e746a58e19007a5fec039403586f211ec29d807701064f0c3e7826f126e24d449c891512f2248c44584c50cfa150405f87cd0faa177c5f4808b07a60f4412c814700690146028806e80f71a8c0354051805e013c1e0805b30da0894028880500d501461fa80630022080c23d819930ca26c491d84bb26f5013e027800910ee30d201fc92127b100de242814920a100c638c841c805b20f43da82f6805300bc5e5401da40a01f200dc0892b8216e40449897003a1afc014867f005a00dc018801a806f16e404480290bde178c004800d0caa00dc07e8742806f160c2c984fa80634d6c01685e30caa19fc35f8009001a625c902883f10ba11d4019882d0bc6089401b80af0f2a38d42c181d1013100b62f186550cfe1afc1128009001a625c902883f005a0704416847510ba00c4025803f28760c5c56e40318a921e7437a402d83aa178c2c185931c69006e00d82248053002400e86bf011216e49ad802d0062625c8c281c70b064ce4b9481c90ab2481401985b90f8a00a478580cd221d00c6b899934805b00240298089001200342dc802d26b6481441f804b00a20a2a016c089230a06d40d885b926b6007435f8009312e481441f80330f8a003402981c1005a53fc52886f120e245947e9911300624452016c00d00a620b43e281c1044a48142dc808f0612032414582d52efa50ec1a8807b0b0600b4049841a811f48148b282d113f6647420d80110059007600e95470111007604485b9247e1954004800d011e61e49ad979b0bde625c902883f105202540e381cb006611d400e40958a9215fc31f8582811f5e6c0e794a510bd0226c4b8009010a21dc230407790ee018a038c47d2a3101b669c8202809327ec032402f93f600ba021c5c9082900be004887700c900ae2ed992f044a06648e58699038211e41bc93c9124226449ec951f197d009e1128199002e01da012c0950695007611281e328760c2a009c01300a6009441e81c1067a27ec96f84a105ee018421b40138026014c013801d0e7e022405b879d05ba1ec4194954f290200bc152801f064e0bf2013c053016e009c2a785231862299427782e30c1604f45c180a30c19009e009805301121d5c00ec829003a01f2009c05300260096012804310e20122009c089016e1b8c0098071064a16dc166882e8027004c371854d107a027405b879d0f6a009c0f0843b077a085c10c8864804f02dc3da883d01121e7409e81c505c60cb48ef806d072a160c369876880271b8c2a6883d013a022405b879d03c6077c08d801305c60cb4a1b91df00da009c150839503860d7401594a8811302dc3ce80a922f613d409e827f011d021ec97807c80e31e7405b86b51932160201cc78d32e5002e01e8097166d00260528203007248146108039010e070441e80090bc2197425c80608013002c0388009014e02245f040a793f600e201ac035051902861b985c280b31a7c3b24039814e3472007c79d268a602c21b8715064d002e1129739001500260048687048201c2004c0ad19f20024005800f054200e421f81c080730e241c240099842029410180b519ca02cc11280710012025462d40098142002c67c80090bc61c7c05983c100b2316c0a4881306f22f8cb5b80b1032e4dec49a8939124623642e74009975202cc11280a11026052400483f518b5002603887f9001633e405083c100720c8c2f18379016601641e989211266245c9c2923926f60e741cf80ab05ae065c135812b076e5adc30686110ece198c27c836b040e002419440b399f202cc05640b599f20284056800b0d6e) (ReplayFast.packedGroup 4 0x20cc3fb80530382313423c85d7000e2e040028375126a604462c801718ae145424e8028800f11e4c3c8225278220b401483f306f2204c1db93d90066641a002cb812a320edc59b4001806a001461f800b000e008c21387a50a7e003c177804b000263d449b8b8105da5462007c0310016003c0098023003e12144fd8028803f01bc007853f004601640298c4d13f60182009c02100262c42007c00700de1e04007806d0449003e011806f000e1e041018b631a01002e011800500de00440038781187e080c69c8d0116c60892003c00700de115c04f400780de008c012844b107a008405b879d04fa5ce43da93bd0c720db4a89919502350016043806f044a066400380110cde00144348427040631843d9800b166e00cc8ad89250d3211e4432400b80de21a463087b3107a00842a282f6800f0894037802517020dd40038021040601f4029801f25021ecc37191cb06420704626831b0a9a00ac23c85d118ae00a47488043001e002a010c06f009e008c0138011004200d40128037325e2e0411281990d221fe428280390d3228244d39187085e11e494740378046009c008806f006a0094010804f006e08945c08c3f0ff22ecc74d4037833230fc3518505170100d6011920517f900860108c52804f0084629802700630894b9c8022804f))) (q (q (ReplayFast.packedGroup 3 0x15c038926127cd003e0028001005e0f04029990310ee0234031806b001e080c030805700561b2a009c00110ee02340028001005e0f04c81869900c600b429c83b7000a089400080130f9a01ac0cc98a90f9d004e0008005005a14e41db8559044a004c49089330f9e01aa009c001089a00140178225090201ac0cc87cf04de24e448a888b011619f433c87d50bb21a5c17d93de801f1ffc0178379107208943e7800f0bb247e449a804d2712015c2a296c10d8245b402f400fb28a1f3a005c0b70f3a11bc13e811b0c710016b9c807c8003007403e800118a60084ae0800d000a0064101400580425704006808d00de) (ReplayFast.packedGroup 2 0x4ef4a168002801b066423e8379008a4f24263803e800f000443b8015001e01f4000805310ee00440028225005e0704c4b989507821204c81808d0036080c026800d00ae0edc34c85d70f4a20a40a4803d000e1c843e4835b0f0a27ba007c005044a000400e807d005e21dc00a8013001e62540468063007a)) (q (ReplayFast.packedGroup 1 0x3c0088005044a0054003807d005e07041e091af32061a64001808d00d6080c01e80330bb20b6c0068a1f00ae4a040264003907a1e7405b846f0016) (ReplayFast.packedGroup 0 0x4800110e20074000805310ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43894 : (runProg 6 (evenMask 217) (s43894,get4 s43894 0) p43894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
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
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z3000 57),Z7179,(R u1 Z4 1)⟩,⟨Z719,Z3856,Z719,Z719⟩,⟨Z1401,(R Z5518 u96 96),Z1401,Z1401⟩,⟨Z2161,Z6326,Z2161,Z2161⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3321,(R Z7339 u110 110),(R (R u68 Z174 68) u100 100)⟩,⟨Z899,(R (R Z4656 u48 48) u112 112),Z899,Z899⟩,⟨Z1559,(R (R Z5665 u48 48) u112 112),Z1559,Z1559⟩,⟨Z2336,Z6542,Z2336,Z2336⟩⟩,⟨⟨(R u68 Z373 68),Z3505,Z7616,(R u68 Z373 68)⟩,⟨Z1100,Z5044,Z1100,Z1100⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R Z2610 u122 122),Z6788,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z566 4),Z3691,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5345 u48 48) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1975 u110 110),Z6082,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2755 53),Z6972,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3070 64),Z7199,(R u65 Z26 65)⟩,⟨Z739,Z3954,Z739,Z739⟩,⟨Z1444,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1444,Z1444⟩,⟨Z2206,Z6390,Z2206,Z2206⟩⟩,⟨⟨(R Z249 u14 14),Z3375,Z7406,(R Z249 u14 14)⟩,⟨(R u87 Z950 87),Z4730,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u87 Z1599 87),(R Z5698 u120 120),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2415,Z6594,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z427 65),Z3574,Z7667,(R u65 Z427 65)⟩,⟨Z1121,Z5086,Z1121,Z1121⟩,⟨(R Z1816 u100 100),(R (R Z5851 u48 48) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2666,(R Z6865 u110 110),Z2666,Z2666⟩⟩,⟨⟨(R Z621 u14 14),Z3729,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1313,(R Z5386 u120 120),Z1313,Z1313⟩,⟨Z2012,Z6146,Z2012,Z2012⟩,⟨(R u53 Z2807 53),Z7010,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u117 Z3149 117) 121),Z7242,(R u68 (R u65 Z65 65) 68)⟩,⟨Z756,Z4310,Z756,Z756⟩,⟨Z1487,(R (R Z5604 u96 96) u120 120),Z1487,Z1487⟩,⟨(R Z2238 u123 123),Z6450,(R Z2238 u123 123),(R Z2238 u123 123)⟩⟩,⟨⟨(R Z302 u23 23),Z3422,Z7455,(R Z302 u23 23)⟩,⟨(R u4 Z990 4),(R Z4966 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u64 Z1622 64),Z5741,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2444,Z6662,Z2444,Z2444⟩⟩,⟨⟨(R u78 Z485 78),Z3603,Z7710,(R u78 Z485 78)⟩,⟨(R u87 Z1166 87),(R (R Z5131 u48 48) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u53 Z1888 53),Z5962,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2707,Z6907,Z2707,Z2707⟩⟩,⟨⟨Z645,Z3763,Z645,Z645⟩,⟨Z1341,Z5416,Z1341,Z1341⟩,⟨(R Z2052 u48 48),Z6203,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u64 Z2877 64),Z7070,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z3259 u123 123) u128 128),Z7285,(R u4 Z152 4)⟩,⟨(R u65 Z845 65),Z4511,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1526 u14 14),(R (R (R Z5637 u48 48) u96 96) u112 112),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2278,Z6498,Z2278,Z2278⟩⟩,⟨⟨(R u4 Z335 4),Z3471,Z7512,(R u4 Z335 4)⟩,⟨(R u117 Z1058 117),(R (R Z5005 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1726,(R Z5792 u120 120),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6733,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z538,Z3644,(R Z7838 u110 110),Z538⟩,⟨Z1202,(R Z5179 u120 120),Z1202,Z1202⟩,⟨Z1939,Z6022,Z1939,Z1939⟩,⟨(R u117 Z2737 117),Z6929,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3801,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1378,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1378,Z1378⟩,⟨(R u121 Z2112 121),Z6266,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2939 121),Z7126,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3010 57),Z7185,(R u1 Z8 1)⟩,⟨Z723,Z3873,Z723,Z723⟩,⟨Z1418,Z5530,Z1418,Z1418⟩,⟨Z2177,Z6342,Z2177,Z2177⟩⟩,⟨⟨(R u1 Z181 1),Z3331,Z7364,(R u1 Z181 1)⟩,⟨Z913,(R (R Z4666 u48 48) u112 112),Z913,Z913⟩,⟨Z1569,Z5685,Z1569,Z1569⟩,⟨(R Z2346 u110 110),Z6550,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z384,Z3531,Z7636,Z384⟩,⟨Z1105,(R Z5053 u120 120),Z1105,Z1105⟩,⟨Z1787,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1787,Z1787⟩,⟨Z2622,Z6816,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z581 68),Z3707,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1279 121),(R Z5351 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1984,Z6102,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z6976,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3099 u122 122) u123 123) u128 128),Z7217,(R u65 Z30 65)⟩,⟨Z743,(R Z4108 u120 120),Z743,Z743⟩,⟨Z1450,Z5572,Z1450,Z1450⟩,⟨Z2215,Z6406,Z2215,Z2215⟩⟩,⟨⟨(R Z254 u14 14),Z3382,Z7424,(R Z254 u14 14)⟩,⟨(R u87 Z961 87),(R Z4908 u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1609,Z5706,Z1609,Z1609⟩,⟨Z2419,(R Z6614 u110 110),Z2419,Z2419⟩⟩,⟨⟨Z436,Z3582,Z7676,Z436⟩,⟨Z1125,Z5101,Z1125,Z1125⟩,⟨(R u4 Z1827 4),Z5855,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6876,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z627 78),Z3735,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1319,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1319,Z1319⟩,⟨Z2021,Z6162,Z2021,Z2021⟩,⟨(R u53 Z2818 53),Z7025,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3174 64),Z7249,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z780 u14 14) u48 48),Z4367,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1499,(R (R Z5613 u96 96) u120 120),Z1499,Z1499⟩,⟨Z2242,Z6462,Z2242,Z2242⟩⟩,⟨⟨(R Z307 u23 23),Z3428,Z7466,(R Z307 u23 23)⟩,⟨(R u68 Z1006 68),Z4978,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 Z1626 64),Z5755,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2448 u112 112),Z6678,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z512,Z3615,(R Z7744 u110 110),Z512⟩,⟨(R u87 Z1175 87),Z5143,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u117 Z1905 117),Z5978,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6911,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z681 78),Z3780,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1349,(R Z5434 u96 96),Z1349,Z1349⟩,⟨Z2060,Z6214,Z2060,Z2060⟩,⟨(R u57 Z2914 57),Z7080,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u64 Z3266 64),Z7297,(R u4 Z156 4)⟩,⟨Z859,(R (R Z4562 u48 48) u112 112),Z859,Z859⟩,⟨(R u78 Z1534 78),(R Z5641 u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2292 u100 100),Z6513,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u4 Z345 4),Z3477,Z7537,(R u4 Z345 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5015,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1736,(R (R Z5800 u48 48) u112 112),Z1736,Z1736⟩,⟨Z2573,Z6746,Z2573,Z2573⟩⟩,⟨⟨Z544,Z3651,Z544,Z544⟩,⟨Z1208,Z5191,Z1208,Z1208⟩,⟨Z1949,Z6038,Z1949,Z1949⟩,⟨(R u117 Z2741 117),Z6936,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z707,Z3809,Z707,Z707⟩,⟨(R Z1389 u123 123),Z5494,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u121 Z2121 121),Z6286,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z7146,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3014 57),Z7191,(R u1 Z13 1)⟩,⟨Z730,Z3878,Z730,Z730⟩,⟨Z1424,Z5541,Z1424,Z1424⟩,⟨(R (R Z2187 u110 110) u122 122),Z6361,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z207 65),Z3351,Z7383,(R u65 Z207 65)⟩,⟨Z917,(R (R Z4671 u48 48) u112 112),Z917,Z917⟩,⟨Z1591,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1591,Z1591⟩,⟨Z2356,Z6558,Z2356,Z2356⟩⟩,⟨⟨(R u1 Z395 1),Z3548,Z7646,(R u1 Z395 1)⟩,⟨Z1113,(R Z5075 u96 96),Z1113,Z1113⟩,⟨Z1791,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1791,Z1791⟩,⟨Z2639,(R Z6825 u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z589 68),Z3718,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1291,Z5368,Z1291,Z1291⟩,⟨Z1998,Z6118,Z1998,Z1998⟩,⟨(R u53 Z2763 53),Z6982,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3104 u122 122) u128 128),Z7229,(R u65 Z34 65)⟩,⟨Z747,(R Z4140 u96 96),Z747,Z747⟩,⟨Z1472,(R Z5588 u96 96),Z1472,Z1472⟩,⟨Z2220,Z6418,Z2220,Z2220⟩⟩,⟨⟨Z264,Z3388,Z7431,Z264⟩,⟨(R u4 Z976 4),Z4938,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1614,Z5719,Z1614,Z1614⟩,⟨(R Z2424 u48 48),Z6634,(R Z2424 u48 48),(R Z2424 u48 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3589,Z7688,(R Z461 u14 14)⟩,⟨(R u87 Z1157 87),Z5113,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u4 Z1834 4),Z5868,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6889,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z632 78),Z3741,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1326,Z5403,Z1326,Z1326⟩,⟨Z2026,Z6178,Z2026,Z2026⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7041,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3207 u110 110) u122 122) u128 128),Z7259,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z784 u14 14) u48 48),(R (R (R Z4442 u48 48) u96 96) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1504,(R Z5624 u96 96),Z1504,Z1504⟩,⟨(R Z2263 u48 48),Z6474,(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨Z316,Z3445,Z7474,Z316⟩,⟨(R u68 Z1013 68),(R Z4985 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R (R Z5768 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u112 112),Z6702,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z518,Z3629,Z7797,Z518⟩,⟨(R u87 Z1179 87),Z5163,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u117 Z1913 117),Z5990,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2725 53),Z6917,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3786,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6234,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2919 57),Z7105,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u64 Z3273 64),(R Z7303 u110 110),(R u68 Z161 68)⟩,⟨Z879,(R (R Z4596 u48 48) u112 112),Z879,Z879⟩,⟨Z1544,(R Z5645 u96 96),Z1544,Z1544⟩,⟨Z2299,Z6522,Z2299,Z2299⟩⟩,⟨⟨(R u4 Z352 4),Z3491,Z7567,(R u4 Z352 4)⟩,⟨Z1079,(R (R Z5029 u48 48) u112 112),Z1079,Z1079⟩,⟨Z1744,(R Z5813 u120 120),Z1744,Z1744⟩,⟨Z2583,Z6762,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z551 4),Z3677,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1235,Z5325,Z1235,Z1235⟩,⟨Z1962,Z6054,Z1962,Z1962⟩,⟨(R u117 Z2747 117),(R Z6942 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z711,Z3830,Z711,Z711⟩,⟨(R Z1393 u123 123),(R Z5505 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u121 Z2128 121),Z6302,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),Z7161,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3057 64),Z7195,(R u65 Z20 65)⟩,⟨Z735,Z3884,Z735,Z735⟩,⟨Z1436,(R (R Z5559 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2194,Z6374,Z2194,Z2194⟩⟩,⟨⟨(R u65 Z218 65),Z3357,Z7398,(R u65 Z218 65)⟩,⟨Z941,Z4690,Z941,Z941⟩,⟨Z1595,Z5693,Z1595,Z1595⟩,⟨Z2401,Z6578,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z418 65),Z3566,Z7654,(R u65 Z418 65)⟩,⟨Z1117,Z5080,Z1117,Z1117⟩,⟨Z1808,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1808,Z1808⟩,⟨(R Z2660 u123 123),Z6842,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z615,Z3724,Z615,Z615⟩,⟨Z1302,(R (R Z5375 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2007,Z6130,Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z6995,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u57 (R u53 Z3123 53) 57),Z7235,(R u4 (R u1 Z39 1) 4)⟩,⟨Z751,Z4188,Z751,Z751⟩,⟨Z1476,(R Z5596 u96 96),Z1476,Z1476⟩,⟨Z2228,(R Z6434 u110 110),Z2228,Z2228⟩⟩,⟨⟨Z277,Z3415,Z7442,Z277⟩,⟨(R u4 Z984 4),Z4951,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1618,(R (R Z5735 u48 48) u112 112),Z1618,Z1618⟩,⟨Z2440,Z6654,Z2440,Z2440⟩⟩,⟨⟨(R Z466 u14 14),Z3595,Z7703,(R Z466 u14 14)⟩,⟨(R u87 Z1162 87),(R (R Z5123 u96 96) u120 120),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1871,Z5923,Z1871,Z1871⟩,⟨Z2692,Z6902,Z2692,Z2692⟩⟩,⟨⟨Z637,Z3750,Z637,Z637⟩,⟨(R Z1337 u122 122),Z5409,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2030,Z6193,Z2030,Z2030⟩,⟨Z2865,Z7051,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3228,Z7278,(R u4 Z148 4)⟩,⟨(R u1 Z814 1),(R Z4466 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1511,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1511,Z1511⟩,⟨(R Z2267 u48 48),Z6486,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨(R u87 Z323 87),Z3465,Z7481,(R u87 Z323 87)⟩,⟨(R u53 Z1030 53),(R Z4990 u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1700 65),(R (R Z5772 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6720,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z529,Z3637,Z7806,Z529⟩,⟨Z1196,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1196,Z1196⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u53 Z2731 53),Z6923,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3795,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1370,(R (R Z5474 u48 48) u112 112),Z1370,Z1370⟩,⟨(R u57 Z2089 57),Z6250,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2926 57),(R Z7114 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u64 Z3282 64),Z7318,(R u68 Z166 68)⟩,⟨Z888,(R (R Z4624 u48 48) u112 112),Z888,Z888⟩,⟨Z1553,(R Z5652 u96 96),Z1553,Z1553⟩,⟨Z2319,Z6534,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z366 68),Z3498,Z7582,(R u68 Z366 68)⟩,⟨Z1088,(R (R Z5040 u48 48) u112 112),Z1088,Z1088⟩,⟨(R Z1761 u100 100),(R (R (R Z5819 u48 48) u112 112) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2602,Z6773,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z560 4),Z3684,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u57 Z1248 57),(R (R Z5333 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1971 u110 110),Z6066,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2751 117),Z6953,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z715,Z3839,Z715,Z715⟩,⟨Z1397,(R Z5510 u96 96),Z1397,Z1397⟩,⟨Z2149,Z6310,Z2149,Z2149⟩,⟨(R u57 Z2953 57),Z7173,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z3001 57),Z7180,(R u1 Z5 1)⟩,⟨Z720,Z3861,Z720,Z720⟩,⟨Z1405,(R Z5519 u96 96),Z1405,Z1405⟩,⟨Z2164,Z6330,Z2164,Z2164⟩⟩,⟨⟨Z175,Z3323,Z7341,Z175⟩,⟨Z903,(R (R (R Z4658 u48 48) u112 112) u120 120),Z903,Z903⟩,⟨Z1563,Z5671,Z1563,Z1563⟩,⟨(R Z2342 u110 110),Z6545,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u68 Z377 68),Z3506,(R Z7619 u110 110),(R u68 Z377 68)⟩,⟨Z1101,Z5045,Z1101,Z1101⟩,⟨Z1770,(R Z5834 u120 120),Z1770,Z1770⟩,⟨(R Z2611 u122 122),Z6791,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z574 68),Z3692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1274 121),(R Z5346 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1976 u110 110),(R Z6086 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2756 53),Z6973,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3071 64),Z7200,(R u65 Z27 65)⟩,⟨Z740,Z4052,Z740,Z740⟩,⟨(R Z1445 u96 96),(R (R Z5569 u48 48) u112 112),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2207,Z6394,Z2207,Z2207⟩⟩,⟨⟨(R Z250 u14 14),Z3376,Z7409,(R Z250 u14 14)⟩,⟨(R u87 Z954 87),Z4731,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1602 u96 96),Z5699,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2416,Z6602,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z428 65),Z3575,(R Z7669 u110 110),(R u65 Z428 65)⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨Z1817,(R (R Z5852 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2667,Z6867,Z2667,Z2667⟩⟩,⟨⟨(R Z622 u14 14),Z3730,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1315,Z5387,Z1315,Z1315⟩,⟨Z2014,Z6150,Z2014,Z2014⟩,⟨(R u53 Z2808 53),Z7022,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩,⟨⟨⟨Z88,Z3158,Z7243,Z88⟩,⟨Z758,Z4312,Z758,Z758⟩,⟨Z1495,(R Z5607 u96 96),Z1495,Z1495⟩,⟨(R Z2239 u123 123),Z6453,(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨Z303,Z3424,Z7459,Z303⟩,⟨(R u68 Z999 68),(R (R Z4972 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1623,Z5745,Z1623,Z1623⟩,⟨Z2445,Z6666,Z2445,Z2445⟩⟩,⟨⟨Z490,Z3611,(R Z7719 u110 110),Z490⟩,⟨(R u87 Z1169 87),Z5137,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u53 Z1891 53),Z5966,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6908,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z651,Z3775,Z651,Z651⟩,⟨Z1346,Z5417,Z1346,Z1346⟩,⟨Z2053,Z6206,Z2053,Z2053⟩,⟨Z2878,Z7071,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3260 u123 123) u128 128),Z7290,(R u4 Z153 4)⟩,⟨(R u65 Z849 65),Z4518,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,(R Z5638 u96 96),Z1531,Z1531⟩,⟨Z2284,Z6502,Z2284,Z2284⟩⟩,⟨⟨(R u4 Z339 4),Z3472,Z7516,(R u4 Z339 4)⟩,⟨(R u117 Z1059 117),Z5007,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1729,(R (R Z5796 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6734,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z540,Z3645,Z7840,Z540⟩,⟨(R Z1203 u23 23),(R Z5183 u120 120),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1942,Z6024,Z1942,Z1942⟩,⟨(R u117 Z2738 117),Z6930,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3803,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1379,(R (R Z5491 u48 48) u112 112),Z1379,Z1379⟩,⟨(R u121 Z2115 121),Z6270,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2940 121),Z7131,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3011 57),Z7186,(R u1 Z9 1)⟩,⟨Z724,Z3875,Z724,Z724⟩,⟨Z1419,Z5531,Z1419,Z1419⟩,⟨(R (R Z2183 u110 110) u122 122),Z6350,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3337,Z7368,(R u1 Z186 1)⟩,⟨Z914,(R (R Z4667 u48 48) u112 112),Z914,Z914⟩,⟨Z1572,Z5686,Z1572,Z1572⟩,⟨Z2347,(R Z6553 u110 110),Z2347,Z2347⟩⟩,⟨⟨Z387,Z3545,Z7637,Z387⟩,⟨Z1107,Z5055,Z1107,Z1107⟩,⟨Z1788,(R (R Z5840 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2623,Z6819,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z583 68),Z3710,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1280 121),(R (R Z5356 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1985,Z6106,Z1985,Z1985⟩,⟨(R u53 Z2760 53),(R Z6978 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3100 u122 122) u123 123) u128 128),Z7220,(R u65 Z31 65)⟩,⟨Z744,Z4126,Z744,Z744⟩,⟨Z1469,(R Z5583 u120 120),Z1469,Z1469⟩,⟨Z2216,Z6409,Z2216,Z2216⟩⟩,⟨⟨(R u78 Z256 78),Z3384,Z7426,(R u78 Z256 78)⟩,⟨Z967,(R (R Z4914 u48 48) u112 112),Z967,Z967⟩,⟨Z1611,Z5707,Z1611,Z1611⟩,⟨Z2420,Z6618,Z2420,Z2420⟩⟩,⟨⟨Z440,Z3583,(R Z7682 u110 110),Z440⟩,⟨Z1126,(R Z5102 u96 96),Z1126,Z1126⟩,⟨(R u4 Z1828 4),(R Z5859 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6884,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z628 78),Z3737,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1320,(R (R Z5400 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2023,Z6164,Z2023,Z2023⟩,⟨(R u53 Z2820 53),Z7034,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3183,Z7251,(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z4396 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1500,(R Z5615 u96 96),Z1500,Z1500⟩,⟨Z2244,Z6466,Z2244,Z2244⟩⟩,⟨⟨Z309,Z3430,Z7468,Z309⟩,⟨(R u68 Z1008 68),(R Z4979 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1627,(R (R Z5761 u48 48) u112 112),Z1627,Z1627⟩,⟨(R Z2449 u112 112),Z6682,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z514,Z3619,Z7757,Z514⟩,⟨(R u87 Z1176 87),Z5147,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u117 Z1907 117),Z5982,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z6913 u110 110),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z683 78),Z3782,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1358,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1358,Z1358⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6218 u110 110),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2916 57),Z7087,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u64 Z3268 64),Z7298,(R u4 Z157 4)⟩,⟨Z864,(R (R Z4563 u48 48) u112 112),Z864,Z864⟩,⟨Z1535,(R Z5642 u96 96),Z1535,Z1535⟩,⟨(R (R Z2293 u100 100) u112 112),Z6514,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3481,Z7540,(R u4 Z346 4)⟩,⟨(R u117 Z1067 117),Z5019,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1737,(R (R Z5801 u48 48) u112 112),Z1737,Z1737⟩,⟨Z2576,Z6749,Z2576,Z2576⟩⟩,⟨⟨Z545,Z3671,Z545,Z545⟩,⟨(R u87 Z1209 87),Z5192,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z6937,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z708,Z3823,Z708,Z708⟩,⟨(R Z1390 u123 123),Z5496,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u121 Z2123 121),Z6288,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7150,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3015 57),Z7192,(R u1 Z14 1)⟩,⟨Z732,Z3881,Z732,Z732⟩,⟨Z1429,(R (R Z5544 u48 48) u112 112),Z1429,Z1429⟩,⟨(R (R Z2188 u110 110) u122 122),Z6362,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z208 65),Z3352,(R Z7384 u110 110),(R u65 Z208 65)⟩,⟨Z919,(R (R Z4672 u48 48) u112 112),Z919,Z919⟩,⟨Z1592,(R (R Z5690 u48 48) u112 112),Z1592,Z1592⟩,⟨Z2365,Z6561,Z2365,Z2365⟩⟩,⟨⟨(R u1 Z396 1),Z3550,Z7647,(R u1 Z396 1)⟩,⟨Z1114,Z5076,Z1114,Z1114⟩,⟨Z1802,(R (R Z5844 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2645,Z6827,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z590 68),Z3719,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1294,Z5370,Z1294,Z1294⟩,⟨Z2001,Z6122,Z2001,Z2001⟩,⟨(R u117 Z2784 117),Z6984,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3110 53) 57),Z7231,(R u4 (R u1 Z36 1) 4)⟩,⟨Z748,(R (R Z4164 u48 48) u112 112),Z748,Z748⟩,⟨Z1473,(R Z5590 u96 96),Z1473,Z1473⟩,⟨Z2222,Z6422,Z2222,Z2222⟩⟩,⟨⟨(R u78 Z268 78),Z3390,Z7432,(R u78 Z268 78)⟩,⟨(R u4 Z978 4),(R Z4939 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u64 Z1615 64),(R (R Z5725 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2426 u48 48),(R Z6638 u110 110),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R Z462 u14 14),Z3591,Z7691,(R Z462 u14 14)⟩,⟨(R u87 Z1158 87),Z5114,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u4 Z1836 4),(R Z5871 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6895,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z633 78),Z3743,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1328,(R Z5404 u120 120),Z1328,Z1328⟩,⟨Z2027,Z6182,Z2027,Z2027⟩,⟨(R u117 Z2846 117),Z7042,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3209 u110 110) u122 122),Z7266,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z785 78),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1505,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1505,Z1505⟩,⟨(R Z2264 u48 48),(R Z6478 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u87 Z317 87),Z3446,(R Z7475 u110 110),(R u87 Z317 87)⟩,⟨(R u68 Z1015 68),(R (R Z4987 u96 96) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),(R (R Z5769 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6715,Z2507,Z2507⟩⟩,⟨⟨Z519,Z3632,(R Z7799 u110 110),Z519⟩,⟨(R u87 Z1180 87),(R (R Z5165 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u117 Z1914 117),Z5994,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3789,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1364,Z5463,Z1364,Z1364⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6238,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2920 57),Z7108,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u64 Z3275 64),Z7304,(R u68 Z162 68)⟩,⟨Z882,Z4600,Z882,Z882⟩,⟨(R u78 Z1545 78),(R Z5646 u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2310,Z6526,Z2310,Z2310⟩⟩,⟨⟨(R u4 Z353 4),Z3493,Z7568,(R u4 Z353 4)⟩,⟨Z1082,(R (R Z5036 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1746,Z5815,Z1746,Z1746⟩,⟨Z2585,Z6767,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z554 4),Z3680,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1239 57),(R Z5327 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1963,Z6058,Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6943,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z712,Z3833,Z712,Z712⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨Z2131,Z6304,Z2131,Z2131⟩,⟨(R u57 Z2950 57),Z7165,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3060,Z7196,(R u65 Z21 65)⟩,⟨Z736,Z3885,Z736,Z736⟩,⟨(R Z1441 u96 96),Z5564,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2195,Z6378,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z219 65),Z3359,Z7399,(R u65 Z219 65)⟩,⟨(R Z942 u23 23),Z4706,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u87 Z1596 87),(R Z5694 u120 120),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2412,Z6581,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z421 65),Z3568,Z7660,(R u65 Z421 65)⟩,⟨Z1118,(R (R Z5081 u48 48) u112 112),Z1118,Z1118⟩,⟨(R Z1813 u100 100),(R (R (R Z5848 u48 48) u112 112) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2661 u123 123),Z6846,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z618,Z3725,Z618,Z618⟩,⟨Z1305,Z5376,Z1305,Z1305⟩,⟨Z2008,Z6134,Z2008,Z2008⟩,⟨(R u117 Z2788 117),Z6998,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 (R u117 Z3136 117) 121),Z7236,(R u68 (R u65 Z62 65) 68)⟩,⟨Z752,(R Z4264 u96 96),Z752,Z752⟩,⟨Z1479,(R Z5597 u96 96),Z1479,Z1479⟩,⟨Z2230,Z6438,Z2230,Z2230⟩⟩,⟨⟨Z281,Z3417,Z7447,Z281⟩,⟨(R u4 Z986 4),(R (R Z4959 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 Z1619 64),(R (R Z5736 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2441,(R Z6658 u110 110),Z2441,Z2441⟩⟩,⟨⟨(R u78 Z472 78),Z3596,Z7705,(R u78 Z472 78)⟩,⟨(R u87 Z1163 87),(R Z5125 u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u53 Z1874 53),Z5931,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,Z6904,Z2694,Z2694⟩⟩,⟨⟨Z639,Z3753,Z639,Z639⟩,⟨(R Z1338 u122 122),Z5411,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2033,Z6194,Z2033,Z2033⟩,⟨Z2866,Z7053,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3237,(R Z7279 u110 110),(R u4 Z149 4)⟩,⟨Z833,Z4472,Z833,Z833⟩,⟨Z1513,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),Z1513,Z1513⟩,⟨(R Z2268 u48 48),Z6488,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u87 Z327 87),Z3467,Z7486,(R u87 Z327 87)⟩,⟨(R u53 Z1032 53),(R (R Z4995 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1706,(R (R Z5773 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6724,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z531,Z3639,(R Z7819 u110 110),Z531⟩,⟨Z1197,(R (R Z5175 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z6924,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3797,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z6253,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z7115,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 (R Z3287 u48 48) 64),Z7330,(R u68 Z168 68)⟩,⟨Z890,(R (R Z4650 u48 48) u112 112),Z890,Z890⟩,⟨Z1554,(R (R Z5656 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2320,Z6537,Z2320,Z2320⟩⟩,⟨⟨(R u68 Z367 68),Z3500,Z7586,(R u68 Z367 68)⟩,⟨Z1090,(R (R Z5041 u48 48) u112 112),Z1090,Z1090⟩,⟨(R Z1762 u100 100),(R (R Z5820 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,Z6781,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z561 4),Z3688,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1265 121),Z5339,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1972 u110 110),Z6070,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2752 117),Z6957,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z716,Z3840,Z716,Z716⟩,⟨Z1398,(R Z5512 u96 96),Z1398,Z1398⟩,⟨Z2151,Z6314,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7176,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z3002 57),Z7182,(R u1 Z6 1)⟩,⟨Z721,Z3866,Z721,Z721⟩,⟨Z1407,(R Z5520 u96 96),Z1407,Z1407⟩,⟨Z2166,(R Z6334 u110 110),Z2166,Z2166⟩⟩,⟨⟨(R u1 Z176 1),Z3325,Z7347,(R u1 Z176 1)⟩,⟨Z908,(R (R (R Z4660 u48 48) u112 112) u120 120),Z908,Z908⟩,⟨Z1565,(R (R Z5673 u48 48) u112 112),Z1565,Z1565⟩,⟨(R Z2344 u110 110),Z6546,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u68 Z378 68),Z3527,Z7621,(R u68 Z378 68)⟩,⟨Z1103,Z5046,Z1103,Z1103⟩,⟨Z1773,Z5836,Z1773,Z1773⟩,⟨Z2613,Z6796,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z577 68),Z3694,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1276 121),(R (R Z5348 u96 96) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z6974,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3072,Z7207,(R u65 Z28 65)⟩,⟨Z741,(R (R Z4094 u48 48) u112 112),Z741,Z741⟩,⟨(R Z1446 u96 96),(R (R Z5570 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2210,Z6396,Z2210,Z2210⟩⟩,⟨⟨Z251,Z3378,Z7421,Z251⟩,⟨(R u87 Z956 87),Z4732,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1607,Z5701,Z1607,Z1607⟩,⟨Z2417,Z6606,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z430 65),Z3579,(R Z7674 u110 110),(R u65 Z430 65)⟩,⟨Z1123,(R (R Z5095 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u4 Z1822 4),(R Z5853 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,(R Z6870 u110 110),Z2668,Z2668⟩⟩,⟨⟨(R Z623 u14 14),Z3732,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1316,(R (R Z5390 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2018,(R Z6154 u110 110),Z2018,Z2018⟩,⟨(R u53 Z2809 53),(R Z7023 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3170 64),Z7246,(R u4 (R u1 Z89 1) 4)⟩,⟨Z766,(R (R Z4344 u48 48) u112 112),Z766,Z766⟩,⟨Z1497,(R Z5609 u96 96),Z1497,Z1497⟩,⟨(R Z2240 u123 123),Z6454,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R Z304 u23 23),Z3425,Z7461,(R Z304 u23 23)⟩,⟨(R u68 Z1002 68),(R Z4975 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 Z1624 64),(R Z5749 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2446,Z6668,Z2446,Z2446⟩⟩,⟨⟨Z493,Z3613,Z7721,Z493⟩,⟨(R u87 Z1172 87),(R (R Z5141 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u117 Z1900 117),Z5970,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2715 u100 100) u120 120),Z6909,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z679 78),Z3776,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨(R Z2055 u48 48),Z6209,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u64 Z2879 64),Z7076,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3263 u123 123),Z7295,(R u4 Z154 4)⟩,⟨(R u65 Z851 65),Z4536,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1532 78),(R (R Z5639 u96 96) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6506,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3473,Z7523,(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5013,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1734,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1734,Z1734⟩,⟨Z2560,Z6736,Z2560,Z2560⟩⟩,⟨⟨Z541,Z3647,Z541,Z541⟩,⟨(R Z1205 u23 23),(R Z5189 u120 120),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1945,Z6030,Z1945,Z1945⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z705,Z3805,Z705,Z705⟩,⟨Z1381,(R (R Z5492 u48 48) u112 112),Z1381,Z1381⟩,⟨(R u121 Z2117 121),(R Z6278 u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2941 121),Z7135,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z3012 57),Z7188,(R u1 Z11 1)⟩,⟨Z725,Z3876,Z725,Z725⟩,⟨Z1420,(R (R Z5535 u48 48) u112 112),Z1420,Z1420⟩,⟨(R (R Z2185 u110 110) u122 122),Z6354,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z3339,Z7371,(R u65 Z202 65)⟩,⟨Z915,(R (R Z4668 u48 48) u112 112),Z915,Z915⟩,⟨(R Z1574 u23 23),(R (R Z5687 u48 48) u112 112),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2353,(R Z6554 u110 110),Z2353,Z2353⟩⟩,⟨⟨(R u1 Z389 1),Z3546,Z7641,(R u1 Z389 1)⟩,⟨Z1108,Z5073,Z1108,Z1108⟩,⟨Z1789,(R (R Z5841 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2634,Z6821,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z586 68),Z3712,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1282,(R (R Z5366 u48 48) u112 112),Z1282,Z1282⟩,⟨Z1986,Z6110,Z1986,Z1986⟩,⟨(R u53 Z2761 53),Z6979,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3101 u122 122) u123 123) u128 128),Z7227,(R u65 Z32 65)⟩,⟨Z745,Z4127,Z745,Z745⟩,⟨Z1470,Z5585,Z1470,Z1470⟩,⟨Z2217,Z6410,Z2217,Z2217⟩⟩,⟨⟨(R u78 Z262 78),Z3385,Z7428,(R u78 Z262 78)⟩,⟨Z970,(R Z4917 u120 120),Z970,Z970⟩,⟨Z1612,(R (R Z5710 u48 48) u112 112),Z1612,Z1612⟩,⟨Z2421,Z6622,Z2421,Z2421⟩⟩,⟨⟨Z450,Z3585,(R Z7683 u110 110),Z450⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨(R u4 Z1831 4),(R Z5865 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2677,Z6885,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z629 78),Z3738,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1322,(R (R Z5401 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2024,Z6170,Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z7037,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3205 u110 110) u122 122) u128 128),Z7254,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z782 u14 14) u48 48),Z4420,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1501,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1501,Z1501⟩,⟨Z2245,Z6470,Z2245,Z2245⟩⟩,⟨⟨(R u87 Z310 87),Z3441,Z7469,(R u87 Z310 87)⟩,⟨(R u68 Z1010 68),(R Z4981 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1663 1),Z5762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u112 112),(R Z6690 u110 110),(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z515,Z3620,Z7784,Z515⟩,⟨(R u87 Z1177 87),(R (R Z5150 u48 48) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u117 Z1909 117),Z5986,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6914,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3783,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1359,(R (R Z5439 u96 96) u120 120),Z1359,Z1359⟩,⟨(R (R Z2078 u100 100) u112 112),Z6222,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2917 57),Z7089,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 Z3269 64),Z7299,(R u4 Z158 4)⟩,⟨Z873,(R (R Z4564 u48 48) u112 112),Z873,Z873⟩,⟨(R u78 Z1536 78),(R (R Z5643 u96 96) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6515,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3488,(R Z7553 u110 110),(R u4 Z347 4)⟩,⟨(R u117 Z1069 117),(R (R Z5022 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1738,Z5802,Z1738,Z1738⟩,⟨Z2581,Z6752,Z2581,Z2581⟩⟩,⟨⟨Z546,Z3674,Z546,Z546⟩,⟨(R u87 Z1211 87),Z5317,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u117 Z2744 117),Z6938,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z709,Z3827,Z709,Z709⟩,⟨(R Z1391 u123 123),Z5500,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2125 121),Z6294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7156,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3024,Z7193,(R u1 Z15 1)⟩,⟨Z733,Z3882,Z733,Z733⟩,⟨Z1430,Z5545,Z1430,Z1430⟩,⟨Z2189,Z6366,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z212 65),Z3353,Z7385,(R u65 Z212 65)⟩,⟨(R Z938 u23 23),Z4674,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u87 Z1593 87),(R (R Z5691 u48 48) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6562,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u1 Z398 1),Z3563,(R Z7648 u110 110),(R u1 Z398 1)⟩,⟨Z1115,Z5077,Z1115,Z1115⟩,⟨Z1803,(R (R Z5845 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2646,Z6833,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z592 68),Z3721,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1299,Z5371,Z1299,Z1299⟩,⟨Z2004,Z6126,Z2004,Z2004⟩,⟨(R u117 Z2785 117),Z6986,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3116 53) 57),Z7232,(R u4 (R u1 Z37 1) 4)⟩,⟨Z749,Z4184,Z749,Z749⟩,⟨Z1474,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1474,Z1474⟩,⟨Z2224,Z6426,Z2224,Z2224⟩⟩,⟨⟨(R u78 Z269 78),Z3412,Z7434,(R u78 Z269 78)⟩,⟨(R u4 Z980 4),(R (R Z4945 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u64 Z1616 64),(R (R Z5732 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2438,Z6642,Z2438,Z2438⟩⟩,⟨⟨Z464,Z3593,Z7695,Z464⟩,⟨(R u87 Z1160 87),(R Z5115 u96 96),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u4 Z1837 4),Z5872,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6899,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z634 78),Z3745,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1331,Z5405,Z1331,Z1331⟩,⟨Z2028,Z6186,Z2028,Z2028⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7047,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3211,Z7272,(R u4 Z144 4)⟩,⟨(R u78 Z786 78),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1507,(R Z5630 u96 96),Z1507,Z1507⟩,⟨(R Z2265 u48 48),(R Z6480 u110 110),(R Z2265 u48 48),(R Z2265 u48 48)⟩⟩,⟨⟨(R u87 Z321 87),Z3449,Z7476,(R u87 Z321 87)⟩,⟨(R u68 Z1016 68),(R Z4988 u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6716,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z523,Z3633,Z7801,Z523⟩,⟨(R u87 Z1181 87),Z5170,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2727 53),Z6921,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3793,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1367,Z5465,Z1367,Z1367⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7111,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3277 64),Z7305,(R u68 Z164 68)⟩,⟨Z885,Z4609,Z885,Z885⟩,⟨(R u78 Z1546 78),(R (R Z5648 u96 96) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2316,Z6528,Z2316,Z2316⟩⟩,⟨⟨(R u68 Z361 68),Z3495,Z7576,(R u68 Z361 68)⟩,⟨Z1084,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1084,Z1084⟩,⟨Z1755,(R (R Z5817 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2598,Z6768,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z555 4),Z3682,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1242 57),Z5329,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1966,Z6061,Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z6944,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z713,Z3835,Z713,Z713⟩,⟨Z1395,Z5508,Z1395,Z1395⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨(R u57 Z2951 57),(R Z7168 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3061,Z7197,(R u65 Z24 65)⟩,⟨Z737,Z3886,Z737,Z737⟩,⟨(R Z1442 u96 96),(R (R Z5566 u48 48) u112 112),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2196,Z6382,Z2196,Z2196⟩⟩,⟨⟨Z225,Z3372,Z7400,Z225⟩,⟨(R Z943 u23 23),Z4707,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u87 Z1597 87),Z5695,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2413,Z6582,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z422 65),Z3570,Z7661,(R u65 Z422 65)⟩,⟨Z1119,Z5082,Z1119,Z1119⟩,⟨(R Z1814 u100 100),(R (R (R Z5849 u48 48) u112 112) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2663 u123 123),Z6854,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z619,Z3726,Z619,Z619⟩,⟨Z1310,Z5380,Z1310,Z1310⟩,⟨Z2009,Z6138,Z2009,Z2009⟩,⟨(R u117 Z2789 117),Z6999,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u117 Z3142 117) 121),Z7238,(R u68 (R u65 Z63 65) 68)⟩,⟨Z753,Z4272,Z753,Z753⟩,⟨Z1484,(R Z5599 u96 96),Z1484,Z1484⟩,⟨Z2233,Z6442,Z2233,Z2233⟩⟩,⟨⟨Z290,Z3418,Z7450,Z290⟩,⟨(R u4 Z987 4),Z4960,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1620,(R (R Z5737 u48 48) u112 112),Z1620,Z1620⟩,⟨Z2442,(R Z6660 u110 110),Z2442,Z2442⟩⟩,⟨⟨(R u78 Z473 78),Z3601,Z7706,(R u78 Z473 78)⟩,⟨(R u87 Z1164 87),(R Z5126 u96 96),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u53 Z1879 53),Z5954,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2696,Z6905,Z2696,Z2696⟩⟩,⟨⟨Z641,Z3756,Z641,Z641⟩,⟨(R Z1339 u122 122),(R Z5412 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2034,Z6198,Z2034,Z2034⟩,⟨(R u64 Z2874 64),Z7066,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3257,Z7280,(R u4 Z150 4)⟩,⟨(R u65 Z840 65),(R (R Z4488 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1515,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1515,Z1515⟩,⟨Z2271,Z6493,Z2271,Z2271⟩⟩,⟨⟨Z329,Z3469,Z7506,Z329⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5000,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1712,Z5777,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6725,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z532,Z3641,Z7821,Z532⟩,⟨Z1198,(R (R Z5176 u48 48) u112 112),Z1198,Z1198⟩,⟨Z1935,(R Z6014 u110 110),Z1935,Z1935⟩,⟨(R u53 Z2735 53),Z6926,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3799,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1373,(R (R Z5488 u48 48) u112 112),Z1373,Z1373⟩,⟨(R u57 Z2100 57),Z6254,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2928 57),Z7116,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3317,Z7336,(R u68 Z169 68)⟩,⟨Z895,(R (R Z4652 u48 48) u112 112),Z895,Z895⟩,⟨Z1556,Z5662,Z1556,Z1556⟩,⟨Z2321,Z6538,Z2321,Z2321⟩⟩,⟨⟨(R u68 Z371 68),Z3501,Z7588,(R u68 Z371 68)⟩,⟨Z1093,Z5042,Z1093,Z1093⟩,⟨Z1763,(R (R Z5821 u48 48) u112 112),Z1763,Z1763⟩,⟨(R Z2607 u122 122),Z6782,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z563 4),Z3689,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1268 121),(R Z5340 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨Z2753,Z6959,Z2753,Z2753⟩⟩,⟨⟨Z717,Z3841,Z717,Z717⟩,⟨Z1399,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1399,Z1399⟩,⟨Z2154,Z6318,Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z7177,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z3003 57),(R Z7184 u110 110),(R u1 Z7 1)⟩,⟨Z722,Z3868,Z722,Z722⟩,⟨Z1415,(R (R Z5525 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2171,Z6338,Z2171,Z2171⟩⟩,⟨⟨(R u1 Z180 1),Z3327,Z7351,(R u1 Z180 1)⟩,⟨Z911,(R (R Z4665 u48 48) u112 112),Z911,Z911⟩,⟨Z1566,(R (R Z5680 u48 48) u112 112),Z1566,Z1566⟩,⟨(R Z2345 u110 110),Z6549,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u68 Z379 68),Z3530,Z7633,(R u68 Z379 68)⟩,⟨Z1104,(R Z5047 u120 120),Z1104,Z1104⟩,⟨Z1782,(R (R Z5838 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2621,Z6800,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z580 68),Z3696,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1277 121),(R Z5350 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1982,Z6094,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6975,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3098,Z7213,(R u65 Z29 65)⟩,⟨Z742,Z4104,Z742,Z742⟩,⟨Z1447,(R (R Z5571 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2212,Z6402,Z2212,Z2212⟩⟩,⟨⟨(R Z253 u14 14),Z3380,Z7423,(R Z253 u14 14)⟩,⟨Z958,Z4905,Z958,Z958⟩,⟨Z1608,(R Z5704 u120 120),Z1608,Z1608⟩,⟨Z2418,Z6610,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z431 65),Z3581,Z7675,(R u65 Z431 65)⟩,⟨Z1124,Z5100,Z1124,Z1124⟩,⟨(R u4 Z1825 4),Z5854,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z6872,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z626 78),Z3733,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1317,(R (R Z5398 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2020,Z6158,Z2020,Z2020⟩,⟨(R u53 Z2817 53),Z7024,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3171 64),Z7248,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z779 u14 14),Z4346,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1498,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1498,Z1498⟩,⟨(R Z2241 u123 123),Z6458,(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨(R Z306 u23 23),Z3427,Z7462,(R Z306 u23 23)⟩,⟨(R u68 Z1004 68),Z4976,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 Z1625 64),(R (R Z5754 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2447,(R Z6674 u110 110),Z2447,Z2447⟩⟩,⟨⟨Z499,Z3614,(R Z7728 u110 110),Z499⟩,⟨(R u87 Z1174 87),Z5142,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u117 Z1903 117),Z5974,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2716 u100 100),Z6910,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u78 Z680 78),Z3778,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1348,(R (R Z5424 u48 48) u112 112),Z1348,Z1348⟩,⟨(R Z2056 u48 48),Z6210,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2882,Z7077,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u64 Z3265 64),Z7296,(R u4 Z155 4)⟩,⟨(R u65 Z854 65),Z4551,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1533,(R Z5640 u96 96),Z1533,Z1533⟩,⟨(R (R Z2290 u100 100) u112 112),Z6510,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3475,Z7525,(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5014 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1735,(R (R Z5799 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2572,Z6742,Z2572,Z2572⟩⟩,⟨⟨Z543,Z3649,Z543,Z543⟩,⟨(R Z1207 u23 23),Z5190,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1948,Z6034,Z1948,Z1948⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z706,Z3806,Z706,Z706⟩,⟨Z1384,(R (R Z5493 u48 48) u112 112),Z1384,Z1384⟩,⟨(R u121 Z2119 121),Z6282,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2942 121),Z7143,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3013 57),Z7190,(R u1 Z12 1)⟩,⟨Z728,Z3877,Z728,Z728⟩,⟨Z1422,Z5536,Z1422,Z1422⟩,⟨(R Z2186 u122 122),Z6358,(R Z2186 u122 122),(R Z2186 u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z3341,Z7377,(R u65 Z206 65)⟩,⟨Z916,(R (R Z4670 u48 48) u112 112),Z916,Z916⟩,⟨(R u87 Z1590 87),(R (R Z5688 u48 48) u112 112),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2354,Z6557,Z2354,Z2354⟩⟩,⟨⟨(R u1 Z392 1),Z3547,Z7645,(R u1 Z392 1)⟩,⟨Z1110,Z5074,Z1110,Z1110⟩,⟨Z1790,(R (R Z5842 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2636,Z6823,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z587 68),Z3713,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1288,Z5367,Z1288,Z1288⟩,⟨Z1995,Z6114,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z6980,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3102 u122 122) u123 123),Z7228,(R u65 Z33 65)⟩,⟨Z746,Z4128,Z746,Z746⟩,⟨Z1471,Z5586,Z1471,Z1471⟩,⟨Z2219,Z6414,Z2219,Z2219⟩⟩,⟨⟨(R u78 Z263 78),Z3386,(R Z7430 u110 110),(R u78 Z263 78)⟩,⟨(R u4 Z973 4),Z4920,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 Z1613 64),(R (R Z5718 u48 48) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2423 u48 48),Z6630,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z456,Z3586,Z7685,Z456⟩,⟨Z1128,(R (R Z5108 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u4 Z1833 4),Z5867,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6886,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z631 78),Z3739,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1325,(R (R Z5402 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2025,Z6174,Z2025,Z2025⟩,⟨(R u117 Z2844 117),Z7038,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3206 u122 122) u128 128),Z7255,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z783 u48 48),(R (R (R Z4441 u48 48) u96 96) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1502,(R (R Z5621 u96 96) u120 120),Z1502,Z1502⟩,⟨Z2246,Z6472,Z2246,Z2246⟩⟩,⟨⟨(R u87 Z315 87),Z3443,Z7472,(R u87 Z315 87)⟩,⟨(R u68 Z1012 68),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1680,Z5766,Z1680,Z1680⟩,⟨(R Z2451 u112 112),(R Z6694 u110 110),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z517,Z3621,Z7785,Z517⟩,⟨(R u87 Z1178 87),(R (R Z5158 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u117 Z1911 117),Z5989,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2724 53),Z6915,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3784,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1362,(R (R Z5447 u48 48) u112 112),Z1362,Z1362⟩,⟨(R (R Z2079 u100 100) u120 120),Z6226,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2918 57),Z7093,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u64 Z3271 64),Z7301,(R u68 Z160 68)⟩,⟨Z877,Z4568,Z877,Z877⟩,⟨(R u78 Z1543 78),(R Z5644 u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2295,(R Z6518 u110 110),Z2295,Z2295⟩⟩,⟨⟨(R u4 Z351 4),Z3489,Z7555,(R u4 Z351 4)⟩,⟨Z1076,Z5023,Z1076,Z1076⟩,⟨Z1743,Z5804,Z1743,Z1743⟩,⟨Z2582,Z6758,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z548 4),Z3675,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5320 u48 48) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6940,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z710,Z3828,Z710,Z710⟩,⟨(R Z1392 u123 123),Z5502,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u121 Z2126 121),Z6298,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),(R Z7159 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3052,Z7194,(R u1 Z18 1)⟩,⟨Z734,Z3883,Z734,Z734⟩,⟨Z1435,(R (R Z5552 u48 48) u112 112),Z1435,Z1435⟩,⟨Z2191,Z6370,Z2191,Z2191⟩⟩,⟨⟨(R u65 Z214 65),Z3355,Z7386,(R u65 Z214 65)⟩,⟨(R Z940 u23 23),Z4676,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u87 Z1594 87),(R (R Z5692 u48 48) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6570,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z415 65),Z3564,Z7650,(R u65 Z415 65)⟩,⟨Z1116,Z5078,Z1116,Z1116⟩,⟨Z1805,(R (R Z5846 u48 48) u112 112),Z1805,Z1805⟩,⟨Z2649,Z6837,Z2649,Z2649⟩⟩,⟨⟨Z599,Z3722,Z599,Z599⟩,⟨Z1300,Z5374,Z1300,Z1300⟩,⟨Z2005,Z6129,Z2005,Z2005⟩,⟨(R u117 Z2786 117),Z6990,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3122 53) 57),(R Z7234 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z750,Z4186,Z750,Z750⟩,⟨Z1475,(R Z5592 u96 96),Z1475,Z1475⟩,⟨Z2226,Z6430,Z2226,Z2226⟩⟩,⟨⟨(R u78 Z274 78),Z3413,Z7438,(R u78 Z274 78)⟩,⟨(R u4 Z982 4),(R Z4948 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1617,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1617,Z1617⟩,⟨Z2439,Z6646,Z2439,Z2439⟩⟩,⟨⟨(R Z465 u14 14),Z3594,Z7699,(R Z465 u14 14)⟩,⟨(R u87 Z1161 87),(R (R (R Z5120 u48 48) u96 96) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u4 Z1838 4),Z5914,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2691,Z6901,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z635 78),Z3749,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1336 u122 122),Z5407,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2029,Z6190,Z2029,Z2029⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7048,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u64 Z3221 64),Z7276,(R u4 Z145 4)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4448 u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1509,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2266,Z6482,Z2266,Z2266⟩⟩,⟨⟨Z322,Z3462,Z7477,Z322⟩,⟨Z1023,(R Z4989 u96 96),Z1023,Z1023⟩,⟨(R u65 Z1698 65),(R (R Z5771 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6719,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z526,Z3635,(R Z7804 u110 110),Z526⟩,⟨Z1182,(R (R Z5172 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨(R u53 Z2728 53),Z6922,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3794,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1368,(R (R Z5466 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u57 Z2086 57),Z6246,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2922 57),Z7112,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3279 64),Z7314,(R u68 Z165 68)⟩,⟨Z887,Z4619,Z887,Z887⟩,⟨(R Z1548 u96 96),(R (R Z5649 u96 96) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2318,Z6533,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z365 68),Z3496,Z7578,(R u68 Z365 68)⟩,⟨Z1087,(R (R Z5039 u48 48) u112 112),Z1087,Z1087⟩,⟨(R Z1760 u100 100),(R (R Z5818 u48 48) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2599,Z6771,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z557 4),Z3683,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u57 Z1244 57),Z5330,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z6952,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z714,Z3837,Z714,Z714⟩,⟨Z1396,(R Z5509 u96 96),Z1396,Z1396⟩,⟨Z2147,Z6309,Z2147,Z2147⟩,⟨(R u57 Z2952 57),Z7170,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3069 64),(R Z7198 u110 110),(R u65 Z25 65)⟩,⟨Z738,Z3891,Z738,Z738⟩,⟨(R Z1443 u96 96),(R (R Z5567 u48 48) u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2198,(R Z6386 u110 110),Z2198,Z2198⟩⟩,⟨⟨Z228,Z3373,Z7405,Z228⟩,⟨(R u87 Z948 87),Z4708,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1598,Z5696,Z1598,Z1598⟩,⟨Z2414,Z6590,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z424 65),Z3572,(R Z7663 u110 110),(R u65 Z424 65)⟩,⟨Z1120,Z5083,Z1120,Z1120⟩,⟨(R Z1815 u100 100),(R (R Z5850 u48 48) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2665 u123 123),Z6856,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z620 u14 14),Z3727,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1311,(R (R Z5383 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2010,Z6142,Z2010,Z2010⟩,⟨(R Z2805 u120 120),Z7003,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u117 Z3148 117) 121),Z7240,(R u68 (R u65 Z64 65) 68)⟩,⟨Z755,Z4276,Z755,Z755⟩,⟨Z1485,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1485,Z1485⟩,⟨(R Z2236 u123 123),Z6444,(R Z2236 u123 123),(R Z2236 u123 123)⟩⟩,⟨⟨Z296,Z3420,Z7451,Z296⟩,⟨(R u4 Z989 4),Z4965,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u64 Z1621 64),Z5740,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2443,Z6661,Z2443,Z2443⟩⟩,⟨⟨(R u78 Z479 78),Z3602,(R Z7708 u110 110),(R u78 Z479 78)⟩,⟨(R u87 Z1165 87),Z5128,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u53 Z1885 53),Z5958,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2701,Z6906,Z2701,Z2701⟩⟩,⟨⟨Z644,Z3757,Z644,Z644⟩,⟨(R Z1340 u122 122),(R Z5414 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2042,Z6202,Z2042,Z2042⟩,⟨(R u64 Z2876 64),Z7068,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3258 u123 123) u128 128),Z7281,(R u4 Z151 4)⟩,⟨(R u65 Z843 65),Z4509,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1518,Z1518⟩,⟨Z2272,Z6494,Z2272,Z2272⟩⟩,⟨⟨Z334,Z3470,(R Z7508 u110 110),Z334⟩,⟨(R u117 Z1056 117),Z5001,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1720,(R (R Z5789 u48 48) u112 112),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6729,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z535,Z3642,(R Z7837 u110 110),Z535⟩,⟨Z1200,(R (R Z5177 u48 48) u112 112),Z1200,Z1200⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u53 Z2736 53),(R Z6928 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3800,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1375,(R (R Z5489 u48 48) u112 112),Z1375,Z1375⟩,⟨(R u57 Z2102 57),Z6262,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2929 57),Z7122,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3319,Z7337,(R u68 Z171 68)⟩,⟨Z897,(R (R Z4653 u48 48) u112 112),Z897,Z897⟩,⟨Z1557,Z5663,Z1557,Z1557⟩,⟨Z2334,Z6541,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z372 68),Z3503,Z7595,(R u68 Z372 68)⟩,⟨Z1098,(R Z5043 u120 120),Z1098,Z1098⟩,⟨(R Z1764 u100 100),(R (R Z5822 u48 48) u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2608 u122 122),Z6787,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z564 4),Z3690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1270 121),(R Z5342 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1974 u110 110),Z6078,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2754 53),Z6971,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z718,Z3854,Z718,Z718⟩,⟨Z1400,(R (R Z5517 u96 96) u120 120),Z1400,Z1400⟩,⟨Z2157,Z6322,Z2157,Z2157⟩,⟨(R u57 Z2956 57),Z7178,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43894 ok43894)
