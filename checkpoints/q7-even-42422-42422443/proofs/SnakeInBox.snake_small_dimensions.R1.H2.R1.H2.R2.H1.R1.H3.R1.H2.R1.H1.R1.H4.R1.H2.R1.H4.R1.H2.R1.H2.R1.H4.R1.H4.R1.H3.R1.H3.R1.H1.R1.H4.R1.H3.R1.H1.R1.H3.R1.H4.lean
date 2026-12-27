import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38125 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3244301) (lf 103366441533496) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1080966174210916410) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 103366442483872) (lf 837768492777685044) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003074083391570215076) (lf 1022435873675477028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1646737) (lf 3547567) (lf 1646737) (lf 1646737)) (node (lf 12550758563) (lf 1080989263820882020) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 9298239979323086733370) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 5903624713299868942348) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1080966172666970140) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1135039055815114842) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 107761669537806) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404368996933625331722) (lf 136348502523932) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515701) (lf 9150422824656682041388) (lf 1515701) (lf 1515701)) (node (lf 14564384921) (lf 1022401787740766228) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 90170288537626) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597575) (lf 3211543) (lf 972891874627551294) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1135020364721520718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369576645) (lf 9298122882434240004148) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 124809469362224) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11476885643) (lf 3244369) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059277) (lf 1135043454465704056) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 7969714092754625363980) (lf 8389533805) (lf 8389533805))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1035945568885194780) (lf 1466515) (lf 1466515)) (node (lf 16443449493) (lf 9371981942711529554020) (lf 16443449493) (lf 16443449493)) (node (lf 811059) (lf 999883789603913748) (lf 811059) (lf 811059))) (node (node (lf 2214830101) (lf 1026915281966759980) (lf 2214830101) (lf 2214830101)) (node (lf 34638576115739) (lf 1135001672419590188) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389402653) (lf 1022407285433204758) (lf 8389402653) (lf 8389402653)) (node (lf 1121531563521933528) (lf 891800691847708704) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1613957) (lf 3260709) (lf 14899937368) (lf 1613957)) (node (lf 3288670245) (lf 1117010364392734806) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 9371972909123995729972) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659657) (lf 1022435875286089788) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637904994347) (lf 1116987273641295900) (lf 34637904994347) (lf 34637904994347)) (node (lf 122609439662223) (lf 1117010363385856086) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211047) (lf 7969930265536739541004) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 94567060045852) (lf 14429659287) (lf 14429659287)) (node (lf 103915996995733) (lf 1135030259721961500) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110882003) (lf 1022399588180606988) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 14966546575) (lf 1035923580733145134) (lf 14966546575) (lf 14966546575)) (node (lf 68723570860085) (lf 810743596478529582) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510223393) (lf 1022418280818081818) (lf 6510223393) (lf 6510223393)) (node (lf 139105000128748) (lf 846766894060372004) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 335889) (lf 3473717) (lf 335889) (lf 335889)) (node (lf 8560118009301034123428) (lf 138547391594586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 124809469624400) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957263) (lf 3457381) (lf 5435957263) (lf 5435957263)) (node (lf 1071953480082833550) (lf 927840484519739420) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12396716473473078722576) (lf 1026943867054456922) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 8560027918612425900046) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 9060433948) (lf 10268893333) (lf 10268893333)) (node (lf 16577405095) (lf 1144052852273938460) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 90170020102166) (lf 16980549813) (lf 16980549813))) (node (node (lf 1319065) (lf 1035926879268028468) (lf 1319065) (lf 1319065)) (node (lf 16980091061) (lf 9298122879135705120814) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 14899527718) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3211535) (lf 118759604551736) (lf 286731)) (node (lf 125906229436579) (lf 1135009369605242938) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 9297996781644673400884) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 1022413883576811558) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7379454317793767374980) (lf 3260741) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1135032459483644004) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415693) (lf 9372080998813587701818) (lf 14027415693) (lf 14027415693)) (node (lf 1958115) (lf 999880490532110348) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 963883575726948380) (lf 16174686377) (lf 16174686377)) (node (lf 6107586579) (lf 1144052852273938522) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587504) (lf 999913476015652878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18143888236565) (lf 138547525812252) (lf 18143888236565) (lf 18143888236565)) (node (lf 2039993) (lf 8855364991469339918380) (lf 2039993) (lf 2039993)) (node (lf 16711885001) (lf 1022408384810631188) (lf 16711885001) (lf 16711885001)) (node (lf 2023639) (lf 114359544709146) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 3326231) (lf 15570108478) (lf 1335443)) (node (lf 11745435815) (lf 1144027563976278094) (lf 11745435815) (lf 11745435815)) (node (lf 47834058006599) (lf 1080962874132348980) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 11812167728) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 1144052852743716988) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551566) (lf 8855473096552094679118) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389500973) (lf 7231862344203410636812) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836931263069331460) (lf 3408255) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638579237) (lf 1144031961552699420) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154915823764) (lf 9372063007504822370404) (lf 134154915823764) (lf 134154915823764)) (node (lf 2056437) (lf 6936696429023057936404) (lf 2056437) (lf 2056437))) (node (node (lf 33537050976269) (lf 1135001673023848492) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 9371954890327439704108) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862871) (lf 1022420479572934678) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531562716496056) (lf 108862389141536) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 123154228576346) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 15235252284) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863866925062) (lf 3539291) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637770711055) (lf 837765192095219740) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 8486511197877514797142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 127552744914956) (lf 8523735143) (lf 8523735143))) (node (node (lf 1761431) (lf 98964972404764) (lf 1761431) (lf 1761431)) (node (lf 101716973625493) (lf 1117018059967332380) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 8560136008302017871892) (lf 8389599349) (lf 8389599349))) (node (node (lf 122056529363094) (lf 1116988373152940039) (lf 122056529363094) (lf 122056529363094)) (node (lf 33538661785629) (lf 7600896323561772761134) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025179297) (lf 972862188551864346) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703804) (lf 8560181053094384680996) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 79791760605869320014184452) (lf 3277113) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 139647037456474) (lf 3154468899) (lf 3154468899)) (node (lf 14564270279) (lf 1080966172667232314) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1044959922616074328) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1026919677798285340) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448465) (lf 1135030259721961562) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 91268994875406) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 123154362794012) (lf 10805780629) (lf 10805780629)) (node (lf 101167016493206) (lf 8412499018511429255212) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076798002144061472918) (lf 1022408384407977998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 999902481436082198) (lf 2023543) (lf 2023543))) (node (node (lf 15100813457) (lf 1116991671687872519) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 1116988373153300526) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 124809469231136) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 8560136023695180660784) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 999906882032795708) (lf 548899)) (node (lf 125906229502117) (lf 963883579015348302) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8486430114392524308532) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812062219) (lf 3293511) (lf 1812062219) (lf 1812062219)) (node (lf 59926672416781) (lf 1117019160351539302) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906513037) (lf 1008919572671840334) (lf 15906513037) (lf 15906513037)) (node (lf 1859787) (lf 6936669403027247153164) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 8855473106447699329120) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 127552879132686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15944730714125) (lf 139647037456412) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 8855401020266358947884) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 1022425976996937748) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164280) (lf 90170691190816) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1089541) (lf 3277083) (lf 127556503011396) (lf 1089541)) (node (lf 15503515811) (lf 1008923973201428566) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8412724202890844700724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500754985) (lf 1022431476971077688) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887652997286160605188) (lf 3473751) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130304812884109) (lf 837764092583575580) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945543) (lf 9372026966613175435342) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 8560081960708442816524) (lf 16175177901) (lf 16175177901))) (node (node (lf 810731505810817156) (lf 3539327) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 131948912263196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 9298276032309361573990) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 999887088138846228) (lf 2056439) (lf 2056439))) (node (node (lf 10805797015) (lf 810743599498428462) (lf 10805797015) (lf 10805797015)) (node (lf 1126003273486450858) (lf 9298194935630231552044) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114603743) (lf 124809469149206) (lf 17114603743) (lf 17114603743)) (node (lf 1007707) (lf 127554087092256) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1368199) (lf 3440941) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 125353386082394) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 9372080995515052818484) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 16845930564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 3318163) (lf 11745222795) (lf 11745222795)) (node (lf 97318524477583) (lf 1008901980485435420) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9298185951520720978006) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 82472901722126) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 102263507337244) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759972) (lf 1117019159478976540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1022425976460066828) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 8560181044298291658772) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 837768495663366196) (lf 1318945) (lf 1318945)) (node (lf 11658617006051033448476) (lf 927837186790375470) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1013431976446263456) (lf 15234973722) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1720444884832141374) (lf 127554355527716) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1384583) (lf 3391803) (lf 1384583) (lf 1384583)) (node (lf 3959775243) (lf 1035951068658057312) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 8412724206189379584058) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 2056414) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3457387) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 1135006070465789980) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206729) (lf 1117018059967332442) (lf 15101206729) (lf 15101206729)) (node (lf 62129454063665) (lf 96766553096206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942553) (lf 126452763508764) (lf 14563942553) (lf 14563942553)) (node (lf 135252279607446) (lf 8855247897879028072492) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526426882121) (lf 1022425976594284558) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 114359276273686) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 963872583899070522) (lf 11476967587) (lf 11476967587)) (node (lf 12685090977) (lf 9298167915131978907694) (lf 12685090977) (lf 12685090977)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 118759872987196) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1035941172919189582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 963869282344288308) (lf 1614019) (lf 1614019)) (node (lf 135805189808295) (lf 1022418282294476848) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 1135039056419192944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963874826322060) (lf 1135020364117262414) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1663147) (lf 6936696424625011425292) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 1144027563506122780) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 9372026976508780085344) (lf 14564352149) (lf 14564352149)) (node (lf 958515) (lf 82473304375316) (lf 958515) (lf 958515))) (node (node (lf 1946378253) (lf 837764097616855084) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 1026915279752085548) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1044959918052671508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775325369) (lf 7969786161343779700768) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 565253) (lf 3277089) (lf 118761215164496) (lf 565253)) (node (lf 2751782949) (lf 1035945570965700694) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 9298167918430513791028) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 15235219512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774698310208405636) (lf 3227993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1008900880973791260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 1008923970718351446) (lf 122609573945487) (lf 122609573945487)) (node (lf 2072813) (lf 103363488743436) (lf 2072813) (lf 2072813))) (node (node (lf 1252047977019793414) (lf 131950455947269) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 93091568025198314593337380) (lf 1026943867054456860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 9372081028500401651824) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056419) (lf 999889287162134548) (lf 2056419) (lf 2056419))) (node (node (lf 14966595735) (lf 95666572050478) (lf 14966595735) (lf 14966595735)) (node (lf 1126002723126591642) (lf 9298276000423524368428) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621446862) (lf 1022405086678351898) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 2056379) (lf 8560081973902582349860) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335879) (lf 3178801) (lf 335879) (lf 335879)) (node (lf 15637749925) (lf 131950455947354) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 9298086856935755857978) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803241) (lf 1044959921408114758) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 1116988373152940060) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 62127843434513) (lf 9298239994716249522262) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 7674566188674247294990) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893717) (lf 117653515763717) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 1135039055815114780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 1044959917515800588) (lf 135804653068487) (lf 135804653068487)) (node (lf 2040053) (lf 127553281785876) (lf 2040053) (lf 2040053))) (node (node (lf 1297089471455658008) (lf 98964972716084) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 103916399665325) (lf 9371873826633658515502) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709555343520) (lf 1022413883174158368) (lf 123709555343520) (lf 123709555343520)) (node (lf 140204511772910) (lf 103365233573926) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1384581) (lf 3309885) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 1135030260460388448) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8486529196882861523002) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 6493893502061884063756) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3441009) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 102260621656092) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1117019159478976602) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488242360368) (lf 8560136005003482988558) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 50031738724379) (lf 131948911755271) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279119897) (lf 7896044227642150830124) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900407449987383320) (lf 1044959917650018318) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712130791) (lf 6493974574551758274586) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351717) (lf 1008908580172857402) (lf 1351717) (lf 1351717)) (node (lf 12617973936) (lf 9298239972726016966702) (lf 12617973936) (lf 12617973936)) (node (lf 9003074085041039229124) (lf 124805576114212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 14899609648) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155655) (lf 3260685) (lf 107764488110136) (lf 155655)) (node (lf 125905424130211) (lf 1116994971095728186) (lf 125905424130211) (lf 125905424130211)) (node (lf 1597507) (lf 8264979113515059462196) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 124809469263908) (lf 1892455) (lf 1892455))) (node (node (lf 1384601) (lf 3178821) (lf 1384601) (lf 1384601)) (node (lf 12550758539) (lf 1117018060839911524) (lf 12550758539) (lf 12550758539)) (node (lf 1663115) (lf 9372026955618059157562) (lf 1663115) (lf 1663115)) (node (lf 2056429) (lf 6051198665889813790732) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1116994970222805020) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1144046255204073562) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 8560181040999756775438) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 138546786828293) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 9297996777246626889772) (lf 16711622837) (lf 16711622837)) (node (lf 15101272265) (lf 720657310883774484) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 96767358402586) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204363) (lf 3227927) (lf 13959299134) (lf 1204363)) (node (lf 10847144904496058220550) (lf 1135020364117164039) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 1008905279020679220) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1044959919931719728) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624369291) (lf 3260753) (lf 13624369291) (lf 13624369291)) (node (lf 103915728511141) (lf 1144050653720461432) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139655) (lf 9371954909019137376334) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194605) (lf 999887087601975308) (lf 7584194605) (lf 7584194605))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 1080981565829988380) (lf 12550824099) (lf 12550824099)) (node (lf 16443285653) (lf 9298240002412830916708) (lf 16443285653) (lf 16443285653)) (node (lf 679987) (lf 84672327663636) (lf 679987) (lf 679987))) (node (node (lf 33537319477261) (lf 1035922481221517356) (lf 33537319477261) (lf 33537319477261)) (node (lf 32439015923739) (lf 1144008871808548908) (lf 32439015923739) (lf 32439015923739)) (node (lf 191321466421276) (lf 1022408384944848918) (lf 191321466421276) (lf 191321466421276)) (node (lf 1121531563521933496) (lf 936836688792502304) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1105927) (lf 3309861) (lf 15571075176) (lf 1105927)) (node (lf 3825541157) (lf 1135024762768031830) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 8855473082258443518004) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 124809469460540) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994343) (lf 1135001672419213340) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 1135024762163773526) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 114358605185036) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237139) (lf 95666437472284) (lf 1237139) (lf 1237139)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 1022401787203895308) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 828743699457835028) (lf 1728691) (lf 1728691))) (node (node (lf 14966513807) (lf 1035923580867362862) (lf 14966513807) (lf 14966513807)) (node (lf 33539064438813) (lf 8264952088618760306734) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 1022420479841370138) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703804) (lf 999902482375606308) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598033) (lf 3522869) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 138546787336199) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 1008908577555562554) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579047833768) (lf 1044959922079203408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731789) (lf 3359079) (lf 2214731789) (lf 2214731789)) (node (lf 1071952929991475342) (lf 963869282075574300) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027448521) (lf 1035951066443415642) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 90169483231246) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 123151744991237) (lf 10805780631) (lf 10805780631)) (node (lf 16577405079) (lf 6862972516317008347180) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 91269531746326) (lf 2007269) (lf 2007269))) (node (node (lf 1319057) (lf 1035926879402246196) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 1008901980485795886) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3244303) (lf 14899675192) (lf 548875)) (node (lf 99517413531813) (lf 1135009369739460666) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 9371783757939645825076) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1022420480646676518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 1144039658604183652) (lf 33538393350181) (lf 33538393350181)) (node (lf 13624713357) (lf 963883575995449422) (lf 13624713357) (lf 13624713357)) (node (lf 2056431) (lf 81373255860236) (lf 2056431) (lf 2056431))) (node (node (lf 5570256915) (lf 3375481) (lf 5570256915) (lf 5570256915)) (node (lf 16174686353) (lf 113255738097692) (lf 16174686353) (lf 16174686353)) (node (lf 12470404365078690807826) (lf 8486529217773582450784) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8892402629997261095088) (lf 114358739402766) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236557) (lf 139646432673797) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 9298086849239174463532) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1022413882368851988) (lf 16711884953) (lf 16711884953)) (node (lf 2039929) (lf 118757591285786) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 3162395) (lf 8560181070686570725444) (lf 1597587)) (node (lf 15503532199) (lf 1144027563506122759) (lf 15503532199) (lf 15503532199)) (node (lf 56630151028807) (lf 1116991671688183860) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 16845766704) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887580933094851559428) (lf 3359063) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577741) (lf 1144052852877934716) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920481182758518798) (lf 9298194954321929224270) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175177957) (lf 999889286625263628) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876947) (lf 3441023) (lf 10268876947) (lf 10268876947)) (node (lf 29140480991253) (lf 123151745499164) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070428668052) (lf 9372081021903331885156) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007267) (lf 720657308400746516) (lf 2007267) (lf 2007267))) (node (node (lf 1946329101) (lf 1135001673158066220) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124557991190806554) (lf 9298185928430976794668) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321431) (lf 1022425977131155478) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 114359947362336) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 581639) (lf 3260711) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 123151745499143) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 9372026952319524274228) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915945) (lf 16845865020) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96216999387275) (lf 3178845) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 927837185984806940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297806) (lf 8855446079352376918102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 8559955861018387841038) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 98959536390151) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 1135032458745249820) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1022413881831981068) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 103364025614356) (lf 8121131109) (lf 8121131109))) (node (node (lf 122056529363086) (lf 1135002772535476270) (lf 122056529363086) (lf 122056529363086)) (node (lf 68723570810925) (lf 837765194242801710) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025113761) (lf 1022435873004388378) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089087) (lf 999917875538624548) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1106053) (lf 3309881) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 1026943869269082208) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 1116994970223067194) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 15235481688) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 3342697) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1035926877187244060) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 1144037459110920282) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 7674638246268285353998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393365) (lf 125353251864604) (lf 12416393365) (lf 12416393365)) (node (lf 135252279705766) (lf 6862999537914772619308) (lf 135252279705766) (lf 135252279705766)) (node (lf 9076798001593970114710) (lf 1022413881966198798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 103364159832086) (lf 8523817079) (lf 8523817079))) (node (node (lf 1335331) (lf 1135006071070359604) (lf 1335331) (lf 1335331)) (node (lf 174826577149998) (lf 1135002771931217966) (lf 174826577149998) (lf 174826577149998)) (node (lf 1876069) (lf 1044959918857977888) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 103365904662576) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 107764756545596) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 113258623877198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459205866317692932) (lf 8855364995867386429492) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777063) (lf 1022435873809694758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906414733) (lf 1035941170838716494) (lf 15906414733) (lf 15906414733)) (node (lf 1859755) (lf 999883789067042828) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 1080977167783411740) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 9298194964217533874272) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 33537051025429) (lf 783720902088310828) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 9298122878036193493036) (lf 16711622837) (lf 16711622837)) (node (lf 6107586635) (lf 1022431474555158548) (lf 6107586635) (lf 6107586635)) (node (lf 13872496543863466033208) (lf 7674593220167616217120) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 106501) (lf 3178785) (lf 114362497499206) (lf 106501)) (node (lf 15503581351) (lf 1008923973335646294) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8486511179185817124916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 1022435875017654328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940491) (lf 3490135) (lf 9731940491) (lf 9731940491)) (node (lf 6936768500368374268044) (lf 927836086473162780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 9298276019115222040654) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 96766418878476) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 113258757996549) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 136347495645212) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 9372063008604333998182) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 87970862596116) (lf 2023651) (lf 2023651))) (node (node (lf 10805797007) (lf 927837189676056622) (lf 10805797007) (lf 10805797007)) (node (lf 1126003273486450842) (lf 9371981911925203976236) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967038159) (lf 1044959918186889238) (lf 14967038159) (lf 14967038159)) (node (lf 1007675) (lf 91270471270436) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1630343) (lf 3457325) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 126452763508826) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 927843783860142138) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 1022431477910601798) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892706443) (lf 3375457) (lf 13892706443) (lf 13892706443)) (node (lf 131403519221927) (lf 1026916379263352860) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 9371972927815693402198) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449731119) (lf 84671925010446) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 102263641554972) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759956) (lf 1135033558256893980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1022431474018287628) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 108861583835156) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528777241) (lf 927840488210939956) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107381) (lf 8265069182209072152622) (lf 12685107381) (lf 12685107381)) (node (lf 123709958062240) (lf 16845586458) (lf 123709958062240) (lf 123709958062240)) (node (lf 1720444884832075838) (lf 999895885439959078) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1646727) (lf 3440955) (lf 1646727) (lf 1646727)) (node (lf 11745468587) (lf 1080987064797626464) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 8855446063959214129210) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 15571116136) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3285391) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 1144013269854748700) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16174948553) (lf 1135032458745249882) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992464) (lf 8560117990604973473806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 126450682527751) (lf 14564139161) (lf 14564139161)) (node (lf 135251876954262) (lf 9150395803058917769260) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526426882073) (lf 1022431474152505358) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 118757322850326) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 102263507599418) (lf 12013838499) (lf 12013838499)) (node (lf 12685025441) (lf 9371954891426951331886) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211529) (lf 7969930285327948841008) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1044957171957956668) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1080977169192976462) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 8265105214304626065460) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 1022425978875985968) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 1144046255673950320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332376204) (lf 1144027563506221134) (lf 129756332376204) (lf 129756332376204)) (node (lf 9224444023323630321834) (lf 720652910354235404) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 117653784674332) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 9298276029010826690656) (lf 14161584277) (lf 14161584277)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 4093878299) (lf 963864887183458348) (lf 4093878299) (lf 4093878299)) (node (lf 34638710399003) (lf 1035922479141044268) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402715) (lf 15234924564) (lf 8389402715) (lf 8389402715)) (node (lf 136905641238745) (lf 96767761055776) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1155205) (lf 3326241) (lf 14899871824) (lf 1155205)) (node (lf 3288670247) (lf 1035945571099918422) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 9371954894725486215220) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 16845832248) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3277145) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1026915279751708700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 1026938369496268886) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484269) (lf 9395748876) (lf 16980484269) (lf 16980484269))) (node (node (lf 1252047976952643590) (lf 136348368306183) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 93091568025196665124454420) (lf 1035951066443415580) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788950) (lf 9372081032898448162936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056403) (lf 8560027921910960783380) (lf 2056403) (lf 2056403))) (node (node (lf 14966595727) (lf 1008901982968873006) (lf 14966595727) (lf 14966595727)) (node (lf 1548349) (lf 9372062976718496792620) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1022407285701640218) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 96768029491236) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598023) (lf 3309873) (lf 598023) (lf 598023)) (node (lf 12416589993) (lf 136348368306266) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 963872580879171642) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579048063176) (lf 15235334214) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973581) (lf 3375461) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082866342) (lf 1135002771930857500) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12396644407632502259728) (lf 9372026971011221946454) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194287) (lf 7969714093854136991758) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825475609) (lf 117653515763719) (lf 3825475609) (lf 3825475609)) (node (lf 12416606375) (lf 1144046255204073500) (lf 12416606375) (lf 12416606375)) (node (lf 122609976533143) (lf 15234859020) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 6789122477532624715798) (lf 16712114357) (lf 16712114357))) (node (node (lf 1297089471455658000) (lf 1008905281503756340) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 139100906021045) (lf 963865983809404974) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 1022418281220735008) (lf 827491) (lf 827491)) (node (lf 140204511772894) (lf 11140579366) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1646725) (lf 3162431) (lf 1646725) (lf 1646725)) (node (lf 11745452195) (lf 1144037459580928096) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 8855464078357723643962) (lf 6107553867) (lf 6107553867)) (node (lf 1007659) (lf 7674485122781442850828) (lf 1007659) (lf 1007659))) (node (node (lf 14026940557) (lf 3457393) (lf 14026940557) (lf 14026940557)) (node (lf 11879702673) (lf 1008908577555300380) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 1135033558256894042) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312604388730732592) (lf 103363622961166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738707987) (lf 131950455947292) (lf 50031738707987) (lf 50031738707987)) (node (lf 1405154423310975000) (lf 837764094731173932) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272279) (lf 15234875406) (lf 15101272279) (lf 15101272279)) (node (lf 16712130775) (lf 6936696432321592819738) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528894341157) (lf 1026922978548154426) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617973920) (lf 9372026949020989390894) (lf 12617973920) (lf 12617973920)) (node (lf 9003074085041039229092) (lf 1022424878559035428) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 127555160834096) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548871) (lf 3326221) (lf 108863999754296) (lf 548871)) (node (lf 99517413499043) (lf 1116994970222804999) (lf 99517413499043) (lf 99517413499043)) (node (lf 4765294659) (lf 8855274923874838855732) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1646745) (lf 3195205) (lf 1646745) (lf 1646745)) (node (lf 6862972516324592599178) (lf 1117018059967332359) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 9298276008120105762874) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 6493920523659648335884) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1135009369000722460) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 1135043453861691482) (lf 5839151171) (lf 5839151171)) (node (lf 132506789224625) (lf 108861181181966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 138547391594524) (lf 12550627467) (lf 12550627467)) (node (lf 1515689) (lf 9371783753541599313964) (lf 1515689) (lf 1515689)) (node (lf 16711950553) (lf 1022405086275698708) (lf 16711950553) (lf 16711950553)) (node (lf 16577781975) (lf 103364428267546) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 3277079) (lf 14496235582) (lf 1335435)) (node (lf 10847144907794660253702) (lf 1135020364855738446) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1876165) (lf 1026919677798596660) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 11811971120) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3293521) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 1144050653250650119) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 9298185947122674466894) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 87970325725196) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 1117010363385823260) (lf 12550824083) (lf 12550824083)) (node (lf 134154915823812) (lf 9372026978707803340900) (lf 134154915823812) (lf 134154915823812)) (node (lf 111830139851395718072385586) (lf 6493974571253223391252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830093) (lf 1080958477495304236) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124558541550665770) (lf 8855446056262632734764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 191323345518620) (lf 1022413882503069718) (lf 191323345518620) (lf 191323345518620)) (node (lf 1121531563521802424) (lf 972865486348337184) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 122887) (lf 3162407) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 1135024762902249558) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 9150620987438333214772) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404873) (lf 1044959920737026108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370723237347941498886) (lf 3473755) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 1144008871808172060) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1144031961552732246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 118756651761676) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642899) (lf 95666571690012) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 1035953265466703900) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1022405085738827788) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 101165002326036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87971266216078) (lf 1080959577006932014) (lf 87971266216078) (lf 87971266216078)) (node (lf 68723570860077) (lf 8855247898978539700270) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401054597152) (lf 1022425977399590938) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 139105000128700) (lf 103365099356196) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 335897) (lf 3178809) (lf 335897) (lf 335897)) (node (lf 3154485291) (lf 138547525812314) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1026922976333479994) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052578913616040) (lf 15235416144) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473613) (lf 3408231) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 98962086723612) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 1080987063388209242) (lf 15101206735) (lf 15101206735)) (node (lf 17114718383) (lf 999890386271125518) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 123154228576284) (lf 12416393367) (lf 12416393367)) (node (lf 12013854871) (lf 7895990184446622285868) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 96767089967126) (lf 16443547829) (lf 16443547829))) (node (node (lf 1843361) (lf 1080962875541815348) (lf 1843361) (lf 1843361)) (node (lf 139100905971885) (lf 1026916379263713326) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 101166881374256) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 127555697705016) (lf 286739)) (node (lf 125905692598437) (lf 1144016568860000314) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161600707) (lf 927840485325258804) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 124805710331942) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513093) (lf 8265105228598277226574) (lf 15906513093) (lf 15906513093)) (node (lf 1958091) (lf 82472767504396) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1008919572671741980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761491) (lf 8855464099248444571744) (lf 1761491) (lf 1761491)) (node (lf 1085498367919390896) (lf 118756785979406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537319477275) (lf 139646903238684) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 963864884297777196) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 1022418280415428628) (lf 136904298930377) (lf 136904298930377)) (node (lf 66527500640313) (lf 14899429402) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597603) (lf 3195163) (lf 999917877686108228) (lf 1597603)) (node (lf 11745419427) (lf 117656670388310) (lf 11745419427) (lf 11745419427)) (node (lf 56630687899719) (lf 1135006070466101300) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 1022420481854636088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3408215) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 783720896249823260) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920480632667160590) (lf 9371981930616901648462) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980517101) (lf 90169349013516) (lf 16980517101) (lf 16980517101))) (node (node (lf 12147925139) (lf 3473791) (lf 12147925139) (lf 12147925139)) (node (lf 33538930286629) (lf 125351037190172) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 9298240003512342544486) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 4093878293) (lf 1144008872278605868) (lf 4093878293) (lf 4093878293)) (node (lf 103916399648923) (lf 9371972904725949218860) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862863) (lf 1022431474689376278) (lf 140202833862863) (lf 140202833862863)) (node (lf 1024123) (lf 118757993938976) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1171591) (lf 3309863) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 123154362794074) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 9298276004821570879540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 127558583386174) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745239183) (lf 3244381) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510375) (lf 963865983540641820) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 9298167937122211463254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 81373390077966) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 98965106622492) (lf 1677910037) (lf 1677910037)) (node (lf 134702322458773) (lf 1144039658134208540) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1022418279878557708) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131061) (lf 9932619796) (lf 8121131061) (lf 8121131061))) (node (node (lf 122056529330318) (lf 1135002772669693998) (lf 122056529330318) (lf 122056529330318)) (node (lf 68723570810909) (lf 8412553062806469427246) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709622460577) (lf 124809469181978) (lf 123709622460577) (lf 123709622460577)) (node (lf 1720444884832141422) (lf 118758262374436) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1187975) (lf 3326265) (lf 1187975) (lf 1187975)) (node (lf 3154468875) (lf 1026943869403299936) (lf 3154468875) (lf 3154468875)) (node (lf 14027399365) (lf 1135009369000984634) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 127558584352872) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1080962874132037660) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353743) (lf 1035953265466703962) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 999895883829346318) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877013) (lf 125351036682247) (lf 14563877013) (lf 14563877013)) (node (lf 135252279705750) (lf 810742496966901804) (lf 135252279705750) (lf 135252279705750)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 10066837526) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 1144013270325116980) (lf 2617548835) (lf 2617548835)) (node (lf 174830805049402) (lf 1144009971320176686) (lf 174830805049402) (lf 174830805049402)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 11811668016) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 108864268189756) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1008919575154917454) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 9150512901047276126260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 124809469280294) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 1135033558995271782) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756332376260) (lf 1080977167783510094) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056395) (lf 84671790792716) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 1482931) (lf 1117005965339246620) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 9371981940512506298464) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 6789077440436839301140) (lf 958563) (lf 958563))) (node (node (lf 1946378261) (lf 783720902222528556) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 9371909854331165917228) (lf 16711622825) (lf 16711622825)) (node (lf 6107586587) (lf 1022435872601735188) (lf 6107586587) (lf 6107586587)) (node (lf 113643491687329514818043960) (lf 7969741125347505913888) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 172037) (lf 3211553) (lf 14899789894) (lf 172037)) (node (lf 8486285992611741450374) (lf 1026938371710943318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8855446060660679245876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227497) (lf 124809469427768) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11610988683) (lf 3178841) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488486564) (lf 963864884028997660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 9372062995410194464846) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941733) (lf 101164465455116) (lf 1941733) (lf 1941733))) (node (node (lf 1252013892092182534) (lf 125353386082309) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 33538661720085) (lf 138546787336220) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 9372081023002843512934) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 6936714443421567451156) (lf 2023635) (lf 2023635))) (node (node (lf 14966595739) (lf 963865986829303854) (lf 14966595739) (lf 14966595739)) (node (lf 1126003273486385306) (lf 9298239971626505338924) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114587351) (lf 15234940950) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 6936768495413189017636) (lf 2072827) (lf 2072827)))) (node (node (node (lf 139271) (lf 3522861) (lf 139271) (lf 139271)) (node (lf 11879653541) (lf 126452897726554) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8265069188806141919290) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 1022435875957178438) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13892968591) (lf 3440993) (lf 13892968591) (lf 13892968591)) (node (lf 131403519221903) (lf 1035923578652311580) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 8855473100950141190230) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 6493974567954688507918) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 113254932381701) (lf 2214797333) (lf 2214797333)) (node (lf 9002839869819446395028) (lf 1144040757645852700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1022435872064864268) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 114359142055956) (lf 16980582645) (lf 16980582645))) (node (node (lf 1297054836503805968) (lf 927840488345157684) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12685107373) (lf 8855364992568851546158) (lf 12685107373) (lf 12685107373)) (node (lf 123709957996704) (lf 1022407286104293408) (lf 123709957996704) (lf 123709957996704)) (node (lf 14093884496544902529086) (lf 96768163708966) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3473723) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 1080987064931844192) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 9298167921729048674362) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 16846225512) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3375473) (lf 14026940559) (lf 14026940559)) (node (lf 11879702701) (lf 927843783054671900) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 1144039658134208602) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992432) (lf 101164599672846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7969822190145161576596) (lf 126452897726492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 14899396630) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476983971) (lf 102263641817146) (lf 11476983971) (lf 11476983971)) (node (lf 12416589985) (lf 9298185929530488422446) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644005) (lf 1022418281489170468) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 114361021104176) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 14899707964) (lf 1138823)) (node (lf 1368103) (lf 1080977169327194190) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 8855401024664405458996) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 1022431476434206768) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 1144046255808168048) (lf 97318390292621) (lf 97318390292621)) (node (lf 129755929673868) (lf 8486511193479468286030) (lf 129755929673868) (lf 129755929673868)) (node (lf 1941613) (lf 7305631306099873546252) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 1008923970718318620) (lf 1532083) (lf 1532083)) (node (lf 16443449541) (lf 9372081019704308629600) (lf 16443449541) (lf 16443449541)) (node (lf 974899) (lf 6493947549655459119124) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 94566926204972) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064487963) (lf 1080958476085837868) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510305309) (lf 1022401787874983958) (lf 6510305309) (lf 6510305309)) (node (lf 136905641107641) (lf 101165807632416) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3178789) (lf 127557308317776) (lf 1220741)) (node (lf 3825541159) (lf 1080981567239487574) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 8855464075059188760628) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404901) (lf 1022425979681292348) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 43433863553039) (lf 3342681) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 1035922479140667420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 1035945568885227606) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941677) (lf 8560181039900245147660) (lf 1941677) (lf 1941677))) (node (node (lf 1253527) (lf 138547391594503) (lf 1253527) (lf 1253527)) (node (lf 93091568025198314593222676) (lf 1080987063388209180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713690646) (lf 1022395190134030348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056371) (lf 90169885884436) (lf 2056371) (lf 2056371))) (node (node (lf 10403111055) (lf 1008901983103090734) (lf 10403111055) (lf 10403111055)) (node (lf 33539064504365) (lf 9372080991117006307372) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288977) (lf 1022408385213284378) (lf 6510288977) (lf 6510288977)) (node (lf 8389500989) (lf 828752495550857252) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 139269) (lf 3375413) (lf 139269) (lf 139269)) (node (lf 15637815465) (lf 136347495645191) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063144) (lf 16845946950) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731791) (lf 3391845) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 1144009971319816220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540187664) (lf 9298276023513268551766) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718439) (lf 87970459942926) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 117656804573212) (lf 5972959257) (lf 5972959257)) (node (lf 12416606359) (lf 1135043453861691420) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068439) (lf 16845471756) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 7969714098252183502870) (lf 16980549861) (lf 16980549861))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021037) (lf 8265105211006091182126) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 1022420480244023328) (lf 843875) (lf 843875)) (node (lf 140204511707358) (lf 7969930279830390702118) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1253521) (lf 3309887) (lf 1253521) (lf 1253521)) (node (lf 12550791339) (lf 1035953267547095140) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 9298185936127558189114) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 78074720927756) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3482023) (lf 11879587985) (lf 11879587985)) (node (lf 16174686383) (lf 1026922976333217820) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 1144040757645852762) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 1044913185855356942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738707979) (lf 136348368306204) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 8264979109117012951084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 16845488142) (lf 14564384969) (lf 14564384969)) (node (lf 2040055) (lf 999887088541499418) (lf 2040055) (lf 2040055))) (node (node (lf 88253503491431971867082756) (lf 1026922978682372154) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12617908384) (lf 9298276001523035996206) (lf 12617908384) (lf 12617908384)) (node (lf 8707908163813707907236) (lf 1022425978070679588) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178765) (lf 846777889176649784) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155659) (lf 3162383) (lf 114361557975096) (lf 155659)) (node (lf 125905692565667) (lf 1116994971229945914) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 9150422829054728552500) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 15235055652) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1646761) (lf 3227973) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 1135032459349426276) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 6936642381429482881036) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1144016568389681180) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586627) (lf 1144050653250650202) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587536) (lf 7969930266636251168782) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 102264984453258) (lf 138546786828295) (lf 102264984453258) (lf 102264984453258)) (node (lf 1515673) (lf 927836087278747692) (lf 1515673) (lf 1515673)) (node (lf 15101272217) (lf 1022407285298987028) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 10335272986) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597579) (lf 3293463) (lf 1818686) (lf 1597579)) (node (lf 11342766243) (lf 1144027563506122757) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1035926877187555380) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 15235153968) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 1144052852273938437) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551622) (lf 9371972923417646891086) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 6936714439023520940044) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 9298276031209849946212) (lf 118761350267028) (lf 118761350267028)) (node (lf 2023669) (lf 6789122476433113088020) (lf 2023669) (lf 2023669))) (node (node (lf 4093911069) (lf 1116987274514333740) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550600218) (lf 9298167914032467279916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025162959) (lf 1022418280549646358) (lf 123710025162959) (lf 123710025162959)) (node (lf 9187586568371679461560) (lf 10737926176) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 1144031962022789206) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 9371981916323250487348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404841) (lf 12617277500) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637904994319) (lf 810743593928343580) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 8412724221582542372950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 14899314700) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 98959536390149) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447573) (lf 1080989262411497500) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 846758097967349780) (lf 2007157) (lf 2007157))) (node (node (lf 999887088542466190) (lf 1116988374025961518) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570860061) (lf 9150395804158429397038) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025179345) (lf 1022431474957811738) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000063164) (lf 11006361636) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 598041) (lf 3227961) (lf 598041) (lf 598041)) (node (lf 3959791659) (lf 139646903238746) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 1035930175722438714) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 124809469689944) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 1008905279020367900) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174948559) (lf 1117015860944044122) (lf 16174948559) (lf 16174948559)) (node (lf 16040714415) (lf 8560036925811680657422) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 123151744991239) (lf 14563877015) (lf 14563877015)) (node (lf 16577257623) (lf 783720899202629676) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007221) (lf 101165136543766) (lf 2007221) (lf 2007221))) (node (node (lf 15100813465) (lf 1116991672560844852) (lf 15100813465) (lf 15100813465)) (node (lf 1135011022429913260) (lf 1080959575597465646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779)) (node (lf 3293443) (lf 999902483180912688) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 12616974396) (lf 548883)) (node (lf 125906229469349) (lf 1144016568994218042) (lf 125906229469349) (lf 125906229469349)) (node (lf 8338874188302428700867) (lf 8265069185507607035956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3260743) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 1080990363332509798) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027366541) (lf 9298122896727891165262) (lf 14027366541) (lf 14027366541)) (node (lf 1958059) (lf 5903651734897633214476) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1026933971449659420) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 9298185957018279116896) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 14899331086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214830107) (lf 139646432673799) (lf 2214830107) (lf 2214830107)) (node (lf 12416622761) (lf 8265105209906579554348) (lf 12416622761) (lf 12416622761)) (node (lf 136904298930329) (lf 1022420479438716948) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164312) (lf 127553684439066) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 3244315) (lf 14899773508) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 117656804606038) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687948871) (lf 1144013269855060020) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 1022425979412856888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887652997285959254020) (lf 3424599) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 810742494416699420) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 9298239990318203011150) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974509) (lf 999895883695128588) (lf 1974509) (lf 1974509))) (node (node (lf 12147957909) (lf 3506559) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286613) (lf 126450683035676) (lf 33538930286613) (lf 33538930286613)) (node (lf 134154915709076) (lf 9372026979807314968678) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 4093878285) (lf 810743599364210734) (lf 4093878285) (lf 4093878285)) (node (lf 103916399583387) (lf 8855473077860397006892) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 1022435872735952918) (lf 15101321423) (lf 15101321423)) (node (lf 1040507) (lf 14899478560) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1237127) (lf 3375405) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 125353251864666) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9372062981116543303732) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 15235317828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892722831) (lf 3277149) (lf 13892722831) (lf 13892722831)) (node (lf 97318524510351) (lf 95663551791132) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 9371954913417183887446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 102258473926661) (lf 2214797335) (lf 2214797335)) (node (lf 6936804533563976614036) (lf 1080990361923141660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 107762072190996) (lf 8389566565) (lf 8389566565))) (node (node (lf 122056126677134) (lf 1144009971790233646) (lf 122056126677134) (lf 122056126677134)) (node (lf 68723570745373) (lf 9297996778346138517550) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958062288) (lf 1044959918455324698) (lf 123709958062288) (lf 123709958062288)) (node (lf 14093884496544902529086) (lf 14899511332) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3359035) (lf 1253511) (lf 1253511)) (node (lf 3959775267) (lf 1035951068523839584) (lf 3959775267) (lf 3959775267)) (node (lf 14564270277) (lf 1144016568389943354) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1859806) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3391851) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1116991671687872540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085573265) (lf 1080989262411497562) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722499121) (lf 8560081961807954444302) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416458905) (lf 125353386082332) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675349635222) (lf 8264952087519248678956) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 1022420479036063758) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 108861718052886) (lf 8121147479) (lf 8121147479))) (node (node (lf 11208532131) (lf 927843786880041018) (lf 11208532131) (lf 11208532131)) (node (lf 12685090993) (lf 8855446057362144362542) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280644) (lf 16845635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 114361826410556) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1008919575289135182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221259681832964) (lf 9298086853637220974644) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407143297191) (lf 1044959919260631078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 1144040758115811430) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114362766885004) (lf 1117005965339344974) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056363) (lf 6493974566855176880140) (lf 2056363) (lf 2056363))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 1135020364117164060) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 9298240000213807661152) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 7969669061156398088212) (lf 958547) (lf 958547))) (node (node (lf 33537051025421) (lf 810742499852582956) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 1008900880974168108) (lf 16711622809) (lf 16711622809)) (node (lf 6107521051) (lf 124809469132820) (lf 6107521051) (lf 6107521051)) (node (lf 136905775456473) (lf 7674638256163890004000) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 303109) (lf 3244321) (lf 127556637229126) (lf 303109)) (node (lf 1384489) (lf 1026938371845161046) (lf 1384489) (lf 1384489)) (node (lf 118210990497987) (lf 9150593965840568942644) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738601) (lf 1044959920468590648) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11611021453) (lf 3211609) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 94564040146972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606508239) (lf 9372081009808703979598) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676909) (lf 999902480764993548) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 126452897726469) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93089501971846011145191444) (lf 139646433181724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 9298276037806919712880) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023603) (lf 738671706910261268) (lf 2023603) (lf 2023603))) (node (node (lf 10805764239) (lf 95666437832750) (lf 10805764239) (lf 10805764239)) (node (lf 9224218816401005428890) (lf 9372026947921477763116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587343) (lf 16845553686) (lf 17114587343) (lf 17114587343)) (node (lf 2089211) (lf 999895885305741348) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204807) (lf 3457327) (lf 204807) (lf 204807)) (node (lf 12416524453) (lf 131950321729626) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 8855364999165921312826) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803273) (lf 124809469542470) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842263877932630150) (lf 3490145) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1080959575597105180) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192783) (lf 9298194958719975735382) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 720654009865863182) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 113258757996572) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 1117024657037197340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 124809469067276) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 14899380244) (lf 16712114405) (lf 16712114405))) (node (node (lf 10625756950164750401552) (lf 963869285229969460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16980091067) (lf 9298086850338686091310) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976446263456) (lf 1022408385615937568) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555360443678942) (lf 101166210285606) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1253509) (lf 3522875) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 1135030260326170720) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 9371954898024021098554) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3408241) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 963872580610506780) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206673) (lf 1080990361923141722) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510795824) (lf 999902480899211278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 131950321729564) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 9371756731943835041836) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 124809469083662) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 127553416003606) (lf 17114800375) (lf 17114800375))) (node (node (lf 8338730055520019054755) (lf 1008908580038639674) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103366442483872) (lf 9298194936729743179822) (lf 103366442483872) (lf 103366442483872)) (node (lf 128108474179749) (lf 1022420480512458788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 118759067680816) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 127555966140476) (lf 1204359)) (node (lf 10846892702916925472774) (lf 1135020364117164037) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646789) (lf 9150548929844295155764) (lf 1646789) (lf 1646789)) (node (lf 8781695141208057757862) (lf 1022435874480783408) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624270987) (lf 3211601) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 1135043453861691397) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332327052) (lf 8855446074954330406990) (lf 129756332327052) (lf 129756332327052)) (node (lf 7584194661) (lf 7674566187574735667212) (lf 7584194661) (lf 7584194661))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1026938369496236060) (lf 1466531) (lf 1466531)) (node (lf 14564237461) (lf 9298194966416557129828) (lf 14564237461) (lf 14564237461)) (node (lf 811091) (lf 6936669407425293664276) (lf 811091) (lf 811091))) (node (node (lf 33537319477269) (lf 1008900883457245228) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064422427) (lf 1116987273641672748) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389353501) (lf 1022405086409916438) (lf 8389353501) (lf 8389353501)) (node (lf 136904835801273) (lf 103364830920736) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1351813) (lf 3227941) (lf 1044957173837004888) (lf 1351813)) (node (lf 7046766631) (lf 1117010364258517078) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 9150611980239078457396) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 1022431477239513148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 43433863536651) (lf 3359067) (lf 43433863536651) (lf 43433863536651)) (node (lf 1433647) (lf 1080958476085461020) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1080981565830021206) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 94566925828124) (lf 14429659287) (lf 14429659287)) (node (lf 101716973740181) (lf 1117015860944044060) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419007622332438) (lf 1022398488668962828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 91269397528596) (lf 1859795) (lf 1859795))) (node (node (lf 14966546583) (lf 1026916381478387758) (lf 14966546583) (lf 14966546583)) (node (lf 33539064504349) (lf 6862999539014284247086) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288929) (lf 1022413882771505178) (lf 6510288929) (lf 6510288929)) (node (lf 14020088513050675347516) (lf 101166076067876) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204817) (lf 3424565) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 138546787336197) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1022435876628267088) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3424613) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866318) (lf 837768490630152220) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 101553901350691461298454544) (lf 9372081014206750490710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 999889286759481358) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 8926216220) (lf 5973155865) (lf 5973155865)) (node (lf 12416508055) (lf 1144050653250650140) (lf 12416508055) (lf 12416508055)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 87970996813846) (lf 2072821) (lf 2072821))) (node (node (lf 10625756950164750401552) (lf 1026919677798285319) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685058221) (lf 8855401021365870575662) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 124805307678752) (lf 811075) (lf 811075)) (node (lf 1148555360443678942) (lf 114360350015526) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1384593) (lf 3350935) (lf 1384593) (lf 1384593)) (node (lf 11745452171) (lf 1035953267681312868) (lf 11745452171) (lf 11745452171)) (node (lf 1695947) (lf 9298194943326812946490) (lf 1695947) (lf 1695947)) (node (lf 1958125) (lf 5682263784414951669772) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 1035930175722176540) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906933904) (lf 1117024657037197402) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507191877809) (lf 9529966606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404224881745549475850) (lf 136347495137287) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1405189058262794264) (lf 8855274919476792344620) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885015) (lf 1022399588717477908) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 87971265249306) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 1080966174076698682) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12349472928) (lf 9372080992216517935150) (lf 12349472928) (lf 12349472928)) (node (lf 9003056068993060733092) (lf 1022431475628900388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195149) (lf 999902483717783608) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p38125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2228d8c7dd10c146be2bc87f780d21fdc45d51a9a3521fd28d6c45f02ba170c2bc84e1235722e48d4c9091141469e02682e2907f242441f4a8d95162a34044517781ea02228a2c173011143ce368877321e544861858309011143e617b90ed8db60b7a297c15102be14ea293c5270e5a14ba875c40d0812149284dc325064644c261fc7b7213530de3db877f0dba1f62603c7b521d91f4e3e990eb180d307e8bb87d8915f244445747d38fa61ae46264c15a05e17b47e74bc78d861dcc8254b7382020222492c88110ed1f4e3e986bd16e523b617a82da91d30bd416f47dd91fa23a23e9c7d3124e24641e287b30d3a448233ec67d21f221d23e9cc2b0fa6313c3ee85b10b3630da3e9c2670f661a1c60f83e9178e1f4c367914501aa30523e9c8ed124a1a7435a8c3f0bb619f423d87d31829307e13383c510de1ecc1d2871d124a1f423e9d0eb180e1ebc3e687d323360fa460f51a58886186a8d1c92510de1f3e3d787cf0e3a0e928d0d08f1231467e37a919d85ca0b6a3eec6830cfe1f7244ac919124e225287ec5dd21f9466e3b886c90f99466613e9126a32f10bc30551958e5e0c8c2928419005d464e31386f4a0c309f43dc83d720c11f0e35687c2a28b1afc364914505c5464618e90f6a31f139c264518d88fe12528c5c471011120ae48a882aa31320e48c3c7f700d1461641b88679212219a8c1c2590cc521ae468886aa303140c29d517f8af64592875cc2b225e43aa8bec6150cc145ee09e8088a2f31abc38351778e6e0ec28bac6c30f9945ce36d870c91e323c433e47d78dae1f5a48dc42f20691fa63f4891aa2e30c7488547ef8fde24643df516f8f7209f41da516d84fa1a6a8b5d1310d3545a606a84caa2cf109424a514da29a22ba8b2c50d0ac9458e39787430a5122fe49388be988b1ebc3e94c1f8ee631145e38c1f22c3110c82248d78d9e1f4a3f6c7ed11ad415e3dc9056a2bf0a0c0c29126a2bb0dd417283f6a09b1ee4826515b8a1e144401751598f720ee28abc149039119763dc865ca2ab1ee43c087daa2a71ee43ef51518f1205241b9514f917e1fbc47a86f68ad305242b1c5690e6a158a8a6c911125512162438485005d452e88491498f5e1dc436487ce8c1f177430751478bca1b7c22187850c4545161198c44a287094c12685faa2731ab489c51418bca17a411a504ba0961f3289fc1e7070e0fea89ec7ef11da19f289dc67d1232249c47648c78fda231a89cc75f226f1ee43e05135923a2302899c27720c544c62418481005d421e84388c0a25f1ee41eb9122a25b189c306512ba20624aa894c5e70bd200ba890c6b90d6a31348908c3ea24f1ee418e83b8a24b1dcc3e651238d721f1a890c74f0f7d447e48d891d11ed447682388f4a2371af485c51198d86445e3d787cea22b1ad434d51139f4e3d340ce8ebaa21b1fbc886511181aa443e13e82dea21b24943e6510b8f1205241b650efa1de30aa884d0e71249441e1b691058e8615aa881c91111cd440613582caa1ff099417482ca91df23bc33e50fd885e183a87dc8e911fa22c2871c7d521c60b2a87cc8fd11e143de347868b076143d618282b4a1e71ec413583e902f241ee83d87d4a1e305e483e50ef8b3e2bba3e6c7af0f991fae3d787eaa1db1d7c3e047eb91ce1fac49587cca1d72bbc2cf8c4ca1d322fc873c9271231439647e8856a1c7215c47e892ca1c31df41c487a6a1bf0dfc03488690fef23cc3fb50dd86421d1408c836ca1b71024223461380a2184c169823486b300fc12681ef042d0d3e1a7872f06b102e601d82a7017143660aa81070246076486bc81521ab245c41a50d381c60752089c11302221d12868c3170761433e18a836ca19b00f418a8321026141163c39044a19715042a48744a19300f40b58088a18f07bc10a50c58ece0d4a861c053081611fc22250c180a209cc13a8234a17f1ad4357865e897b12f42058444a17742ec85e844b089212c42048494a17b11942338494a17712f422650b98f7209dc34d50b78dbe11fc34d50b580a2094404450b3821e04c2858c24706f51566087816b0261154e2ac85530e8942be23384b109fd42b6029846b011142ae7d886f11f5542a62f287b70efe1d12853c2ad2141429608783490261428e85086bd0569428601d80b8a13f1edc3bb909aa13b13c4044509b8dca1f6284cc7b50d661d743e15097872a0e5c044509588ea0222849c6690cde1c941d28903122221ca848c6e7099d423e493886ea11b0c7c1c2822706d5422e0f0813d039942260de8372a10f1fa449450858292073a841c43d005d42063dc827707aa0ed2834c7b50ebe41a283fc3df07ed41f63d783e90da209ac3e9907ba0b60e9a82ac5db0ea61a9c82a50798f6a1aec3af83e30f8541de0a48564a0eb0c5c1ab50738bc617e2838c7890e8941be1c98352a0db0c743a2506ba08e234a3e2c7b50f8941a635d87c2a0cf178c2128600a0cb1d4435483cb0f7d418e3dc9061863a0ec282fc7590f4941763d787d10fa61c4c33387bea0b724a4438c91d10e1416618883a4a0af0c7413e83b0a0a3414467b47c98f6a1f2282ac1fb0be5414e2388662a0a316745a7504f900e245444e504d863a0eca825c67d125223be48e88eea0931edc3ee5047924e2492822c5e50dc208cc311444d8816113232ec7830fbd196e32d80870cb9) (ReplayFast.packedGroup 6 0x1d14931c5130a2a00ba930cf9f202e170c80c525f8d261a440529128a4bb1b24306525b8816111a92cc72b0e661e8292bc04d00a20b72917c5e5046648ba92ac7b10f6631b2929c7570c9a1e82928c6a703f60a5a927c31d22a146963bd86d90bca190c8d251b58eb246d2926c7710ee6335a83bc5ab20ed3f6e77f82c51fb5492e7c1818b1d65491e3bd85650e5a1e9291ec77b0eb248de2bf87a48f57143429547a98f521c9c3d5523388d211bc20751e98b1a47a2911c6d908fe132a902d1d70052045411a83729d1306840d28e889f431df432c838b87161e8a76bcfa11dae12947d151e78bb206d42e74a298db2139c38649f38eb216243d049bb8efa0e3409e836c93271b6432b84eb0e0d01ae8fb806a91c321dc44092228fdf1eb43f74857a08e236a035c06b05fa238490c838910ad238617e827d063a1df41c4912706da06c41ff406ba3ee46e4470923d008217e4923923b00d626bc4ee89d113da1a943a7826b10a525c63be920890a70fa4919406ba372238491e924710a601aa42bc3e707f1214e1c4828707ce48da3eac8fd10a60a5a035d23b247a1eb402085f900d626fc4fd89a115160c141f486d1244a416453e88770ee2220449887d480d700ec01f807900d6264c18282b70efa0e24912868f21820ffc4a1870d06d61cbc3d285cd0cfb16844dd406b8bb648ec91e803b00d6006c01f807900f619f442b83e9135a1df41c48305240a0adc90392250c4a1a3c34c90c1152e0dc490486cd029206e40db872f0892291c3d284cf14ce15b4514850323cd215e4a8859f13e519f691d923d0cfa215c4b8524983ca0ffa4fbc9f70b422542923c03b007e0eec92291bd13a20f2c4cc5245860a0af2919c6d121cf1eb487350df82ae437a8a5c03d008248ca4b8c7510f5a01042fc89931332268482c86a50fdd215e91e803b007e0c1415b92250d1e1a4c38688571286168427a89ba90af1df43d680410bf225c442b89fa92e3452c4b885a109ea29ba8a5c6a50ea2452a33ec0410bf22a2c4d68305244a19f454b523d80d601e400c923c90bb176c46d885d0be20ce431283750f45490e3a786a50f7f1eb43df52418bca48ba91fc30504ee0ada91ec77d063a482411a8643240548ee3bb920a90c3218491cc8fd10a548de01e803f246b3f147a58331200148ce2c28526a46300ec02084f5093d41661359058a45f190c3bc920090af1b4402085f904d60c441d2887510ee23f444088571262452453e8643240248b6912821d05ca0b2a915cf3324533a940c88f7ea44f1b64276870ca44b190c90dc6d50e11468e0fd8fbaa1cf1efc87391a2913723f444d5215a3f63a640c88f7aa3f706240ce8e908cfb1a942ed87ad0076010433e886f88f212723f7c7ef10dd452e3d6914b0f7d150e2a187448cfb28344e7826b06220e94366867c91c3480c3218a930c4a01042fc8a8723f61b6c90c89a905fa427c554921b242a1b243b887af0d4e176c3a985f111b6237c4708927122223f443788e310a22184306821d05b6098c13e8a0906220ef491351fba42a0e243be89cb00f201ac9018643003208d49128a930c4a01042fc8a870bb646e43a9836b061e0c7450487b304d647ec4d486a7077a17c446d88df11c2249c48888fd10de2144430922787520a6c19d8191130947ee366803b007e47ea912d2030c862a4c36680410bf22a1c01d803f23721df41c4836b062a27ac0fd89a923f70c1415b868f0fb247ea911c9312291488617e9206a43f0ce490ec8e111fa218290dc1fb2429486601d803f05ee09cc15b521791be2444428521593d647de3ad91f6a3f72aa43b891faa4271a3c38651f7807a00fc18a91f6a42308e470b51dba3b601a21dcc2cf0771483e03491db0161483613e82e2a4171b5c3ec520987120daa903c38907fd481601d803f0e121a3c15b52038eb247f2900c6d50c3947fe36d82fd0e1147f61c4877d0f4517e62f185f8a3f700ec01f82bd07760f7c4f582b70f5e098c13b8a0907d21f54188892910e20e92473c8e7122222622fcc7570c9a17e28fcc8fd11c146e68dc803d00821cec394852ca3ef0e241aa51f58b5e175a061c045018546a6364860a8feb24243fa80689077229c0eb887f1075137e26f91a900d147ce1ac836ea3e3237c488891ea3df151c73851ed8a8e153c0e651eba38647043d248b5916a207e48a881ea3d3163c04451c182de4702480c91d12021c928f3c42f21f547960eb91cda39a208a45bc8b7102b245c40a51e387822df28f0cb7723bf0f045c251dd88b615e28edd1c90fe522e645c8909238f20dc0ef51c590b6234440751bb820a04da8dcd1bb0cb246e434591c70e1a0e248e250d583aa1ffe86a87fea3b313f404451c58e621ca43d2873d0e6247648ed91c50111476e07f83fea3b31cf439891d7809e01441b951d58ea6240e48889030e49474e48488b8a3a320cc403c915100d47364848836a38f471c8e651cf8ee21b2426484270faa44ac30551cd8e621ca48e5c3890f4943ee3ba853921f6182a44fc89f2393245c3ff51c7a3761cc439e879f237e46ec8dc879f0e7a1cc489091c582ce0db28e1c171238303f404451bf809e01441b751bd878a0f044cb51bb8e521cc41c487a2a3731cc434587290cae1c1c23987a0a36f03fc04451b58b161e92528ca51149e02228d9ca6b14da)) (q (ReplayFast.packedGroup 6 0x4bb43e447e790f21f9a995c783187d4ca63b68902a64f1d841f087c8a64b0c7c11a528987020c549445323871248f2990c31507060d4298fc27305bd4c76139869aa6371d648e55319862e4994868531788f61b4c2565315875a1d12944c765251143de3ed90490e6e43da989c3c716b54b3636f92cca6231d94839530f8eee1f6a986c093005d4c2e37287dea6131de4980530785ea0ff2982c77b26014c0e3bb93018eb64bfe1c987a4a5fb08442fd52fb862e0eca8cac6d323294be614183b4a5ef189430e52f584221802979c27d25954bc63fc8918a31346240ea506f8eb641ba977d2ef18920efc64052ef879a0f1c60252ed8cfe1a1c48b52eb8e4e1cbc87b87d8a5d34ba41e683c917694ba662483cf16e119c633887cca5cf143429452e588321492971c31706a54b8610892df8d6e180296ec6e70d354b6e13b83b0a5b30c5c3a252d784ee4b2a96ac28125a70a0c8ad52d1812e4282967c20505694b3622184c4a5970f4c868525d8c7e4972964c77f258f1b743ef52c58ada1e3a961d1090f7d4b06370861aa57f07cc10952bd81ea0b7a95dc40908891c964598724a5731b743bf846908ee186a95bc50d0a49032e13f80cb05bd3ea67d58fa9094a3b7295ac41310fe01a2959c74b0bdd4ac648e878f255f22ac48552ad91a24aae312878ea5533eb47d485351ebd108635a842120e54a9e4808928a54b0dd41a852a38eb216243d252a18fd2243294fc1e9212d4a7612f865ea5371d2c3148790a53309dc1db529784be198a94ac8d111854a4e42d87f2a52305ac098528f84fa0ec292ec6b524b94a360898130a5173ec47d6878d1f394a261088350a1ff43fc8215287910a104a942c4250a494a0e3f08808a5031d8c839527f884a14342bd87630a4949f6272927b88fe459e35a9166a4f30bec17c8088a4ef1b9482452758d6a1d8c92ec42520e549163598c06a47f1ae43e0520f8a8e1642904c5ad0fbd481612a821aa3f7097432f51cf86060bfc04451c181e202228ddc56f0f1d0eae13583aaa35b1ddc8d4c6e30fbd465e44c88af0a71465613288ea898f1a3426350ffa0161e3482050fb88121122477c8ef11c9438e314878e90bb1d4c42e50d98f5e473a85dc32523294296019920e978f1ebc5e350938f5e438a83bc321240941662ee90fa983f062486c466b8cd6424a493c0eb235924763ba9196922f1edc60f491580a642ea488c5dd24b9243e3c4907687731ee41dc4909833e47ea483c7b320b1241602391ba91ff17748d448fd8d62491247dc6b1247d23ce12d91c091e30c7490448e38d8e43fa46ec16b21490e9e3d983a68bdf176c2f74123806a048a305c5dd0c1507fe01b81fe840300dc10041fd806e07f2209c0390825105601c8414815b00cc05640af806602ba054c033015102ae01980aa816300cc0584137808e04da09dc047027504e60238138826b011c09a4127806a049a060c0450181031602280c48193011406440c7808a031a110c0490441088e0248222843f012410f4129806a04a220bc039082d08960248224824b00d40924433809610ca21ac04b086910c602584308fa31ebc3e8460d8bba183246cc91d11b91fe649387f89157249c47148a3924e22aa009c8f3002522264798888909723cc425484191e62102401c8f310052036479880c911f23cc451488791e6223a3f1c9090fc5220648488869093242442448239212208a40bc909102d218e440886290ab220442a48b391b222ca475c8fd11e1237e47e88fa91a32444487485f9222217a445c91111bd21fe43f888a917b21fc47548a990fe22f2453c87f114d224e43f889290fb234443e487991a221e242dc8d110b52136468884c9087234442147e1922e1f82442c917110920b648b882c8a172454285487b922a21ea422c91510891c9648387248ff7241439247f991fe1c92285c8a90a1501a63fd80688fe71fe403447f18fe601a23f2c7f100d1004e3f280128fcf1f9c00947e38fc6004a3f0c7e1002541ee1f486d10f5e05e4135907a90ef21dc4408931222d44b636085dd22592306494891d1182166246bc7af11ad0e963d983a487571ecc1d543a98f660ea22ccc7b10b3117c62ed85f08be7176c2f9525b80a6496a919c5e7246548ee3db923aa4171edc90552018bca4802911c4e7244528a63578a28a4631abc91850f984e643e23e1c7b50f851f5e3db87d6a4e71b9432e4613849e184a05cc0f90171450e2f19142a1b7014c86d51118dce4442891c7b5224549c63679124a1a31ee486844bd80a612f2863c24d218d156601e8558a16700f4859526f812a429a11ac051046911260298448888f014c223444580a61112225c05308951136029844c8fb71edc3ed47d98f6e1f623efc7b70fbd085601f821483ef17a40fb440f8bce103a098c03d0261035e02680d68c47179431145fb8bc617ea2ffc5e30bfd18862f286208c3f179430f461d8bca187230dc5e50c35084e01f8212843700fc10d4217807e085a10cc03f04310ec63dc83b087671ee41d943b58f720ed21dbc7b9076d41963d690648bfb178c2fe46018bc618023e3c7b50f8d1f063da87c0a4ab1eb492a45f98d5617e290cc6b1243145060289140a4db0a3c1458eac813f027c34d526b9ff63fdc3c68fe4a4d311242f3840d0e89499e3a2811f24bd499634982830502) (q (ReplayFast.packedGroup 6 0x2b543b8919b125a24ac8fc88d128f251eea0b8524a8f34bfc2b6858515b218b43c75417a8f2189ca0b547988224bfc2f79416a8ef1e1ca3685e520d951d626886250de551c635092ff11ca1f7446c87e9122651c43df54738c661e3aa38d2ff0eb21d9c3b18ad9158e2b4c319879128df0cb42f8546da47e2b6ca3686c30f9a24a43f4872f265e2ab48328767158d51b63b5875915b15056a0a8adaa8d75054a34d12f15b542de2f290b6a0db1ee48365467925623443c75465a08e466a833c76320cd518e13b83d520c551861ef8350a8bf50ac2f8545da47e2b6a2b4c5b30ad1516e18a94598f120db2a2bd42b0f1d48fe3af923ea8ab1e44a29c8d111f10e8e33c83a3120151463568c06a89f18f436a87068faf1e0c3eb544991d61feaa08d379222d4bfe3a3941115a25124569874b0ea62b64563858525fd5126a24924515b5513631f87a6a89710bc938892d1136129aa24d41115a21d2456c85850ea22b1c3a392fe921f14344875447885e4162a22c26707491ae635c9326a887466c56a54398c4a0b9437a5411a82a2b6c3a3923ea5eb10942fc52d38c4a49d2952c4e503ca4a662d785d4873b24a43f4913512561eb41dd8943128a14043a1850d159a2b3c3b9847b0b3205dc94c8ac7254a2b24a08839d2882240c2ed8ad2a54b1d0c9fd92d3076d4a661dd83c120ca2b2494c8aac977f1894319943915b12d8e5b19243079e0f341e3859f177e2f2a5e6c419081d2efe5e092d716cd2da6496892b23f223442f8879103f24a925b1cb6925ea0f3c1e683c7177e2f345b194418ece084435b9066a87f1cdc1a852f5a82a1a843df859f25e9508ea11892c96d31a845b483bb0f7e167c3a883d3178150f621286b50c020d2c296543b8696149a5b4d4150d42167c5b487bf25eb1d1c3a4875117822f9421286b50c0200fc1048be313722fa42c285250a4e14440979131284d2da62cf83cf079a2f0497a913316d14bd63b284250d6a4bd45b354398b0a50de1c987a8a86b236447b5433a72a24aaa18c6330be250ac3c8542f8a1a1642a16c6330bdd50ae46c890ca853189487054278d6a125424e907301f619543298088a84b189c2f7542391be1bd2a10c8570be1507e3be8383219d50763a883c10f7d506e88e87cca8331af424a9417884a2b4aa0ac5a12827166c567541195920f14556540f884a14b297ec6b725f94c663dc9318a81b44743795051a0a23442a05c65900d60222a04c4ff0c86112aa03c199274d04663cf879906be187208bc119022e1d12a02c8931021500e13d822f28031b8416d53ff820a049a24fc67f0d1a126224bc49f0d0a125a9fec0eb1076136a9fdc32305020eda9fcc12306f621ac40d53cf88a2101409293cf08254fde16b931c8443181411053f58d6e17ea9f9c0eb238d4fc600080aaa7df207c09a53ed81c600cc02381050fe220549f453eb8d0e1a6424d40b1833a02c29f4c19d02494f9e0838189024922e645c8574a78f1e7c23b86610c021e7c9e386ab0cc14f964498828899b101420944c7898e13329f1c41310fe20129f0c66327bf020c2c853dd80fa16429edc0fb09fd4f6609a800d043d4f5e3ac87770f454f56235844aa7a71c9c39a8528a7a319fc346849aa63b1af498e53cf90fe20729e6c1710b214f2e3789042a793021c03f84fea78f1e7c33153c588ae1fd29e1c315272d4f063c187daa20b1e240a4910522a14efe3c386e104661872976c6bb25d94ef624484910d350dc61218037008e05448c3436986e21cdc1b453bb84be11dc3cf8664840307b402f8061109a21ac421822306fa18a410053b98b221d643bc8744a76f145c28e8744a76b12d406b411b823602541d68186a767046c3a253b1820a04929d7c3150e890d0e1a18130869b09640148113069a17d410b45f78bee19929d6c4b508951c063b187010c010d761b1835d0e894eae1b28744a753041c0c88124a74f023406180ab1013472440453a582464d9409b53a3864200ba9d0c08d01894e169c2880a8f9f411c84787cea73f1d04399836ea73b445c9cdd05b0749420e931937d0ac20514841539984aa085a9cbc77d06d5462e020918a89bf117c2e180eb09bd4e564688790a7271dbc2b78538a7231fe448551f1a3e217ba9c7c71d07494e360848134a717037c06e8f96a7130244061538781d6038476a5385904604d29c1c7870c454e0622f8e62a6ff07b41114e139caa384c3028e68a6fb498c2b2537b8e86159287dc46521f54de6468892a83fb07b40fe5377854a08529bacd99066a38129b9c041007612629b8c4270a7d4dbe1879298a6db1ee418e9070a6d709dc1da51c1a3820b7a9b4c6df0462188a9b3c12326cb205441053638da2445a9b0c76107b60c5c3e48687076d4d7e1229186a6bb0f5c8265349863a4d249a5535b87660ed439b868f0fb14d664018818a6af09f48ac53558da22fba9a9c76b0fa1499693283b087bb1aec1ee87c8a6a31df4980534f8ee61f429a6c23306e54d2e3c187d8a6931a3c8ac534787b61f2297fc77d25fd4d163b38744a6871aec9a0c3e30f91424e3689092a67f1b7c3c284430c354cf623b8664a67707ec3a985f0a6730e0499bc31521894cd61e08906a6671b44622533187020f4c1fd531b8efa4c6a997c3d525b54cb61c483faa5db1d843e452eb8c4a17c243cc3d725d6) (ReplayFast.packedGroup 6 0x29747668127103a22a4a23804b1e0a015c02d85310a9e15dc7864a5d8ece511c3b38557067e48f22afc76700923ba40258f0508d2504c0248ee90abe012c782846b1e2211a4786832700ae016c02c878d06fa25fc43688a914ba16742bc517d84a645f2542c78d0bda2a12a38c889117551ae19885ed13bd511e027836706ca0d7c3d1861524d1157e1af8ef48aaf155c2af8744a887155c2af93aaa85b20dc0ee5421810a112420683672755504e1b3835f0f494e4e0b081651d9a0cc477a534783de084a98cc0f921414c16127825d0c414bae2819392a4a70c743c3836ca4130c8c14083b0a26f180412c9072a21b1af415d4fe782da42ca7e1c74b28592b6e07f810107f9231e75b8fc3051a3f9a381c0f90202126232ec6af09f203dc24d43dd8e061bfc34d439d809e01340e741e9873a2b5c1ee865d15ba482456d88c7159a0f741ce8ad7159e250c4a285030b362b4435784f50b9e17542b685830b0e07a489080890e1a489c387910d0daa2b2c312944715a9443635f86c90e0e191c56a50b982ee2efe28185988cbb1b5c32e48c7a8d62b441ee839d15ae15ec27a85ce912b443448545538a1a4db21eec39d15ae0f743b3855315b61ab49a3455387ba1d9c89b88950aa62b4c46387352509231e44a855315a6178c4638acd07ba0c5c3dc8e46912b231c5668bbf15ba0f743b38943128a466c56a878507a64c622a9c6a5177e2b7444a8ad9118e2b341ee87670ed60c5c1ce8ad725fe1ee485c941716d22b5431285e50f0a1b542a95137918e2b342a483dd1286251498c90b987a60f7244ac8c7159a0f7438ec57f26090f765638bbf15ba231c566839d15ae504c56c925315a60f74556871d15b61ab43aa91368e3b1a9c0fd877b25fe41941e58921123e24648fc885f208e17c48cd862515aa1b548d2861b1596151c36787a928d20dd438e833887bb231c566941315b21dec5df8add073a2b5c97f86b107ba2b6c35292eb15aa179436a91a50c86510c30d90b915961344a10842708f21b3c1dd84a7112a1efa975d41315b20f7456d86a504ee2efc56e839d15ae4bfc364919b0ee251a44968929077647e43f4942125d50f763aa83dca8871b543218706a8431d641ce8ad70d6209dc4638acd0ef62efc56e92ff07ba2b6c352857f0f421894321870515aa0ad48cd81f92841494e3bd85e30eae494c2a0936ca5d7419455686b125fe1a9418282b50e1e07e49755413a4122b6ca09920915b62efc56e876b118e2b343e686cf1596169ca0cd419159d154e2a9861aa82f1a943148b68a82b17943c28e46a82724a43f4906528c62ab29a2d2910a55391e2869344918f0e7456b88c710f22b72463c8c715a250544638ad107ae391a9b7c77d06d9391e1ce8ad72826455456d48c7a82e16bc5658acf08f6140ca218e4702ee1664463892f24e1391e91f8adb1c8e0ed413b8aad07964bec5634e478a0648fc56d87730f5e4bfc3e694691c8e24ac354890326de2ab2a21c773077648fc56d839d15ae4bfc27a9443155a51b63549469a5861f32a21c39d15ae1abc1dd87cd12521fa49218ad3084a419c1568496a82f505c56e85b7186e2b2c3658ad4a82f1b3c56585af159e2b442cd9468a4130e7489c8ad6a2ab1d7c3e14711a2421c3e388867f0e1d43a635784f50e0d24762ee891c977f0e7456b88798dae4d2a1cecacf247e2b6c43c87350e8614041ce8add265e1f64556868f0dc645649658acb02ee2b1c23d859921d2419243ccacf10f22b6ca0c839d15ba2efc61b8ad4977f21e456d920915b24554566839d15ba16c4a0b8bbf0c5a1b042ee876f0d424bfc48e92b111ca15b446c947128f5505e1ce878315b9482643c8adb159e0e7456e8777282e11ec56586e30b36482456854198b362b42a0bc39d15ba1ddc3ec944310f22b6c5679155159a140c3d8839d15ba4bfc347868d0d7e1b8c36e8acb15aa10bc2ee877507620c3c18b8901158e225c4729417094e247455684d10c4e5062a21c39d15ba1ddc43c8adb159e455456685030f624bfc3dc83d307aa1f6461b8ac7155a1a2456a9417061e1d643a254178eea17743fc891920c94b360bb9348a2ab2b3c1ce8add22aa16a4568859b25994da62cd8adaa2ab0e748aa8adc90f30e7443c8adca59b21e456d52b18d8a177431692b0915722ac48c51539242237c3794bbf95961b8c8a9439d959e0e74a36946b15a248fc56d86a10d864bfc3dc93690f7e0eec23f92cd159a1dcc892941715aa179436f911b155a4194563831728861d143bc8ad9177e49f45694bbfa47e2b6c35092ff177e2da2a21c943128a4b5483154178d8651ac568923f15b651b41ce92ff0d424da49668acd224a24ac468892d23f224a428187730f7e0eec3d78943128a1774a3c8901061e505c29292d507614b36272847f0b4e51dc96688db28ca2b529b4c919208e510c361946b15a248fc56d8919208e449456694830e6a25144a18515073a24842d388df0d42110c99f86250de6134496693690909520ea358ad1073a1b0c48c9047224a2b342d3857b2886110c3c28560a8ef169c91f8adb0d424bfc23f84e50a1a15ec966852515aa1044212942515a50e7691f8adb0d424bfc56594770a1a2b349388929073a52063f487be873b4bfc1ce547f8fea471aa3ec77d20d951dea358ad1247e2b6c350946d28ee)))) (q (q (ReplayFast.packedGroup 6 0x39c055552d811e02aa8f2c14f23ca04daa95c25f011154a60a8824b2a4f04d41bf94cf90d6209a908c14d299e4842a92c0db0185548e32686ab0e1154860ea918506fd547e0b990b4aa3b11a4222551b906a077aa64c105299154568e488852a29546628c852106b9545e23985cd0b2154560d28413001602aa9e2c04b2789544e00b801f0111544600a801d0111543e0239188aa1b2404472860eaa1711cc25885470889542600380aaaa0f04c43ac8112aa0b012c20292b4aa07097c33055018dbe1872a7fc34725214f9e0aa93e6a9fb0d1c2ac54fb812e026434d4003806a077c41a8837102a1fd40018124a9f30b240605347849a4d1aa7bc4a5018553d616280c0a96f00d4a5b54f395fa2ba41e08b4aa9e310143028432815b023405654ef81de4282a76c50d0ad553ae01d80f7011153a625784bb0d35539e228840508624bb62098885111912fe3a487be87cb0f9497642d5897e130c34d42cf859e0b5434d54e58a6a04daa71c083010a185433154e1847a0dea2fbc4710bed17d62fa8358a9bf1fcca6ec86b06f5536e02484570c0a1fcca6cc84d04454d7e01b8153008e118c9af54d7829e04248f28134916f056409288b70ae95356121837aa9a7009c06b54d18a1a15fc3ac852aa99f4d940924a8581d22a12a66c4ff29971abc24e409d813a0b3c06b54c98342435e0eb90d70249531e23284c1257542560809094a98b0b4411a802501ad530e01c845b230d39fe04880c09213242473f818d1d0d530629a8db291b3236447240b181c602c2716c09b22512a965528b3890d321a46fa8e2d066a3632a5fc0dd1ae54d0635d872b268130463028c10a97b0cbc0ab8122a9770534908c105026937c66f892111c0952e619a81fca96f461c40c8124a91f523c0ea54b5807e00ec15d437da30e1e341be54b381c6023c05454b18bc617a49cc486990d2363c1968d8690d30cbc1988df686fb21a41be4df1848a08fc6f84dfb807200dc6fd54afa95e067c0c68d80a95f363c0c48dc2a95b038c0758d52a91b523459f54aba5fa373aa54c34913d1529e02480451ad1529604980d6a947528c711823b1c2d528e124823f1c11510e2349442a94339842e18e66a93f23ac43a83a8a93b4bf4739549b858a35e2a3cc18f1b994bf62f185e525f936560a781551b5e13bc6ca48b5826e22d42ba52fda5fa51e45a2c62d0c662d12a4cc0db230d525e45d8578a92b42cc03788bc89df05842775493900e0302a48c7ff03ad523e9f7883293d3178c2f489e8a91b178c2f28b3b0c522ce2688d48b1a1618cc688548b8c5218b468654899b8236ec1988d809bc317b46f05487829e04daa42c04b008e36aaa41c023026151ee399873f0bca179c2b385650962111aa3cc5e30bca2d1e5a78629168d51de06784caa8d717042df8e5ea88f178c2f48259042d510e2f285e70a8e1122a16d1c9015150864a4894d011146fe3998741237d22f601e88bca72738146cc83311c6d4bf62f185e516932d245ab862716a14a4e2db85b508e64f7427f5269845209828bec06910fe105a824c4c90b713c062f185e515da2bac3138ae89dff178c2f2807300e2197a470c3e911c2241a49dcdeb031e068449d8dcf1b3201bc8594d3f8342069469f4aa59676189c59e493b831e24ea542c7f52859281694982ee93d3095c10b49df9cae399c29a8db093930bdc384493b9b9e06840d28d991ab222f60878095225121b604280830cbd1b8e08084fe8c771b8c2db90488c331b0c3b591168abf1d9497e416588d645f202bc04700ae3b4208cc7f70ae9016e3f9886b2161016633f868705bd015e02580491e0a3ba42af86150c2e186449d80570f4204643d140579af635f40248ee900963c142af8619127618540b289c900ae3c341b2822b276e41cc2ff86b7268d015e4e485eb00923ba41af8ef500963c142af86151e22180c02b805b00b21e3431d88bd10da0dfa4e4c16500923ba41af8ef51af635f40258f050abe186449d81170c2a3c441ac8ee313923c343c689e927260cc40988ecc93930124774816506b23b8c6bd8d7d00963c142af86191276185478883650e8a4edc28c89c89277012c78280491dd2157c30a8f110c3205946be8d7b0e5e1d8c1af83591dea3b8c49d8f0d276e14844e4cf0128d63b322afc16500923ba40258f05009e35f46bd836706ca0d7c77a855f0a9e155c91e8f0d0ec60d644e48ee312763c422afcef500923ba40258f0521f63c0450287590ec60d6477189c91e2224ec2f68f0d13be14842af49c984a62722502c04b1e0a43ec77a80491dd235f4934808708d211ac9518f0d140a0d649a38a5d8d6e41ca502cf111e023b8c2ff8a84939311ac330493b8ec61d64542878d1e0227a4291855f86623b32277c10d026105960248ee900963c146be8d7b0ece510c3b380491dd2012c7828d7d1af624ec277816502ce508477a8f0d0c2a1e3478844ef927629742af876700923ba40258f05009e35f46bd836706ca0d7c86e92690e8a3bd430a8617045608c42878f11088a1e3478685190b220d542d7803f0112121427784ca9277297449d855f0ece0124774804b1e0a013c6be8d7b06ce0d941af90dd1dfe49a43a28233046230dc28789c9005e2a941f48a05030a504e1e9904c94bb157c3b3832700923ba40258f050006015c6be8d7b0f16) (q (ReplayFast.packedGroup 6 0x72c0e480cd22f558be10e860cac5b177436588eaac571b2c89e441b805a106caf55629812a061ab13c23306d557969df95e52089589637384c4ac4703ac8f25621823a061ab0fc69f0c661bcab0ec87d104d586e7e194350de519de33b8902ac331dd448152f7a1ca237c16586f5043a4bdab0bc7f527e5585634286990575584e01f803b0565584623f849aac1f1c84475560d8776415ab05c47b0b3134b631686f49a4734dc69186291a5958263198d308927122c249869aa8631a7ca1856078ff2236ab02c47f22d1580e33f8f258d1a125278ecf1d03423c92b00c6c70de957fe3bc861c9ef301a445384da9e4b3c740ca8f789e3b3c740c78f24abfb014c220802eabf7094411a55f981f655caafbc6271a6957d61199400a69b1e1c9a64d218c5a3482af9c0a3012a126aaf8c04f009a0732af7c22d05b1450e8a18234a0a71db4360862d0c1a4abc3c845fb8bf6414c30055ed8b5e03540e555eb8c0244dc10955e98fba183a8b4c6e722d1579e23f86af244653bc24d55e584be11ac33255e3860a1ac4386543f8e4e50fa967c275259d57868fc88df0be20a2c37a55df84661e1c9df836b0c4a0dd43c854398dc20b6ca1c861cabbb09f486855db819e131aaecc27b045a07daaebc6a50e9e17c2aeac6bd0939427627b909caba718ccae8d4330c31527e3d9949ea8471b0c34f86190c66508aae7c26524a157368c8934aa33f1b849df82330c4a467aae2c9190cea5712916d22d2481572e13986b10d35572682293bf2b8f11ac22253998d7a44349cc82b8ab6b19fc39387d8a8ab515437a4873877a21caad7c3cb04ca0ba4832925110ab215449152c3a586445a8ecc4fb23b156a60f283fca88b0c441de944490e70c4413383a510ea21cc91c885f0ea607ec928833905ca56961ba83f8aa1b1774a86400382aa000aa87c14f2a1d502e32b940aa84f1d5ca1353b98bca4ee2841c5b3210549963dc9264a1b3177486c50bb8e8642eaa04c5c7281151c622d9470a1af055486b54c9829e5322aa1d4432a8554162289504a9b708fca6d53f982ae4fe2958c7752561137e0ae84deab43057cada556b88c656a28f2c10923c9551611f9544aa2b1dacab554f581c65452a25c09129e9501e06d9406a7db053c9f6467b8d9e512a1d1c67b074550f63b2943ca78f097c9e353e188ee4f8260fc035183d566e01f95a4aad3118cad0554b82ae566a8dbc04f236d51861c09460aa2f0384aa554f781c253daa78c45d29e153960a994e4815b038405654b9847252e26cac15d1b29531607994c4a7d305549f453a781b64e9a110c23f044152ce1ea9306a5371db494d52c78efe4b1a3b0c46b2b5d0f6e1ed8760a92705c4a8b544f890655a22fbc2590bed07f611c81fc9f871a7c7e153c3831652ca9d0c38327852476365891ca7171aaca27538781b64e829bbc25526ed4976070938a959303b49c349118eae4972482c771122123fe0a6890491e31dc447f48dd8efa23c242cc03d11b90bc606f82f1292621620f4c1e9159153be04994ee813b03cc04e4057808a015aa52c0ef29494b863b292e0a577119495d51b98d0646e286dc46521b5431e01f90c6ab231b9c06a82e286370c6cac855c5a11e0e92210c64f0841570e333866f273957063ab91fca58f16d4963514584b64512adfc255042556f623a87052b770974332470188ea4a5c3809502ab731d8c2ff55b788ce12c4225451b8a36148c3a255b58f1a0dfaad9c04702a61fd2988c2132622085204fc0f301ae027404f55b180160312ad7c615088d56b637384c8ab57041c0ac8195024956a612595a782be1fd2ad2d0c7268e1d9421055a38d621c2aad0c15f0f1a15e2002c03911021fd40028412ab3f03e4ab9504fa09e136aacec68f0d32133aacdc3310251233e40188cea81312c42a394090b21566640c8126ab2f03d406b509584ba4252acac0a301421a6aaafc7632abd564e080825d0e0a0c32059c0b3005d564618c802eab1f1b6423f86af0d3546de0b191b6a8e351c420952d98f724b62a30c31528c1563639687350f49562e2338446a7bb149c292876721654e169c4810927090b8604093dc85b30b8434782d8ab1318fc9df4761a1a21d8434387c8ab0f09cc17a8059057155be3be956eab0b24c462255838d8656063a89468a0df0c5c1e9906eaaff190c3d45567aace1252abec3c515f555ee18e956ea84b1a7ca12506ba2ea41ac2e255798702433aabbc72f06d955d607b9573812a4282ab8c6af04ba1c148c58494aadf0e241b6556d8d425072ab5c74928d155a605a82790149559e35e90a1092d559636a861aaac710bc3149058aac33dd47ab9211820a48429d8c14d27615056a0a8130aabf1aac2fd55018642047a9d9c4452a02112208ec11d2765556e046955aa0cf1ad4833554585925512aaec1112215556e06d80aaaab30a7c34d4011802207faaabc1ed043d555601c8459230d554e20284510825554600f801702da11cc044554fa92202aaaa6c4690111552e04894f6a917522c82855498f321e74089554788ce12d422255458c0a0892aa1c46902e2151c2e493b90891550619894d4857b209409a42b385661a1c15e553f826e4f9421a553da70a39faa9dc17129d551c6a388574aa7347340ee5537832254b2a9ac763042d54ce1098a5d042d54c607b90a0aa5f) (ReplayFast.packedGroup 6 0x5d8e313891caec305dc2cc56278e5e1c9cb13516d8d5e45b2bafc6db05fa1c2abaec38122155d6e1f491008fb716c43ed54338ed650ccb634bd98d8a1b1c5ec4d278c5a189c69357598b0a417ababc5ad27815d562348448a81b1b0ca069174aea719fc3ec57518ec6109424b9137213954ae23a952aa35b16dc8d64affa47e2bfa63fd2d30f1d2bfe57f8c7eae9f16c49e0574d87121df43d24c67827a0e1c1b64aff95fe319ab54c76b0f9910f60a487890b661b9c06a9085039a5aa421e822d04525d2c9be85690aca028421c874305be23cc1b6574b82e202242348473098d10f62d9910522a2564421e827f27455aa606a86e701fe03f4b5452aba5561c3aba4c515030d5d1e2bd890e95ff167c57f5745804a00a40c353d9904621249ec5743811a0302ba0c2a72b3d5cfe3aa87c0ae7b11bc020804d01e64512b9dc16921655ce623f84e709295cde07c8496a1371abc9ab8741213645b296ec27d25b950ee833842528755ca63579728ae6b0414a5b56bb8bc65aeab15c7b12c5545b63dc916cac8b1174b22441b8d6a106aad0c24b2b41512e06f944aae671dccb755373a4624dca307c7710c1d597e357965eac9f1a4cb27533b8d4e4ceab98c6ad264d5cbe8568089009a131aa0bc74f282d2da63a58b68ae5b01fc332521f8d4e4cec0fd921ea8571abc384463d8c7a49d294dc6a70c524ceca15929aae57599c07981cc9d133a2479881ab1d455ca627a870c8cf3230c4648903124a19e41d457278d5e1c1cab8870cae4b179436a870b29f60c1498c46b38d66595a848c0d521215c8e46f9720a8a718cca3994532e431b1426b86f2ae3f18cc5a656638f02598ab8ec38f21914e462ed939128e54e9608293a4ae3709ac1d2561f8d8a135cb0f56ef8f0a5bbab8cc6252bad5c5e3b18a5cae2b18942af8cf293931ac436d89c8ae271b64264571189ae1bdab87c6c30de546260719188a58b1d8c93a84250c4a4b1429248b582a622d2b86c4d9094d5bfe3b385250a52107cb7f570b8b2a240ab84c6b1244d5c1e346849cae0b3f0ca3984110ada1492a39c74b28e55b5e3a596d6a53313b494c570388de14b2792c6af09ea11dc2378f2521d15c0612f870eadff04bc04445a78af6169c2e756fd81aa0bd4b7dc6e7263d57b60f295ecadf330b41ef8ba0adef0bf492456f584e61b6c17b82daade7109c47846738ce61662b74c4f52dd15bc6316891caddf110c2b556ed8db21abc2738706add71b3c88b56e78da25b9ab74c6af22e55b9e3678bd6adcb13d438756e38daa187ab70c6450f0a1b5421d861aadbf13d42ea56dd85fa56a2a1cc78f0de615b4a1c56dbab864b0ab6cc6b10e11586e319961aadaf18ccaf053738d5e4dcab6acb7d20ca300a9b9c0410076597c9b956d38cfe5b4a474c6e511d15b4e9e8849d08da13fab68c25b21915b3e03e830cad9b10f420756cb8d861b3c64f56c9809e01340e2569b808200ec24e55e9ad3618620edc3e307f907660ec805f03b522c6af488b0a8af4424938422f84f608ba14ac63328ae3f0a144c289052a23aab63c76b22e95b168439124ad871b0c89256c185fa28a2b5fc30514515af6aca8186ac1f0f0c13386a32c1d5aee2f2865b1ce55ae634f82e92676485e90b9250ac931e1cb2456b786220ceab5ac2e52d670dd41ff56b187d2186290ec1fb2676487419d56afa4c6159a79ac1fb07923cd28b9c2fd22e55ab6188876b273b0fa4368826b27395aae2f883290f215aa68b496a78d320b7ab52d0c706d15a8e05d82e2ad430c4461d569f862a0e041b546778cee1662b4ec27f05c55a6e494887128895a660e883feac7b11ecb1e5697860a0ff2b4ac0d503995a4e8e68138ad231a3c15c44a989a212a2b47c3cb2d1b1b44a8a568b8d5641cab44c6a92a295a1e36787ccad0b18a4482460f8d92183a429c3c504ce1aa4429568387d24d8ab40d057241208d2b3fc78307a655e482681bf21ed59f613583a89a1718cc68552f186224bc4a0e567b84e60bd4afa56798d3e23aaa62c24f298959de127830ca7470c7c9d156758f021d12b39c56b08d2496ab38c03f007a0d5ab37c0d505b159b636c84e70e1548063c39200ac9b139cb269660acd7093411a56698c524a6c9578904accf07340e4809b01ad599602887b90d5e1b6c8cc827d045a060cb27916aa2db1b6c8b655cb8db6572ab15c5dd08f658aab31c5b50fb5579e27395e6a6e701ec020803b00ea53349b956618d5e139cb08565f89ce597623f84989fe717047f95367820a05349b351a98b6e46a2b10d5952c413a3e0d48e8eacb31e043729658acb716dc96456598b6a1f7ab2bc041007e1802b2ac5dd0d9611ec4755653828e145408f56518f0e0daa994c63d277d248e2ee932890c7218c491564f8e660c74893818523ae060c894564da9de1322b07d60f0751592e5f6823319f958162d79604ac931b7c30d543989a21742117c22f2871591e35a8498ac8b17b420a56438eae57aab20d1db2ab558162729604ac7f1de430d563d8da623aab1dc625277d58e602880530c45212e10f884b104934b63608d2c913f227c26d563783de08d2b1ac6c10c5a1db43065633a3a2075aaa7c08f01c6062caa75367a6ce04d2b0cc62d0eda1e42aecc6c50de94c862ee96188ecb0c7caec475b8eb64c82210c765084158c63b6860aa2f7))) (q (ReplayFast.packedGroup 6 0x493c8b8825112ca060c0c281772d020eec380878923ae0524a31975d18ce0fc420e85b3039a033c04484390afa15a220ec7710bba1ebc10e96e319662ee4682847b0d465a1c49689290fba465489a890517fa1664693822d0a02107401756e38ee21b24b57c6a128d15196524924f22e20944b40831d12be1c04b27821d0f12475c0a4850d26da51943b181730afa0224a8183ef09f21c3aa32c567084e183a8bbc7930ada183c21390718a1a159a649ca49173751944854b5188e645da524c31d249e45c412889652d020ebc4af87012c9e0dd43c491d702921ee45248b511a6233ec5a98c6707de0fc43b596e320e2242c82396872b1e32aa5a8ca49063a493c8b882512d020eec4af870106ea1e248eb814928c6319c1f783f11736247c48c88d1208e2d443b587910c4a1c3c8ec90710b66281c64e859b192541c683881cc97371efc3548b9b0b3e2af2838c7930f2215b431285630e1e03d42338088949305243c49579149245c492782512d020eec4af946307de0fc49a39071272a33ec5a996af2dc716ac2ce8d12ad5f2ec40a481cd29de59a67e78ff9051a3b1a9cac6c3252f1a84a8a50719a622d4667c859f16a129869ca891e94935d1c828460fa33644ac3074a0183563a924dbc789046257f4b574965a6ae0c8c11a495f871245c2380d7470e02257c4db8a610b422922380c9b70e025d1c4b2470182ca415c8b883ef0e0226dc0a4831d02ca4d34500801b00f61e243dc9111088e14342b581c1221e1a24723859f13d5418633f97068e03059482b83d5136e052418e8165269a415cb2c917106ea493c10e838907de0fc4380911320c226b483889a6a0c307ec8305113807a00ec01f8f3d1d5a06747c850618b3e2a1a380c03f008201ec38092972b711c0601f80410db61aac386870123fd26de8308165a49e45c4128914102ca26dc4a1859f2f32272a0b2d46302ca267449f91130b3e26a20b2d75d22e2493c128914100ee01d403d816527ba5e64ab1c985079227aa9eec3cb079e50820b2d11302c929ee2cd8a7aa22745c4927825122825e620b2d171071200649278251046a28040a487892ac61cb4ba3876327ba05942b581b50382259401d91132cd20fbcb33cf9f034a3ae24b2c965130a166c4af5113807a00ec88982c71dba069473e53dd8e5a01dc03a803b002a010499f80d727ba5b8cb3385472f22186ab71c3f107ea403c77d82c71fd559a601e803b1e823d947598f9b033a4842ab1d24f22e209448a08552a07317042df9038940345c418e814926ae0ecc1f88075002a5a8c5005071934259a44d14a0181ae07124f8d3a320e127be32b86590111187e50089f9009a014c4f8956313de187c4fa556389ca131a8c7d03b206a12947874a01940248fc50550e38db2014c026847f231d283e3b690e2940f1b3cb5449f1a47e282c4f889f9140316844a949fd8d4a466c3139723125927c64fa85af13de187e2bd8585140e014c028807100e615b44f885031402282c9229451180e27f4332867f2ac6187c57f4a018a062804507916915fe10bc365956320b24b4c4fe51698dba1dfcb1c4a018e921dbc281805300a21b3c892892b115e234429c878f085e189457f96e324ea2804bb889fca12345a4bb39090ac7f190cb1f57b3879a5e82254c6b105ee43e438680bb0951233e0d580ab119e168a50ec04f00a615aa50dca1d143600babbfc789063e1d1223ec47d0b315b3629a8f74ad4716cc0e4554d80a65532b4dc6990d0e5a6aad8c47f08325b3286fc21d2d4533fe18e9199037e4d322f9c92b10be24b491c91f90d4e099c18883bd0ea607ec99d829706725dfc19d85f308ba092486f489380d21fd4449880b2b6210ca5abccff16ad439e1e2826707d234de36890e699ff33fc91f859f1a6d5ec612d830caf5f08741b457ad879651a2bd5c5a92781569617283bb2b49582e281960aaf5345248958904aecf119c2244ce787be5d9a59fcb3f19cd5e9e38c87bea1fb1dd487e4d1b817612b259fcb3f247e346a243c48701a6133ab3cc5db2cf144ee2ed86a52276490a3f7c7ef07515e9638f8598a73717942f18660a1cf439cbd2871927355e9688b871321cd5e8e61b8234af431a843df579f8e320ea2205c6230c3a102cae3441d883a1d8c10995eb2b721a14355866308d6103a476c27311d95e7612c821486470c8c1409158af370c743b3838107a60d42bccc75f0aa519ce82388bf0a0619cc89250fd8d9643f2bcbc6c328d15b6e3b99468922f094c1b446d78dae245a476c6e511d9571604a802e967f167c59f48778e461c6c1f488770755570eae196db2b8a1efabcac1c901360732bc9c767007e00f41aa547789d251dabc8c68d0daa5b4abaec3152eb9558e3659562af1f32bcb1a8caaaf1b21e468051798dae45e2bc5c629123946ee3b791baaeef176cbbb57898d321252bc3cfef0bda3eea950d2a1097d5e161dd9242af071894bba578187d2508abbfc29b01ca0a5aa6ed4dd104d5df681d85cd1f5d5dee3a3872f2bbd5de61c083faaeef1a9c8ca57758daa43a25e4c6cf0da22f228c2c15b03be46141bd57738d7a125202dc0ed00b55dc63b596c726f251cabb7d3bf17c15db63b98b24a2134424622538f988a1f4433a938eaed709acb1e57698cc21c3a458c133043a22c429f576787020fe2bb2c6c31889) (q (ReplayFast.packedGroup 6 0x24c05c57c7847a087abe2c6890d260b7c90e57c381ba03a46b557c184a629226c5cda5021a362a8d3c6890d26013402882e2a23f1bd488f97a0953b1ccc2f185e50e562a743d14e439c8601443448693234e390e3a08e42af7f00f42f485e70136043c01757bd90660752605d7bb18a2302c1e38af2af775eec1e683bf19115eee5b083c1160d5ee66d18db30c0a36aaa88c8bd00da55caa4dcb77158951962c29258a2ff13bc8bf540b9bd2365c6ab93ed1b61477e8ef8e52a1eb43d46f153818942436a9bac25b0d221cfc340872b093614a407c90c8a3d747ac23184611cbd47ae9c08e68a3c3115c22a8e68a3bf398c3028e10a1eb375c3028dea9c8737ec9ab4e419bc237aa6fdc183030a44a26b7c25f0e66178c2f2872b253a47acbdb4b7796ee32241e78b0696ef0f141e18b6085770aec430c72b0d021f023e4d5112141137e12f8a488577502c15d825f0f921ba439986890d261d042f186810bca0e241c0866114925ed44f4846b08ee37ec8ef90f520c621845bb8df71c7e390471e804b22e61c3490e83f51c160dcc6ee823909be12946b781c31c85477e344868107de1c32430d40b070231444f487c90d26178c87a906329350aeea0588610f920aec8f0838123be4dd472251e1a81621843e4869323c20e048ef8e4520c62dda8f0d40b0f921a4c3408381060a477c4f482b48577502c3e482bb23bf1a2434083ef0e110aeea0588610f921a4c3a085e31c8a5ee44f48e05057652541db90f516ee51946284b7796ee478287ac6930d0243d25bbc3cb078a302a15dc861281627a47028e450d261a046ac82bb05262ef45bb906323bd5ee61c0940aa6eb27a49ba8c50af6b178c2f2825f2f695ede34486810e195ed62388660af3308541a282b8a5434a843c8579184a608d2b91d33b1116247c83256b99baa376c1968ddca8171f245d9940aa937526c644540bad7246fc3e487330e820db41b581630d12178c34085e50e1a1c2423a80ff04a6502c33057078486091c6f956b98bca1f2439987410bd25ae41b5455385fa154ab5cc3ff06120bf411a568188ea578aafec9ef23f94e7e399872b0f49321e8a0939e988317047294bbb8bca179c2a7844894030c1410a486190c228043e48bb38e661d0418482fd22820daa5d6c04108da13e484b486190c2280631286810f921a24384486186ea57f43e485e30bca0b94b40838107de0c145008c4110c22eb41e58e4890c32eec3148aff10c22eca5ddcbbb190e21861e58860ad03189469055fd8e5618942f18d2b0bca34d431491fd1a7537866f08dd4abef57dc695549ba8ca2ef41de8df6a8cb34ac0fd8bbca7f30cc49fc4c838eea18323e4d49b0f9251943a08c8312e1526e3e48d218e5647f23e4cd210f9151963e483891a433484b5d53e98d821b14656536d8e661d041b6531389de14aa94dc0ef0111389e7038e27051a356a90ec253228134ce040807f0cbd34862f28d209a53147c24a4d219a4218cc3138d329a43178c2f28d211a5147063788e269c9b178c2f482a31c5b095410a486186221d4c13381fb24a2218419c4d25800e4fa254ec7a508ee47ea3e4c5e50bc61f2432d83890e661d04641836a8f931f242f18d25153617946978a9d07120e045ab862912762d6a5fdc1151c592a762f18d250bca34bc399872b0f462d5c3148e728f93178c6928a9d1536179469787330e821cac0e8929b0f920fcc1b6836b02c6320c3d18b570c5248748e0822917f606dc72651c18d121a4c8e09140a43b0fcc3448693010e45040db82de99071ccc2f185e50e56196c1298c4b8f4a2ede23b865e8f93074494d85e31a4a1a4c3a0872b20c61f246418b5726da18945db93411a721a943a78c4b06a207e42f8888b123e4c4c9214c4b8e661a4c2f186810bca511c15a92a323f52ede31285e31a4a17a45db979d0d4e1d6c625875310d20c441de812124394db60e8929b0f922d5c399872b0f451f2634990631906178c69285e51a5e1a04395878b0c52196c72287c9262634e294dc5e31a4a179469786930d020e241c0865b16ae27a462586291c0a37ac0fd83f107ea0ad45db4e4d9af239341638e22a49f35e472682c91c2d45dea4d8e16a2e32b14a318b0699270f34a8a4c4f88e613fa254c6db0951311e13296b898830e141c486810d261a2483183ef0e121c34524c475273528066278c410c52311a4dbc6870d1e1c224b2cb5516be18b45ad456981c605540ce81d48aa71b6c88740cfa2be493ca3180cf04620c740a487012c9e45c43c491d70f72498c9b68553076645641f886870d320714a7785692ca6148c24e495f92be3dfc0cc8ea492bf063c0d28e948ad308c49318789136e57f401793b7081d154e380964f249e033c1188789063a475c931936d0292060c4db95fd005e1474898840e88733d347a082c71d99107620e8f33034a3a2a20ec1a11401033e927917104a25a041eb8439083a033c8b887012c9e0dd4a31975d2cc615a4ba3855312be30bc5d18cfd253633d24afd6630b3e166c5a14569a2e2598cbae94630872107406787012c9e0dd45de8c511a6a4a6c69585538a1a1d8c9b64439883a033c4af84392cc634ea21cc41d019e257cb318b5f0b3e341a20ec7012c9e1d1c2a940cfa49e45c41ba821d0f1205245248771019e324c8bb40cf92be51945ab8a49063a) (ReplayFast.packedGroup 6 0x123c14a93a71aa10a562f1846d0bca436c27390fb091e02ec84181b1274e51ec2bf865b25fa35620fec0bb1c9e1a2434885e52ffe1a4434480bb0992178c72781fd08e2010439985e512ae0a543308d6f236a393c23885e30bca197c4ab86910cba462a14ac0bb0d121a4c12e82531c36383c16e82c5159507f605d86890d2207f42648e590d12178c34085e516220a5458741fd8d121a4434085e521b6132ca21870724b25272062c9f90176393c34486910bc6179421381fd018a25546a984c91cc62c44587862714b22c4a6a9d3a71bbd29560a69734901f2134407495588e2109c05d86890d224e9c6ef84c91aa629544ab94eb04ba094c4aa8e1d058a38426efc48f1ab5365e39985e30bca1cac27a85cd0cb64a743d2495588e21a2434886930992354c4ab8a551596493ca75483f8bc6179441f462b88aa569a062c5e30bca3794236848f1a8a00cc04680db015620043fe8807018a0afc315921d1bae0b146ec883f8e0a47ea315c817008a37ac22b84dd1bce147c6c293b11b3e18ac6ed815704961fd2315c35f1bae0b246ef44dd88ae2124022873f0e5615b4ab585291bb652a46ea82452b66367c1af8ddf2a8a375a0fec42708a627e472791b709ba1a44268868103fa126a14ac6270e0e2c4a0fece4f0d22109c34480bb09a2132422980e1008a0a5458581fd0b36365a0feca5512ae107ca75823712aa179458885e3161e1cfc3958b0d09b622843fa81fd1b0214a40ab85851b822c54bda86291b9d07f628f8dcb01ee010420f84db29d6228411b883f0fea56cc0af8d9d1b8213bca5488f3216a0c9c1a38dbb1b7e36f46e1828b03f90a5607b8691084e1a2405d84c912ae1cfc39595752ff222f49a08b170a52178c587874f1c9e29544ab85e516221ccc34486910e7e15b40da856b16162c242cd8775161a1614b938b15052a2c4a26ec6910d1202ec26884c901c201142f185e51b725494bfc8d9f161e2c444ab88bd2b8a3614081814d2fea11bc9d894b7103208dc315888f1bd61374374865eaa4b13446a751b78d22109c34480bb09a213248db95250b362c2aa92c691084e1a2405d84d10992365a927c25305b946de22980e1236d365e340872b0f822c5a4fcce4f2fee27e46dc8d97091e379407081951b0a147c6f385bd08be469c6f184a5236f136c44e88072a2d469e07085e521b612848274d979b7206646a249f9afee393c6cb89f908da353e34086910935296634486810e0d27e652a89f90d2202ec02087330e821a0424d80ff14b2147c2e684ff2416353c04480512ffa45442dc4d4f81fe1ccc39f87410e721cac038925f24ce0514a4990970cb21e8a52cc5e513f2436c39f804501760104395852914b201c411b925f020604346a78dcb1a8637146ce84550066036c0a987e5103e53926a7c1991ab5296639f872b0a521a04348849b01fe29542f289f921b601048db9805011251ec52c819b0332353c1a391be94b301146e58d431b8a367422a803301b606bc0a985351b8628bc1a3834b0b3a37046dd824302312956020873f010601bc03e8171301527e605d86890d22420c26480ff13f205c4c0649f98d221a2405d9083099211b4b3084cf01fe12840dc8a5513f2372c6a18dc51b3a1154019808d01b606bca928dc310160fc41f995b31b82091c6df49f981761a443449083099211b407f9661099e172c0dc8a550d261d048ac85b300821a0439589f924be040c0cc8d411aa2355429a8455116a1f04528c59d2fb527e63408071300a4c9c528817913f2166c5054a51a34e3bfc02880710bc617945284a558d261d048ac873f00821ccc39c85e30bca1cac28f926700e2014477f91a70c3e600c0bc8a5194b226e45288a550c4e493ac01cd4303563602841c6930d22029402087330e7e1d0439c85e50bd21cac02990fb24be0514841851f24cd365e05d8e4f0d121a442f2848f1b2e5ffe86d90fb0b66132a6cbce4f2fee5ffc2478d971ca6371407081951b22147c72a845f3005365ebfb8d973026393ac0bc6c928d1604e348848f0d1202ec26497ff0d021cacc0985c90f826056c048c910b3e3282c09c73f0d22123c34480bb09925ffc399980101c2114c0dc8567302216ec26d88a1113a208c403951729ee372c6ce800729c960463998689301f1f642dc580d80821cfc041806f30175bfcc0258098b42601e2ce8c98b00b1cfc395841f0a5205a4a8981309b2f393c6e69805032a365ac02cdcd1cae123c730845301c25ffc28f8e67300716f4827d04f01c24e22bffc48f2ffe3992c00c48f1cc95ffe2f284a121b6129472d57f7afee39babfecd970356355abfdce61094a395abfcc04f022a5712bfbc1b51bd95fd639f872b0a515fce96b81868153202405457f18a6a4792bf7d29d2eb15fb640f8138afd71ccc39f804f00a6159a986c04d26195fa61f8939ea92f4d7ca4b42f1858e0bc2bf3c16d2fcb11cc2c84d118bc6179468857e3821a44a2bf0cb3f0b3616745ae57dfa256466abeec32709dd5f6e65c97d99636168466157d78e7e1cac29257bf809a5efabb3c5e50bce5d9aae2c5e90bce00ecae257d5849e0b448a057d3921a1e3abe8c83710ce55060ab9540af9f178c2f4979d07be511a9e2c2492789292612f879f149152c607581d686a71d043958e4d06a652c2be6c15127095f2e15694eeaf93))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac374870b26ee0d4405c809310b6227445247f78166393c24780650fee1ba40c7885a8fef01940c782f300ca38cc39980b30e561e9c727848f23d651ac6e78dcb1b8e370452c81a704962d5c6e186f1069636fc6dd80b9006e024c6b180450fee55a2179c0651c661ccc059872b0f4e285c727848f23d651ac2f185e909de04c45428d4505e6375410c82ad1c1f069c6e14d459a8a52aa542c48f0082107c5424dd5831e01926a2d2fd14652a16011801f0d121a04385931901f20c040444a3380ca393c2f28db31a8a479429890fa942f393c24780b323d60194a3580410e7e178c2f485e70e56020c037807d02965bfc294812b09de4a44a4a8217005e024c179889d1b9e22966ef8d78913b1ccc39587a723d6019497e86e910b6377c6b98d751ada1e34493485b9b96371c52c892685e701940e88e4f008224ec179818f1b9636eca4b8d9c85e7063c52c40b39c9e1ccc23897f50166020c0b591b5273502ce72797f500ca123ca3585e505e60574059805321b643ec45e84a10a6220ec6e3818f23ca36b42ad8e609077117c26d91ab0ae902ce03282f302ba393c23897f5091e51ac0598e5308be20ec038823704a6096445e8e0f1bfa37140248037031e51fa059c2f31c9e11c4bfa8065091e51ac0e887330e7e02cc42d883b1b8e5fe445e85671b5a14d42ec8a3290b71154025815d00e208dc12c825d117a36fc6dd8037150902ce17980651c9e5fd4247946b031e02ca41dc5e30bca4e6c32f878b0dd2249a059c17708aa012c032815d0bc6179c7278471091e01042f285e91076216c9cd865f0f161ba46ea804f021a02cc8c5485b846e096444e8dfe90771154032815d10b61ba441d84e090b711540ae85e30bca196c3c5857923a64fca179c5e31c9e11c4bfa8065091e51ac0e885e51cbe285c45e8dcb031e216c72a804b08a60bcc32f929d046e09647198e01113b00dca3f485b80ca063c72785e521f614c48f28daf0ab6399a179c6e91c9e5fd403281d1091e51ac50b88bd1b96397c348845309c22274452880710b6545c6ba80ef29de462cab88287046e0bcc70f4a179cbe01340298eff21c635d472a84a50bb2285a6eac9271b8e394cbf88dac975b11c42f185e5253a2eb4bda40cb80ca03742f28e4f08da51ec87d91e123f652142479083019635646aa8d411aa2351c2df8535048a0462065ce4f091e420c03280dd0bce11b402086890bd2556c40087f5046e37c46ea8051005e022408080caa3831794727846d28f643ec8f094850bce1cfc3958529091e019402085e92952420c8e0804d01ea00bc864808b046e096c90e924f81d2038c6a5521da3f651fc3f891c9015616fc6aa51e1a3c239542318e58a3f705740a78daea383420ca428d791aea359c69e8d611ae2118c0ae85bf048a038c29a8118a36f1bc46b584a51c35450602580491c1d38ce0ae815b1c65420e01b80331a8d377e02280651c9e17946d281d7057e20cc41c88072712128486d8dd5230e00dc6ff95171bf9375611b91411be13696b198e7e9b2f03aca5f4d859abe36446c98d6f894a4ff26a9c035006e361a6a2cdcf1cc636ccb118d119cd2530472c4a599b96373c3c68dc09403042445a4577afaa15da062c04d00821a44340846f02e64a6c24d406580ca03146f649f984be43224cac34b288d25568e08e72857712d486d4223a1c6255a0fecd11167d03166bd81bb1cdd019672789f9018a07f42f28e4f0942436c39986890e7e0194bfd82230a3e0aec0dc8567301d0aee4aa822302d2179425090db0bc6265415d87330bc61794bf79464932b1a04348849b01ee1ccc344874123ae5c9a4aac5e50942436c238829512aa296497e49558e6627ca32ec6890fb1088e39f872b0a52179425090db04465fea15dc65b25fa0a5673184a51cb1088e348868108de126c0dc80f702e2010414a87330e82475a032ce4f00ca1cfc3958529044611b407f865d05751f7e0a693a48cbb01442bbc7330e820dca26ec6890d0229241fa870885771cfc395852902e2010414ac089070a4db2111c46d01fe12842e684ff091e06c402780bb0082497c0a2804f02e21cacafe859080cb393c24780bb00820194027810d0362497a032ce4f0a3e11b424780ff0bca128486d87330e7e159c03288012ab6088c6ab40659c9e147c2f284a121b61cfc39985670bc611b424784d100821a24340872b052a277c03287c109ea365ca3287df05761b3c58f8b2716462c94352961a80cb03fc25084ff1cae355c0328e66852b147c2f290db0e7e1ccc2b3846d01fe088e2e584ff241616e2032c0db0066474c0b480ff008a02ec34486930d02115403295b30c56369ca5490b51b42368c0f68223107e097c16e8da5056e022414682c51329088e6d188492f72088a032c16901fe178c2f48237011201440328df11402528a032c065046e11542f185e50cc21e2c2bb85351b6907f62f284a121b6378c2528de51bd211b42478d452ab6200440b81fd0a3e379c4248d4501b600cc02280bb09ba37ac41f97c51bb2375c162823b043e18ac0f68ddb295237520fec7330d121cfc3958d850a524ec42e38d9f0a96603a062c9f91c9e03140fe8de3052a179486d805301761a24348873f0e56379426594431bce117c6a78529117a16f48d38db8852b378c2f290db096237a20fece4f03fa) (ReplayFast.packedGroup 6 0x123c318806101d60dec71846319c9e010c1c6811900ca05542f485e326ee147c43481290c572054a8d438d9c9e010c28f85e90bc64ddc6a980f9091e046423780650082364c2e080eb071a013c0b38bbb228a02246c88d8d046e012c229815b28fd0e3672780430a3e35fc9b68065029e393c021851f091e364c2e080f9023211bc020973d228a014c6c884531b09046672780430a3e019469f81192e820e340d38d8e871b068403241199c9e010c28f811900c90dbe2f185e929464ddc6f842dd8d26178c34085e91be65e644f442959a4a02aa128c7f1239204ae0c5952c8197062408394b68087032c03281a50086356a065ce6b0e7e1cac727812b08da14a4021806500821ccc3a0829504a2032c31582dd124e038c1b7838d049e4324044816106d90e361c68e228c57178c2f2810109f213dc71185bf15490dbe7278041025611b414a87e501960194735815d0086179416e8927006618ac15d889d0c620dbc8ed462b80ca010c0958e4f08da39ac14a804101960b7449380330fca05748f091410c561fd4400863081970a5439f872b025614a4027801f00de46fc8e094a9019518c614a80651cd60574727812b08da010c02085e505ba249c31880ab21f6022ca3d814722511f9639f872b0a52178c2f482371be2528ca54821726da013c08096fe8c6300cc055955b001235e46b494db1ae118ae14a80651cd605742f18e4f025611b439f872b0a52010c02085e9009a03d416e892701c618c411b8df12dfe085a16ec7330e561f92128c29500ca39ac0ae8e4f025611b439f872b0a52010c02087330bca03a431582dd009a03d415d91e104a2450431889270fcb425c3d34631af7e00cc3fa87e5100202ac0458007011e216c9f78d9c84a30a542f28e4f02560b7415d91e10e7e1cac23685292f7e18ac03280e91cd605742f18043008209444938631009625b44b9897f0c523962318c0330bc642943fa8287051a2004863952d1b750b7639f872b1c9e04ac2368529052a18ac03280e91cd60574021804105ba2274128892706de18c2493cd59071b16fc97e84f529190946399872b0f4e0e34128489d8bc61794025804512da25cc6b88d790c4e436c27389788c6300cc2f187f5214a2004143828d2ab6431c6b3462b849209041238e05295238da1b7ce4f0bca478423190db096239b216ec06501d20b9414a8e6b02ba04ac02194a3294e0b74019836f1c2e35a4231964086df0194021812b1c9e39ac14a82dd0066529c17294a301d205741b78d7908c616fca3f436f80661794aad82c510021ff43fa880723c24e049c342dd8d261a2417282dd0bc617946ac8d3d1a9216fc1628ad315aa2b4431384f515ad0a560328e6b0e7e1cac727812b08da14a402187330d121a4c3a0883f249e0a5449382dd06de352469e8d4b058a251444e436fa94e393c236883f00ca1794019836f1c1235ac2df955b0c6220045d68e19047a18ac70d8e210962436a493c2950e661d04026889d975a0daa14ac05105290dbe032815d06de35a42df87f7a922556a1b7c23b06de556c16287fd100e5d0a1b7ce4f00ca1ccc3a085bf0c622eb46b6836f09de0c9c8c246319dfe13d44b442f384be462a14ad7c1175a4e7a128c6890d2617942f48251046a42d408092bc8257353c021c0651c9e010439f872b091e010c06c80eb01d2365c70e804d012644a405c8e3f034e0a54294848f1cc6013402080932252123c399872b0256107c54293750f4e4bf214ad7f504ba04ac8c540438e7e1cac02185288233063c0d08d80816706846c940438166393c24780650d121a4408c97bf2ff222f402997eb09920bcc0218d791a220a54508404380a65fe48fd91eb28d61fdc44e8043114e22a42708e5f1ca636b429a85748087010c2f189270c5218c449a8068924f010c2f185e514fe24dc31b8068913b178c2f286330c5a29fa3fbc0532ff247ec8f5946b0fee229c45485791cbe35d472a84a509b51fde348868900a6132402880432ff247ec8f586810bca1fdc38594a300d224cc49c8937236e477a3fbd7f923f6178c2f493772e8237c403481a7006e37da179d7eb00a601442f185e512ea25bc4ae8e1323be34443148627124d046650b8e4f091e02cc8f5806528d60bcca54889d1b2a13bc0988a85127635143c587f70232373a3fbce4f091e47ac03287f7238e474c2bc8daf1c02011c01b82450fe924ee0328d9523d651ac0e88e4f008224ec0c781198bca372c6dd8d9d006e091402381190a6214d487d8dc4913b0bcc0328347113a22960c78e0e913b1a0417994a90e7e393c24780b323d60194a3580410d122274385825b01f228cc45291fb009e5bfa452c6890d02393c247870b01f2096ca5480651bbe29646f888a5009a107c86448a59ace22946b44a59afaa0d7ca6b8d609467373c6e58dbb02ba00dc12288a51b7a5f546b1804528fd229601b8a32913b02cc452889d1b9d28ce024947e914b0bcca548e4f091e02cc032946b0fee2276a1b92fc90b7013cbf147f79c9e123c8f58065008217a42f38e6914660574027810d1bbe00bc0498d7885e7393c24780b323d60194a3580410e66178c2f285e90bce1cac3d38e3305e61fdc42d8d4525fa013c0868dcf005e024c6bc8da51bbe0afc9bb8e232cd645da42dc0651c66393c24791eb0d121d042f186810bd2)) (q (ReplayFast.packedGroup 6 0x37da058c39b07d5019e4258134808703a492797c301d63874021800308221cfc39585251c42017c03180030972171ca218e1b080a104cc0888830a625fb2032c4b91c41010e026803b012644a400184110e7e1cac6c581210a59000e727806500ce000c927848f06a5000e0328e4f0086147c0018d3f071a019c06581191ab618ac05882370492092c12282dd1c31032e001838d00860194065862b1aae510c6a840cb80ca393c021851f000634fc06588210d021a4424d838d0bca0804094810527622064a4388030a62556c87d8d508253393c021846f0252395c5dd8db08253510c6d581bf1b8904660328e4f0086147c0018d3f01960e340aa803500961fc422b8d5b0c5602c60588801102e4ec47378db5037e3742058c0651c9e010c28f838d1ab618ac69f80670bc617a4aad80b1050e0464bce8e268007393c247800300ca170473240cb9c9e0e34032881527ce000c05993b10196123c09497f90b8236b2094c00300ca17046e340cb9a8635040df8d56800701941c68155006a019c72780430a3e000c247924f1a7e032c09481df106a20dc0598d4b278a35420efc0651c9e010c28f8003091e34fc033924f071a05540ef41298196000c72780430bca436c87d84e709ca15fc0fe40cb80ca393c021851f0006123c69f8067249e0e340aa82950196546c0328e4f0086147c69f8067249e0e340aa8815016604a46a683270662511c6a340cb80ca393c021851f0006123c69f8067249e0e340aa80ca852b019472780430a3e000c2478d3f00ce493c1c681551492032e6ac80c5aa3602ce8e488150529000e03386910d02126c1a986310166000c7318e230196091c71b40038166019c06280030496092470c40c59c9e179423084570996394c41b80530576436a001c81106a60e34001806481671a0431883530d22126c032838d0166031406581a110d1032e1c68065113a068402584530195031603380431c9e1a2434985e50bd208dca5180c505be08d2065c065071a05540658a551b9e5fe46d9486990d21a2434080670c621c2c97e489d80863964a218e6c816721a402186890d02019c318870b1c9e147c03280b325fa398a434ce6500861a042c2868900ce18c43858955167a204603281a1071918c60218e4f0c621e7cbda463186a6393c0218065071a11bc2f185e51022196c32f857f046e096487d8869034201941c6815503be000c41a8453102a18c2434c38d1c6237fcbe884ca9023019cbdb4631871a01946fe8e2f0342552a265c35300ca0e340aa8e4f0086147c05981de86a7019c03280eb01d2387215dc8170d02393c0218691093601941c6815500821a24a2184cb012644a408181a1024908060218e4f0bca0d4c15d82011b890d4e6b894431aed08062f282bb0382395a08ccdcf1af2070473640679c9e010c23786810a3e1a44033849b107e01940e880410bca046402682bb2faa5cf41a98df1040207045fd8e6d1cae115ca0542019c9e010c23786810a3e1a44033849b107e0464bea973d06a637c42f282bb22820e3403281551c9e010c23786810d22019c24d883f1ce6356c6e88e5b01c6080208cc065071a019c0218e6f288618c408c8d3d1ac618ae07193e726b204aa08cce4f0d02010c348806709360464237883f00ca22741c681550202010406e862b009e059c92f8089020608dc09294b71032200caad8d5908ae3542318c38d1c9e010c23786810d22019c24d883f020201940209443037e18ac69e8d791ae2358422b93ed049608fc6b6951f1ad118ae1c68067023218acaad8801102e4ec46da462ba42235021c6ce4f0086147c6cd406780ce01942e098011c9d080622b80ca80cf0e34ba080f90bd2178c9bb8e4f091e010c28f846f00ca010439f874100ce03ac6cb8d931bfe371c02680932faa5cf49f391291c2238c440d811f0662059c044825d0402398a033c38d2e82393c24781190086147c032862b1b2636043188d5f10d2204440388a71066075c03384db234e12946c848699c9e010c28f85e52a2e4e249c08d908c6317a42f193771c9e010c28f862b1b0e123c6c9838d2e82354c08c846f00ca010439f8741009a024cbea973d225236246c6811f009208e40ad8bbb1b22114cb0b462b9c9e046403280410c56013404991290206435a315c38d2e8203e42f485e326ee393c2478119008611bc03280410c564514499863110d236742f485e326ee393c021851f01f201042379145071a5d04a44848f1b8e1d0439583550d121a442f2816717760224264825d049e36f46e28dcf094a3042434c10721ad18c603281551c9e010c2378d6d1ac635cc6b38d6104862eec6b8804b08a6032a315c06502aa013c02989270c5601946d58d6108a635ba1c6c0f90bd2178c9bb8e4f091e0464021846f0a3e019402086890d221d043958357071a18c4b9e91451b2e013c02984c910d2249c4998dab1ac236846d484a5066a2752499c0650c57055431593b0924f01946cb94c91b5921a6348868900a61324027806502aa393c021851f0e561d041ab85e5188221a46ff8e3f1b5a0cd49d289e3085e2752434c5c100c918c603286310b8201941c681550bd2178c9bb8e4f0086147c43481190252206c435848f1c6253546ff47e588ae461a318ce4f00860e3408c806502aa17a42f193770a3e21a4094881b10d6) (q (ReplayFast.packedGroup 6 0x2aa49188a7b14cd285e4bf8a1180ee00f4020807b0a4e14b4918942e93c7149ca17852c93ab00fc02087630d5618024bfc95514ce452c91f8a7b155125e62ed91d492e70a3c7db496da4322a024aac939187d24ee3a1852c927300f402089378e4e1cd429649358eae4b7a499c6bd056d249e7438f2903163c7a44fc0d52b3a564244ec293132d22464fd86b31411223635286a9134102a604680db01525d0a441c05922e521f62ed913d109e4942425c03f00821ad442548698f3e0da242dd33b077a485a425d6570bfa1d5c331484785ea584a3aec03d008215ec29346b38eba1aca420c31507025e4a41fc767062a59c241ec051009e1d0c39a83729037556c252889e802317b40089644902f03ccb3b481184a611ac30a865e8fe3060c192935685ab03d423384b529a6111a04fc2d105aa531430b809e8c6300cc02294988b9b01fc0419483214115de07095548997093c1b443b9829e523a1a9c5190a421d1216ec29515f50aee58282958b362be20ffc3311e9102c657c80b115f61d7c2cd8b0481631c9c05887db160d077e61b8afe816302c43ac8b0281631d9c56f87470ec61d7c57e8b0501622c0402fc6330d861a943b5805f22e902c60f280b125322bd2058c1e50ec62bf43af8b050d4a1d9c56f86cf2a2a0eec1e59697156101962d585d280bf24b4a8a943323f251ba02acdb526da015402f800308221cfc34986810e560fc41fa82b5295214b202ac05f02de018c02a80d90006104439f872b21420074011852d0a4a04c4239971c80c71a0434880030822125202fc0430e661d040ff804300aa0a540328db9021202c439f8741023e1eec15d8dd901be359400181df1bc6101402f806306a50aee0118db90006104434987410bc617a49bb8129017239046ee83b7033604b4a7940b185ba0152032c0550086000c20885e30bca17a415d8de501625714032805100a6359406f8dd926ee04a472090f514fd02c6001810f01610e3600180b188221cac05842bb80860e3214ac04305760a521c6c0e101da35942bb8dd88577015406c82bb2ae64d0400184110e7e1cac1c6810f0a590e3602185e52b8a0194039805100a62a546b290f501be20fc6ec42bb80aa0aec16ec06503890aee39f82bb00461d0408f804301b2007c6dc800308221ccc2f1872b0a4a04b4aa882dd295247ca16ec0d900aa4284084804300be018c00182dd054e376406f8d6503be378c202835388264fbc44142dd88e60364850803b00861a4c8518ddd02524514180819b1bd65ae478042bb80860a56399874103ff379407080ed1aca3764bea837280cb00ec2f485e7261901566ad805501ca036c6b580431bb206ec7104055a6da356c06d804300aa5f541fa8d6480ab4db402a812900ca07fcbb3804300be018c0308003052a0fd46f38dd721ea378c2028535086a54fc448800d29b10a569b6804307ea367a0ffc7330e7e07fc2b340559ab6039407380431bca015470e40659ab6039c732829501b211cc15d806509fe13749b6406585ba356c07280db00ca35aa16ec0550577010c6f642959ab6010c10082950b9a171c6f4429581ce3992110c6910d021272100c00308225f5a0ffc46728f501561fa936c8087018c06c800301c603740218055295a34f409497d51ab235240ef8d51080a18140ff8d410402350c0848221086a4f94a43422183be354400184110d2214d46ab8d550972171c23994cc840307046ab41ff80aa038c06e8d3d0386355a02ac04301d6017c00184110bc617942f4872b00764ddc02a8d972f9237fc02680932faa38fc8948e11020607fc2f68e6304420aec6e3829510b608046c9881b066a21ac60f94e1038638c49e394a0857717a42f193771bfe22f46c994b9050e567a14ac055008615dc6cb422181d601542f480430bc64ddc6ff8d97009a00ec049912902065f2402f883d1082206410093ef1b59080671f803b044107fe07585e90086178c9bb80551bfe365cbea8e11009a00ec049912902065f2471f805f03fe20f44208819040236b4110d7f910b652bc6c983350245080602f93ee83ff07b403081ff050e4c6202ac0dd00aa35ea0efc4b50575015602a872b0006104402688bd01631cfc2964055809a00ec049912900865f5409485e90bc64ddc02a80d90e8202c40ef80d7057e0ee414a82bb0286040c00185e51b3a36846d18dab2f7207b4202822115fe080442342bb8bca179cac542958086024c06c81df01ae0afc058804d007644a408197d5025217a42f1937700be01846d98e171b9e381442d8d9903120a540918813108a555a0efc04d0076024c8948103008604a42f485e326ee128425c84b503bd0a566cc85e90bc64ddc702833527260fbc7224201800600e42f185e503da17b43f0817d19d9077e3a080432faa015400180390d26178c2f28e151c06373472b8e6d03da10142f6860529e233b444687e122b205f463c412988ea20fa058c0430126013401d91292faa036405880d7094212e425a8e150206017c09a804300c620944438e570266000c202843129e2277c7368473107d04662028430816317a402185e326ee024c026803b22525f5403082bf0232209c058884d1b7a555c6dd41198206032e02f81348163010c15f809301725f542f485e326ee0184413887d109a032c0588df92aae3832065ce0b2aae) (ReplayFast.packedGroup 6 0x410c81890af29ce40da437c03f20ce18e433e807700ea01e403d8a11142e5dc48d94853808200ec24b84d10c7219f4350803d13c65344437970f0c4a214a437c67d11ea411cb618a310b3628b2429c041007a18e403a867d0dd200ec03d849709fe11fc24e867f094200fc833893910de214c313899f0c3642bc25a8eab1e723b7c0d593a690df19f4374807510a6189c2f6899f0c3642bc437499f94de166c529486f808240ba429ca6b0b36293a31cc67d0dd200f401d8031003600fc020807900f618e453985272296419c24b866509a213942e3977d088a410c7e78ec71eae40bc0aa9035048a038ca8246398eb21d9c3a3867d007a00ec01f80410a4e1d742b688532f420eec31c89e72d36419488689a68c731d64bb8863890a719f448c90472d8e19f43619125147d1c0636894688cfb1c04420886f0cfa48c44cf467d90a648c433e83e9137e27da33ec69d0cf926fe01d803f11f5214e42986670d4a2eec01d869d007e27544df8c45125221c455288fb13f5214e429923115a9214e01d803f0ea2214c5d689290fd21efc1dd961526e5214e01d80412cbe00f43b587730ee2214ca68801b00f6111451c89b38daa58fa437c8410e0227944d2803f20ce2a0435285db10dd26be13b94b4933f26742cd899e928709ac69b470190821c0233ec67d1285214e9188a108e0329dc53d869d135e271454986d110a624644ff90470e02449451e49af935e48c48328919208e00ec020965f1422281c1e586a90d3a5a344d949af8d521a7403b807500f201ec4d789e70da24f74a8a4a7b8e921d444f34a7794f61d3c3a88a77177727544ee4a7b8d3a00f40208bbb138a2a4ca6886d1123229ec51e4bbb8f761abc0354bad8d3a00ec0209363222e1b3cb2f89b2954b0fa499a486f8d3a271436887af00760104a3186bd13fe09ac1f4933510ea21bc4754a938d3a271401f885320ca27fcbcd89e4951b0e243d44a77950225563ab895494af05241b44a358ece0e4c3d1496d93521acc4d04955807e010435a8600926b00ec02089a5092e1344b8749338d861bd2446c6ad2e7d211e01f804112691a764468955007a010491f94d10eb2211c521877312da24b446f869d146a26a4139921915321b0c34f89330c4a189c52b4933807600fc37a82e5126528d649691f9111a47dc4f5933b143318948fe469d908e2554020888d007a5344521877312da24b446f87dd0eb200fc5438a8d2b72180431f86c30c4a19fc343869d15261bd4552890492db22344aa919b0f9a2a4c361922f1531211e53b888d14321d644b686a10082223401e94d1143228d48fb877d07125d6442387bf0ea22b564ed859b13b129de50c888d008200f4a6891f70d4a28d492188478776415c42391bd133128d64aa89211232237c823919b146a29dc36196c3133609cc8cf4a77911a48bcb3d89a4946b25544d18a3924325b0c5474a19911a010401e94d112aa00ec51a8a77233628e493896c31432597c5474a778082223401e94d1146a1aa43ac91f712aa00fc49689290fba237c3f4906513ae27843b986c914ee2774adc85f90c0218944f2867f0d0e183437a8aa5843a467253bc6a9111a47dc3a792432c1a29da51ac6a9111a47dc4aa922f2b124efc3128a35125a24a43f4906513ca2774361874f2bc2490a51aca352e462794b6189d6946b2a04b618a34952f08749204a8d80822a1c2fc8a9892db223401f804112da17e430086b7134929560238a54950b1b0cb57496d92da268253bd0650f7e0f144e84a73807a0104286857b0a552236446803d007600fc020807900f629dc8338a73150529de4468a770c7129ee82391248c7300f401d8031003600fc020807900f6419c293849724621d7426885c709ca199454084451d8e5df48218f57205e40d40aa80e30c72541253bc88d007a00ec01f804100f201ec2f58a738a4e125c91885c70cca30548214a5b85fa4442509c8f5208e5b1a446d23f007e419c44686251422284c543862914af4efc5494a13911a2844312803f20ce284c535863314ae29ca509c88d142218942cd8a1314af1abc8ff4a13807e419c5094a218d9e51a250bca11007e419c01d80412cbe166c5094a158c5a29f2509ca570c66293a508d23f14b522364aa923f142e486452d803b0082597c91f803f20ce28844468a13142a267c3678a110ece276c530c3cb2a29284e01f9067247e00ec020965f14421d243b5803d14261e3c2b68526942700ec020965f1216411c2cd8a07142528863b5803d008229dc54389a914421d2c503892d125647e4468933b0f1e46ec4f5856d14861d9c3d54a17a47e285c52dcb3f1542166c52d4a17807e01e403d90670cca3f4401e8f59247e25543b58a1715322a04352897f14c2279250bc03f1fa200f47ac803b1d9248fc83389550082285c54385270ada5dc250bc9550d861dac350897f142e29863b389e2942f2554a8a83bb0526211c4cb497f8e920cd419892a092ab00f401f807900f625544bf8aa3142e2a6c52c9067151619943a58a7b247e2aa4542876713da3d647e88335066229849214a8595362a8c01f906700f201ec3328a59007a00ec02089e30a4e125c2e3904293c701dc01e804100f6278a53dc95512fe2a8c3b693bf152d296603b8075007e010403c807b0c4a18ccadc8a8c942f255450b875f1467)))) (q (q (ReplayFast.packedGroup 6 0xc64df806b02ca250c03b83e30d7652d413b8a0307d21acc541803116ae1a7c34782632c260b9442089e70da20b2c48387690ee221d497b8a9082cb01dc420806b006226fc0ff885d02ca26944d381a9050a0f5c4cc83e912610a163aa87c4835306a403b8165134e26fc018884103fe217419682848353059401e803b007e3cf475686ad1f8a06a449f46ad80d60594428893e82cb26fc018884103fe2174035816504ca1a9c0fd86ad107d21764f282e9132d07fe018884100ea1a7403c830d007a00ec0ff8f411d6606ac4a441ff80ea00c434e8079061a01dc01e803f03fe269c7dd8f4106620e247f241ff937e00c4035884102ca01d434e8079061a00fc8d1416580ea1a7403c830d0d6600f401d803f150226844ee82e91f763d04759889106623fac7f283f112d606747cd407780d607fc1eb80770d7626ba03bc07700d607fc1eb8079006201ec359878b0cca1dac42089bf0da21a7403a803f061a059442e89a113ba22747da83c912d522760ff806b137e1b44420876b00f200c403d86b30f1619941eb807700ea1a74186816510ba27744d08feb112300f401d8293066a3a1242ec03b007e1d2c34f86331f7251547588fe9065a22720b2c03100d60f5c420816480ef01ac0ff83d700622104172899f00ee05964f289a500d61acc0188a8103f600f401d803f12ee0f2479a81ab1d4d01de03582e5133e07fc01889bf00ee1a74174896d0d3e18cc9ae817702ca266c4ce867311ea24d20ffc079006201ec03586b30f1619943b58841137e01dc01e803f10ba07fc17282e9133e25b44cc89970e9618cc1f482cb2ba20cb41978f3a90bb1dac01889bf13fe279416583bf12ed07fe03586b30ed621044df807710ba0f8c0ff889113ba0b2c1df896a83ff01e4018807b00d61acc3c586650ed626fc368803d0e961a7c31994230dea51541f488f913a2222c0ff85f090bb00c44df80770d3a01d403c830d10ba25b4bc0899890bb01e4018807b00d61acc3c58665137e01dc42e889113ba0fa4af4485d807e18cca118fb907d207ec4e8406b908201dc4f5885d00d600c434e8075007e01e447d830d1f7523ee03b88fb154221740188a99137e1b4401d803f008224f44c28619150e24b435b88df0bfa189437c84d128c6282424c89e32c2923ee035803d007e23ec47e8f3c91f726fc03a80310d3a01e447d830d127a01dc54c9463141224c6483892512625d9249ec07712a123f6197828587120a1247dc85d00d600fc7dd485d80ee00c454c89bf007a010417282e91352584c1dd83d511f501ae03b8031153226fc01e804100d60b9447e43dd83223e0a035c07700d601dc4df885d13520f74135893c87bb01dc0188a9907ba21744d48847150e1a7c01e804112aa268c47a89330bda3d3c19a833120260fbc80149a3937e1b4403b838928c628241f487cf065a0a124aac07700622a641ee885d1352211c543869f137e1b4401e803f00823d04b099787066a0f5437a8a0911ea0fa43e7485d87ba01dc0fd8955150d0f7603b8031153226fc368803d007e0104550876b13463d0442e83dd135221044f5874d066207eca2a8a870c4a56e21eec07707ba2a824d1c07700622a644df869d00ea01e418689a3130a2a1a4d1c07500621a7403c830d0ed601dc54c89bf007e010435b92e10c0217f44f587470c4a518c50483e905960cb4ae8498580ee508c4a8c3e9127b518c50448fd85d226a4b0983df07760f544f588fb9412278c1658aa10ee65344521485d80ee00c454c86a313520f76b09885313c62822148c76720e901ae42089ea806301dc0358031108227ac148803100ee261401e803b007e3cf40d58eac852307ec1ee4031806201ac4df807700765cc43568291051a3ae41eb88fb03f6217444848fb937e00ec4e8885d87d23aea148c06b00621ab4b9889bf04ca00ec01f8ead1f8a0a441eb883f13a20fa47e3483f807e3f141eb86b3137e1b44428896b12a220fc1f483110f9e0b2c3aa876910b921461eb803b007e3ab401e8f3d002e00540c881871f0120fe4df89512d5a25f2356c03b007e49b2142c03d007e3efc19a8f44806300c41dd915500620eec03b8285107e27aa142c077006201ac1939562806301dc142803107bb275454342cb86224e72018c077050a21044f5893d137e01ac132803d007600c401f81fb24a221444459055267611741658fbb1e7a3ab41f783f31f7e444c7c8815704964622165c03f1f890a168aa89bf0da201ac13288410d6601dc1eb828513ba22441f49445062221d49ce90e50ed61dc41658a83152e29f2142c69d0032005403582870f5e26fc368826510821ab41eb82850f6a0f744a489d121e227621eec6a7007600fc02081fb10fa3eec703847907ba1262035c07700d6455401d803f11fa26a2035c077134626a435888fb00d62a8247dc077007600fc4f188fb1411278e3b583bb137e01dc9ce831107be27aa4d1c3e32e621ab41dd89bf0da2265c1eb899907d209ac1888907273a21d43b5877121ca269c91689a2937f1a7403b923f1395267e1f1961283ff0cb40ff49438eaa4d0a49cc03f008256e2437c3c10cf9214e01d803f04ee0f54886467d87d2250a31cc3d5056501de03a807b0cfa1ba431c80410076125c27f84a1007e419c01e85270ada01dc03c88530eb21644332853110de) (q (ReplayFast.packedGroup 6 0x4c40148212954700b4550c9e5081d2a6ea3e8a1b20c52a0e3a88a828c9b19343834a99840e24c42924a978eb21614549c7770f492a467468ec50a6a3afa547c91d225649c2501c0f90619175e3be83890f4a1cbc3d481e5240e319c51685d6872b0e5c1ca8a0314721762545c79f08012a1e2c2931a950700dc01a83c12d6d2a060a889d3299e42c20bfc10902fd29f607483b881970424403881f019639fa53dc775085e1b2c23d8503232e129a00ac01516a129de00a8e4294e700546fd49ef802a27ba537c0152a9927c600a89f094d70054ba84711802a1c42533c0152135296600a974a94a70054b7f4a4f802a5cba523c0152745290e00a9664947f0054b274a3d802a45ea51cc015213928ce00a91d88637005418d4a31802a4512516c0152129286e00a92d4942f0054a134a15802a4df2508c01524c9283600a92629413005493c4a03802a4a7a4ffc01524cd27ee00a91ce93ef00548f448f3802a23ca4f6c015224127ae00a90ba890b005424249e7802a44c24f2c01522b5278e00a90b493c30054856402f802a00ba044c0150111277600a909693b71edcb3a443d802a10f24ecd1092f41275e99597a293ab00542398b7293a7054409a483b82a614d4252883a93a31a9cb6b48e78d52239a04fd7d5013d02ce07180b2877304241dc4011848a00424e7c7ad2275272e3d8976a92ef1b644bb49c78f724b722bbc0450aed216e133885a938b0fbc5d9440b8d1a102a4e0c5e92efd26fe3a897b290ef1b4443b49af88fe51da4a4c74b129100660a680188233114408c481785a2205a4d6c2392aad141e06e8e7e88fb141c23e49a98f0655e2289c5132b61269e3618bd8934b036cba149a38642594a4d0c76725c5267e3b392d8933b1d9ca3043518ece0d421abc76706ad266e0238f7493330be411482d8932f1d9ca0b498d8ece2da24c2c7b32c1d25fe34f95e092fb1a34b69497788fe59324b6c6c52e191d4e3a9921e92d71ec4b1e49558e9650c24a8c76b2ba125263b595d2928711d4a04493f80725412474c27311d1048e00a847704ba470a00cc1050245000600288010156000400580188beb1d9c2fa493d854a567a49cc7e910e20c44a0e866f074924d6372931e92630054212851122b644c405a849c920f1e0c0a4857f0b6a459247ed0cd06a523ee2d0897490af5b1c42b8fc291eb19fc34284c88e5b1c9c396856688e311c4212866091cf099c1e2979f0f7d0d563b38354919f16ac882489d802a4e8c8a84891802a43748b54875862a21d2323c647243521f600a952a90eb1e2472342518066094242ec0dd1b49214e75a8ec90f1a3b12218c80d110e030c005843090a3090416195569097123c293484781c603ac7614841826a58741f5483f8f0e1e2439a872721f6112c23485248fb71e240a485668ebb10bc9754755810201fc33146bb8c16239c25346ad86d24c941b6469d81aa1b9c906412b81c604aa2fec45908c240aa195c69f0ede15bca2942858ede15bca3941ffa99e04e20d4c6a304ca0ba414b419f82f20ea20b2cf4b033a3ae205fc0270056061a05ec0f5276901ee22d841280f31af413c80b5056d01de04d818680eb067ca5e404182a604da01fc27d05b500f600a8089228a09743d1403b802a040484a91450f4500c635786d509e6006e3228706803300e422c92b4802b210400a401780763c4200ac031050a48fc34e803d007e005c61b80750032006c00a89cb13821a843ed89c70eda3d644bf8fd0803300fc02085ff2b6a17f200ac075003201e434e8031186e08d401d801480eb00c461b81ff0032010403c807b0cbe198c35d8754807740a41648fe2803700c461b801703fe05943ed8a910c4e2a0a00ac01500ea1a740d480d71dfa006403c869d006230dc11a801500ea06a406b8285007a00fc7738ee11d960b0c19a83311dde3be41f78ef2802f07fc00b875d150200c461b807716ae00ec020906107ad005e0ff923f15321d7454085db0032005400b81a90036286c34e89c5006201e403d86ad0b7630dc223865f151e1f6c5ab80bd2f5628f205ec76d050a1d443d6801500ea1a740d480d7007a00ec01f891d085e1f7475e8f511e063f2419580bf017a1fec28188ce8fb700c435687770fb51ab60ff81a900ea01ec356475d83fe00c403c807b186e212a3aac7772ea6590a35dc03f008201e403d88470d6e198c2fe4031835207fc03a807b00621ab627f803b0082125a31cc699093100c601881ff15360a1431c891f11a21ab2359c2e92b9d1ab691f803115521d44018803d0082452c3ae85271546291c2b68a590ede1e3a31cc03103fe2a6c91f8aa9050a1d44bd9898c835300c434e863b139e18e4506826b247e2aa414283c1062207fc54d86a1131a06a4a0e4639806207fc31d8a9b050a18e4356885313591ab691f803115521a8434e89cf0d8e4194ad789211516237c37a8625127118e6018869d139e0b9417489ad007600fc31c43d78eee1f62142c1ff13ca00c44f68075003601ec1eb828513b61ab44eb91a9186e13fc4e9844513c2135c21790328d5b00c4b3189ec850b0a141ebc0310f0627b2142c0310fb627b20ffd23f006221e451941a99232423c1d4817914cd059650a80778c6618a4547406b8d4e21f2018c06b02ca250c03b884113ce0f8c35d94b504ee280c01883bf12f9) (ReplayFast.packedGroup 6 0xabe157955895432a840174e97aa6a54ca743c157296d349e35091531d09347e69396091a3d3a163a897a09d07056ca904e7b829e24fa73cc4772305394e7298f1302a23c9a73bc035006e00cc74140b3816620d2735c469241d17f622985fc92771cbc49d4e698d0e5e22733c7830d5938260488e089ccb4d1cb8b8358808b011c0224ac981d22b22005c00b159138c60aa8e309c27053cb4981d4801703b47094005800a399400547f5811a434c6e5883505d250b2005c0390fea2004055800b2569399640093f09cc700dc2f6845d22f939861989366808b01240228ece9cbf014412780888acf06fc7c145618ac2159a000d52f0002200431a8881082d0df6125837c9cab039c0758ea49a17342c59f4e2781d6389a608c4591821394e0ab8155029a3d6a727c819100654da6b8c04d1ae139167c1812b1d65390e028808888c307b4be3445788c240f422b903288c3118422990369c83095412d834e9c7f2064401955a8df71bec76a80db1d2d38de71b8e3f01ce038473b4e3f9d3e036c76c4e3781c603ac06e8e7a823f2794296811f1b5936be6dd8dae9c671df451a4e3182b6053c78a4e2f809a03bc0444e2781ba3c2a711c5c120452b2692e8ac91dd5342e3168d0a9c4316fc7f946fb81c6037473c46f988ee1642333c6fb0cce1be270fc5c11fe938763508749223d386e34186950935385e921874f23e13856370963882b305540ac4e1381be3b62232c05308ca0222708c15503a9383e06f80e51ced383616380a89c1710342964e0381d2380a0acc159029a3d72704c0c3100e5ef2702c14f02ba3c5a701c0df1db938067ac8de91eed37fe2f486810e824c441aa47e580961f921bec46306f937f61638dca95030424540400d801a5f1a6fdc783062a0daa6fcc59b0b422cda6fbc6af2e7137ce35b875720e537c68ff82fd00b137a62c885311bcf23fc6f2d3652761378e234854f02ce16426efc0392569376639e873106d92fee1c78bfa9baf15ac1c28a6e9bab1294a8b94050231373e7eb823b1fc9373619783351f79372e0ea91d10181371e85086b529f5224e02284a508a6224a2b0c1bf0ac137160a694dd2975242697c802e8347249c0d189089b871e142b3485ba08a572495d802d2bd51d4e18883bd10b65ad43a941978326065c7404927a42a249a003c2c5000d37060c581891d1536fe77884a51fe136f673e84a51d7d36ee76684a51ea536c612182471f7536be7a28ecd1e465f3478c43dd87ba3aca6a3c26b1a8d36b620c802e9b5323e46964da5837a282416c4d7b8b1a35ea6d1c953078a26226d0c33f0ab136760d78ea49b33065479943a5878a099c35497a70749365e3b385e50f0e4eba6cac9e72235364e0b780ff10f93646b398a149b1f1aa48734d8d8a1a15f42954015809a0052093c151020a0cbc0934d8b83e2084a6c4c45f1401361e39787430a4910ce2529517280a10ca4fcc05308d627e245cc15d1171361607a804d02e621f26c0c7ad25e135fe04196ce9af7163c50492489af33b647c982c51f2d34f604281311a7935de0e281c901aa16e26bac5c31f1135ce0f081748af3117c2bc4d7181e60222688cf331e463a2c6888f189adf5e540c34d6d81e203cc1ff4d6b809e01441b44d6980a2094c044497383e60862463c1b307f90a4e463897305160a4c757497392e63aaa6b3c5b9037623d26b2c081010e0c326b1cf831f121bc47c74d61830e0e726afc039006e00cc7544d5ba68e086c17c82da9ab3059c3564d5793ba0ffa6aac4f50bb1354e1df82ca9aa307840f189ee9a9f078c1fb4b999f823ff41988f4695772aec91f8b989a9b52940e24383a742431c1c1475ba742431c3ad4bab87660ed414189ea86330c6410a4b999732167c5d543a784d60fa41d34d4b8776448a1c1c31507060d52491c627267514ce3b7910311a2248c30585330f1d35261928183076517c63a5888b11a217c43c881f906ea0d426a3c6c72279312e3bb920b186e312c3d14d4584b2097c1aa4d43a1221a64242822d2b21350618889789a7f2da4903443f846610fa69ed7030a5134de25885b89a4b15fc2bd8b3e9a37038c688c18b077133b608393f8988b07748e689d2983f039ca9b4939878224e2608d3e32a5d019e2f187570e89002618a8350800f08ec9ec880b0182001c0048066887f1b7c9c1843f01aa0b8c13f827b148e00bc0a1934c97f70fe412a835091af24bc3e8892f11ae31125eac7790c7e1d5c3d148d78ee624bcbb2859b11ae16ec8a490510d9e2f542ce8b1322c22c8a5eac5bb125e4524bb2859b11ae414436786d10ee62f7c5ea85b308852fde2a385b891af24bc46b8bf717f651444979149195648bc6084bf7983e2fdc5fd9451125e33b4321934f2edd33b65fb9451125e49343e84bf797f651444979149234a2a5460f843d17ed307e497933297f7514449793530b3645246988c1f188a1b443678bfa98f31de432489f29883109c68d4c1f925e4d3a60ac7791366190c21387a10ada14e2608d6e718892fee66e8bfd22c232ca5ecc15f29bd2eee104914297670934b1b4bad98ce422c0698a4696e75e545234b6998ce27b2243c9ed0e19110e3c386df2c72451c22182310292121c506856a8883052482282330dc24d342208a4701a25a725a8c1e303c2022256ad0fb09912aa61749600954b))) (q (ReplayFast.packedGroup 6 0x15f437484ff1afa160478590969afb3b1c7878e3f22313576177841d1eae3b1c7d780b3816615a23facd5d1bde1fd46be42ef836a0ffa063c0df018e47141774c4f81ea313a890c3d5030d447e2a48551039937f63dc9314811b02346fe51199eae4ec47ba4edd8eb21e8a752cedd274e3a92889c5c1296144367d781a51d8d393e1988fce9ac73ce46b18f531f7a4ea40738e4ea2133e347ab8f75032a4842882c7330e6243c67e090a0a1cf11fcab350c9a0764f2c7fc50bfa19a47f46b49396a1771cf43a08eeea16b344c856c59f19c542ae1b48d6923f92ea65d482e917e540f61c6848f207a14b439d8fc0a14b3d340ca8f86a13b3e0c0ca8f40a1371b9cb5395ac9e2f419c6b4933d03ee3c5a84bcf3903563d4a803c763281d028e087851f0442061c77780a30d0612727e4c6650cb601fc129940101ad3df688c911d12653aae33f868705b53aa63c38ea91d560daa754ca472ca117de0aa8124841b083475442b78d7a125c9f585f7056d3ca65a086a1200d3c6e2d08ea38b3a2faa749cea3031e06947494ea39efa06647514f0981d603747844f039e523f24781819b1e353ca67e48f031e513cc67908f7d032a3cc2790c18f03423c8284ac9271dde1a0c34a8494a123420496891588a7b1dcc3e6914d0a7923d623f88f50929420e0878fe7062e061a83ad59f02c940f61c68491091e4284296873b29f540ce836902b9436449a753c77305950c6e18d83e706463a9a814d41b0ded403634f86a31575401e5a18ad116822bec4378ae69ffb43341b64ad588fe4f4456a84969fe7043c0c34fb99fe63ee27f4cf530332358a7f1c39308013dde7bb8fe91e653dde0d08fe28c03081c3004f4598ea0efc61c4e9581c203b47784e879e7206546b1418983124f02072c0e501ce3fd2707ca551d0e3d9a6e0cffd1e211f669158dc11d2a3c8a37dce0f0df516de0aa815b1e890e2e03f897c83131edc3748189071616dc28f87d90b62147c0b6810f026202541708f4f2fce559cab988bd2c061a1496b96bc8fb31ddc2c285890fb246b49ed47d9ac061f6248bc473092d1bc63788f768717245c0c486e9036a16c4949838b122e06242db846f0b2205cc7a85003a65608d22dbc6e9122e16c42db82e112fa4d2a7fecf53033a3ce27f9cdb12019389e22b8e2728fd3fa60d38f4a9fc706b47cf4fdf9eca3d569088f409ea33d541fd4917a40606243cf81bf186e245c7a84f55ae820ffa761cec3033a3d520c4c5b103113f5e7c7818f1f613f260d68f03032a3dea6cccd991a22063c7914fc18d7a0a8434d47ff8ffe04aa7dec14d02ae3d9a7d9c47f2b592b265648ffa9e8f5f9c79ec51f092d37466f6818f1ba1383e0748e0e9b330684688cd991efd064e6888fbd245106460c881931d710e2eb018f4683131ba41c592931f821ba41c58c3727c249d42db8ee11f663cf47a782e1247e3f241fd8a3108de0aac7ac8f8f1f6240dc8188155020e06249e74fc987163cf40dc83f51df230dc7a84f3d8f063cf27dbc6bd05713cf6374838b1f664a4c3ec83fd1f6e3cf27e0c51f2c064d2a7d9c7831f653ef668881891d2b067474a462b9d923d647d8862b1f1d3ee68068ffb207a40dc8188f7702a203b449f4fb387163ecc61f86e925263be417085b70fb225f47dc83ff054e0c327dcc1730b223ede23796029f673be479e81b907e24ae47a84f63829e056c7b34c4b9eee3d94378c6f11ee12b267ea86051fe121a6378902880172b24005438b989621a41c54f1780e224221c5c77707161e7c78b438b8eee162c2c496c901121d641c54c4b90d201fc2c487590eee480c3cf8c370fb2312c85f868d084a1c0c90348698eee162c2c487d903723d8c9018d6910d13d8e07f80f727a13c2e6b48368800f3fd47ef90071ee2001c7854f3f9f663cfc7eb8f6306623712003c0df000d3e267aa81951f113ed61c983509f270e247a84f5d81f200f27adc5211ddd3d4e7598ec90de23b0a7a8d32b1ccd3d3e039806f0b213ce679c8f408f831d7c3e0867f26953d260b983fe9e8f24dc3ec4f3d8b924f3279ccf590de23d5279ac767068e1e8a793d7871ff53c7e12c92be9e3303cc01e4f178b1616243ac96c9007a0ffa78acf4103123e0a788d0ab1f353b7e1c68ede9e0706840d3818f1e3d3c0616883689dff04c4a8380232142088277ec99f1da9001e0a880068c730b7c02c8638814b120c0524e8fa0ce3a3c8b34e91834e3a42747d347081536b622e92b4924f1a04348849486330c64862490993ce36b4550434fa4123524484431986320d3a0d1d209005d065e0d18927032e3a3c78d4ef9810e4f7a779c15b127d3a460d2818f1d213bbe1a983411da93bae12e8d709bbb2b9c5a083c115f52bbe5ae8b0307822bba6dccddd033636e2773c47f2ba93a0605a80b72acd0d0e72f836882271d8c2f1851f02261802155cd1f1a1616845a2429d853a0aac34d411382da044c1a183529c6319fcb48416582ca38c40d681af1d01394e3a689012fa505960d381649c633a640d58f28968b1ba45a24b499c62394a5a2cb4516913b86234844a9dbf4edc24b4ed582da4a322fdc6b70bf53b3e35e849a9d970c541aa4ec584ce527a10cc1f104313afe34f874b28be51ca75ec6c327d13ac66b5926901113abe1b68a471d57106449d4ea98ec64fd2753c325005d) (q (ReplayFast.packedGroup 6 0x31241658bf88c572494ac24621809a014c26343079ad627b2180c301060e022228ecb7306d913163d78771254e466a1d6c6db019a4c7a1c5c6af2cd90aae4498bf080ef1a9455d4007800e01dc2f185e50dd20fbc54e96bb10c20aaa1a1d4ef038901de91f807683270524b954139aab620244d240d3809a3c62052c6a10cf901de09c80070afa160405283f303263bac99f80d3017216cc2bf847f27a213142a780770391064e2d988e0827315f400380a507de0fcc09c8d6d009a14c41c5854b0a92151c0e0857f0b02282472f8eeb294a49d4310851d22620d0c72a81928717001c1f783f3027235b402686e90afe16045048e5f1dd635c4a5280d72e5649d41c5809b0aa21874434862b168a3c8491543439f563dc44238ec31c25067681d85c11f5d04e62be81390a92152c00383f3038a5d043fa800707e60294ba08e370a8e152c1f785311692067420e89d91d49067671b8fa913b23b0c6dd819d1b7904e600383f307de02941a185311f5e40ec7ba8f091ec604e440f88330b8207721a1c00702ce013c4fd855107e602940e597411afa1ee41d68f5b1dbd02962c0834280ef49d40e680a5021e42cc1e980768687001c239881b07de04041a1481ba47e001c0b3804f13aa15442a79305145a152c2a288690afe401c40d4e018e5e0daa434c5510a423bbc2bf927510d137061988fba9b5f3f6c16182c71dd136167f28f651b8a3d02219c45308650f761ee8f409ac708ac1b44d25880a114421a49d983aa20cc41a881f23923494aad89d91da1349674588ff1d192ea6242962495533ccc7ce8f5f1cc23e42523d4ef2ae6073a218c8ff086220924ecc833106a207c8e49509026d265e084948691c347b426347ff8ffe434a449cd1d18ea30e44708d129123000c20893db044121a61558e7490370aac82147f58a3e07c47ad47858d6a5842394ca4706d91bee36189d881cf114c07346f18e5e42ea377c7b12ca91bae3528e168273053c09c46bb8d462aa2265c385099508e611c937e8c3705349ff45f782aa381225dcd6b112100ee239803a895f1d2c9c842b78eda265a128c6cb0d75047e071825081cf039c40d405f8e9a017a059caff0c4e31f2051c86920450236a7d90f0800f001c04683f1068e148428f84ef29fa1ba472781c90b6615246279094811b001c1f886e9000e14340518007011a02cc2bf857d02e63ce478881a121923ce46f4854b056e3d92059c6e9071a15fc2868d85189e12bc07a84bb267e401c05294ef207a1ca47e040a5883a2d147648fb101663d62046c00707e2023400580a51c9e143400386e9014602547888f390342384441a88150bee040c0678186814b0234003850d0dd2028c6e08f111e7202cc7a9408d8dd2001c2be80a5011a4f6c2d98e4f039a57e404a81152241029628680a3a00e4eea046c007083a1bec8f6911f0146409c7ab8ec71ff23c3c0468fae81471434803838d0afe15f40b9854b1c022d1430d86210d1641841ad93b6811b055404640078dd20294286857d0afe001c28f852107fe03dc91f80a3012606dc0dd94ef214e0a8496f811f0dd6439c3c2854d1f921bba08fc09309124f6c25d84b5220a15aa051c0a5000e028c374811f0dd615242a881ce823f14842be848927b616cc08f81ce8ddf0aac7dc46eb800e147629085138a3e425208fc5510a9e13bc85d8261099e1a24723400787fe028c08f83ff0146001c246d09d1fbe071e0dc8ff8800f028c0e383ff014a44a428680f7247e401c2bf96630afa1604374856d0776001c7c49815214a3a1c37786eb09ae35a4332865b1a4a0b64038823704b212345d485130372153c8c745139e7e0b0cbb8951517e91236a278ea8800f1ba415b8d690cca196c11b860304b2001c74a848d03723f3c7ab900b19da3e32246d5610a8e36bc01a8de91f7a3b447b68f6f058e224a003c007037240ea15bcf39219237a42a586f0838f0e342bf857d0b02143405280a30dd214c407d848f27b614b449d9007092248fc25085b30e521d9c0e39091039e0f9c2a78145055a0a84a278f17216e0aac81b94e72061071ea7782a129d102960e38f3d014909863458695099d071e05286e90a1a148428f822103e2071c0268c4f0a26034c4f841c781461ba40e390852231071e052851f03e2028c1108521038e154477741c792be147c110852104c2071c2a48eee84c31bec6db8e3b1c5605443fa41f18d061a5424e40a581460ffc052811f837606dc88440a582921ba405183ff03c6047c9f580a5092e106428e857f247e386c2869007071a15f42c081cf219607c47f48d6283e30adc33280710635047e1c6857f0afa160428691190b66401c1ce8089210a12d40db80d329da5bbc39387310e6e24dc32d811f091a53a40fa81f104c142162d990849ac73ce46b18de91ee144c65a28e00a25316cc263854f039d4466239909781fe13fa727c1c50a96072a051c0a303660ffa71fcd6905b535f6bae83e69abb043c85983d3030d028e051811b22150bbe7ab8e4f2015028e91f82ef1aba160485985b308fe0f4c290851f014641842a684ce9abb15fc17785b30afa160428686e91aba06c4b7790070cb60aac7ac8ec9035638026aec2ef0292107437d85b316923ebc0ea8835102a4462177c57d0dd20bbc28f83ff03c613fc24b42ef9aba078c1778d5d0362) (ReplayFast.packedGroup 6 0xf9a842c189210932360f19093191a188485d9109279a3be452c81b3036e035484094130646291c6b28213219259a45d25109a176328c88d50bba126323431081e324062cfc9e68ef914b206dc06a90bb07760fcc8648d19167a31cc5f78ce50ed641ea85dc46f08d20fe46b2971720d259248848368991b42ec88d8c8d1a9248240c2913b279a3d3c2348908a277446c6468ca3836240e2646d11b036642ec8499203279a11a48918b3f231e2c346468ca318aa327c650876f2d960f1c3a496aea2631cdc3d151298e8648ca890cd170b3e339288dd0bb209a42ec8499203224615b42afcb3f203a3e3481384e316fa0e6c2af8c7718e65dc46385119a79a11a48c790c9193d42ee1f99093247e432484acce5167a167c68b5093a12a524c07f81b902e2424a7eecd4921e23f7284ac1bb02e2446485d9094a23305c485d86f90b7206248bc9084a21308d4685817509c6407a849c473212544163a78ce0a1f7062491d9084a1e3293453c859f12d1434e84d85b89a172cfc685948aa18733ac0bc8c76a177078c0dc90ba8147028c7f650bb8efa05c476e90a58f3611dc8554e0baeaa43ec705509da54635a476e5095a79a39ac23788f4a1271d648555085967a33942cf9043a47e345a797c5f702b23cba81fc23d048e3f5281ec3052db140ae3ac902b28f940c623594e31ad140b650d91589fd3095c1b44d75810a01f427f46519aea3dfa327c6510c9e022273ec08f012239f2178c09105e13f769fd83b5050624227e5d2bb2186532a773c31f26dd1c2e3be8ec085231a1c347870a8143080489180a1209a0284773876724120a440878f7b830a3d164f292e5005d0a463b3852713420a44294841f084a0e3c1c88a1b13ca08544fd80951f6d3b9e0508ee70a4e10640c28fdc96df40f45b7903e9e531d443804f0389de0722748d77909c50286bbc80a11fd23a42775c0951fe53a46271901c9d030e24abf4e059256234449691f90c6626343a197049bbb18cc4c640a1a24602825d5d6cb0f992dbe81e83cd079e2dba5bece0513b327641e783c716f927665d383c318e9138e6ee8f45074b37741e383cd180502867f480a109c60e945d58e552ef23e544ec8f0309de0714a778d379d2234da4eccb41163a2ae459e8ae70d521dccac143a589c616e43578df712ee106448a834f1caa37dc20f841109ce49ecb3094ef263610fc0e28b3f028604f44f6838b07ee18941c092911f2a0e9478189d907d22b42271c5b91dd6138a72ace551a39138e1fe83032dfa420423f977907f640b4790895f09c6107c7404eeb860a59846fb80b7083e3a6679083f69a6f3a640cc8f7a8c03189444a42058d6e18020bac381040a0022050c17520c602840c18d369d9f0e04b52800882eb05d47e58fe92ef20ff4ba295bf20ce3b3c773c55907f53b3e0b2852716822d0c58e8ab915f62b9c5958b390822140c3b987511dd538165a0957d157105d67e58e050b7206fc773841f07fa27ec1c8812f02e938167e58fe90b725bf4773847f2cc23b3c21284b722365d149cc80a1206205947948e04a04b0cec431c8630f7d3f7e3b78cce9f9702540df90250a4e4f4c7ef80b7083e3f2a81fcae707962ae281ecba716820f2461c50398efa55ea816cf2916793f2e7908eae9f2b3f2c7ca83cb23c53f2e61c8c03078a2dba7cacba7077a31d2710c2a507ed0e963b583a48bdb40b481f85ed1f9535e607d92d127790bce6fb82f307150b167108d790b8216f476d82c51f293fa67f48e86a06f27ac9975031821e34da812c10f012a34da7f4cfe91d8616e41fe84e909c65b441fd50218c4a199a69bc18724123f744f5890908320ec469b8e689fd33a1c2dc8ec30a4e107c2748f2107f53f7eacf83fc9fbb48246a4802e82eb0fdc0ba89fa9fb74d1c6c595909f9308743074fc18e6a14921d5c3e907553ef65828af1077a2b0a7dccb0116b20f1455f4f9989d2138c4ee4d9d834e36727cbc7272aed3a7e2de85bf1d3d38867108f991f2d3ec635086a315853eb66c78ab49af335e471085bf1fba0b147834f998b7a3e627d5d2ef15da2d641e08b009f4b0204b964fa396fe0f2c6024f898efa1ab27b7c23306d13cfe79f85bd0b7e3e8a760c767275d3a8676085c11d410df60af837c9ec70c147f14f53af762bca207c46d08ce103a03bc6a900ed3cfe81085c11f493c861c3838501113c661e78b6a9e2f0f141e58ade912b1dac44a87909e131d2c3c84eef8d865b142cc4eeb8bb61ecc188960720a935063d98d409dd32c745868b390ee61b3c768c6a528d113ce27c84f3011109d613a802e9d9340942df8fa69d8740e47d685bd1f55382606e8e089d531d3ca3448c188f62304b434ea591825baa743cfaf0b7e410273ac42f19f539862ed869f178d3956675859f1685393e33989189c7f1a14346870c94e71a4c3a08a7322b1386e03c89089c2f02d44844e138ed6424a702c41d167936f67c6818f1f5d36ee2d08d7d8b3a34026b8c305075a27225b9c6d516e535b69218c498b3e33825fcc6b52bd52dce4499768939309cc4e486db1c7d238635488e0874b1f4449488710fd22dcc5fc8939074a2dba5fccc39288a2e9a5b9d6d518e9276663a86eb18e1245e23b84730e15238613387ee912711dc239870e90d311bc48b48478292206e114836890130e141ff47f59902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c7459e8b410ed61b0c3a486a10f8e54543cd817716565dc43398b39121631fa3e3c03d0f8e12cc59e8b410d422d0c36180d32a2a2cfa3cdd08128262dba259c79b0966034c1708f4f007a257c6cc85191ac11e6e01e80d305c212cc3cd8a179e8e10723cdd4632ae512ce0698a17096639542dc82e11df200f456a8d992fce05b4537879b01aa3eca56ac0d3142e12cc2dc82e11e9e00f40e08e550f365bf421f957315aa5f9c20e4a17807a1f1e1dd8e90896700f47d7901d1b7a44340d08f5129fa3d5a13dcfa7201e063c0d081a51f0e3d3475d94fd1ea1034e87d923f0ada034c3e3827b0b1612cc50b85890b7225a44f68a28942f2d045a18b1d0ee625a459e96c3125624a445787e90b722cac281847f0a72285c2138b3924860eec7ee8b7c896709ec3e3856d096642045a18b1d16822cf4b6189290fd224ac457877315f655b45738b2b230204cca0f427ba47e09ec72a4d61a12229cc397873720d92eae3dc8efc84f7034c13d85b90b1628a4871966108fe5bb407c957094b31dcc3b88cc88e272eac8cd877319911bee9258f9a899f24a42cf87e914b1031e06384cf0e261dcc37d8c5d07d22f72267c0c71abe1a842cf910528d109ee3e3803d04f65b242674d5f8d864d52651ce85191b167c611427b81a616e491f85890b161f1c01e96c911ce09ec3cdc0a504ff318c2cf8c74814b031c3cd817919d202945f1427bad921d646bb86e70abe59bc06a82df0c861a5c349827b04fe27949d5479b818e293c3b9879a97a704cc9b748e7a47e2df44fd88e68d0b1a145f747c78f8e2f4c01e85890b1625a44f6920697a71f1c58e8b3d17a6060c0c28b2b0a062d0c361877312d205dc2b6858b0f9a19cc4958929123222bc89a85390b32109c23c8a17247e242459c8b412f0a48225e9c7c7163a034c0df8afb168648fc5a096c30d4224a43f4941d283e2b9a342cbf10d0a2f723e3d23f01a606fc01e87c720722f4a3e3c7c70967034c2dc86d9007a0c14259903c97a7507c7f383e720ea0ff23e3d23f224239540698177149e1b0c01e81bf0b1616242dc87c70ada32345e983bb0ee61f3449588af194629e46748c750a06060c0c292090a723566213890899470f3c2cf8a4d13f62e5a5e9c0d302ee00f40df858b0b1216e43e38bd2991b034c0bb803d037e162c2c485b90f8e2f4c1dd83fc97a7293c87887730d861f34494847f0fd2285c6b6903918e929669218ce0942f109450b47c79caa1f1c1cc8a5916fa0f1c53c89fa94b3293c3b990f114121e6e83e879b17e11f1e52787730732239c3e34a4f9972167c66648e787763f8c27147c7873241f43cd8bf12dfa507c1f383fc8f3741f436187cd12521fa4438859f11ce2d8cb7e8b968d0b2fcc5e9945716c5190e3cc83fe8a274d8c82d83a6873b1b2459d40d3807a57c41ce92030f2e11dc3cf825d01a60bf43218d5913d9034e901879f073a2a742c5803d24061e5c23b879b073a034c0e595f11eba28244fd8a2d0f3e0fec28987b9063a23f476f45138f3e1e5c3cd923f07ce5a7cba2979117aa144c1c1455f8b161624504451d813603cc0de8f0101ad12ce3cf83fe873b0e2401e83fe84c357c428e40c7967a332c8558d18808b332c68c905118e62fbc61a8775059500f60b8803d008a524c37c83f50e1e42140b880450df200f4a4983f50e1e0fc49e6846f08d2031c0da904d0b72359c3e39281070259241ce40c7808a00f41f880c704c10e762718d0b203d031e1fa80c720990986022803d07ea031c022856d292605c437c803d07e20fd4387923f0abd031e0b886f929261c3c1708f4f1df206cc52c9118808b0e2401ec0c7292611cc3ac80ff02e2446c01e80c7292611cc3ac909301fe05c41ce8fa1011100f6063949308e61d6491f909301fe05c427f826107e62a7472f8a4f0f721a146a49209036606c40c28045191a014c2598a6f145a27ec01e802f1af208dc12a8403083250fc6af8b6f1ffe3bdc80d8f691d6e40440a880db1b5932368788908949f293c00e801f1ac1293e516920284c3031c84982610d0a328ca4949b38b3e2932342d493073a133e539902a84c3031c23980ff29261d640b8911b018e11cc07f84ff08fe524c3ac909302e20e740448685039e133c3be8edd0c96098485f8e0a8d1b0b1c1648fd284c309841fc8759247e3b7484e811704b24e8484690ba8d0b031c239817101fe524c3ac913a899f1a24bb384ce8c432794a3e40c7818e424c0b8868d136606c431090390df118860f180c70d1a424c4d98183030a05c4387868507e60c249048a6f0c424f347a7846f154126ce0b8839d1366354437c49b382e21c3c342871107e60d3c89483b28d1b031c8498621279a224c1f98305203a45545be46858d0a1a343834621818e078c0b88621036606c485281710e1e37c41848a6f13663e22310c0c703c6424c0b8839d13de162438840c783c605c48428c8d0df211dc6b488dd02e24214646909322121884091847703c6293c11b84a11ad21be43cd80c6a15731cc67290f317dd031e1fc923f03c642ac9d081b707ce0a1c7fc8f0f1b5e031a89dc1b7215544268428c8d08ee05c437c81e30f36442488dc1b1215544268428c8d08ee05c437c81e31ad21e5c3cd9093073a048c04482590c963b840f1923f073a0fe404490ab211a4e840a190bb9c36) (ReplayFast.packedGroup 6 0x8cc70a86452dea10fc95d8445081a192448f88d10c19192692187bf0d522aea306d3bf0c4a5dec3c8852b06ea13bc7b744c98556011401e8389244235ac6a887a88557132430680c7078e0aaa306ca59078e323416580c6899f00f498d44c9808a00f47408b3f1aee13241f480c689932cfc3a483c72b860c4464680c7055719f46c786a50b3e2e5ca208ce0818f167c5f140a58c5a387202dc78f0476057c188842d00b5011672a91210556011459f8d77014a31d457f86a10c5a12cc1dd89d909c6510418a8ce718e20b942f88da8814b0aac0228b3f1aee02946668d130c5a2a3c65080c713b2138cb7e944119ce2fc468782e52f01031e3168a8f19425b1c49687dd11be58d4478821d084e031c5f886e701aa5644b37869905ca1324268866689671d2454242aba12a011459f82ab18ea1a849ca89d909c651044ce8ce718e207e417286332bae50d449942ab808a2cfc052878705560eec4ec84e32ef255e4b3d81b917e20fa481342ab999a35dc15583152d8e24ac45788d1018e2fc482295df269a109c38b81330a7d0aae53c8d77007a30e43a682cb17e24efc822843f0c4a11ac95d84452866143c1ba962726263dba052c045167e0f1c9ca40459caa00f40228a59014a31cc62e8c7515fe1b0cb61892d12521f743f489bf05e6300a052d121008a296401e86c30f9a24b43ee80a51a260aac179c76721c24e84312962e855701140528d13199a296436187cd125a237c3ee91f9007a138c61c82ab0622043468787572852067e3e6892910e224b43ee8a8f0c1a328410e959119d2098c0cf410d8c4e5d8c34f89230dea32845d382e501aa5bea052ca590d861f3449487e9125a1f7401e83c70b3e328c36194372742189410e860d19c5011601e804518e6317463a96c312521fa44df93511805011601e80451996345c3b983c7014a50dc9d0863f046634346af86a51d5102963b98a75186a285c3a89589087e3434b658ed0808b011401e93510149031e83d8ce8814b138c0528ccd14f230e43b982cb17e210fc2dc40a58d861a8433e80a5277e562431280c72f4251a4490877323f2306c663967b26762e3a052cbc317ba1d44b6d40458712029401e877d1ad601141dd89d909c64cdca208175286e5a7cabc810d10225e4498381b71c2e561a022c77d014a00f417994372d3e189410e80451a3a345c6898a590d861fac48240459caa0bcc0228d6b0efa55e40a1831513765a7c1168229007a50dc05284b30ca6282404481e328760ff2259c65f102211d45d484cf0e250bce02280a5007a0bcc68b8c350ea2346482886c914b2332c3be87590f4e18945478c9f2dfa51b45d242f39ad600f41798ccd151a344c68e8625151e3284b7e80d507ce422c4cc84b30ca61922259cd330cbe278423a84c685e71a841798ccf18ee30ec68a87510bba1dd46b342f38966189452c8d6b05e6194c32a8a850ea2306c6198a8f181e5bf406a83e721161926504808903c60ff2179c6c305e512ce01e8a8c808b1df401e9301014a00f402282ab096631dc5f98c3b04d61d4486188c0896701146af8a8d1ad61df431282f30ca61954356813d011212cc62e8c0315fe3a146938a8f1242134462a87dd2de6576a259ca590d4219f4ac08bc285e729643509469018f1d443a78c30814b0e246b582f3014a3dbc9df9045027a192432589e103c628f2052c03d071226bc3bc87590f4e192434280c71caa02942594685871235ac1dd84e32d3e4ce409788e703c635a2249c59f18c5031e06384b318ed031e24990c302f2031c67444938d0a124c83e8cea942f34646398bef1d4e30d24d7c7790eae5132460c6a10cfa5a843f742f387121de401e87590f4e19241798d6b1ede08cc09e8da485e71de401e83890eb21e9c32488c10c7e192c0bb8d6b05e6124c05f86df175a26bc04448c1871235ac1dd84e3267255e409781b111cd124e342849320fa12ce0638c748927167c68e42f3997233ac6748ce518c633845f18d5f0ee60fa435083c70e9e4b0a069c783147e40ca01ec03d10f2421401e4099a14235e424986af0132125201eca1701a60bcc3af8b43167e35dc259803d22725cc43e18afb15ce0eec1658c7f05fa2b42179ca1701a6230459f8b410e922d0c6bb84b3007a15b456a82f32cc22c34774968724ea4ab449542f381a62cfc50b8b431682230401e8ad50e9212cc1708f4f1ada35846c0830507ee3a640b982f308ee49d47744d6da10236026b0c0d3167e285c5a18b41118200f456a87491aee12cc57d8d8107be0ab4573906705963ba4b7e8ad095ab0eec3cd8e909183285c25980d3167e05dc56a8b1d168635dc59585032cc223045864ad582ee034c59f8a1716821d2458e8b431aee12cc1708f4f007a15b4ab986af165619cc48589190f1e189493a8b39248618a41dd8b3b0daa0c1456a4a179b5a285c259803d1ada065c6b0851f2cbd35b601e80d30966285c6b68d809b5b12cc01e80d3142e36b44af82a71b0136b625980d3007a31fa6c0c2e129de428404c8f4f1df207140e581671bc616e427997129aef1dac7ef4d6d89660c1450b80d3007a224c2c8816d1b3135862dc8e92942f034c1708d612ae600f450b4d679b02140c6754d6181a612cc01e830518ff224c7a4859095ab245c74c47c782da39aa259d23f01a62cfc2b684b31686)) (q (ReplayFast.packedGroup 6 0x513c35d8b96873b167c3074377855e0ce6022803d26050abe02284cf167e138c157912109c6011431d8339008a18ec271803d0e925e84646891f073a2344ae490450a1e4aec306876f149d0abe59f863b22420abc19ccccd18ea30e4674876f0a060c443a681790cce1f52157c0c7191a124c3a497a11232423c48f885f1242237c3ee86c70d421e0c3db8311150659f40bc8cb9149629343078c910ede179436e833906ea0de41bb82f31c3a1bcc35d80ed09a213545cb806910fe12a4670842520ce0abc3b1820521ba279a157c6bd055e1262254c76f124247e448f8d411f86141420942f38c4a18cc17943398e925e8448f88d110be0ce43c881f90c66419c670439d937e24843ee8a4f302a167c671891d2ec61894179d27519c1043636f95fe808b48fc022810d05e600f44b4876707a6504c9048d491ef50bce02282f309522df455c810d16822d0c58e8773007a1aa457d8b431b1e2b4498d8315167e192c1ce951485e701145a084a915721aa45be810d0ece2d0c58e8773007a2cf436195152d865e5c59f892d0e9e43843ee8b390c7e0bcc59d44a9808a043401e84a90d6225a41ef8305259e267499c9779041604b409781e309e602244f3841f092912a63b38b4116862c743b98b3d0d425b0c496892923f21fa4a208b3924860eec702899d167e07e4b8c90e0875f0fa4289410d808a2d045a18b1d0ee625a45738751075e04343cd908115721aa4bcb8b3d14ce1c0456843a58e6e1e92086c04516822b9c5a18b1d0ee62bec1d284a91572043444c82cb2d822b4244cc6a9008a2d0c58e87510ee62382254c04516862c745a08ae715f60c441d287510ee61ebc01e810d16560b2c2818ad12dfa2c34367847b09522cfca8a967b0cd2131459d44a9963a3a042548b3b26422262470ca2116190ebe0228b4115ce2d0c58e817716560ebc55c8e4f20c90ebe02283af030a00f44b49036875f05dc0228b4115ce1d4457d83a506220ebc4708ab8875f01145a18b1d16822b9c57d8311074a05dc3a88773075e2b44b7e8b0d1656140c23d86670b310ebe5a18ea7163904360228b41167a1a840228b43163a2d0457383a50ea21dccbcb8b3c808b01148978e55008a04341ed810d075e01123eacccd19d2582c65043af8ece00f41e99209282635240c283af14f23d12389c50f25c90ebe2cf8a4d1e890a6e49491350b3205dc893410d821a011489c8a4f008a043438987d5053609f436d855305fa444416d94ef0b724d1cb34429b8ee6011408687130faa1abc5b78a3f14f230e45f88ce914e61b441328503224a24b449491f9247244d41d78323138e343c2ed81fb0d4e41544b5829b08223284053965e938f10944e343af99d229e43dc803d02ee166423d8ca12b1e285c1d781b5014128fe354859f18463ca45f14a3d82664dc250bc4e70d5e488ca77965d0822109482a8d0e8fab1f545d349c78ec657aa4ddc0e1209d26beafd8372821b0434897804491e30c7451f902b11cf1df48eb48c18c664cea086ca4f021a44823eac59f172d0436086804525e60114389810d147e1f5418b83bb07024cc45fd83f90fd7078c18647d58d861dcc3f58bf1174e5e6c13287cd0d460ba40fc87d512591fae3b9876707a60e046b58a9b09662cfa086ca4f0e261fac8908045233205dc13e8773147e2dbc36187cd125a24a48fc87dd11be44d43f48ca3187233a45d385030d4616648cf847908f642d4650810d138e1ad468747eba2421c4c5b78d5f0ee61fac3e6892d125248e43f48ca318722e9c0d486b303f2419c68747eb818e2fc2389d4630089094621782508dcf10fc6a146c9831e1662342c1f920cd19e6188874d0ccf1ecc33c460f9972338cb788c9089d724acb6344c982f2582a242c62d151d011691f804485571df41c487a50f5235ac39786571aa234fa13fc30519cd098e6a88d56808b011413f419f8ee63b42022c263199a011401e82ab033e276498d967b090a2cfa0cfc03d008a098c66682ab033e133c59f83a7090b344c68e8ccd05fa121468784c901aa59bc10e860f084e139c84d44c99a3a333465092d3151d121617e8629151e3284b37821d2fbe5a121d3c78704665a7a0cfc03d008a098c66682ab1a3a4c6c59f83a71a2630e4188819f0c4a18a493a8d0e833f1b243b9819e874f30e43a68d1d199a1dcc53c803d087e411465095c92576281c20693790c190aae68e877314f22fc41f49363125a1f7415583bb13b2138c99c817526360e04182899d288204bc0968b3f2ef2082c68781e301120e8468982352f1618a41b48ca1036e1b6424284eb21b10e8636a87870c8a568c233956485572fc41f4877326c624a443883a702f233a2131ce55055601142648263078e2cfc6bb83150c960e841e38b3f1aee0c5432587490f7e2464823919b2169192e3a493290466577cb7a890d0fd21922131c045078e0aac2648b3f1aee192c13183a1a15a1aa41d08a4f0b3e49d45cb86252dfa2a3c6484655885e183a1d0c6a51891098e1e384c9167e35dc32a87490f7e246413183110742306c3398c2284c70aac02283c709922cfc6bb864b0e921efc48c90470cce0f1c59f87490f7e2464823927123360bf459f8749078e327406a90ed04c61fbc0bc8ce28ccf466c6644655967e1d241e395c306223232325c749007a1e1c99493bf208a) (q (ReplayFast.packedGroup 6 0x316457f84851909084601e8045033e02cc75e8211085a49c454789290c5a0daa216ccfb1a62132484396c684231dcc5118a1f19663264655862d2d8e140c0bc892d125624a43ee88df115e44d4bc7860b0422166410e842d0cda0e04696970f06d203b411d81331ef215cc8c0451d845a0b6c28e82e289330c4472940b38932316457f8a8f0c4a49d405944999d7a1dcc3e6892d12521f7489a8499077e0f0c25984c919f630b45d08a8f2ec65c52259c3bf07760794bbc8c1689331dcc3e68929226a24b43ee8499099233ec54797630c4a570467944998ee6326483d839d17ad067e022867709322d5c3a4859f18d2325467b83c70d9e2a3c0cf862524ea33ba24ccebd09662bfc33c849889671a843b983c70b3e12cca8a946919f21d3c54792d319e112ce3b984b3192d19e6547862d055d19de543803c873b1df40f28389265a481c6b582f905f60bd44fb930107cd065e217839c808b00f402281970ccf337c2cf8cc4832f065c6618c8f19b231840bc847b150e33743b596c7125a24ac49491f911a244d42cc85010e2e21dc5f092c52ef65c146684197832e192e2cf8cbe832f065c2e8c59f18b5065e2e886a1078e19f430786c30f0e4efc11986250b3e33043b587491c3a1efc172891f03ca5a7cb3d8eab11a2065cbbd885a8ba31a841e3867d0ba2183e2cf8bda8ba308cc9d085d0808b011401e460d8d3e244467945d18b0a1d643bc95c9208a5d64015840d25764d12289cc2d1aa62faa254c9290fd22d8a160c6250c6649d467a42af8b3e31aa0a1c50302f219e42644045950e01141578143196e322469c87872d3e08cc5ff826b1a121b143d9817908f6132446288c92cf22494695898528822ef20a1c1e50f5e1dcc2548a0b18b2320464286cf0f0e0c54abc969f2d8e319c0998143046208ac119892d125624a45e788df115e44d4636850308f6460429f86c90ada109c4f38a3922ce174463e81c30d3e18ccb3c8ed705825762254c77303ca12a42899271125a24a48729135099234043c3969f046608741c0832703ca2fac1f4826b1c26238c17296f907ed144e65787872d3e0e04361821d04662f5c1f49117125a439488088e305ca41fc5c544a9996649c4494836ba26a132468242af808a2a1c1578cb71912314469d97bb0e9a0c443b78d090a0605e425442af83ca1ebc3b982af141631646408c09190a1b3c3a687cd18da24b449589290a0611ec8fc88d1226a1b242cc819506d608c42798c7d20ce4b149a385058d7a24c2279c8d10e9a1a7c31996ab12f10dae4688c090e9a1e1c505840b06d60dd41c283870f2228e4319916718f90dae1b58369061e13bc6c189028953199c26442af895232bc36782ae89531b0c157c77303ca1f34495892911a244d410884c9185a34146a98beb032e5dec25442118ee61ebc60b8c9919661d34188850302f219da022ca87008a084423c8211055e133e2cf8d02855f0f1c30186a10b3e29a46838787062a55e4b4f876f0e92319c0a182312c9608ac3df8921123e237c51c89e722ce33d431985f10d760f7c5d142118ee60abc24c92710b3e31ac18a838118d21d9c35086c32a2a0eec1e78e0506a22dec1088c648933167c62942af8ee60f1c1578b570e92167c64a86cf28d21aa43528b9d288233ba157c3c70d4219f42cf82af24e224a43f483a716c50abe1d38bd0808b2a1c02282af08f3167c63742af950e011454381e5055e1d8c254859f078e30bc6818bed0ea20c44350826b0fde05dc6cc895f06ef13bc6a642af832e0f1c2cf8c2f1a0633d46838bed134e18cc375826b2b5e349c20889cf1746134423c9772808b01142cf82af18d24e54635404583ca167c1e38773008a1d8c24c837709535724b3d841a89330f1c6a9867d0d4230a21bbcbe7272a2fa2022c59f008a065eae493bf2cf657947b78027017e3e941f384ef2142065a022c3c70ee601146a9867d0d4a3092022c77317ce2f045f286c300890abe1e683c7180101161e387511da100f6022863b008a21e491f80c7055e2c7401e837689275bc445584be873b1dd49d088b1283d0dde59e8b3b161a4c6c5a086a10d8a2cfc3a496f10c5a239488187dd0fd223e448987bf0dea5694b0c40c7808a1f0406342af986e0112063c0450f06031a069c1772825031e063920b0089031e8908377055e031c0698d13167e0114666863b19425bc44729135259a1f52069c0c706ee2cfc02282af0d421d2431d839d0f7e167c1dd83cf22662e5a063c377167e011415792c9018e034a19cc6b5138d034e674965b194211ec36287b10bca1dfc8b482f318720c748af946319fe2dbc5d38bf105d209940358d0f0ec642a4069833913c90bce9658a1b133d031e350874928c633fcb3f8b6f018e1efc490859f11be2e5c17986ba86ef0abc0228373a61e40e40df934886734b2411881bf06e50abe157804506ee31d419c8b3f19d205e468b8a79199a1edc31d878319421f54362847b118a23243ee89252de226146898ba71b2e4b244d4969f038606fc118944f13c90dde157804506ee124c89086a1167e1d2431d878324ee26a4b4f81c3046623a44ec87bf073b24843ee839c89270ddc157804509320f1c2494499967e1d2489086a1018e1efc49087dd0f060c548eb863b0f6e26a4b4f839d1b2e4b2411881bf038627942cf88df05e6) (ReplayFast.packedGroup 6 0x2da4b94427194ca09c224dc4f50d5e126a28ec6cb085e226c3ee84ad21be43f2160c03d09660b04216c1e526610d161ea908107f615647bb42c1896600f41608a6904e3518c1838a8704e10b06259803d05820d121cac7790b0a31e41ca97588583175ca3182c117b65ba42eb946305822f6c517827106d7466481c81bf0a390b0693889290fd20b04b748bc120ca2d9a160d27112521fa41b59243058219e46129275122218942164679a0ca3a145ce4307860e13d40f28d550b0e3c944f69729101238fc8b38b728baf1b3ca31836b0bae2e343548679060e5454660467998322e34832892111be09c465f95af0d7632ec31295c08baf518c0f2915f0bae13d418385d90ba24c64b9488090e1e580c36a84708baf0dac54382c0868b00f42599463181a322c5c3834517a2419448c90472dd25b0c64a451d871235ec2eb43458966518c3688b870d52322c3b98c0d0ea219e4a3441f78db60c5c9ab95dd0fe209f453b916d1486279c0fb83450a391c863ac858520ce109454c429ba4e211ec14d46218eb21882388c765045a0a8c84482d88ddb31441e48bbc8c97305c1e48b8a8c1f06a435981f920ce34aa305c685035109c6138836b17420f24616436b879e0f345b64271858230646618c8b198a2e3465f8e8504e21a843628921197a237c1b587210c1d0dae742892111be1aecad7862524ea32ea160c64b0dda342464d8d07185e2e8c1b586a10d8a3a14305892111be0b0435d872117d91bb636186ed24e224b449492390fba237c3f487011742341461686a32de2182c3888beb0e4309f48cf471183521acc0fc906719e51c0636186a1137e545461546ed8d86326464b9689170d19e664c83cf170d19de61083c91725199e37082de8c972d5c5ce8d011a0632543b787490c5f1aa4510460b99f233f46138c9319f5174620e8fe712bd0a6635182e904ca0a6229fd067258a081c49844d58c663afa262c5dd0989132682295c9081a365a259d23f008b00f49528044890b347c6914479877e0f0c5ba443f8e921e3a0a1c787028510863b68420885713942ea44218d8218b4b1a860b043a109c44f426f843a4e820a1ce15087d01160228879008a00f41378142873b411451e934c84ff09cc17b96f52bea087487e8cfa84f71a94a8a426fadee0bf4b6e86db04de0e041c380731ae20f9a0a1c03d008a09ec0a18c8918da079413f838107fe13d450585d906ef3c942c389ec84ff07946308bcf18b2084413f8aff085e0ddc462889b0fba129a1bbcc6118b2079457f86af085e11ec28185990d9205dc0ca8199073a245479683771d3909fe50586d509ea00c4b9495e313da0f9c89f421188f6140cb998929226a16643648177032a066479583771d35050e13d803d008a08445ff8cdf196e34240f2814307760efcbbc8c50828705e426488c9124a0c1c69d876f03ca23143ee8aab028659f46288721070209fc4e583ff177a1a9c69584f508424e2c4f68d35027a5ebc87e4211808a00f42158179060e08446478be119ba11ec1f488770ed63a92108d6e70ee608445eb84b320f510ae01e8cc319322fac3b98513085611e41dd81e52ef111e668287732d0624a4438892b115e0fa4135971b0e461dcc1c0924905ca384c10e83692d3e04cc3c38e750a7d10ae64c842b07760f0c5d081e51ec510ae3b99683125221c449588af125a1f743b383e92e361c8c7198c150c4a247467d427b807a0114242827b08f2167c21544a7a1fa128e164931688572f2462d8c6b0ee6128c0f2842a89471d243e689290fd224ac46889f52a2a490c3548c6509262dea13dc59f04f6341c3a48a69193633140f28d5509ea3c942c389ed0e225ca471f86250daa580c8b38cfd082233d448e86a511b217ba13dc59f04f5124e83392c5040e141213dc4930d9e0f1c13d8be92a2a1aa43528b6717ca13d41828e3f22cd09ee1f483c703ca09ea249c3c7192e322c5e8876f07d2354c6c78c0d170e0f7c8074485807a0114183c1e505560e24903858f0b1a0c1a216ca8f184d10ae1dd83cf079a0ff4bbc830516d50e760f296de84df07944048381070e0f9c51995e2843f1dac9b1419f811227b4323405ba17a112a022c03d2e9e016c0228666816717743d686a10e9218b43b697a11c3a248448f87dd11be2344b1a860b0de658643c7823b08561364251815f0fe623ac426826b04de087a022c05b008a00f40598c8f19b2318466b924d198605e423d819f19ba18b4503892d125624a48fc88d1226a11f42cc85010e2e4b14b0c878f19a2057ca388fc2833f31848cd8cc308f605e4496892923f244d42cc85010e2e1d642c2852508221094a128cd08167016c022803d033e1744059864b078e09c62cf8cc10e925b8a0cfc5d1078e067c65f8cd50ee241ec1ce8bde833f0f1c350867d073a183a059c59f1979016e02280b300b634d465b8aa7191234e468480c1885e1b2c3ba85dd0a0611ec26488c51186226c3ee88af095a129c4b6891d0a7214fc37684d50c5e56cc4e586ef101609c4060405b8166011401e84cf08f20f1c543805b033e0dae350859f0926341a0cfc59f19f9016e3508ebd0f5a32b45158a27196a1dd43a4862d1c3a1efc490891f0fba237c46885332c6a182c379805b2c3102ce0cf80b3195e1b3c6408d0104235b1426440b3833e011401e80b30422)))) (q (q (ReplayFast.packedGroup 6 0x1b1426b832b19e6518c67f8ba117d61a8c17486f711f209de468827687930b14255434583124c6a117c22f04ff0dac1628513006109de96991ba845f0b14018822f06d60f22131c64b006108be162803104ee1dcc1b58263068a1304938892d125624bc3ee88d10fda1674682874d0ade46ec3c9862506ea08bc35784f305fa5d7c26885c503a20fdc13f83e689e71dcc3078030845f49c4495859d1a0a1d3446891bb0c4a15bc3b984f32ee249d41178c7d277e354c5fa44f38c4a4bbc3fa93bf045d1306c038030868b0b1401882770ee60dac13185bb095649c4496892b23f223442ce83451a0a1d342b791bb0f2618941ba85b924ea518c6798ba10c52415467d84110f0e494c9008e652aca378c2f64345a4e2167449588d1125a237c36787731a0a1d342b791bb0f2618941ba8d0109ae41ac0e883ff068a0b9437b9275201912aec04803088f31e1c312956484c7098c1b582c500620f262ce8cc2872b0fa4315971a86d70b142d0803084c709dc1e482c500621dcc2d0836b08f2354c3578ea305fa47fc8b984f904c6013402882d884c7195c131436bb0120dac23c8911095635f437087790d9e1e2cb6184d7125a226c46f859d14be298c3068cf32e421bdc2f9862505ca0e545d044ab8ee6354c78d44798b3a31b21cad2c1263e109c05d84aa84ef0b1413b803086d70dac6dd84d7151e19ec312862708f6182a1b5c59d19f508be312822e858b18ec91f82c4860f1ebc368826520950b16101864b247e080c29f830706d60e5427982030ee60b142d0859d174211e42a98dba88f3139c23c80d505fa3ecc0a1966f084e3f2467d42c5860e0dac1ca84f3040616ec3dc85a10b3a29945d08a730aa636ec36c8a5b12ee579cb3084e70d5e563c78d84c1122a4b44a7d953126325c9430a82e10589154e2b786c32d865dc4351892d19e6237c2a944f3840613262d0859d1a09129e1e38f18885b06fc9a3836886d75afc83c836b060e080ca3196fd085a129c2ce84f2885b36ec3b996c312521fa4264859d180210b41e3870089935b0c49487e90991129e5ab8c1d0ed6317c6a98bde86d741e41b5430784060c1c32686530d5e139c87186d9247e0f9c51496ed1326129c18589ed240a35444ee853f077e48d40b692608ca71ee435790e30db211fc5398a290d360c2c14190a12cc11936b5f83068c971674bec4307840616ec183923f14a113ce60c8cc317b61a84437946318b50c1e1ca84f3060d0f2681c838911e213bc0d881bf1ea23a22183d23f040636ec101923f0a7e080cb6189290fd20f244df859d01aa48fc3c58ba114be298c1838c6d0be633cc4cc8fdb20cd0f2691f83c91b75183e2ce8478879348fc29f96c312521fa449688df247248fc4df859d17420f245d08beb0d761acc312860ba4ea33ca2a9d27528ea49ea279c395247e080c6dd8203247e13cc29fc5a10a27167461644f384065b0c49487e92dfa48fca3184c98ee626fc2ce842c894f1aac326447997d6354c63643cd877e11e460443bf87920efc1e68b82885b144c636439d8ada43821cad23f06d709dc1014307a2221a74028855f26350b066e08fe480f3020c6b583691ffa093403c8eae85371d5c3298df308de1e9a13bc5a10b3a3422138c5031ddd08460128338840707dc89784b283ef00f49528030835300b422441978b3e3302018c03d2e9e12cc01e82710cf200c41018aab042207dc69c8cb70d8a337c28187b9099206a469a81971a75084613b82111a7109de66f8cb706d634ec0d4c76f08f6140c8cc81770b32231446187dd115e5bc40d48d34840700c425992f3040508be93a8484840712cc018803d040608463f881e50e46154cb7b94ef25221072101c67904e212cc018803d040630846478cd908f629140f2872305f22e4c66e876b0e9a5b1c496892b125247e446891351182334496285010e865d8481642038cf209c42598031007a1c8c3b981e5072a079460b8a25195e2e2c17c86c30d4632cc3a696c7125a24ac8fc88df11a2230465292c50672419c93a87430e6a40b411782031cf2198c27891e683530c741ce4031896600f4216867904e212cc01e803115560c1c69c8cb717fe1b4c66f847b0a0631443d894630dda2ef4307826505d2213c03588bf1a56166419c8177064500c633c8271096600f40188a45060e323c23d8be118425b9c3d88cd90a7e19dc5c986a304ca0ba40358cd10672419c19181f902ee06a442788bf2f4a44f2018c67904e212cc01e827700622734183403183ca0b0410881e508f60a6c281831d006223142cc81772d920c1a018c47b0f62226c3ee84a700625ddc183801f00de20f45448131200d0b065128306806326ac0188bb085370794160427784e219e4259803d04ee0a6c13b81e5072b11ec2819271125244d42cc86c902ee34444af84ef06850a6e60b8bd71716192c5438caf0ee6140c3d88cb32d8624b449591f9247213cc30542778a0609dc14d83948a7f07941a243958ee6140c3d88c17144a32bc35e839519665b0c3a6892d125647e446884f30a7e3292305c60b19490dae18e88e706d51c8e0f294b28cf3167c13845d78d524652253c42f094d0e560f283d526590b061ea969684e312cc01e82c1085a09c217cd6e90b0a1d641ca85d909ee13c44ee83ff0f52563417c92850cbd00c63c380310daa) (q (ReplayFast.packedGroup 6 0x3e499596771bf500c6022800b0cee0d04328895f29de07140d2855d018e16e40188ec2834b002c3b3851f0cba432c3e388f50b71011633b800b07a60d041a383e1037e37641ff8f510016069424b851f1d865d7402241a5821e1a740df800b0ece197408084b7215e5af435a95bd10ea031c33d81a50c951a7635781872d7a1bfcaf941a5834a2a4233bc41d0cee366234bc7872c6e0d5233bc00b07023d42330c30b0d1e1a1c4f6864f0e0e11b4b45455d8aba391a32ed0cb2fcd07d634b824f059a07d46cb823483ff07fc858465187be002a305c9e50a5117466e9818f1bdd12de08084b712f9145681f8dce8a271cdc37844f9935e0db2279c0ff215d13061b49253046912ae6ce966687d721ec1f5449f8ca23e2a1c3c93f1c790dce80c85bd202d0d3e25b90968687009410943038e1e1b5433042b3810a2a92130c6bd09d2584210dd0bd088d06b63c0865d13b503be6c59115043501e673380831ff900c625b8d78801703bc0f1800a805f0d3c0c2802e801701e40b7800b006205243c48385028b1434a768a6f0ac9046e3b594110f2503be018807900160514077817304b605243c480cf03920734bca80f314de5d242b540ef806205240a285d1035a013403c814502e6002c01894ef01de024c13088c702364cbcba28a0d0f12375a130c00b039106b600581cc828b00c400581ad028a026c0b241ad835a1f640058f02835b002c01881ad012a05960a48789019e05920d6c00b22ae00c20a2c031001605120b2d7450a99051606781450931002e01880cf0015056611f87e480170564005819082b301e40058159036a06b42ac8164835b567c1fe8191a47e0f9a0acc031019e01e40d6815904c20fc40c8803100f2078c948801f0afa3c820d6c303056601e41f88159032306b40c84303856600c403c81e307ea06ec0ac92910a1a00ac014801f00463c843ed84ab113a10ec233849f2bf50ace01880cf04c348fc005815907ce19da0acc07904c20fc40ac809e84c300c40a4800b0685056600594ef00f213bc94880232a620712005c079056615640da841d20f200c403c82b3019e58a400f8387070a1e242ac800b05ea27ec83b843b0d39002e15981b507fa0ac404a8031019e02fcb14801f113a07040df80790ab216cc2d59629003e002c2be80b71e41002eb148515017e14c40ac87db10961d8400582611d86144c35695391e210ace0188079060605bc1fa83f103c6027c1c292910a1a433401480232a2645442be84ab0fb627e421d8e972182428c15943039b3200c403c8387219a4544948802b0a1a05240e283850b660c0c3b087db0afa38bc4af4303806201e41c39291004614340a481c5070a0e242d985ab0606257c7eb8e2f294a49d42be95e50fb6342c2798ec286070c14358870f23fe565a154c24304963f42130c70f0e1a11ac36a8446835f1e2439441ab835606b60d781ad1d15027e04f819b035a3c8a0d5ceb903563d2a04fcf85032a3d2a03cc09f00f200c413081e103c605243c4836909f215f472f426184c2027e91f803100f2033c1b983e706060aa41f9814906d2093c88587430e5e0c846b585b3013e182c364409f829237649b687890b6604c47ad8085013e13040e2437380f200c40a48369049e442c3978d6b0b660fec0f081e306e62d4236ecd750261194e1988f6080f348fc03c45139b76448203cc031019e0ffc01883f90a26078c0f083e702921e2427c878929da01e453745138a26194a364c08906e715f41b9465387fe0fe41f381b9036a00c42d9865303c607840f29663221635ac1b489a3063e1cbc1b98bf70afa2d441268e1a8caf195c7fa465380620ffc0f086528d672e7c1748be883433d040d08f9a8d5b3ce447f8c4a8d3b14342be8561a7a6158234dcdaf1fda3f541648ef08cf74a2c26446798afe491a33bc3bf1a6d195e7f88ef11fde37547c14653aaba04c2326c68724250b066c282c11e81068e0d1818684c300c406787890292072405f82608c731854bc8462b848a398a30bc50d0a59183e2a48ed48c1b101422892ed0869182e2c08d728bfb193c93a45f78f1a54a22f6d0db0fb5158e16c96f529dd154e3c486ac82b317dc0ac454d8ac6014c50a45438a9a150a25ac0f5096914fe0a481cc828b57c40a48789028905660ac8f2f02a63c4a253d2db06190f3681886150ea90516bca8144877f0f341df84a68a571e2427c449f893e18e225ac4b504fd144e0678030828b5d1450a8145030d13e60a4937b221513ce07a90ae898306fc2d98789019e0da49b687db2c4202fc30b844689570e141c384650fb5027e04e8369013e1f6a1b9c50d0f121f6c7fe83730a5512660a481c48793373479b832d1e8507ce4b981f317f10dce86d8d6308c90dae2fe80ed14090cae2e18d88858b4824ba2427f88ce13fa0c8c1911f09098e0b4928c832306447a5422f904a274a018d23f04fe0b14131822f058a0f241b5803084ef1dbc48e92af0f2900c6018859d09560dcc01882772f1a00c46828cfb0e9a15bc95842778f6e1b743bf920b1a0234140c4832b19e615bc3a6876f09ae31b492a85e50ec609dc2e2818f0d6a49d421296210c4a14946e48501093109de1958cf304ee2352255c031247616741a28d0086e700c41b9859d1a0a1d342b784ab19f64ac4bc644ab8e9a1dfc964920b1a02) (ReplayFast.packedGroup 6 0x1d5627691f48e8b13f427d8f2083b70bd40ed409b8136565a077c77504a1000e00180ee8a87000c2a1460f8006183a131c00304c5188600186208e83000c47e473f80062eaa04cc00301310bce00182f28e17000c385429d80060a7239cc0031d811cce0018f5a811b000c046472b800637f2394c0031da91c8e0018d948e43000c6e3470d80062a6a384c00310e912ee00184ba86bb000c1ae435380060d4a383c0032a311c0e00189f08e03000caca46ff8006572a28dc0030a351bc600194fa859f000c16746ed8006541a08ec00302391ab600195488aaf000c2ab469d8006391a08bc003022d1a5e001906c8d23000c9fb468180064c721a6c003069919ee00193bc8cb7000c86e45e98006432a2f3c0030e891796350970e871f0e3c1c88a328a9b18948bc4147828e153221ac4050869178e343868f0e0d137e1e383cf170113762dd85ab03ed13261e989a0889b3c5c55883c1155d0eb657b83c115c500be904802e874b32141e18bb88347504c1e9818503450e563b5976c871b1b0c3678b12870f1cbc1d241af9ad606ba1b7c6bd0e410d563688394869f46d484e405b889a016a17bd6611f950086013802084c3053c62242218b960d3a10dc0b704c107ce39781f28317062c9d3421985ee0eb20bac3df02e9080602b8e2683fb49ec747400188b200020e9ca1d1b21069606e8dca825308646ad402180422a8a031c0e11075015635a8a6a8087090c67640038086080403180030e8204a402a949280872184021869d0252178c2f28e7303fa4bf202ac4dd2215010e34e8201000605c409487410bc6179423b86f92a06442a001c129000610442f185e50bd21a74021807100a2014c26f805521ea37ac5388a7f1bc208549a088fb1529015602181290bc617940d2805512de2604314897480ab010c028812909be000c208869d034a17942f1835504420dbc02780550cf6014c0d381d300620e1a0d2c043009e015409484df00a6014400184111b6639640a7822106de24fa021cded00061044493822101f60804239869d02521a4434085e50bce196c1c6816d2fce22f404482370d5a4bf46fb821b0086152c277838f0d2d010e2f286810d22179c00184110252196c34e8221071a22f4100892708e605b407d8089046e1ab497e8df7043611740218039034a132449f950f1b55069609492fd07b20692356c6ad28f1196e02180030822249c11080fb040211cc34e8129071a05b4bf38089046e196c73694430a96396473d8db28cb7010c0018411124e080409486910bc61a042f285e70cb629246fb8e390436056c49f8e5a8d5b04a401888a48d3b080403185c71cdd1a5e02180031cae3bcc71a437d864e0df233dc12909be014c02787330e7e178c2f28a1d1e9e277c5208a37147618a473643d9820211cc51842a795fe2af41e28b52825319ec8df867b00de007c09483d907e20e4c4f4894d02620a9a33dc063025208040b886970cf61ccc395803b07f11a5e094806301fe1a5c23989dc8d2f04a40b7806301fe21f492c4689848e2f6233dc1290e561a240b8806308e603fc33d90bf07191a26bf481288cf70fc4094c389237e19ec2c581290e661cac1c487a30cf611dc34e42a79c92366c19a8e06825334840948a8b0cf504a633d800308221ccc34887390d021a241c6816d124e08843818129054e3cd477f46938eea605a344c67b00c611cc34b87330d121a0439586930e121e8c448838d29fe007c7cc46938cf615fc3cf838d0bca179cbaa89950d26396c6f680030072010ca82815b1c711a4e3569707048237d21ecc3d900160e4c399872b0d261e8c8df8d508d271a4c33d87330e82178c2f2872b0dda1e8a349c00308221a44340849d07b219ec0b887330e821cac07b83f10f4611dc6b4897087b30f6425583d90de21d040058693127a3ed2349c38d07b2018c37888bd00e20254bfc80fb0d121a4c85192572952321a378c8a51b710f6600184110d221a0424e867b071a37447f3951107b23baa376c35104b22eda364c25906a11ab6b838e188d3b27b454e46978b0a19ee399872b239519de2dd85ab09651976018977900151746bae800a8abb224c2c84009a19e00241b487872cd5155676783810d561d9c76780092af20da43c38bba890b0e040044355967e29b43148a70806312140dc80310e66002c2e880310bc617942aa865b090a1d0400583270aba0fc41aa8e4d055a431ca518db51c7237146cd455d8e661cfc3a087390ece1574001841107be0fc46ff455d80e206d42ae45558062002c24285550e6617461a390ce8aab0fcc2aa455d837627fa2aac6890e821a041f883552f9e1c220d2c6890d02069438444df80e601c49cd44c98992376c0a88d9e8993053c0ad8da6890b132400583e10062178c2f296bb03fb07f42d08484899300c44e286890d021c241ff81a589be1c32018c00b064e00c40d283f307e206d46e98e2b1c762a040dc8db6896f0c54867869706d10696018800b07e206943c48ec10aaa433a0d2c031034a002c0dc89a8834b00c40dd803100160f841f985d107e212dc1a080c70372002c193864b099206942b7855c8ba300c40dc83f10016194418a957906d20d5439a943d218d15767c58f7320122a047fb44b7836a00c2022c783219d00c602285d1001619dc1a383ff008a1944018887912be))) (q (ReplayFast.packedGroup 6 0x2ae00081491ec900d67cd85bb034e00047b2856d0ba60d0c0eb883710ce00d47a085d902c206fc0e18f831fda3bc40de885d1d660b2407d8fd506be3f94ad08ffb00c711d46b440358ada00047b285bb024200d47cd85d303420d0c86b81070acd00d67fc800103723d92000c4bd0b76018c28d85d71fee173c01a8f4100023fd422f8a011f0500067fa845f02a63e0c29885351fe2049475980e50332023c05587fd100a201c45385ed09b613847f784a11822000420195c71ff504967c180f703763bc474a85351fe214dc298845f02a605a402389bb09424aec7f7812513c23fec3158fbb029a092c11f8fe51faa06561a48e64829b011c0a9862b0072117cad98069235e228443f878d09c2255420b4125810e08dc22284031bbd00d628d8f83032a053408480631fea16ec09288191006175c7fb85cf08be22dc29a8ff1183e3acc07b81bb1d2a00d42d145eda98e4aec7788e9509424e222ebc5c91ff115e608e96288a8b0c9c005451b836a3fe225ecf9b0af215142e384bd1fee3fbc2d5851a897b15e47cd81a70b76171c7fb845b097a3bc406e801929ae3e0a25ec5790b8e3fdc7cd85bb1c56070425c8f83037a280475985310a6a52947f895b708ce1b8425e868129dd15e62e983710ba9155e28f93b11e8115167cd83b11f36069c7fa80eb0b76535a28dc5bf00323e0c28a8ff108aa14d450043b180323e0a0dec15d0b7e069c07181d7106a06f47f788151066207cad5808f1e820ec47b2810923ca53942988ff10a2b12c495d43b182ba075c41988071c563fb40e18ef129f23f541b383650a3506f622d94f480333fe40df8f650a2a006470f8ff9037a06fc2dd969902e638ac3b383150bd2507cbf243718b8e3fe200cc1bd06e25a640d385451ff206fc2e381c11eca3fd4778814f222620d48e488152ab600647598f410a3e3baca7e8da11cd20ec22a2ce2b15ce00f43b385310aae3d043ef8f650a8a154418a85e68aaf05cc715810f10b23684a0a851f278e56e47938b38837b3fe40de8f651fee16fc0ae83712d32069c0e881c11de203740eb8835102a00647a094fd07f906f67fb85bf06e2069c0e88e2b0af214c42eb8767062a155c7f884551fee16fc0d381bd1de2037445c45d78bae2b9a093c1271ec90dc6b4c81a70bda3d94b4c832706e117b61af81bd1fda3f5477882d905920e8a2ebc1bf0ba515e60df85d300791456b4c83718ab23d04a5d8f411bca069e0e881a1034e063c7f58f8329fa0ffa1a1c0dd02c7070c7784127837e3fe201ac0351fea018e2e58ff8806b020c2dd81631eca05c47fb816902de052c07b8ef1006a018c7f840359fee3d0422f8e95006a3f947b2805706e23eec28a861b024e0c9c7f590a7055a0d0a28ac45f1fca206440e888f230e22a42708515049615e43748ffb0f160f321b8c10506e20cc4acc45a3829a041452a8125046e206440e89e108ca22244548ffb1fde105c31b91dc8acb043c04a97f32ae9142e12f89e0828305043c485810ac90a76357847f0db228a4378829d263105fe1cd817e889b0b1c0d243bf877e1132256d1b5254627b2251c7ad0bad0a5e35487d910aa0a5a203c5b500790ef61de82ca84c71dd4251410b8b5616d4131810b0f6a1c243f942638ba216ac2d9975d161a16ac5738b2b140e1b3c3b5810b04c60e8c6a582ca84c716ac4b4810b0b661d7c28687b50f12179c4e08149080e06ec3f8826313322d446c6857d0bd9101e190840720f22ae2203c969062211ec4948871125a226c13383bd075205dc0e280bb01a23564256410b8b5616ccbae800b161a1fd42d5975d00161f9450389290fd2042c2038b412f422cf2203c39909c5042e2d5975d0fea1dac1cc800b0fca20f450389290fd221c44958531108a212c87c80bb080e138c0858ae6880f002c5a0410b8622281c49487e910e224b444d892b0d9e1dac3d9941d0cde19a433683a9120612b408584070b2a142c46585a290971ecc5f88bc317c6507418883c10cde19a4b8583a8908b0e6428684e3140e24a43f4892b11a21dac1658c3924864b14618483d8d9e002c1cc8f950ed62d04a368ab88feb5d743fa483b8d96177423d87b30d52099c762859528911fd62d585b50fe7002c5a147e58b561d243a687e52eba30e23f2c74d0b561f940058ae68fe31b84119861d27063dbc12f846b11e605bc4f080f105b11fbe36080a48f4f1e9c0fb466ba3364142243ca33090d128e21785dd0f66140c23d89012a1a512444b84a30cd51fb60f494188fcb1ed438443a3959e07a4568923f26d107a60f49747159907a60f4974f15b907a656787ed0ee60794a2e81e925fe140c5438ad9254a2b2c23d8a07125244d43f4859907461f94b6f8ad68fdb1dcc0f2945d03d24bfc4a285af159e2b2c281847b150e2b64503892b1252234489a87e90b320e8c3f28ad71aaa3c9427a856d0b0e27b495547e583d24bfcbd0956d1cc20eec1e28ac715a64a24556400d82a253841648865103e211400689d28fc70e0400444df8702002a1d2c4df07491f6635487be8fab11ec13847c7872a2ca43b78b5e8f4f002c9b084b28f4b2f2c5e7859f03d11e6e3618a608ecb5d1c25941e788fe126c23f86af0db2438c91390e901f255c42c381e71aa909d613c8274889b11347de47619c5a0d422f0c5e10fc51d16b7b874522e5) (q (ReplayFast.packedGroup 6 0x7ac0f78fbb006e08c4baa8ff101261644a0f877d01571bb40058f5481270244239846f1fea3fbca8b84052505012e7f88ff51fde101421940359ff206d47c181c71eca04240a982bd002214c40e38f650a6a3fc401a8ffb1ff206d47c181bb000a0004406808d0096119c7fa8e9526be3eec0f780928097012c049c9d70b71023677884a109624e2474a8ff4809700b41188448806b11ac31c8615035100460028ff9036a3e0c0e38f65021200d47fb8041104a20340dd8ef100223fd4a8b8ff100a63a547f6809129f23f5473f82bf00962d44235843b1ff62ecc9af8fba80973fe40da8f83038e3d9408480351fee010441080111fea36240dd8ef1104a20340488e950186135c25095171fe222140a985ed1fde15dc025846b1ff61c3c1258b2309be3f92025cfef1fee1114009c40300f500467fc8fed03763bc4025801300a20042009c013000a2d42009c04b038e3d947fc81b51f06042401a8ff70082209444381bb1de2024402380050002113c23a846d08ce3fbc7f88039080a046421a80130942180c56481eb200616e2025c0350096119c28687da80973fe407f81c71eca06d47c18109006a3fdc0a98fed03763bc400281e116a2390c7ea82d9059226e44a28179108100d60e38f651ff206d47c181091fda06ec77881d1000a0004715856d02e2012c01a84d101fe02247218fd505b20b244de89b5019604ec2e285490a82204c6b59151019e1ce441388d506ea0c3c30f800b1362213442f839b276226b419b40359ff206d40dd804b000a00d40298b50806b3fe40dd8ff51d2a071c7b281b51de23fc432b803508a610c4092404b88e611bc234865680233f5416c82c9136900160028f830a365acc0084005800a3e6c0e38f650212024c7fc81c71eca00440a88531026e209c426804b06ea08dc041807f010e06ec2a38ef11fda023493582591ad23eec7ea82c908c1024e0028f9b038e3d94084808300fe00441ba8237010e024c0468f0b24d5024e0028f9b038e3d940848001002208dc04393cd0f1602367b281512a4d0016002804b00fe021c0008093092202342df8ff71ff212c485785470c8e112a046c0050126123c7f78039034e023477880dd00ae00440ad804b046e000401e947f0a62116c8f28ff70a9e3d92049c08d1de2012c0008e1f007a069c29880dd23ca02ba046c01102b60744002804b06ea08dc03f80011c5653bc35e80931fea02f405594a50986023420040bd81d6000424581a71fde170401c845912ce51fa055c0d5009600441ba80871c561a0434886e114ae112a049c093091212d437f80bc800b05dc0088eb3000a3e6c37d815b0ffd00160558eb30096004411b8ef1023e3e6c0e38f6502a204240028631045d00160e38f6502a2036c0028ff508b2117c7f78ff7270a128495d85471ff1047e77880571d66012c0088237010601fc000815b0316553c08f84a109a63fd413f86af0c8e436c7f7845d08b63fec7fb89431ff102be7b2855b1ff1006628d8018809700441ba80af0095049628f8f40820f3bc40e18ff8815f071c1ff404b9fe202bc7fc801106ea3d940a88f9b034e00647c1804b1de201fc1dc8d1b01d63acc7fa80930972206c06b404b9eca08dc06e804b132e47944108e1f239224fc0958fef091e3aca025cf650212012c11b85351fee24fc7f785570a3e204c7a088071c1e10a49c440af815e146c7c140af9fe202ac7788f65021200444e98825101a545c0028ff4806b02ac6df4011870a3f92006cf8303823fe2002c237038e0dd40028eb3001a55d41fc82ad07aa3bac160400d810e0dd40028eb31c5612340e38f651f0604240a8823701fe04d4413882110d6210c442837b064e17342488489091e0a1c7f78ff907f20ab40468fbb0442004437e8ffa800b00140e38f6502a208dc041808701fe38a471280351ff609646b48fbb1faa00347c18109011e04d44138821109a21ac8e4882d135a08e41bd837f0d9a0c9c19483330eda002c0c085970b2a1fec14480ae801b0dd40e38f6503663bc47f682c1001a0c9cb9d403580660dd411b81c71eca00d47c181b31de2036c0838f411b0a15149084107838e3d94023851f2e760df47fb4035814e071c7b2810902ee17dc4e98ff71042147c40a8f4107ba4ec2002c2371fde00d47fd845d000a002c193810703323e0a083c033038e3d940a8804703663bc406d94de800b117411b81c71eca054400280db1de202ae0dd8ff8806b020c04380ff1ad23f540e38f65006a04240828f831e8206ccb9d8ef11fda0c9c0064035838e3d94041808701fe35a47ea82591f7607b40198151046e011c09a88271042213443589ad2a820dec15f8f41064e5cec0988f830046023c7f687e10592101477880bd1fe100062dd80011eca00d408381251fee05740af8f9b1fca3fb4055835f036e3f5477882d90f4e0b240f44125806a175c7cd815b1fca00047b281551e8238ac38341078002049a00cc0191f3500d60838f9b076200d47fb8371020e3e6c0d380351fee00047b285bb1fea175407591130a9620cc41a8839100e221444781250942070c7f68ef11b7e39fca8e92bb057e0b2401684031fde3f542bb8459082a18e427086351ff504960838f9b034e3fd48898833100e03ac2ea80011eca4e240b14107806a175c7fb403583ca00d2072d3570745) (ReplayFast.packedGroup 6 0x1df48da443182ce08ba214c1370d01005e00b84ac86ef005c1bb4417802e124a20ac0170881100600b874484eb005c13a438f802e0e3a1f6c017090d00be00b802e87b3005c1ec41a3802e068a1f5c0170cc10f7600b8d9287b7005c30543b9802e17f217cc01705f10ec600b8b5086df005c1b7437d802e18821bdc0170abd0bce00b82f2833f005c0cf4371802e193a1a1c0171e890cde00b8e168143005c0504333802e3c82194c0171c350c0600b83008637005c18d42c1802e2a8215ec01712110a2600b872284ff005c3864263802e1b9a130c017113908e600b8504845f005c4ea4123802e048a01dc0170075089600b887c8447005c4f74221802e1c0a02ac01700a907b600b843c83d3005c52941d5802e28e20e5c0171465071e00b8a30837b005ca7541a9802e28b20d3c0171435068600b8a10831b005c506418b802e28220c3c01713f5058e00b88f282c3005c4f6414d802e27aa09bc01713cd049e00b89e48113005c0444125802e277208fc5bf0b7a3b6208cce9f1d4104167b98f5f0b863dc2052c5f111f101ce7118fa680e3002c26e83db0ced01be3dc8708802f48fc00b406da2a612fa00bc06d002e13740f295f080db005c0368a790b3a2992036c0170b4226ca029c6c320510146b61866a809b4104b669034803f140c29c401d8d4a4aca00bc01f003a014c082806d00e601bc0388053002e26243e08d6b070250844c8895300a201341fa83f105b242641d1896f07d221cc83c894080a7005c8978988802f005c4c8805312f602940bb89610b3625a40f295f10b5616bc4ae87d512ad041e3a897ac814b01440268d6b2d920fd400082d91b5e1fb2029c05312d2166c4b0405383ca57c40298961044602944ae85ab0b3625a2052c4a1002e14c408380a50b71041e00b8991151e1894314927512dd04160c396c8814b2a1c4c0405392ea014c028804f8daa4e0a00bc01710f225ea00bc04f130245a44ba86c10f7601440268017128a23b437282d905c62504172827d1b46029200bc07122d21ba4039804f0cc626044ba862d00a2013400b404fa2d2013c0388f9281eb1aa433e87ec81971b14b8840c98ed6519c30c40c39ade072205ec3150d3902ee4068e7e815f09ac13140aba1de31343e98c068127168459f408d86aa0e8a03ac10b019e2bea030c57f0311012e1f58832806b1e1c3314019a522095c0148e9680271c9c7e0401186924d1a006cc371dc1001609b840508a24a1c4104001800200d48e480111f3600647224001800a3fdc0088f9b001a3fd42e18000801b012c778800d0a6200147fb80ab1eca3fe429a8ff1298e3fbc01a88850026551a000c001012600360068829115200147fb80111f3602ac7b2814f00323e0c1958ff5091e3fbc22d85bf0ae900d6410800d80223e6c0558f6500963bc401a800c800b01840088f9b1c3e00447cd80ab1eca012c7788005002a05b40b98f411fca0414a5d88271042207c43588151066550403a85691f763facbe58eb280c302ac7b2804b1de200140468ff5002a05b40b98f41297602ac7b28f41020a3f940258ef101ea00447cd8821102a01d47f580af00c2038c75980bb27ce3e0a05dc0ab24de0b02057c0ab1eca041400882611f3502367fc80ab1eca02340088f9b01d6012c77881c11f063c74a6b408d80223e6c07580ab1eca012c77880011ff207047c1810904c23f94046809323c902ae083804b809600647c140938a6200f2025c04b02ee02ec0088f9b1fda07141648fd506be3f940ad81a700223e6c06e809102ee02ec0e581c500963fb41648fd5015e20cc40380c3094221ec0008fe5012605242dc87cb07d9024e0088f9b01ba02ac0bb80bb038a012c7f682c91faa02bc41b8867106a47241cd8feb012636c4bee837a815f00447cd835f1fca056c0ea40ab82ee00447cd80dd1e823c740558815106a3842055cf4100224f9c7cd404b80223e6c283880b1046012c01a8f6481270d2c9a38287055a4f0c759408d80223e6c005818d068e3faa025c04b00223e6c2838807106603741af8fe502b6069c0ea404b81760b647ea80111f36141c4058849135a3eec1d1817700223e6c0058f15031a0d2c7f54035829e4e32008c1c71eca3fe40da81bb1f063bc47f68109006a3f5416c82c90022202c411884913a652ec4d68fe51e823eec1a4803780160e8a008c1c71eca3fe40dd81b51f063fb400880351faa00dc7fb81711de20b2416c8531012200140008e7f134a032406c8e951d6612845378ff51fe211cc27f97e5085e54ec92089c2806f3bc4164853102a614d49c68ff1104e2094426880d1cfe018474a82251fea180cadb4035806a0afc02880110a62071c7b28ff9036a3e0c08481bb1de20014000803700963fdc0b885912a763acc4d2880b1046274c7f287990125012e01b8035002214c40e38f651ff206d47c181090376054c29a8ff1046604d42258825101a023201bc035057e00440e38f651ff206d47c1810903763bc401b8ff702a614d47f884671fea3a54a9e40379ff206ec01a932b002214c4000847308d2434a01acff903763bc40da8f83000a00d47fb8037046a180c3c3809308e611bc234804a812705c40088531038e3d940008e2b0b22507c0554037806a3fdc0b880110a62071c7b28ff9036a3e0c08481bb1de2011c0008e2b005a))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac4cb9553030214c480a859b09622fdc17b818916b1056e7cf80e300763dac0a781c11df64354aad411d895601ac007d01d001e3ae42558f9f023a16ec01d8f6b029e056c0e0954f1f09056e01d8f6b1f3e053c3fb8efa801f003c80b85d90a3e404c2bd85831f3e04742dd901d00763dac0a780830806101480a85af0889020e22c8413110a20d40ee400f9f3e16ec80e803b1ed6053c2e390190106123c809947108b6003c45a4083a03a171c80c8f9f023a00ec7b5814f008e14c429a90150a2a12c42339013088a116c016840321d61d9c3ac876302b63e142ac90b309ea40040418ddf0cca085c154415b9f3e04742dd803b1ed6063ca6b4155a03216fc035411d81d6405c27280b39c9603a407180dd1fd63ae477d94a509121244167403ba03a06e47cf811d007616fc80c403b838606fc7c28f9f09c63bec048803b202a056c7a581550166403c2268feb07b2405c2528e08816700ec80a81bf1f0a3bec0b384e30166403a01dc11d0b7613fc7258de30eb20574800915d1fd61df43ac8167023a3e7c01d85c1202d0576234879f0f320d7c1ae840d276504767cf84e31c960fec0df8f85201e05740e18efb023a05543838f4a823b2174164811c82bb3e7c1fd81bf1f0a403c27484e3203205740eb8833100e070c77d809129f204720adc1bf1f0a059c2718e4b0386403c77d80b306c61d02059c0911f3e40040ad8e09034a113425282c91fd6405c0598fd889ff3e7c27484e30a62152c80c855b202a11542df88b889d303740e18efa89c73e7c0df818f1f090d860a5815101120e14800434d826e591a08ec35f1fb1045e80f83610bea392c08e834d022e1444a80449397da2f6c5f3849317d5084623a84e9011101f603e812f042242821b3c6b50ec6109489b927508fe12748c68df701f6428423a87c9004a198c2c59643025e149a114d4e527ca14d469240c78aea075c29880c68167093c117407586ce0d4a035c06b2eba00f2035c14115f613fc03a8b3d0d4248fc271806b074602cc33e8b4280d72b9c27f8075167a050491f84e304523a1449088df0fba141433a806b157209cc350909f11da2cfc10e9635233e2cea114c06b157213fc5738141247e138c03a8b3d16863a1448c967b208e08a2282c06b157213fc5738141247e138c03a8b3d0d423a14490967b007a2cec28286ef165501ae2a88b430f6e050457d8267247e138c5738075167a13fc3d6803d0c761e04b2c8b0d07461b141748b2b08f614340358b390aaf401c21287630e5214922a8c14115f6099c27f8ae7247e138c03a8b3d0d42419407a8919007a10542828b2b2c562cea059c141247e138c3c1814115f601d459e84ff12c6259c2a883a30d8e00f431d92c7120e2c3459d80b3167d1546203930a8a9f1dfc1794229a3362cea10fc8ab0fb101d601e932300e90506067803c80eb00f40a08075167d050601e80cf043e0e8c57d87d716862cac01e923f09fe1e240a484152eba141459d8ae709c61dc43a8831110762ae4b7a82190a1a05041148144843f087c59f803d0a8b15fc155421f8fae2d0c57d83e9007a13fc10f892912725d7457345418c4a150226ad66309a9150693a8b448a6f234444587672e0a1d0c2f844e18c4a18b427042518c4e094228dcb1721fa2d4a282c1ed161913fe91f8b4089c34efc5a944dd8aa21df4bf243ad875a2c8c052887916510eb61d68b1d014a2ca426ac1890a090eb626e80a50a350ade36883a2814b02945919451056e2a1c29b42b789aa02945918b2715ee2c941ca83ad07460fa410f892b125224e4571944107be0c5458f86a5056e17c459086252eea150226acab515ee2c9c1e280f5014a2c8c1d6d6e90a81076e1e29514814b141c05281db07462bdc35083ad0cf902960ed83a315ee1ae40528fad164d076e0ed84ff1649076e2a2854f15c6138458e84d515ee07942ab8b2703b62ad43a99245163d155e36186a1075a54522a7c54509c22c7426a8af70d861ae40528b27156a0f141c08e1d03ca0b941ff45458a8a518c55a4545a5e62b8c8978b270d421e6a2a0d23f0a6f2c6c58e859b164d146e3e08b288a0f48fc59345058b6207942e9402f9a9200ba26ac6250c5a4efc59040a589fe2c943e587c707be0c54a208b1f0d3e135431980a489ff13845438b1c89ab1ae459386a1064e1b0c3e5895912b62c943e38633133a179437a81f901da13544aa845f0d11138691f84dd964e166c58d430389ea2a1c181972889b7032c58c44d380ce02aa262c1492d45130e3198e1c897f222c48f8648823f047c78385c11db50c9628883250bcd12f60678394896b002c59841a7a0c61e1c0d38696895b135c3b8940c8953104442b449389525b0a246d23f0f49122e28184c4890f140c6a04461849a3fa21f6d6812079006e00d86d5033e01fc1f6401b8daa13ec00d444f878a099c14b444b8c9a0f744db4441973646ea21ec7832d3d10d646f943886fb18949df83a280cf40e446e83890efa0c74a3187b906fa10d41ff824f08621ea4ac6959303521c14033823310d910d61c4877d01fe0d3a1bec37d0867078c46e83890efa0d3a1bec3890efa3b7421988dd07120ffc1279039263615fc23b818b06fa18fc11a8323037e16140ce803c86fb0e241ff84332636457c46e824f086a2edc118837c886b0c2c11144338712) (ReplayFast.packedGroup 6 0xefc9e0932b05fe06e4733400981660fcc00783f505ca0784004800b0ece00b41b4957928b6507c242821d0e6a1e1c0fa8bb305fa0bd416882d301d20e9403d8083018e2bfc3169635220623e449589332d861a8c3508b92818f0f1c1e18b9317625b0c8959634805b1d9c1f983f524124bcc96b92cb062e2fec1a887eb07d638b2004c0b307e60fd42658f97005a1f14004402da412415c26040098166132c1d883f506d2079403583f3001e036c070830500123d4c7d5802d046a1e1c1b680c715de03f406e83ac81fb15bcbb894f30c8202b2016cfab06d23e5c01680251dce08c40f781af15de0eb42b797710bf653ca004c1750011038626583f301fa0efc2aa830c81b702cc1fa8369043a0fcc00782fd05ea3dbc7dc83bf2936036c15386c328b60eb4b61892d0fba320c312959a81b70efc1f9848481670794070806b036206e41f9800f0166036c7c6902707360aea075c42306e25a2a06dc3f303624132059c0e1036206e41fa83f301d6036c84c80b305ea481407840b381d60fd41f980db2132045c12a8359011e02ca08bc0e101d606c40dc83f501e1040eb8f8b5e81e33e347ab900b00863f3a075c3f3036e13bc3b3932707ca19fc343848501d30fcc84c8255218e0b8c05940db9c82036a070c3f3001e06c40dc819b1f1903065ab8a9f190a34c466e8cb30182341206ec50d0afa10ec6e140dba1320f9418c40d9a1ee06d49ad40c7870e1cbc39b81230f450266968809881670fcc9a187c30fd502b63b184232a6656e204ac3c9173102461df800e811f1c9c700408396ee2e141e38bbc80f701ec1e383c3176901ee5bf83cf190101a621291670d6a44dc0ea405d890a0e0471040478ef648da020c4771ad100ee8669458801f001400793390015003e0028f4b007648447b5400d964e166cbed4005801e00140208f84800b00ec7b58109001e003480b80ff008e0014239836102690016007800d202e03fc002816900763dac80c94e5203a40542e584672b6e13cc357819e808f209c43580472032003c006901701fe05a42398089046e00ec7b58361000a524c3c5812506fe4002023c04701063bea023c03b1ed604240069017012201a402e80db01be3ae47f58047091e404a023c00d202e003c0b481a9203e209c435882100763dac0238fd900f6405423381632b42400203dc6050451011e007800d202e03fc0b4803b1ed6011c7258e5f049e119c80a840504521f8430181eb046a0b4c166867a80d3024401d8f6b02a6209440688210212003c006901701fe05a40238e7f057e01a47f581a9203e4d7c7e28255011211b42339013202a00e4202822902b21f843018fd903d608d2034c03b1ed6054c406800f001a405c07f8169008e512c7ec8063203e118c12494c30c62404c2478eb8801b003c01d8f6b00d23e1400680d901fa03c407b80011df63ae403d901902a6117c0478821104a47244068631015a0b9c73f408f80d23e1403d901900763dac0a9938c80f701a47c2800f001a03c407b8e7d1d723bec002851f2026501c0cc84a1094a304480a84032a39003680e807b001e172428f901308b2020c77d80e100d23e1401d8f6b021205a400693891016208c44084cd202a274c7358469024a4002006c00f00f617240418efb000a128425285b9001a4052041c00f0376407203dc4d106e6001400781e5007901a60078041836a4072002c00f00d20014020973b0ece4ada020d01d00d2404c002901908b601042dd809480833e14020901500763dac08480692026001480c845b0a62003c0b488b506e603fc23384f3011206ec3748309046e3bec80782f1000101067c280692026101401d8f6b0212001480c853100822084442807a800b01a4809901d0a8e40542908e4b0bd214c401d8f6b0c1e0cfc800815101063e140848004810706d400740698a3e40740348eb9203214c4007808300763dac084808f00822094406800f02d206ec77d900f01b62694a7c82c71fb23fac07e824f1c861194236901529ee405a034d01901d201a404ac531001e00ec7b58a01010706d47c24069891e0dca007c03b1ed63e7c08e800f0a6201a480b80832026147c291901924c2117c19588b51f0a040c04a8eeb24120d0a041c069202e003c7cf901d016600ec7b5814f018e40642a390150b8210140414069801e3e7c80e80b3023a00ec7b5814f01f601a480980c7203205b42a3857d0112405411b893e80d3123c08e400f823a40747cf80dd203205b428f9013001e170480b80fb00d21174228901f12864052034c0dd203205b408e8f9f001e170480b80fb08e6022411b851f202600e480e80b300763dac0a7804700d221fcaa98413202a100ca8540e988be123c80b40dd9f3e16fc007c00f0079031e2b68f9f203a02cc08e803b1ed6053c20880e91fd603e40638117200205ac06e850b044a40549308535080a51c206ed01f048a08fc7e281951fb102ce07580dd202e3bec25c80b2822f047407c8e4b0496090c11e901f1f8a3f6415281ef0c261c8486340e99f3e03a40638247022e4002063c00f1f3e16fc01d8f6b1f3e053c02394c3117620e422d80c6822f0924120823b1f8a3f641a48117252104767cf800f09560554891800f203a147c809811d1f3e170480b84731d7212ac01d8f6b02b63e14084808f025620043fe88231102)) (q (ReplayFast.packedGroup 6 0x4bd4560876b0c7a2af493a86250e92281c547892b156a234428692c480ff016c03f888d150e0654561407f80fe2acc086805b03ce065203fcac10bd61abc03f810f00d613d4a2884951586104403b8a07125a47e495986250c525dd455e410f82b6016a03fc6cf15821d2c02d86950906120403f806b2d5224ac45788d10b362b0c3af810f156a1434110410fa5d61d748dd842708f22af203fc69900fe1b3c02d847b15821d2c3b585eb0bb61ec4a288ac300ee545450383bb125a24ac49488eb226a043c55a8503177e240c1cf830f076e2ac2087c3bb09061a6434a857b021e05341db410f8e120efa03fc6cf00b611ec2508ac10bd605dc03f8695090612040cc806b28a22b0c03b9515140e0eec496892923f244d45df8599156a14042bd810f058a04da087c5eb00ee045408785270a52104420f872d25665e0c92d41998d9e016c23d96a90b3624a456191350ebe2efc2cc8ab50a02088203fc05b00fe0606035815b8b36043691f8ac280ff17ac35784f509361254acf9573083e01fc18140bd96060f145ae405b80b62cd408687c1166d01869a3815a80b7043459b87b700c22ccc02d8b31156e060458d850d0f02066449091f9017a058c460819f1659066683280bd02c506060d7818103a60e8a0c0cab700b62cc40308b33021a2cdc0c083c50796066457c418185d209943a48297098606020e9c10d26562cda0d7c05b166201845998749021a2cdc55b86c70d821b141d18b2f161649dc2d6806b035e24343f490650fb2058c1e2854f15f1043602d8b31156e018459986c30d4648fc59a810d0e921b0c3b586a30f9a51a449689d10796237c596816324ea4bcc31281178d760e8a086cb3503a62ada030c05b16622adc0308b37022e0694086806726465b0c0524061a47e2cd43ac805b16622adc3bb806120be1e8431280610eee1edc84f9303072e0e8c0b186ed0796149c62384251659045e5858117034f2a1c0354117a47e2cd43ac86a3034e2cb44fe81d7165e0f141e5877915f2058c980811720dd075e91f8b350e9e1b143ac92432db6248458d88df0afe50a4b9041a7922249d45978625095904365968ab7247e2cd43a786c3125a24a43f490652486058c1dd897f062a3ed43128627218e0434597405b80b659840eb8b37034e2ccc8dc829c83af18ec02d41a780b637dc20c8ab7034e0eec8aa8b35078a0f2c57c81631a92068a0d3c05b09ce11fc8b38b2d0e962adc3538df708221abc0d39731166a1baca8a86250da25d7c1d141a780b6139c23f9167165a37dc2088ab702c648fc82a84bf1669016e02d94511669016e55b86a9161621e459b86cf00b6058c1e590651232411c9388b1b0a8a5454599405b90f22c2c35781a71666005c5438393244a48f4597805b163616e448d41a7961621e459b86cf156e1aa435781d72a2a0eec1e28af924121ee43b3904d034e46440c1870100b60af20ebc6a9166e01bc0e9c1db15f106be8dd82850c4a49d4596419f8ec6109483381f303590666b3f8162831f21e455f418183f2419c59640b58ece1c4c35e8767259e02d413c8275025a0f6a05ac6bd259e0ad415c820b016a02dc09381e882c706040c7923f15e2067c57686a10336058c579819915c21b3c4a3894b0ed6281c3a49515125a24ac1df91f911be234420b8ae90c66215cbb895d7112a1794aec845902be090426c94de833f060491f8af103362b7c0b18af3150e13d4b7483a31b1e2abc18295e32dca1b54b01847103ca20220c0c18100d5066e0cf819b01562b9454381948337066c1d18ae5225e2bc40d78aed2dd206520d7c19915c2058c579876b225e2bc43a4968712521fa40cd83a32c1a5e820cdc1af225e2bc4572819b03322b8423d816315e61ebcb43892d12521fa48408aaf09461aa4bbb87150f7e2ba41dd9209067106be8978af115ca166c035816315e60664570847b02ee2a1c0558a07125a24a489a85990e3e06bc25183d5155d06be572819915c211ec0b18af302ee44bc578859b00d60e640cd81d315da2a1c0558a07125244d42cc85090e3e11f449588d1125a1d2435784f52be61b3c3d7894712964824093800f0f7a4b145749777035e23aa0e9c16315e62b940cc8ae108f61b3c3d78947129645d4138892d12522b8c89a87e924fe166423e8ae90a12490cb3c9777035f0f4413682690fcd06964888366833f44bc578419b82c62bcc3b584d28333066491f8af083332b942cd92a500d506562cd806a831f2a1c055418195ca48fc2cd8af082eb281c88e961e82c7058c31d8ae082c7058c0b5d74f00d5058e43c8aed02c62b8c26b8c3715ca2bac23d877501de0944312927515d1058ebd5806b0f822bc42cd8ae482bb3a1c035415b8c46571c30e411d8efa4d4408e8382812348fc1f3809082b3005c0ac815b0556224c1d8415b802e481a0acc3890efa196476e41558712036a0a9c72f226101761ef805c829f1ecc6a3401986920062075c76301d502b604380ac8257059c26e41238e96283a08ec16d0e81045e28c873e81fb12045e640e98f720c92070c5b1080d036e1fc800907f501e63c1807881b30c7c38840c7831a074a059c3011391020e07c872080f707b413140458eb209fa016c5890b16022200bc3890efa005a004c00907ea00b49e081b9008900b600487c107e6036461b800f07ea) (q (ReplayFast.packedGroup 6 0x160c0c341f58daa5ca2006d23f0c960032030c76300c1047e14d821682333b744f9812481530464054811e83e72c645aa842f1651075e0a184150b71074e281876f0bba1c943ae4061a0ce106c03041bd8f5e411c33887f883730e0406d419989ca169a036c6a100d905e6372910e828b087452b40df88ce4eb205dc00b00d5021e1ff807f86ea225201dc4c5002300ec06d807f0076003cb3180112eba002c0679069037100462e8808700fe00ec00780090002598c298807503c607bc0bc828b033206d40089531011605147e38f611dc63e040bf82c701be02ec4184011851e49b4746934700220c9c3ef8e8a833300040f78a4724da0516bae9346810f07840cc8087037601d40f18789028906e657780a3181506660f1833282f32b140518ac080ff055401dc3f1247a0fc403a81e100fe0ec42be841f0076149a03fc07f037616cc0bc96630332078c0f08009010e079403583bb03de08746b486af2856191c35f923f077206f40dc8b15162e09ec58741bd96c2166c59b41b98372166c599827b165906e65ae8b4b16a6281c89596848333021c03f81bb0b6607940bc806b07e201d400481e103c6425c0cc81ef1ad206e4598859b16b106e62988c4b1bce00ec79c419980fe16cc0cc83f100ea07843af850d14ae00ec11587db21b61eaa0d8cb310b36068691f8b588333598c03f81e50b662fdc2a483f100ea0024bae80cf14ae3e5c6ec8461044e196c91f832907cd01fe0f0807507e201fc1f083e303ba295c01d934705dd01fe1f880750cf207940bc8531001207840f180012eba033c2958a57007601fc0ee83e7008211a45378461108e08ac10683a303320b1c0d08de70ca63d9a0d0cecd1eb20b5438781a683333db46f48f4c82f30fc40c7416f82a207fa078c2d901e237c203ac149036e002403a81b9034205bc0bc81b100023f847878f8d1f9e037c73f880f10a105e60db800900ea0b640d081b902de0e8c005838102f20d2c06d417980ea06dc00482d9037206840b783a3001606c4a09848d087a079499c83e103323e340bc849282af3efc7e6878d1fa103c6031888280eb01d4277800b037a0fc40d081b7036206e400480011e1e03c49a382ad050e38347634075837239c40de83f1036206e40d081b700120c9c0008f0f058e0d948058f0f1f1a037c73f880b10ce42c40af8157208201d47ab41cb830208448b341bd86be036a0d7c77d069e4e820d0c1b9204d066600482d9007a002cb98869b1e3503aeb528eca80df083c0758088802b0664037801501b60e3c0508009089643420ccc31724161b5c06d8bfb15b61cd434c83910112103c017416f8d1a3b941618eec815b1a6414182810581008612f86c8802b0c5c3b387b925ae434497d802f0d320a0c00a816d06a6147c0108543015a1e5c2fc89b70f320662056c4730b2213b441f4015a1a21a3c90492d708e60c5c3b390c506ae05cc1ec82570112072c00a821501fe548c2c8911f0341028e0eb8385076206bca3183f1001e0e04004838502de3eac36181630e9a0dd4300876b035e518c0de8b0507e2003c1c08009070a05bc7d581630e9a0dd405681d316961adca1984e107460fa4051846d2501074e3198955066a3d62056c1af28c606f458283f1001e0e04004838502de3eac1ba92912e7600a405694f3129218cc1cd8f8e837b06bca3183f1001e0e04004838502de3eac0b1874d06ea078c0fa8333252207cc01480ad03ed05be1f8800102de112c35881d3056a06f41f683a10db21b6c5d983a3294a36ba0fac76b035e518c1c0816307e2003c1e080b10e9a00241ba81e3066607cc0fa846d14ba07de02f94f283eb058c1e080b11e720cd44aa94f3084629720f9c6c30c0106be0d7800900020e141dd838102c60efc0f99063209a068c82b8d8b03660e8c21c82c7066a3b8a0f9c00f070a0e04a3190630346362c7a683351f8d07be16c869b074507ae111870e83d35c0418141dd8016058a0edce8b06623ab20ebc3f12245074e1f88e312db20f74af141af87e2003a0d5d0ff21922d5a0d3cb45168e2d5a0d1c559252204441d9419f8012068c0cf841d02da21a40b041a386160c1485084830d5e0c240cf81a32b3e005c0048f3106ee19720d1c16d045e34a20cfc0170012067c6aa865c833f0024743819f00160f4cbae84b2833f00242e987d701421434184830b03d2002a0ccc16d21660b148418760828f16042be8160813f1594b9d4099a47e002c3b38617013216ec0fb409980161d9c29685110a1e1cec30b923f126e24ec29381470132002c0d183df035658a404f4099801200f400085a10b3a125cb018ba12a6203dca7780990de236ec02c82e91e35051e0b897e501fe28d46a2802c8047008c0148789028d063e0a4945b001501fe3c4910680fb01f4562807f031d060693a84250d6a459c24e847527b501fe03f815b8302016a03fc07d09aa2b1203ec07f157e016c91f8ac31f62056c93a862500fa2b040d2891115662af42cd8a8f00d649fc55a407da4ea189483384250d861dacb638749125a24ac46f88d10de61e3c96284d10ada14448b384970a4e04dc03e82090261056e03f8abf247e2b0c7d886c31576056c560876b2d8e215c319977100be5454208856d02c60eec6c3898c82b7043c0d3414d8b36016a03fc10d00fe2aec2128df71566) (ReplayFast.packedGroup 6 0x17e113803b864e0a5c01d83c100f22bfc61b82750d7a017c57a8af90b3601ac272927d231a12a457e405f864e0a5c01d83c100f22bfc61b82750ed61d3414a806b014a0eb4938892b00be234420b8afc814b017c93f8afc807708fc1888079046a0c9c14b83bb014a08a4b3d83a32d620fa44968929113621c41d580ed007608c437482290d861434120847b020e5d1c0a48011021603741fe84d70dc6408a01dc177007503b611f8327052e01e411a8311014a59ec1d182292d6224ac28380c98ed623443a684170482121c0ff40a5847e0904ba7806b258e1ecc28381890ede15bc28184af03fe021e3b18425040a08e42924079864e0a5c1dd86030c5a021c0118275014a0dd4196832f00f20bd449a927703760fda03cc2412e9e01ac11f83110f66180c3a680790c76052411881d30a0d02961938603010e008c13a823f06221ecc3b685dd052e1d348299619043a243448588ed12020e8c11f85dd0f0614043db80a50d3e155c0ff40a5829e164c12040878782021cba782dc80f3399c03c836908c2094c79d40878e9a09d404383bb06ea036a043c62d28650126350876d0c5a1b043df806d1242247c07687dd10be2344b1a9631087e5864024823b08a6057c5028a83129d008e11a8087004608fc05280cf0a0d0296011823f0c5a1b0c5478441046201ac2d78241224a122c496830f0fba237c9978421022e0432043c2350c5a1d343a5816303fe5104bae8507151e01fe1b38230804701fc14183990c5a008c0358441014a1b0c00880c907d20e8c17a8086819318b44a897a906ea051203fc3990c5a008c0358441014a12b41188149002207b42d9803b2f2a0e8c0b283e90ada0322011c24505061a7c0ff944102c60c4401183bb0c5a0e6436187af00fe0e8cb5883e912562544bd4853306ea087452b80a480ff079417a807f07ed008e2dd862d07321dac122869f050607fca20816305960e8c0f296fd04622a3c0528149021615ec01180c2848b0e640f284eb0c5a1dac361910311a258d4b18821d084e233c1d6891d04621f342d784351259089e11381628487284c35d42258ed60e8c17486a30d8e089431286bb1efa23dc1f487e9047e419470e8adf044f0eec0dc422587461dac17486a30d8e089411f927515fa56bc261863315be0eec35d853711f108961748d8f07d2508c93a81fe83e30ba414386c7054a08a458384c30e92113c3428b4c83a324e449483c1271e468482e410782921e24008853f188215aa060c71f0e36412a05ec07507ed029e0498ac10492167c3594093818207ac06080a7017a024c11240bd818202f41438107053607441f481eb001e00c481341eb8b7606da0e8c0c1020e0abc12141b78ba2080a083c0c1034e002a060c0bd0d8e029c060824f1b1e2c0c06787c7020e02ac0d3c38107a6036a083c24f0d46041a060cb5f014f029c05ec2270746167c5f440a78f060a1c05380c105e60a6c05e40c181560f2c0d340a7986e1e0c053969f01822eccbcd40a78d8e0ba4ba78b3f0d4602ac0d38e85124248e446f82990d76032c37b80a709a206dc0058785168906de0058b14834f002c12740c18f065d3c59f87b7050e1ba439c850d235203fc060824e834709ac1f486d10f9d065e5928197048905460c583fe815f0f043a88311015d03fe2d082aa81ef35946bf85910dc63b0a056d06500f9028e562822902c64cecad7837c8073058c1148b07051e55b4375891f0822234421f8f090ada0dd43c385271b0e13bc1b6402b805603dc07f8f3c8057079400cc02b001206dc0b480a3031218ec01c859129264ae429086f90a3e15b406d81eb06ea00640d08b2316ae2c4c5a785ff0e92069c13b40398f6e00e2051c0750146054439e956e814706dc035802b0a3e05a42c88469001e036c0518d49015a43440d140a3813e028c1c0827a82a300ac0b4803981b60e4c35681308057002428f81b702d2074428983f10a3200ac0dd8039292607c40a88731069e07ba0a8c473277213442b685b900d600346fb85c511a6411c028809f9bf208a201cc06b001207ac01c8189036101062cd8b30807306ec2dc90e7004e463447a86832a8500ae03a83f10a26147c0b482b9013e291c0e7828705620a841ef813100560ad40049603231a5294a8e82bf05b6266c8058f75205e000481d8041048e054401c836a857301d42898f3d056b55bca4941eb83d615720dbc1b709be036a0dbc1e500ea144c15a936f036e027c7a341f18f6e1ddc39941b7856a01d428981b7039e4dbc01841b7801614640dd81b703660ae428f83df148e3d1c0f8870a857316ec3d342b5868e002a155c14d00d50a8e12a82a304260c8c0c842a788ee05cc04440bda47e02f2060d23f01810a9691f949a853b48fc28d429ba47e0e9214bd23f077d0a3e91f8c0a851748fcafb4285a47e3eaa141d23f1f610a0691f8f9484ff48fc18d427ba47e2bba13cd23f2fc109d691f97ba84db48fc9744269a47e260a131d23f1a55095e91f8c8e849f48fc5ae4249a47e2ee2122d23f19b9090e91f8c84848348fc59a423fa47e2c1211ad23f16a508c691f8b16845748fc4c34229a47e2d82113d23f17f9089691f8d3a844748fc69a4221a47e32da10bd23f1a71084691f8bbc841f48fc684420da47e3402105d23f18a107fe91f8b4a808305c402041f78b0e)))) (q (q (ReplayFast.packedGroup 6 0x1f1c00d87b300921b1c2998b550072105c5a640498032029414781630452013c5af874900360a1c1d1967b16aa01243f7404f803202945438041813e01aa00cc7730036001400c815907120104027830f062a058c1e0939d07460bd4b7e9249071a0f043a8806b0b365b6c3508b30809f006400d8005009e0fa4ab783a300ea0bd4903404f808200643be83890ee6006c00287d103a224b40b190e507be4e8410e957900ea0fdc17a82b7009d010600c801b000a01040b1877d07121dcc02e939706d2023c18f8133027a13bc03a806d07460fa416583bb07ee025417f811f030d01b60ac81a10d865bf4b3d8231046a2a3c2178625073a14f202ec16306221dcc10e815507764e7402e83a2809f0b9417a975b0745010600f801a80331dcc002801907460fa43689117125221c4495801b00821ac4182804f02c60b2c99a80c904f5013e1ef92cf070202f43f140418ee600641d1801b003e00ee002816305960a1401d827a803f0f7c0dc401980360bd4298801f00820864036816307be013c99c8019016901b60368041003e01ac00d80052dfa59ec2cd8b0b0ea2166c1e086db04e61dcc9388a21125a19b428e8b2e80db006c02096f5043a0176b7e82312cf6195411a4041803e01ac00d80052dfa0e3489289290fd201740b180412cf60142020d56d0081017600d82f519cd007e00d8005003e5bf41c681e52cf6013c0b1831100a20f043a8805d169e122c598405d8ee65aba028c1a10047008c127404f84e60bd41ef805d1f6d007e35884008037001400f801b009e014403e8d8f2dd20e8a028c005003e006c02784f503ce02c2027c01b003e16ec002807d04ce013c134822b03420a0c02d92a5046211ec2d28271178e23340bd817d0bbe1782027c01f003601f40028d8f0ee6013c1c686a9078a099c3d987cd28d224b449487150e3221c447583a90b2e016a027c1e5074603542d795ed039a02fc08a807a803702945628229054a007c0278b5b02b22d7c3a487d9123e22bc00d404f803e2a1c0528ac5054a007c2dd8b5f03e20e8c027963b04522d7c3a487d9123e234429887c7087e1e442b68375074e577c7b784ef22c5013e1148b5f0e921f6448f88d112421f7429887c70dd2263c4c5896516aa10fc3c8891d0d821fbcb1a85730ae208f403682ed1ef1007e05280b700d6053400f804f0122056c12781a100460e9c112404f814a0144114801f03425b0c49687dd21ca47e411582690f16056c002804f03fe17cc03f8163046a4e841d3821d07460fa4471404f800a056c02880a50452007c0d0804f01da0fa41d19589046a03d4187848b048103d6ac482350efa0e2405282292d8624b43ee8971043a2414077c6251db903b6b61892910e224b43ee90e5288a058c9d0821d11c60e8cac4836705390146027800502b6007c0528051016d01fe3ba8923225a09bc0b14051878a1f6448c90470d521dcc07a8a212d8601440a18b12809f01ac07f800502b6099c38c804f014a08a400f81a10d8609a43c596c3045607fc2f98163125221c403f82830f661c5449688eb0b2e090203fc3a907761d6a027c01f0556068414180050f661c540ad8267014a08a436196c3125a23ac120847b034a08c200fc2ab048200140358531014a05643e3801f055608a4127807f0ade0434281804f07460fa436883bd273a068c46b811b0626242c459852f237614ec09a824b29b9013e002801f014a0aac114806b0a6205643e3824f00fe043436d82fd009e08d499483a70466075c09481910ac60a4a027c0a50452013c22081ff0c4a1aac8ff407f8ade1c5c38c874d0e960d540b181ff07460e9c11a919b125622bc29c842f00fd03762cd8b32803f01ac002801f078a043a00fc01f0a06090200fc2970776029400f404f8e9618a4220401f80d60564127856f267204bc24285310f8e013c09980750a76028445182e11bc6242c037801e809f4ce40978381090a3b3c2aa806f05fa353a00fc1ff218e048c027823480372a1c29887c7166e079429892990d5e35542b68587003e006c0f940b780d6053411440b1add20e8c1f48773021a08c4b99892d125622bc02d87b308f65ddc0ff81e52716176411a856d085e007a052c0a510f202c498780e1008214c41a240b1814a21e4ba7806b00825d3c0588279166502c605286a12e9e01ac61b87490ede15bc02f87bf123e23442a0878e814b18ec118974f00d630dc11a80b10342135c120847b014a03bc96981fe816318ec1188c37046a10bc365974f00d6056412782410ade140c53d905909a21532052c77504a10016052806b000a161400280b12e9900762bd8064800b08fc5818749003a2c0405b8af500be5e8449089190fba411c00283ad24e25bc40ef8b06800b08fc00e8b0116061d24052806b016e017cbd08919208e2bd4058857b140e143458392e7035a1e042d4917f0682001205bc0b7075a02940cc806a816f007458080b7160e1b0c581876b047e1a843a480a500d65b0ca3483bb0076058c18a8ddd24fa2bf205bc0a52eae01aa00ec0a500d602dc00e8b06816f05ac052c295047d00765438b030ed6079c57a9687125a24ac46891f915f211ec11f8a8716061d2427a96e90746029455895e3060a105cb01870f15fa1044312801c814b08fc3d686a904ca5ddcb168afd0c7a2bfa03cc0b70111) (q (ReplayFast.packedGroup 6 0x20e3c487090a1a10943b190070e524ada03dc1a100f6022c821407b80f615ec487807b810601ec106408b8b3a0832041c203034101ee2ce81a080e70fdc013c0731a9200bc9048039008a18ecba78137004e04049e480830e864a3c253402780e648246a48137005e009c20c97372acd01ce022863b0012006c2da96590325011603991330072024406d807b02e601cc0458d65008a033c2c8409181b601ec0b9825b045e01cc017808b007207dc5018419092d01ee039802f0116036c01c800900f601ac2ec81012f624cbc9b58da122c501ee2878039001216ec7618e87020242bc07e40738116036c004801b003a01ac007807b00e60f64764407b800a01ec1d1408b81b6002417d82f5011600bc6a4928f2bba143c948872f22c634f40e3408b801e5de414b407b87d25de41474039801200e400b83771aa900e604c809503720024050803902c204fcb51809d076a0c14048403981320bf404a830b0142051c286853103720c140cf80092dc2028c03d96a3013a035c1da808b0fb60b5401c849f24c23cfc082817f021220bc411813a8147052404a40a18132025400484988133026400483fb012a06e40a383050ab2024401784090a4d026604a800907f6051c28681b90ab2158204ac30b001221e404a80a10bb2036c27d8332812b067c00d800907f60c2418582a707b2178c831404380863e42032c06500e2006a046c0db002e0ffa041c40f0dc5013e25b84611d95011e008801a80770c840148789088613e200bc047009e00ec17e8305002e067c04a83ef00120b941dd93310282066c1d186d1097a1f34496892b125248e446887e9015a093c086874d04ca49440ff80cf0a0e46ec312955f085a0a8a027c03b060a067c02780b6808f00ec182819f003e064201dc04f012a011c018803b0452013c01d804701060254018808d0146026405287f5199d02961dd87492f42248446f804f015e0b9426d40a3812a00c40278b5e813314c401e804f008e00ec04a8031013d023604a8047007600c4027808d013e026463b408d808e02542d980310732006a041c0950062013c5ad403b812a011c0188051034202545ab8083011a00ec1ea80fe80772d5c3a48095010602342d9876b00620eec05182f507be00ec1d140a38b3632543178b9c811b02640858c72810700f404a80bb006203fc0d04051812a011c018804f05ca0eec361806b011a02ec00d87c705061ee41e9819b0f9a014c496892909a2135c8fc87e91d0a093c0288231021a230436f81ff01061e12046c6c30b660234350951501b9023612782312d8e05d426b892d03fe237c8109274808f011c1dd80670146002c0ee8191000a0c4417a808c8147019c04a83ef00121c74a0f81af003606fc07c895e808f025402387f50079011e1f7804717aa1de405a80a3014a48f405d40a5809e0fbc00480a504c6084410580ef0ea5029602782e5016202942cd8cf4814b02942cd8c2e8163166c5d140a58e9e0292051c0b50016013c05883ef008e2f541dd8005169a08a41ea9243124247e405140b5809e011c1f780950e3a0f7c5ea8779146a0974984837b005a564c079811d27421a2c34a8811209102c602780b0808f013c02380b1842e133c5ad4047809e011c057c6a10d4608441ef800b0451011e027809505ca02c406580af008e22b405a80d50b660324172804f07de1bd405e86250f5215b40a9862719a633d43ba8bd3230103566538ebd232632b205ac0af009e02d4064c6c1017b166c67e40b58eae02c41728a190de902be17280b10196013c04a822304421b042d986f5017602bc14540b1809e23dc023820f0b3a08a2057c1a50b71011e3f4804f07de0eecbd085a10e8e011c05d80b6814b07ec227404f90f2598c1f7804f0176427c6b293d704ba30dc32f87571526280c1eb867f0eee1edc004811300ce107400d404facc602ec31d8009009e1e0c04c8c3f01ed013eb31804f012b002405e80b5012a0bf4b9584e7033902560578009017a0724ba081cd2f2a025405d80b507de03240ce8473189e02c405285910f16357412a82371552402c74180e31d8d032600481c92e825e5400583d31fe63a2205ec095016a0024743819d02ce0404bf281a902560462057c0af016902c60588d7481770f54328801a816b025401e40b181aa35fa04cc3d30175025604c8094815f00247434099aeba002c04c40a582020c34218969481330024743800703620fbc04c82fd06120024b9584430aa502660cf8009027e05842be815c812b1744035402b8022026400d84330056026400d81e502e20b849e697e508de02541ea8497127655d4848409588d2025204cc02b03ca02949e6846f0131029603a941f001502568268d492412061415e408f8b761d9203fce3f22ce07a203dc5ab039101b6101807c80bf033c101405d8b3e01f2027c03100350126101801b80360eb201cc281001d007e00d975d0759006e00d804f014a007c00c8b5b16be00e41ef805f001d00e601c801f814a0064114801b000a0c140249709163201741d186d3166e01b45aa80af003e058a036c01b060a07d4024405dadd2012600c80a5008100e600c80a516b6013c0b180390206029400c8229000a55b448f88d1009e2d7c3a485310f8e105c00d4039814a0064114800502c655b448f88d10622013c5af87490a62) (ReplayFast.packedGroup 6 0x171c032404787aa001201dc381011900466b480772f21001e01c8000800b002c0ee801b000a02dc1dd9663002216ac035803b000e0e8a01dc3110075001e05b800b0036052400885ab03ba064402f8007008e005c035807322164544000822d00f24c7c0e080d1019a063419987db08ce11ac082849f14fa3c4203cc00b00361e2405b819103ba011c008805f00e6319c8a881492ade10542d580070b66005c16b81c5017e42cc83880a32b163ce49088c4a80e7006c20a81490b56001c2d98047050e1cbc39e8743063e0c843ed842900e602040668447017e0712039c01b057e1e240a485ab000e011c03c807301a20b5c1308a57086e0cca039c01b0b5601ac0e285790151017e00d85ab00d60014b3183bb00be1e2403d827300e6021411680970e5e1cf41ad84ba812f02740398c670156025a03dc311074600ee1aa809e8023002c00d80b70322011c0a481c92f2a05942bd8017000e01ec008803b018500460a481c92f2a05942bd806b0022026c0ce407b80be00443c4814903da105406680d900e6031c04c807b0666376205bc00b008e009c1fe406f87460ba40864015807201bc0444003802a000a01ac6e9006901a6374806880a31ba4028407f80fe000a05ac755000502ce37481aa816303c400140af82b2000a055c3ed000500960128002807300e400140a58c9a000a051c6e90799028671f8002813b08640014099922e000a04bc0b300050256449800281230e2c001408f8dd256ea045c6e9102d0226b948002810f5ba40014085adea000a041c879000501ee37f8002805300a400140798dd242ba03bc645000501ce36d800280df1b6400140618daa000a02fc6b10005017627a800280ab13f4001404989f6000a01ec70f000500863a48751015500561e98317259600e400a82910042482426483f706a205a40f1806f042900de0d38036806b000c01a92732cb2062401e817901a207048b7908126ae1cbc389827e807b5d3c01e4035806a1e0c1798036806b518cb3f974f0006002c01a803d802e573201ac00105d201f2006c5bb00190046008853e805300e4924401587a60052012c0392dc9007612f82a68033143c07e401381c60312007c59b0b3e01aa001c013001e00942dd800300be2d6a001c013003a00d4001807b16260774033801928c62d5c01b80292d1e2afa01ac013004a0794016c3d3070201ca00ec013004a16ec02f4019ac0a0092009c0252e8e00942dd80488007000c01281e52e9e16ec00e820300362afc1ea804507f9000e01280030b765d1c1018b22800700942dd853100065d3c01640038006009436780130a0614c403d86a908f616ec1018a8716ae545450383bb079624a489a859902ee006497d916f178900b61018b5a800700b401280350005003eba78024800716ecba7820316b62d5c13286d300f61aa4009847b0f5a281c3b5968d1b1e030418389290796176c89a800f0006034c2cc4035950e0092016d747004b0094bae800b0026065403d4003800631ea014c07b000601da012c03d0026166c03d4013896a2cc40d3808f166201ec2d08ce4801f30f4001c003001e419c1038239200d003e00180690106419c93a8259084a003c49b85270b0a161c73c81d503f9003e034800b055601ea001d06724ea09640098003034a086c01680868007004c93a906704b2003c33186df08fe01a4012807b00061ee4048808a804b004c93a906704b2003c10d808902da021a007c01300d2109493a90670d6a021423a86412cba0d9c156829f026242cc088800e802749d4009802508ee021a007c3b7050a003a012d0670026081c93a8259084a1d8c01282390a4a05b403c8054804b49d483382590052198c0098207010601a43b18025012e017430882890129009693a906704b200d2009c083005201a4833927504b24d1c00980250cc61e1c2058180804b419c93a825900d20aca009d06724ea0964034802901060acc833927504b210943318025002605b45524025a0ce49d412c8213004a109403081fd20c213dc8504029810649d448893d500d21d8c014836f00ba1df404bc0e9012b002c00d405da0ce081c21283370dba0d32014c06900f60254014826d00fa0f2c0cd402980f600a402e8b9c80530254034807b005230a42cf819a805301ec354809520ce49d412c8069042600a49a38f1f1222048404181f90ec61d4404b809906ea218c19e4099a7aa189404e85b920a201ec3a886a920ca3f8481a89211232182430387dd208e51a404c8cda813b1ee43c183531525025e03d8751122201a404192750c4a025c472892925222a5c04c8cdb2336335204cc07b013232c43498ca8813324749388d2e812f1d44a404095922201a404192750c4a01ec048809515fe301462f8b7f18ae24743a8821e812b24440908069010649d4312906703f201ec3d680950d52099c04b8c1d1852310c60985dd0d96247423d88ee812f1aa4090906703f21d441889024812b01ec5b88baf17122e443a88311067646c448e40919f460f041e28b7080d3419c104927504b2109435a8069200e149c39d8511024e11dc09b9167093a03ec04b802d011239e42c390b71ae901a6833820924ea09643b1812d025e04dc03481ca811706440074083810614c48339275084a022c2bf8e790c06394430691ef1cb9022e2128763256d))) (q (ReplayFast.packedGroup 5 0x444401f82331621006602b801b28c6001c49487e90032058c001c3810005006602b801b28c602b2009c01300ae006ca31807c8027001c02b801b00520dd40078077077601940f2933100420e543548079123e2464468904700262c6c599927100321e4a009c007001e015c00d80770776079499886a900ca01e448c9047123e2344014837500420e54b438023032e2c2400987928047411c02b801b001e140c3399125037a05dc368830f01c9006658580138ada02d2007c0070106001c0098b5500c22cdc01c8089001d004e0328b5f0e922cdc0038039001e021c00a802500ba02241d18b190c4a0284b01916708222d3435285ef11b658ac135826522e1001e02b801b00ce004c003806b00ae006c00696c3125622bca3182ab00b6008c12792eb0ade5dc421381ff003201a493a802f0672011402894028027015c00d80350082001e00380130b5e10aa003c065000e002400095a90776015c00d9463050600d41d18053006e01ba009c0570036079401680570036079403294630b76058c013800700be0fbc00980330546012c277915f038602e4039806d1efe3e740218f3280db07642db8835239201b2039c1db1d6901b6aad954f1da5012e0f280330b76015c00d946300be071404583688027015c00d946300a6058c2dd8faf2e56402c277915f06f23d5c05c80131d8d001e02b801b03ca16ec1cc82bf000e409c7d7804b03b1019602b80670035017e1d1805700020ba40364027804e56a200fc01f0009015e067806480a7024c56040458c4a001401a8229021a090c1d140078036466400d827d000e06d401981c123ce163c2c690570316054416f86430f3a580c28b872a806f0ba4b468ac48067001c2dd85d9037e5d3c2bd8033038216bc00d94630002567c0bb8039008a125c02983ef07a621a428f92bb169201ec2128e3700ae48140478e7708ae0aa41008fa91ef100ce00382e50036518c0e08183030a01f401982e9006e09f43338059122a57bc15e403385ca00a42ec809500fd001e27884f7000e0b942e58033024a0ffa019c5af00e2017402f85ab037e16ec070800705ca07042e385cb28c657e403e8e0303de0bac17484f709e200dc13e86672b6e3af41ff805713c60d6c0a5928f077601cc54892a9006604e4a3f8f0d08aa3c12024c0490101001e03884d10b7605dc07085af0b56017c0429463000e014e3e3828300a62cdc58c8b2908f61b148a78bbe810b000402f85bb01c201c42e385cb008a518c1f787a905f2564a040c333005101ee77a8eb501ce401203cc0210f7d01de01c95a880e7065c28392971651011e1ef804680cb5d74002405f8b96) (q (ReplayFast.packedGroup 4 0x1e1c3b4873503c6291c0f0818f001200043b393c1077605dc0d9800701622ecc0078063001a004402680bf089100460cb885302ae0a345bc8b95075e2d92007c3f100160f4c0d9800903c2078c00380b100ea0da401e97450021001e00283f100564c6c0d9807506d2063c0db8009000e02cc05184c7231e01342d08256800f011c00283f1001600ac98d81b300ea0da4abc873503c6078400480010ece018c003834b001a3ac487f80a6801b11b4292400783c201d41b481e300c61d9c0048ecb009e03ac126805920e611b41d84005800a00ac038931b006100160388017240e00c2001c01f000e000c01c800500ba00f2002c00d00060904002823108f6001c057824f03ca4cc40b1874d001e08a4ba3850700520dd41ca80390c4a004c02a80a50bb2449c2b681770f2a4a545df4013800607940038029003a01242ec4005800e0054001c007001a02bc067824f0a0e000c0038039001a003c1148a07224a08c436891110745000e0068007015e093c002800302c61d340678507063a01ac01c892b11a246ec312805b012249d411881ff001a001408686a70bb6003c114877308f649c41838929074644d485c9356801f001c0414005a8c6011c0dc8004801b015c009806b001a015c00d80070072003c00c9125233649c435f86d10746) (ReplayFast.packedGroup 2 0xc00581b9000207ac01d800a8003002c193802b26360fc400480050002063c03a81e103c655e41b48787000e0034805800f04a62784026816f1ee9003e059803c801b01d40e781e303c2037c031804d21fe065a003c3f1008e001400583d300564c6c03a83692af2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38125 : (runProg 6 (evenMask 217) (s38125,get4 s38125 0) p38125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38125 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R (R Z7696 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z888,Z4408,Z888,Z888⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5332 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2611,Z6382,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z170 68),Z3620,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),Z4678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5582,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2738 117),Z6733,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3835,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,(R Z4822 u78 78),Z1221,Z1221⟩,⟨Z2083,(R Z5833 u109 109),Z2083,Z2083⟩,⟨Z2897,(R (R Z7015 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z621 u15 15),(R Z4040 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5112,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2272 106),Z6106,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),(R (R Z7319 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,(R Z7782 u95 95),(R u65 Z27 65)⟩,⟨Z940,Z4546,Z940,Z940⟩,⟨(R u102 Z1750 102),Z5388,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2663,(R Z6482 u47 47),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z218 65),Z3691,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1110,Z4722,Z1110,Z1110⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6788,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4871 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2178 106),Z5856,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2927 57),(R Z7065 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4166,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1459,(R Z5170 u109 109),Z1459,Z1459⟩,⟨(R u46 Z2364 46),Z6178,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3099 u128 128),(R Z7454 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4612,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,Z5407,Z1805,Z1805⟩,⟨Z2695,Z6550,Z2695,Z2695⟩⟩,⟨⟨(R Z302 u15 15),Z3735,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1131,(R Z4765 u78 78),Z1131,Z1131⟩,⟨Z2021,(R Z5793 u109 109),Z2021,Z2021⟩,⟨(R u53 Z2807 53),Z6869,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z3980 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1320,(R Z4887 u78 78),Z1320,Z1320⟩,⟨Z2216,Z5962,Z2216,Z2216⟩,⟨(R u121 Z2943 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4234,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1507,(R Z5200 u109 109),Z1507,Z1507⟩,⟨(R u46 Z2469 46),Z6250,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7522 u95 95),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1018,(R Z4642 u109 109),Z1018,Z1018⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,(R Z6662 u47 47),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1180 u95 95),(R Z4788 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2056 u38 38),(R Z5817 u109 109),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2845 117),Z6957,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4020 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1376 91),(R Z4903 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4294,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1539 96),Z5283,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3384,(R (R Z7726 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z899,Z4414,Z899,Z899⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,Z6402,Z2633,Z2633⟩⟩,⟨⟨(R u68 Z174 68),Z3637,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1082,Z4688,Z1082,Z1082⟩,⟨(R u102 Z1954 102),Z5586,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2742 117),(R Z6745 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3854,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),(R Z4850 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2102 57),(R Z5837 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2907 u128 128),(R Z7024 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z653,(R Z4044 u78 78),Z653,Z653⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5144,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2282 106),Z6118,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7387 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3430,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u65 Z31 65)⟩,⟨(R u91 Z948 91),Z4550,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1770,(R Z5393 u109 109),Z1770,Z1770⟩,⟨Z2668,(R (R Z6491 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z249,Z3697,Z249,Z249⟩,⟨Z1117,Z4730,Z1117,Z1117⟩,⟨(R Z2001 u47 47),Z5743,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2762 53),Z6798,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3882,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1290,(R Z4875 u78 78),Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u110 110),Z5861,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2931 121),Z7072,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z669,Z4182,Z669,Z669⟩,⟨Z1472,Z5177,Z1472,Z1472⟩,⟨Z2433,Z6194,Z2433,Z2433⟩,⟨(R Z3103 u128 128),(R (R Z7473 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4622 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z5413,Z1815,Z1815⟩,⟨Z2700,(R (R Z6566 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R Z307 u15 15),Z3741,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1146,(R Z4770 u78 78),Z1146,Z1146⟩,⟨Z2026,Z5797,Z2026,Z2026⟩,⟨(R u53 Z2817 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z3986 u78 78),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1328,(R Z4891 u78 78),Z1328,Z1328⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7135,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4243,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1517,Z5224,Z1517,Z1517⟩,⟨Z2487,Z6273,Z2487,Z2487⟩,⟨(R Z3209 u110 110),Z7550,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3585,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R Z4648 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1853 68),(R Z5562 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6682,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3789,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z4793 u78 78),Z1186,Z1186⟩,⟨(R u102 Z2060 102),(R Z5821 u109 109),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2859,(R (R Z6970 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),(R Z4024 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5067,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2240,Z6050,Z2240,Z2240⟩,⟨Z2999,(R Z7254 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u96 Z804 96),Z4303,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1568,(R Z5289 u109 109),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6338 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,Z7650,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R Z7745 u47 47),(R u1 Z17 1)⟩,⟨Z908,Z4520,Z908,Z908⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1092,Z4698,Z1092,Z1092⟩,⟨(R u102 Z1966 102),(R Z5725 u109 109),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2747 117),Z6769,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5843,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2911 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z657,(R Z4048 u78 78),Z657,Z657⟩,⟨(R u96 Z1432 96),Z5161,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,Z6142,Z2293,Z2293⟩,⟨(R Z3074 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3446,(R (R Z7817 u64 64) u128 128),Z35⟩,⟨(R u91 Z958 91),Z4594,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1787,Z5397,Z1787,Z1787⟩,⟨Z2675,Z6510,Z2675,Z2675⟩⟩,⟨⟨(R Z254 u38 38),Z3721,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1122,(R Z4754 u78 78),Z1122,Z1122⟩,⟨Z2008,Z5749,Z2008,Z2008⟩,⟨(R u117 Z2783 117),Z6827,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3886,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,(R (R Z4879 u78 78) u109 109),Z1302,Z1302⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z7079 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4192,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1495 u95 95),Z5185,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2437 79),(R Z6222 u47 47),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7488 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3530,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4628 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z5417,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,(R (R Z6628 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u79 Z321 79),Z3756,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1161,(R Z4777 u78 78),Z1161,Z1161⟩,⟨Z2030,Z5805,Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3994 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1336,(R Z4895 u78 78),Z1336,Z1336⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z7156,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4258,Z758,Z758⟩,⟨(R Z1521 u32 32),(R Z5260 u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2502 u110 110),(R (R Z6290 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7566 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),Z4656,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z5566,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3806,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),(R Z4797 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u102 Z2067 102),(R Z5825 u109 109),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2878,(R (R Z6981 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z590 68),(R Z4030 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5084,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨(R u57 Z3010 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4388,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1644 96),Z5296,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3351,(R (R Z7672 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z7762 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z915,Z4534,Z915,Z915⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5382 u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z208 65),Z3683,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1100,Z4714,Z1100,Z1100⟩,⟨(R u102 Z1973 102),(R Z5730 u109 109),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2751 117),Z6783,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z4858 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),Z5849,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2918 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4134,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1447,(R Z5166 u109 109),Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z6162,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3088,Z7429,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3472,(R (R Z7836 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4602,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,Z5401,Z1796,Z1796⟩,⟨Z2684,(R (R Z6530 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R Z275 u78 78),Z3727,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R Z4761 u78 78),Z1126,Z1126⟩,⟨Z2012,(R Z5789 u109 109),Z2012,Z2012⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6847 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3958,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1310,(R Z4883 u78 78),Z1310,Z1310⟩,⟨(R Z2210 u47 47),Z5871,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7092 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4224 u109 109),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1499 u95 95),Z5190,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2448 u109 109),Z6234,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7510,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3545,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1012 68),(R Z4636 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2710,Z6646,Z2710,Z2710⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨(R Z1176 u95 95),(R Z4781 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2040,Z5812,Z2040,Z2040⟩,⟨(R u117 Z2835 117),Z6940,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4013 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1340,(R Z4899 u78 78),Z1340,Z1340⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4282 u109 109),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1531,Z5267,Z1531,Z1531⟩,⟨(R (R Z2506 u110 110) u128 128),Z6302,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3603,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4668,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5572,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z6719,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3828,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1213 96),(R (R Z4818 u78 78) u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u102 Z2072 102),(R Z5829 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2884 u64 64),Z6999,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z609,(R Z4035 u78 78),Z609,Z609⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨(R Z2268 u42 42),Z6094,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z3027 121),Z7295,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z864,Z4396,Z864,Z864⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5308,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2607,(R Z6366 u95 95),Z2607,Z2607⟩,⟨Z3357,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3376,(R (R Z7711 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z894,Z4410,Z894,Z894⟩,⟨Z1659,Z5333,Z1659,Z1659⟩,⟨Z2613,(R Z6390 u47 47),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z171 68),Z3632,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),Z4682,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5583,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2739 117),Z6734,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨(R u96 Z1222 96),(R Z4823 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),(R Z5834 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,Z7020,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z637 79),(R Z4041 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u91 Z1424 91),Z5113,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2279 106),Z6109,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3425,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),Z4547,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1752 106),(R Z5390 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,Z6486,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z219 65),Z3692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1113,Z4726,Z1113,Z1113⟩,⟨Z1978,Z5737,Z1978,Z1978⟩,⟨(R u53 Z2757 53),(R Z6790 u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z461,Z3879,Z461,Z461⟩,⟨(R u121 Z1279 121),(R Z4872 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2182 106),Z5858,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2928 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z666,Z4170,Z666,Z666⟩,⟨Z1464,(R Z5171 u109 109),Z1464,Z1464⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6182,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R Z3100 u128 128),(R Z7455 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R (R (R Z7852 u47 47) u64 64) u128 128),Z88⟩,⟨(R u4 Z984 4),Z4614,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,Z5408,Z1808,Z1808⟩,⟨Z2697,(R Z6558 u47 47),Z2697,Z2697⟩⟩,⟨⟨(R Z303 u15 15),Z3737,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1134,(R Z4766 u78 78),Z1134,Z1134⟩,⟨Z2022,(R Z5794 u109 109),Z2022,Z2022⟩,⟨(R u53 Z2808 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z3982 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1322,(R Z4888 u78 78),Z1322,Z1322⟩,⟨Z2217,Z5966,Z2217,Z2217⟩,⟨(R u121 Z2944 121),(R Z7119 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4236,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1508,Z5201,Z1508,Z1508⟩,⟨Z2472,Z6254,Z2472,Z2472⟩,⟨(R Z3206 u128 128),(R Z7528 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,(R Z4643 u109 109),Z1023,Z1023⟩,⟨(R u4 Z1838 4),(R Z5559 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2717,Z6666,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z345 4),Z3784,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1181 u95 95),(R Z4790 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u102 Z2057 102),(R Z5818 u109 109),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2846 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4021 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1377 91),Z5059,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4296,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1541 96),(R Z5285 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,(R (R Z7632 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3385,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z901,Z4416,Z901,Z901⟩,⟨(R u65 Z1698 65),Z5339,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6410,Z2634,Z2634⟩⟩,⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z1087,Z4690,Z1087,Z1087⟩,⟨(R u102 Z1957 102),(R Z5717 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2743 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3858,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1228 96),(R (R Z4851 u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2105 u42 42),Z5838,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2908,(R (R Z7026 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z654,(R Z4045 u78 78),Z654,Z654⟩,⟨(R u91 Z1429 91),Z5146,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2284 106),Z6122,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3052,(R (R Z7391 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3441,Z7801,(R u65 Z32 65)⟩,⟨(R u91 Z952 91),Z4551,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1771,(R Z5394 u109 109),Z1771,Z1771⟩,⟨Z2670,(R (R Z6492 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z250 u38 38),Z3716,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1118,Z4732,Z1118,Z1118⟩,⟨(R Z2002 u47 47),Z5745,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2780 117),(R Z6803 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3883,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1296,(R (R Z4876 u78 78) u109 109),Z1296,Z1296⟩,⟨(R u106 Z2186 106),Z5862,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2932 121),(R Z7073 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4184,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1473,Z5181,Z1473,Z1473⟩,⟨(R u79 Z2434 79),Z6206,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3104 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4623 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,Z5414,Z1816,Z1816⟩,⟨Z2701,(R (R Z6568 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z310,Z3742,Z310,Z310⟩,⟨Z1151,(R Z4773 u78 78),Z1151,Z1151⟩,⟨Z2027,Z5798,Z2027,Z2027⟩,⟨(R u53 Z2818 53),Z6899,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z3987 u78 78),Z546,Z546⟩,⟨Z1331,(R Z4892 u78 78),Z1331,Z1331⟩,⟨Z2222,Z5982,Z2222,Z2222⟩,⟨(R u57 Z2948 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4246,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1518,(R Z5227 u109 109),Z1518,Z1518⟩,⟨Z2489,Z6274,Z2489,Z2489⟩,⟨Z3211,(R Z7558 u47 47),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3586,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),Z4650,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5563 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3800,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R Z4794 u78 78),Z1195,Z1195⟩,⟨Z2062,(R Z5822 u109 109),Z2062,Z2062⟩,⟨Z2869,Z6976,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z586 68),(R Z4026 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5074,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R u57 Z3000 57),(R (R Z7256 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z811,Z4306,Z811,Z811⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5290 u109 109),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2560,Z6342,Z2560,Z2560⟩,⟨Z3333,(R (R Z7651 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7747 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z911,(R Z4522 u109 109),Z911,Z911⟩,⟨(R (R Z1734 u38 38) u42 42),Z5369,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2646,Z6430,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨(R u102 Z1969 102),(R Z5727 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2748 117),(R Z6776 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z4855 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z5845,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z658,Z4122,Z658,Z658⟩,⟨(R u96 Z1433 96),Z5163,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u46 Z2300 46),Z6146,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R Z3075 u64 64),Z7417,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3469,(R (R Z7822 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z961 91),Z4596,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1788,Z5398,Z1788,Z1788⟩,⟨Z2677,Z6514,Z2677,Z2677⟩⟩,⟨⟨(R u102 Z258 102),Z3722,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1123,(R Z4757 u78 78),Z1123,Z1123⟩,⟨Z2009,Z5750,Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3930,Z493,Z493⟩,⟨Z1303,(R (R Z4880 u78 78) u109 109),Z1303,Z1303⟩,⟨Z2191,Z5867,Z2191,Z2191⟩,⟨(R u121 Z2936 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4210,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1496 u95 95),Z5186,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2445 79),Z6226,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7500 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4630 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z5534 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,Z6630,Z2706,Z2706⟩⟩,⟨⟨(R u79 Z322 79),Z3758,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1162,(R Z4778 u78 78),Z1162,Z1162⟩,⟨Z2035,Z5806,Z2035,Z2035⟩,⟨(R u53 Z2822 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3996 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1337,(R Z4896 u78 78),Z1337,Z1337⟩,⟨Z2226,Z6006,Z2226,Z2226⟩,⟨(R u57 Z2955 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z771,Z4270,Z771,Z771⟩,⟨(R u96 Z1527 96),Z5261,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6292 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7575 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),Z4658,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),Z5568,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),(R Z4798 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u102 Z2068 102),(R Z5826 u109 109),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2880 u64 64),Z6990,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4031 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5085,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R u57 Z3011 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4390 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),Z5297,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3352,Z7673,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R Z7766 u47 47),(R u65 Z23 65)⟩,⟨Z916,Z4538,Z916,Z916⟩,⟨(R u102 Z1744 102),Z5383,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2660,Z6466,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1101,Z4718,Z1101,Z1101⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5731 u109 109),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2752 117),(R Z6784 u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R Z4868 u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2171 106),Z5850,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 Z662 46),Z4154,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1450,(R Z5167 u109 109),Z1450,Z1450⟩,⟨(R u46 Z2351 46),(R (R Z6166 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3092,(R (R Z7433 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3475,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4604,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,Z5402,Z1799,Z1799⟩,⟨Z2690,(R (R Z6532 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨Z281,Z3729,Z281,Z281⟩,⟨Z1127,(R Z4762 u78 78),Z1127,Z1127⟩,⟨Z2013,(R Z5790 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2788 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3963,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1313,(R Z4884 u78 78),Z1313,Z1313⟩,⟨(R Z2212 u47 47),Z5872,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2940 121),Z7093,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4226,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1500,Z5191,Z1500,Z1500⟩,⟨Z2454,Z6238,Z2454,Z2454⟩,⟨Z3158,(R (R Z7511 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3550,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),(R Z4638 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R Z5551 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2713,(R (R Z6650 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1177 u95 95),(R Z4782 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2052 u38 38),Z5813,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2836 117),Z6941,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4015 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1369 91),(R Z4900 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2233,(R (R Z6026 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z7191,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4286,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1533,(R Z5277 u109 109),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6306,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z7604 u64 64) u95 95) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3606,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z4670,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5573,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2734 53),Z6725,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3829,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1216 96),(R Z4819 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,(R Z5830 u109 109),Z2073,Z2073⟩,⟨(R Z2885 u64 64),(R (R Z7000 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z618,(R Z4036 u78 78),Z618,Z618⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5107 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2269 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3028 121),Z7297,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z882,Z4398,Z882,Z882⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5309,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2608,Z6370,Z2608,Z2608⟩,⟨Z3359,(R (R Z7687 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3380,(R (R Z7717 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z895,Z4411,Z895,Z895⟩,⟨(R u1 Z1663 1),Z5336,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6394,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z172 68),Z3633,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1070,Z4683,Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z5584,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6736,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3839,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z4824 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2097 57),(R Z5835 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2904,(R (R Z7021 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z639 79),(R Z4042 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5114,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2280 106),Z6110,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z3039 121),(R (R Z7361 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z29 65)⟩,⟨(R Z942 u27 27),Z4548,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5391 u109 109),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2666,(R (R Z6489 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z225,Z3694,Z225,Z225⟩,⟨Z1114,Z4727,Z1114,Z1114⟩,⟨Z1984,Z5741,Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3880,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1280 121),(R Z4873 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5859,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2929 57),Z7070,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4174,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1469,Z5174,Z1469,Z1469⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),Z6186,(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨(R Z3101 u128 128),(R Z7456 u95 95),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),Z4616,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z5409,Z1813,Z1813⟩,⟨Z2698,Z6562,Z2698,Z2698⟩⟩,⟨⟨Z304,Z3738,Z304,Z304⟩,⟨Z1135,(R Z4767 u78 78),Z1135,Z1135⟩,⟨Z2024,(R Z5795 u109 109),Z2024,Z2024⟩,⟨(R u53 Z2809 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z3984 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1325,(R Z4889 u78 78),Z1325,Z1325⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨(R u121 Z2945 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4238,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1509,Z5204,Z1509,Z1509⟩,⟨(R (R Z2479 u47 47) u64 64),Z6266,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7530 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3581,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),(R Z4644 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),(R Z5560 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2718,(R (R Z6670 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z346 4),Z3786,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R (R Z4791 u78 78) u109 109),Z1182,Z1182⟩,⟨(R u102 Z2058 102),(R Z5819 u109 109),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2847 117),(R Z6968 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4022 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1381 91),Z5064,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u121 Z2981 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4298,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1544,(R Z5286 u109 109),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,(R (R Z7642 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,(R (R Z7732 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z903,Z4418,Z903,Z903⟩,⟨(R u65 Z1700 65),(R Z5365 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6414 u95 95),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨(R u102 Z1962 102),Z5718,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2744 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1231,(R Z4852 u78 78),Z1231,Z1231⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5839,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2909 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z655,(R Z4046 u78 78),Z655,Z655⟩,⟨(R u91 Z1430 91),(R Z5157 u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2285,Z6126,Z2285,Z2285⟩,⟨Z3072,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3443,(R Z7809 u47 47),(R u65 Z33 65)⟩,⟨(R u91 Z954 91),(R Z4590 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1773,(R Z5395 u109 109),Z1773,Z1773⟩,⟨Z2671,Z6494,Z2671,Z2671⟩⟩,⟨⟨(R Z251 u38 38),Z3718,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1119,(R Z4751 u78 78),Z1119,Z1119⟩,⟨(R Z2003 u47 47),Z5746,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2781 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u106 Z476 106),Z3884,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1299,(R (R Z4877 u78 78) u109 109),Z1299,Z1299⟩,⟨(R (R u106 Z2187 106) u110 110),Z5864,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2933 121),Z7075,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4186,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1479,Z5182,Z1479,Z1479⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7482 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4624 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z5415,Z1817,Z1817⟩,⟨Z2703,(R Z6594 u95 95),Z2703,Z2703⟩⟩,⟨⟨(R u79 Z315 79),Z3745,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1156,(R Z4775 u78 78),Z1156,Z1156⟩,⟨Z2028,Z5800,Z2028,Z2028⟩,⟨(R u53 Z2819 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3988 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1334,(R Z4893 u78 78),Z1334,Z1334⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u57 Z2950 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4248,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1519,Z5229,Z1519,Z1519⟩,⟨Z2498,(R Z6282 u47 47),Z2498,Z2498⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7560 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3587,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),Z4652,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1857 68),(R Z5564 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),(R Z6702 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R Z4795 u78 78),Z1198,Z1198⟩,⟨Z2064,(R Z5823 u109 109),Z2064,Z2064⟩,⟨Z2871,(R Z6979 u47 47),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z587 68),(R Z4027 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5080 u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5291 u109 109),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2576,(R (R Z6346 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3337,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R (R Z7753 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z913,Z4526,Z913,Z913⟩,⟨(R Z1736 u42 42),Z5370,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,(R Z6438 u47 47),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z206 65),Z3680,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1095,Z4704,Z1095,Z1095⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5728 u109 109),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2749 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4856 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),Z5846,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z7042,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4124,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u96 Z1438 96),Z5164,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u46 Z2302 46),Z6150,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3076,Z7418,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3470,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z4598,Z966,Z966⟩,⟨Z1789,Z5399,Z1789,Z1789⟩,⟨Z2679,(R Z6522 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u102 Z264 102),Z3725,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1124,(R Z4759 u78 78),Z1124,Z1124⟩,⟨Z2010,Z5751,Z2010,Z2010⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3950,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1305,(R (R Z4881 u78 78) u109 109),Z1305,Z1305⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u121 Z2937 121),Z7085,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4220,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1497 u95 95),Z5188,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2446 79),(R (R Z6230 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7502,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3534,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R Z4632 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5535,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,Z6634,Z2707,Z2707⟩⟩,⟨⟨(R u79 Z327 79),Z3760,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1165,(R Z4779 u78 78),Z1165,Z1165⟩,⟨Z2036,Z5807,Z2036,Z2036⟩,⟨(R u117 Z2833 117),Z6934,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4005 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1338,(R Z4897 u78 78),Z1338,Z1338⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨(R u121 Z2973 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4272,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1528 96),Z5264,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6294,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z3237 u47 47),(R (R Z7577 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4660,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z5570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3826,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1210 96),(R Z4815 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 Z2070 102),(R Z5827 u109 109),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2881 u64 64),(R (R Z6991 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z595,(R Z4032 u78 78),Z595,Z595⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨(R Z2264 u42 42),Z6082,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3013 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4392 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1649 96),Z5301,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2601,Z6358,Z2601,Z2601⟩,⟨Z3353,(R (R Z7677 u64 64) u128 128),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z917,Z4540,Z917,Z917⟩,⟨(R u106 Z1746 106),Z5386,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2661,Z6470,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z213 65),Z3689,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1105,Z4720,Z1105,Z1105⟩,⟨(R (R u102 Z1975 102) u110 110),Z5733,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2753,Z6786,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4869 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2176 106),Z5852,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2922 57),Z7056,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z663,(R Z4158 u109 109),Z663,Z663⟩,⟨Z1453,(R Z5168 u109 109),Z1453,Z1453⟩,⟨(R u46 Z2352 46),Z6170,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3094,(R (R Z7443 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,(R (R Z7842 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z5404,Z1802,Z1802⟩,⟨Z2693,Z6542,Z2693,Z2693⟩⟩,⟨⟨Z291,Z3732,Z291,Z291⟩,⟨Z1128,(R Z4763 u78 78),Z1128,Z1128⟩,⟨Z2014,(R Z5791 u109 109),Z2014,Z2014⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6867,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3967,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1314,(R Z4885 u78 78),Z1314,Z1314⟩,⟨(R Z2214 u47 47),Z5954,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2941 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4228,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,Z5192,Z1505,Z1505⟩,⟨(R u46 Z2465 46),Z6242,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u46 Z3178 46),(R Z7513 u95 95),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3563,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1015 68),(R Z4639 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2714,(R (R Z6652 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z339 4),Z3776,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R Z4783 u78 78),Z1178,Z1178⟩,⟨(R Z2053 u38 38),Z5814,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2843 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4016 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R Z4901 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2234,(R (R Z6028 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z7197,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4290,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1535,Z5278,Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6310,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7618,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3611,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z4674,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),Z5575,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3830,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1217 96),(R Z4820 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,(R Z5831 u109 109),Z2076,Z2076⟩,⟨Z2891,(R Z7007 u95 95),Z2891,Z2891⟩⟩,⟨⟨Z619,(R Z4038 u78 78),Z619,Z619⟩,⟨(R Z1418 u27 27),Z5108,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2270 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7304 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z885,Z4400,Z885,Z885⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5310,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2609,Z6374,Z2609,Z2609⟩,⟨Z3372,(R Z7688 u95 95),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3382,(R (R Z7722 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z897,Z4412,Z897,Z897⟩,⟨(R u1 Z1674 1),Z5337,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R (R Z6398 u64 64) u128 128),Z2632,Z2632⟩⟩,⟨⟨(R u68 Z173 68),Z3635,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,Z4686,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5585,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z6738,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3840,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z4825 u78 78),Z1224,Z1224⟩,⟨(R u57 Z2100 57),(R Z5836 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2906 u128 128),Z7022,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4043 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5140 u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2281 106),Z6114,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3428,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z945 91),Z4549,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1765,(R Z5392 u109 109),Z1765,Z1765⟩,⟨Z2667,(R (R Z6490 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z228,Z3696,Z228,Z228⟩,⟨Z1116,Z4729,Z1116,Z1116⟩,⟨(R Z1998 u47 47),Z5742,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),Z6796,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3881,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨(R (R u106 Z2184 106) u110 110),Z5860,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2930 121),Z7071,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u46 Z668 46),Z4178,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1471,Z5176,Z1471,Z1471⟩,⟨Z2432,Z6190,Z2432,Z2432⟩,⟨Z3102,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),Z4618,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z5411,Z1814,Z1814⟩,⟨Z2699,(R (R Z6565 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R Z306 u15 15),Z3739,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1137,(R Z4768 u78 78),Z1137,Z1137⟩,⟨Z2025,Z5796,Z2025,Z2025⟩,⟨(R u53 Z2810 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z3985 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1326,(R Z4890 u78 78),Z1326,Z1326⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨Z2946,(R Z7128 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z753 79),Z4242,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1510,Z5205,Z1510,Z1510⟩,⟨Z2485,Z6270,Z2485,Z2485⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R (R Z7538 u64 64) u95 95) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3583,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),(R Z4646 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R Z5561 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z6678 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3787,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1183,(R Z4792 u78 78),Z1183,Z1183⟩,⟨(R u102 Z2059 102),(R Z5820 u109 109),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2848 117),Z6969,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4023 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1387 91),(R Z5065 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4302,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1551 u78 78),(R Z5288 u109 109),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3325,(R Z7649 u47 47),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u1 Z16 1)⟩,⟨Z905,Z4420,Z905,Z905⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨Z2639,Z6422,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3647,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1090,Z4694,Z1090,Z1090⟩,⟨(R u102 Z1963 102),Z5723,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2745 117),Z6764,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z4853 u78 78),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5841,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2910 u128 128),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4047 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u96 Z1431 96),Z5158,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2287,Z6130,Z2287,Z2287⟩,⟨(R Z3073 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3445,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z956,(R Z4592 u109 109),Z956,Z956⟩,⟨Z1782,(R Z5396 u109 109),Z1782,Z1782⟩,⟨Z2673,Z6506,Z2673,Z2673⟩⟩,⟨⟨(R Z253 u38 38),Z3719,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1121,(R Z4752 u78 78),Z1121,Z1121⟩,⟨Z2007,Z5748,Z2007,Z2007⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6826 u47 47),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3885,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1300,(R (R Z4878 u78 78) u109 109),Z1300,Z1300⟩,⟨(R (R u106 Z2188 106) u110 110),Z5865,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2934 121),Z7077,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4190,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1481,Z5183,Z1481,Z1481⟩,⟨(R u79 Z2436 79),Z6214,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4626 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5416,Z1818,Z1818⟩,⟨Z2704,(R (R Z6626 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u79 Z316 79),Z3746,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1158,(R (R Z4776 u78 78) u109 109),Z1158,Z1158⟩,⟨Z2029,Z5801,Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3993 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1335,(R Z4894 u78 78),Z1335,Z1335⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4250,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1520,Z5233,Z1520,Z1520⟩,⟨(R (R Z2501 u110 110) u128 128),Z6286,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z3233 u64 64),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),Z4654,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1859 68),(R Z5565 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3803,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z4796 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2065,(R Z5824 u109 109),Z2065,Z2065⟩,⟨Z2875,Z6980,Z2875,Z2875⟩⟩,⟨⟨(R u68 Z589 68),(R Z4028 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1391 91),Z5081,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,Z6062,Z2248,Z2248⟩,⟨(R u57 Z3002 57),(R (R Z7277 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1643 96),Z5294,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2581,(R (R Z6348 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3341,(R (R Z7666 u64 64) u128 128),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R (R Z7758 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z914,Z4528,Z914,Z914⟩,⟨(R (R Z1738 u38 38) u42 42),Z5371,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2658,Z6442,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z207 65),Z3682,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5729 u109 109),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2750 117),Z6781,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z4857 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),Z5848,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),Z7048,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z660,Z4126,Z660,Z660⟩,⟨(R u96 Z1439 96),(R Z5165 u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u46 Z2304 46),(R Z6158 u47 47),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3086,Z7428,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3471,(R (R Z7832 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨Z1793,Z5400,Z1793,Z1793⟩,⟨Z2681,Z6526,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z270 102),Z3726,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1125,(R (R Z4760 u78 78) u109 109),Z1125,Z1125⟩,⟨Z2011,Z5752,Z2011,Z2011⟩,⟨(R u117 Z2786 117),(R Z6845 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3954,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1309,(R (R Z4882 u78 78) u109 109),Z1309,Z1309⟩,⟨Z2199,Z5869,Z2199,Z2199⟩,⟨(R u121 Z2938 121),(R Z7086 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4222 u109 109),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1498,Z5189,Z1498,Z1498⟩,⟨(R u79 Z2447 79),(R (R Z6232 u64 64) u128 128),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7509 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3540,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1010 68),(R Z4634 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5538,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2709,(R Z6642 u47 47),Z2709,Z2709⟩⟩,⟨⟨Z330,Z3762,Z330,Z330⟩,⟨Z1174,(R Z4780 u78 78),Z1174,Z1174⟩,⟨Z2038,Z5809,Z2038,Z2038⟩,⟨(R u117 Z2834 117),(R Z6937 u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4008 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1339,(R Z4898 u78 78),Z1339,Z1339⟩,⟨Z2230,(R Z6018 u47 47),Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4278,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1530 96),Z5266,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2505 u128 128),Z6298,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4666,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z5571,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3827,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1212,(R Z4817 u78 78),Z1212,Z1212⟩,⟨(R u102 Z2071 102),(R Z5828 u109 109),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2883 u64 64),(R Z6998 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z599,(R Z4034 u78 78),Z599,Z599⟩,⟨Z1409,Z5087,Z1409,Z1409⟩,⟨(R Z2266 u42 42),(R Z6090 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),(R (R Z7292 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z859,Z4394,Z859,Z859⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5305,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2602,Z6362,Z2602,Z2602⟩,⟨Z3355,(R (R Z7681 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R (R Z7768 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),Z4545,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5387,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2662,Z6474,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z214 65),Z3690,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,Z4721,Z1108,Z1108⟩,⟨(R (R u102 Z1976 102) u110 110),Z5734,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u53 Z2754 53),Z6787,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4870 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2177 106),Z5855,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2926 57),Z7058,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z664,Z4162,Z664,Z664⟩,⟨Z1455,(R Z5169 u109 109),Z1455,Z1455⟩,⟨(R u46 Z2358 46),Z6174,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3098,(R (R Z7452 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,(R Z7846 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4610,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,Z5405,Z1803,Z1803⟩,⟨Z2694,Z6546,Z2694,Z2694⟩⟩,⟨⟨Z297,Z3733,Z297,Z297⟩,⟨Z1129,(R Z4764 u78 78),Z1129,Z1129⟩,⟨Z2016,(R Z5792 u109 109),Z2016,Z2016⟩,⟨Z2806,(R (R Z6868 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z526 79),(R Z3978 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1317,(R Z4886 u78 78),Z1317,Z1317⟩,⟨(R Z2215 u47 47),Z5958,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2942 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4230,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1506,Z5194,Z1506,Z1506⟩,⟨(R u46 Z2467 46),Z6246,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3180 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z4641 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6654,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z3778,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1179 u95 95),(R Z4785 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R Z6956 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4018 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1375 91),(R Z4902 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4291,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1537 96),Z5281,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6314 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3263 u95 95),(R (R Z7622 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3613,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z4676,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5579,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2737 117),Z6732,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3833,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R Z4821 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2081,(R Z5832 u109 109),Z2081,Z2081⟩,⟨Z2895,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z620 u15 15),(R Z4039 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5111,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2271 106),Z6102,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),(R (R Z7306 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z887,Z4406,Z887,Z887⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5312,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2610,Z6378,Z2610,Z2610⟩,⟨Z3373,(R Z7694 u47 47),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38125 ok38125)
