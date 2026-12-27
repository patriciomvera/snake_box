import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s30634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 7674728343549600366652) (lf 57349)) (node (lf 125355399856260) (lf 1143993478645252112) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377215173) (lf 900822184887795752) (lf 125908377215173) (lf 125908377215173)) (node (lf 843843) (lf 8707502790911056789516) (lf 843843) (lf 843843))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 59927477723149) (lf 116553869918232) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306155323595) (lf 8855392014166615818286) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 846764700405825550) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581174406) (lf 13086670872) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 954876376337989656) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858284177) (lf 9371900864724097204300) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372022478413690945710) (lf 1044926383753330726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 13691805772) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1080980466318344220) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 9002650693891923230728) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 8781505953182282924068) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1204363) (lf 3211569) (lf 8781713142954398154832) (lf 1204363)) (node (lf 22542605918217) (lf 1080943082922639376) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1144030862041055272) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 882793497290637324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 102258474024984) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 131953878499386) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 7010609502809062080526) (lf 7584194637) (lf 7584194637))) (node (node (lf 10035389090457605750792) (lf 112163272884252) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 3624206364) (lf 62125695688721) (lf 62125695688721)) (node (lf 8855446076609906966672) (lf 1004406080392364044) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584161873) (lf 1044931881311469616) (lf 7584161873) (lf 7584161873))) (node (node (lf 12550627475) (lf 900827140340645946) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 95668115193886) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 6493992579054663139336) (lf 1810587) (lf 1810587)) (node (lf 140204578824383) (lf 8560136018197622521894) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630814725) (lf 3162431) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 102264245534736) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906181) (lf 7527172396562072010796) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 6936741460621285212172) (lf 15906676933) (lf 15906676933))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994343) (lf 837765192095219736) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 131955623329876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 846764700808478740) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559501) (lf 107214061027368) (lf 114910844559501) (lf 114910844559501)) (node (lf 16174686381) (lf 900815587817930780) (lf 16174686381) (lf 16174686381)) (node (lf 8117540287063797563540) (lf 950363987596787772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919390896) (lf 1071961175657136190) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88521357582479) (lf 1144026468625399884) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325103) (lf 8855274911780210950174) (lf 12819325103) (lf 12819325103)) (node (lf 761941) (lf 8707628889501600137224) (lf 761941) (lf 761941)) (node (lf 3293449) (lf 7674692304856976687146) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 8855364976076177129488) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893214411) (lf 837765192095285294) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 7674692288364302270476) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 89619861667856) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169870) (lf 112155286749208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395977) (lf 9371846811632964010042) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 8707709960891962720276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 13087653934) (lf 1220629) (lf 1220629)) (node (lf 65425170161703) (lf 102258474139676) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728711) (lf 6493884492663606050824) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 8781415881189735350308) (lf 2023655) (lf 2023655))) (node (node (lf 352291) (lf 954842291477086224) (lf 352291) (lf 352291)) (node (lf 1548465) (lf 900815587817930792) (lf 1548465) (lf 1548465)) (node (lf 1826975) (lf 7231979435594699227144) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 9002857881465015205936) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 9002893916859104002108) (lf 155659)) (node (lf 88858040197222780681601030) (lf 711647909585862672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 918844280247222312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 6936642381429482881036) (lf 1925349) (lf 1925349))) (node (node (lf 109960357789828) (lf 3440987) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 86864103194648) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 9372026949020989390894) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 6936714440123032567822) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 116561319460888) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458745999) (lf 1144046255204073496) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556937) (lf 9371900865823608832078) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 792727003643379754) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 15033720928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 783713199668396062) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 7674512142180183867400) (lf 1777865) (lf 1777865)) (node (lf 1007677) (lf 6494019617145101828134) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 95669054717996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3178861) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884109) (lf 131948911853592) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 123158724870216) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 8707709957593427836942) (lf 7315497005) (lf 7315497005))) (node (node (lf 97316511015053) (lf 123158389325852) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695639569) (lf 123151745089564) (lf 62125695639569) (lf 62125695639569)) (node (lf 942163) (lf 950356289404665892) (lf 942163) (lf 942163)) (node (lf 132507192107217) (lf 846774597218435122) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478020865789331144716) (lf 1008913531397734458) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576148511) (lf 102265185058846) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403)) (node (lf 1148553160883421374) (lf 8781505954281794551846) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 116557896908816) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 9371873825534146887724) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 8781415867995595816972) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891648401540) (lf 3391869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61027123601455) (lf 1080959575597105176) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092016033906830) (lf 139654083887216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574767) (lf 1062937482922655764) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6493974569610265067656) (lf 109964249595944) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 1008901980485435420) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 1044957721713770556) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1071986464424575084) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191075032088930599054) (lf 1144037463741677664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9371846796239801221150) (lf 17114325167) (lf 17114325167)) (node (lf 761885) (lf 7674638242969750470664) (lf 761885) (lf 761885)) (node (lf 3293453) (lf 9002857878166480322602) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 10134610055) (lf 10134610055)) (node (lf 33538124898317) (lf 9371954874934276915216) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 8264979110216524578862) (lf 13893197963) (lf 13893197963)) (node (lf 62129453998121) (lf 9002857861673805905932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403519221931) (lf 927843783054671896) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750395921) (lf 8855392020763685584954) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735727) (lf 765702107344224292) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981046450943836164) (lf 918841538044854318) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503480342) (lf 1080966172666970140) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023623) (lf 8781280757807751200776) (lf 2023623) (lf 2023623)) (node (lf 2023657) (lf 8560081973902582349860) (lf 2023657) (lf 2023657))) (node (node (lf 1400995) (lf 711647907975233552) (lf 1400995) (lf 1400995)) (node (lf 104466222547104) (lf 1080959575597105192) (lf 104466222547104) (lf 104466222547104)) (node (lf 123709890896033) (lf 8707800026287440527368) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 8707908134668730171440) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 8707908141265799938108) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 783705503087001616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1080973869248479272) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8781316788803793485836) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125925) (lf 86865042718744) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 15033172022) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 6936723447322287325198) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 107212987154460) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 10603446300) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 846751502306869256) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913457) (lf 1044928582776586282) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056275853246472) (lf 17046683683) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9224227824150619963546) (lf 927828389891735582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 679963) (lf 765699906710355976) (lf 679963) (lf 679963)) (node (lf 892989) (lf 6936768496512700645414) (lf 892989) (lf 892989)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 6862972500923845558288) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 112161729380396) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 8560027917512914272268) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136196747268) (lf 3342701) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 837764092583575576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028197523471) (lf 123158993305676) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 7674728318260832927758) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114908697059465) (lf 13087522846) (lf 114908697059465) (lf 114908697059465)) (node (lf 11216124826914795126800) (lf 94561624227868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 1062965521542905892) (lf 1728659) (lf 1728659)) (node (lf 132507191877809) (lf 936852087324147772) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164998020038557708) (lf 927851487487967304) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216705567) (lf 116558836432926) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 7010510420318724866056) (lf 2056347) (lf 2056347)) (node (lf 925793) (lf 6936768498711723900970) (lf 925793) (lf 925793)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810658) (lf 837748699420868624) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8560226109437932765320) (lf 102266258800686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 7674638245168773726220) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810471) (lf 13422362648) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 1008918473160097846) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438094895) (lf 6936723450620822208532) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 139651063988264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11289920815357025861650) (lf 12482723868) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778311) (lf 1062972120223285308) (lf 778311) (lf 778311)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140077751713934) (lf 774698303697911824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 9371873817837565493278) (lf 140200551866527) (lf 140200551866527)) (node (lf 123160135106764) (lf 7674647250169005228040) (lf 123160135106764) (lf 123160135106764)) (node (lf 3375377) (lf 8781713122063677227050) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 94560953008152) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8855337970971087274030) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960214593576) (lf 8707908114877520871436) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96217938911371) (lf 918841536031588368) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 1144016568389681176) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 8265060189303468556360) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 855774099891798052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 116558232961156) (lf 1144021519413788718) (lf 116558232961156) (lf 116558232961156)) (node (lf 33539064487979) (lf 927853678659469340) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 6124958618387998687240) (lf 1777753) (lf 1777753)) (node (lf 135256306680024) (lf 7010609514903689986084) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10773096719422698307588) (lf 9663905808) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663171) (lf 13422362664) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 8781713103371979554824) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440927) (lf 8707709977384637136946) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 9003074060844199149628) (lf 1138823)) (node (lf 1035923583015338118) (lf 918813493921382416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 1144026463994478632) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 792721504743063564) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 1144001175226662936) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 112162668904506) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 6936768483318561112078) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 10939187228) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189365801) (lf 1008893184392282140) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178546321) (lf 87970326142988) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 801737501433020464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 116561319460918) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 774706000950558750) (lf 4094124077) (lf 4094124077)) (node (lf 1827037) (lf 882793497022201864) (lf 1827037) (lf 1827037)) (node (lf 8523833455) (lf 7010564480006927826982) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622626) (lf 8264925050528321617936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 6494001588452941152268) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189349415) (lf 954857684640038936) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 123159127523406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 738678309751390228) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524526737) (lf 1080958476085461020) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762089264516544363790356) (lf 950362887279837232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 1098981673909780540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 927853686511222860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216607263) (lf 900806791724974110) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 6936777505910978658346) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855274904083629555728) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 116559910174766) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9002803818478277361676) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 107212047581200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 15033171992) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523123217) (lf 1144037459110920246) (lf 44535523123217) (lf 44535523123217)) (node (lf 110621361578709332299202606) (lf 7010609506107596963860) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 878304193461829676) (lf 10403094675) (lf 10403094675)) (node (lf 133052920774802) (lf 14227767324) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777875) (lf 1099000917242314812) (lf 1777875) (lf 1777875)) (node (lf 7986896951) (lf 7010528450110397169700) (lf 7986896951) (lf 7986896951))) (node (node (lf 15100813457) (lf 837748699420622864) (lf 15100813457) (lf 15100813457)) (node (lf 12819341473) (lf 11543085096) (lf 12819341473) (lf 12819341473)) (node (lf 778271) (lf 8560136001704948105224) (lf 778271) (lf 778271)) (node (lf 3522833) (lf 7674692308155511570480) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 102258473926680) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 9371864819434403758126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388489) (lf 8781316789903305113614) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 6420178585566483398790) (lf 13086556184) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 1080973869248479256) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595533) (lf 8855365006862502707272) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017710) (lf 792724804620124198) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2080579607) (lf 12483584058) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559979) (lf 1008919572671741980) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 7231763262812585050120) (lf 6510288969) (lf 6510288969)) (node (lf 8523833403) (lf 8707709969688055742500) (lf 8523833403) (lf 8523833403))) (node (node (lf 10773348923200854310916) (lf 918813493921284112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115941660810297348) (lf 15033172008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 6272532573176966791180) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 8560145037491505184828) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8560172059089269456956) (lf 155653)) (node (lf 1026915284114751620) (lf 6346391609265000529936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 918836583665713192) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 720657313635139596) (lf 942187) (lf 942187))) (node (node (lf 79174032212100) (lf 3473751) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307651596) (lf 123151744991256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 9371900848231422787630) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 855771899660582926) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574514024582) (lf 107214866432024) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 1080977167783411736) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353743) (lf 8855446073854818779212) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 1062940782262845478) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 13826023502) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 1080987063388209180) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 720657313366704136) (lf 1777877) (lf 1777877)) (node (lf 16846250171) (lf 8707800041680603316260) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 1143993478645350416) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 1080987063388209192) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 1062937482385784844) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 112155286634520) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 139650460008506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 7231970431693979353102) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035389090457605734408) (lf 116559171977244) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 26941055115281) (lf 109955994943516) (lf 26941055115281) (lf 26941055115281)) (node (lf 8855446076609906933904) (lf 950362885400789012) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584161841) (lf 1062946279820984368) (lf 7584161841) (lf 7584161841))) (node (node (lf 12550627467) (lf 918841538850160698) (lf 12550627467) (lf 12550627467)) (node (lf 12685099180) (lf 7822203200455068467230) (lf 12685099180) (lf 12685099180)) (node (lf 1827019) (lf 6936714436824497684488) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 8707709970787567370278) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664843) (lf 109960827043856) (lf 96218878664843) (lf 96218878664843)) (node (lf 128106595131529) (lf 7600959372857044434988) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 7010528436916257636364) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 900815587817930776) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 139652204838996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994217999302828) (lf 855771900063236116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114909770817673) (lf 1335336) (lf 114909770817673) (lf 114909770817673)) (node (lf 132503030833297) (lf 918829986595848220) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 950367286131720252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 1062957274937262148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 105014166282383) (lf 1080980466318344227) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 9371783745845017919518) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 6936768480020026228744) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 8560136020396645777450) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898341) (lf 9371873810140984098832) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 7379535394676855488558) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8560136003903971360780) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 107212047712272) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524510375) (lf 116553870131224) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418185) (lf 8265060181606887161914) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058063) (lf 8781496937186935144468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 15944596496403) (lf 107214061092910) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437260579116744491030) (lf 123151745204252) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023635) (lf 6936606350433440595976) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 6936768495413189017636) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 1008885487810838544) (lf 417827) (lf 417827)) (node (lf 1548449) (lf 927837185984806952) (lf 1548449) (lf 1548449)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 8707718983484380266544) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8560226102284798001212) (lf 548883)) (node (lf 88859811120685952419553314) (lf 6862900443329807499280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 927851479636181032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 7010429357724455305228) (lf 1990885) (lf 1990885))) (node (node (lf 109960827576454) (lf 3539291) (lf 109960827576454) (lf 109960827576454)) (node (lf 130304007577771) (lf 774706000279355416) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 12482723894) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 7010501416418004992014) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 123158389325848) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 86864103194652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 8855446078252865290324) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 846770199171924010) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275853262868) (lf 15033983072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7010609527555859234970) (lf 10603528222) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761931) (lf 8781316786604770230280) (lf 761931) (lf 761931)) (node (lf 8255283261) (lf 6936741474914936373286) (lf 8255283261) (lf 8255283261)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 9371720687753653223440) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 11543167020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 6567779557548658819084) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3195245) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 139646432772120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 131954818023496) (lf 44535523139599) (lf 44535523139599)) (node (lf 110016382146554406048989228) (lf 8781496933888400261134) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059469) (lf 131954482479132) (lf 114908697059469) (lf 114908697059469)) (node (lf 11215841098488869093392) (lf 131948911853596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 1004399484933111844) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 1062947379332612146) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10478164980977407000588) (lf 1080971125435793466) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705591) (lf 109961766567966) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 6272640657369000624136) (lf 1728667) (lf 1728667)) (node (lf 1040497) (lf 9002866883166711824422) (lf 1040497) (lf 1040497)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 123154966773776) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107668906121) (lf 9371900847131911159852) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 6936768482219049484300) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 1144009971319816216) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1008908577555300406) (lf 1712209) (lf 1712209)) (node (lf 62129856700463) (lf 1071944682177413140) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638247921714299016) (lf 123156241842216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11289668611578869858322) (lf 1080959575597105180) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 729111) (lf 1062952873400885308) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 6494001601647080685604) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 8855355976573503766558) (lf 17114325151) (lf 17114325151)) (node (lf 15101305045) (lf 8560081958509419560968) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 8707718980185845383210) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723179) (lf 9372026932528314974224) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 8855274920576303972398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040680) (lf 8707718963693170966540) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938927759) (lf 107212047826960) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 954865381221548056) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 9371900854828492554298) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191861423) (lf 792723705108496420) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10000416900) (lf 954870335063883822) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 918844280247222300) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 9002641686692668473352) (lf 1630359) (lf 1630359)) (node (lf 2007273) (lf 8707655926492527198244) (lf 2007273) (lf 2007273))) (node (node (lf 1466531) (lf 79167521783824) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1144009971319816232) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 8781587002582412951560) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522845) (lf 8781695110963702595632) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 8781695117560772362300) (lf 1204357)) (node (lf 127005338427527) (lf 9664004112) (lf 127005338427527) (lf 127005338427527)) (node (lf 5302198343) (lf 1144024264971190312) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 738678309214519308) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 900806791724777496) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 16107044918) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 8560036925811680657422) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 107214061027356) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 86865042718748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 1004406080123928584) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211025) (lf 1062942981286101034) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269787) (lf 17046986878) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1080950779504033822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 792721504474628104) (lf 614427) (lf 614427)) (node (lf 7852630077) (lf 7010555472807673069606) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 7379481334988652527632) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 116559775957036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 8707601870102859120652) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 900814488306286616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 131955086458956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 8781532962685419290638) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773263) (lf 878304192522305566) (lf 97317584773263) (lf 97317584773263)) (node (lf 11216124826914795094032) (lf 900814488306286620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1744981) (lf 1062972118612672548) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1044938478381236284) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 34638307647519) (lf 123155906297886) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 7010555475006696325162) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 927820693310455824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 109962840309806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 8560081960708442816524) (lf 7986864231) (lf 7986864231))) (node (node (lf 43432789811215) (lf 3441023) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743823) (lf 13690830872) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 1144026463994478646) (lf 44535523155985) (lf 44535523155985)) (node (lf 110621361578709332567834670) (lf 6936741465019331723284) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 13422362652) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 1071972722408276028) (lf 581655) (lf 581655)) (node (lf 16443662549) (lf 6494019616045590200356) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805829777) (lf 783705503086870544) (lf 10805829777) (lf 10805829777)) (node (lf 1144019321196232862) (lf 8855392005370522796062) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 794719) (lf 7010609499510527197192) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 6936777509209513541680) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 95660598853656) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 9371846805035894243374) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 8781713105571002810380) (lf 16175145191) (lf 16175145191))) (node (node (lf 96217938911367) (lf 1080971122617221136) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458762415) (lf 918844280247222296) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901283135817486237712) (lf 8855355999663247949896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203773452463) (lf 1062939682751217700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558232961156) (lf 1335350) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115755) (lf 1008918473160097820) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 6272532570977943535624) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 7231970443788607258660) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923201055662114) (lf 79168461307920) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1613893) (lf 13690830888) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 9003074032256896827400) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473695) (lf 8707718984583891894322) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 8781713133058793504830) (lf 1204359)) (node (lf 126455045701766) (lf 927820693310341136) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893165191) (lf 954876376337989672) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 801728703997820940) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 95660598951960) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 113262180548666) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 7010555459613533536270) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 13086670876) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 26941189365777) (lf 1080950779503951900) (lf 26941189365777) (lf 26941189365777)) (node (lf 132506252353681) (lf 1004392886252634124) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695729) (lf 846773497706807344) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579283) (lf 123158389325878) (lf 10671579283) (lf 10671579283)) (node (lf 4094124061) (lf 7379472335485979164702) (lf 4094124061) (lf 4094124061)) (node (lf 1810643) (lf 936836692550746120) (lf 1810643) (lf 1810643)) (node (lf 8523800687) (lf 7010609516003201613862) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8855220860888101011472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 918828887084285996) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 6936723446222775697420) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994347) (lf 1080958476085461016) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858267791) (lf 131955220676686) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152620) (lf 747685509006147604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697043081) (lf 1008913529518686238) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702673) (lf 1144008871808172060) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 1004406082808283184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 936853186835775550) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10551960982613777367054) (lf 954875282128011340) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11732696719070832541742) (lf 954849988058726430) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 794717) (lf 6936741458422261956616) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 9371783738148436525072) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 123156980039726) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 6936777489418304241676) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723237347941498886) (lf 107212047613968) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585063) (lf 16107044888) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192783) (lf 7822320309438543102010) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 7231970434992514236436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 918841537910636588) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 15033171996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777863) (lf 5239505895649074839560) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 7674611236765148987428) (lf 8523800631) (lf 8523800631))) (node (node (lf 123156108132496) (lf 900799095143333904) (lf 123156108132496) (lf 123156108132496)) (node (lf 1564849) (lf 11677319208) (lf 1564849) (lf 1564849)) (node (lf 1843423) (lf 8707709954294892953608) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 8560136023695180660784) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 109955994845208) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 7822347324439237607470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638241481) (lf 738678309348737038) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600770206283894702214) (lf 107214061027352) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384971431) (lf 1144024264971190296) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858316945) (lf 8855392028460266979400) (lf 114912858316945) (lf 114912858316945)) (node (lf 8855513644349823500462) (lf 846768000148668454) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 13087752250) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 1080977167783411740) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 7674485120582419595272) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 8781496945983028166692) (lf 17114816755) (lf 17114816755))) (node (node (lf 94569074278532) (lf 927820693310242832) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926681115943859833552900) (lf 16107044904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 6493893502061884063756) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 8707718990081450033212) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 8707746011679214305340) (lf 90119)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 927843783054671912) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 131948911755288) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8855446057362144362542) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1071944681774759950) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 109964249595928) (lf 1187857) (lf 1187857)) (node (lf 131404458746023) (lf 1080980466318344216) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085573265) (lf 9372026965513663807564) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 1071947981517602854) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86871553228934) (lf 14228414548) (lf 86871553228934) (lf 86871553228934)) (node (lf 138001528610987) (lf 1144037459110920220) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272265) (lf 6493920521460625080328) (lf 15101272265) (lf 15101272265)) (node (lf 1144052310303654074) (lf 8707908128071660404772) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1597579) (lf 3326257) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 774698304369164304) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 1144037459110920232) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 1071944681640542220) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 116553870016536) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 112163608428616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 7674692289463813898254) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 116561319460892) (lf 79724190736521) (lf 79724190736521)) (node (lf 62125695672361) (lf 112155286634524) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609772716176) (lf 1004406080929234964) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7583965233) (lf 1071953479075741744) (lf 7583965233) (lf 7583965233))) (node (node (lf 837756402512576650) (lf 954870335869190202) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 7010501413119470108680) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 8781496947082539794470) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 112159850332176) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107668971721) (lf 9371846803936382615596) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 8560054939110678544396) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026184060967) (lf 954858784151683096) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297806) (lf 131956428636256) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 936836693356052500) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 107214866432040) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686353) (lf 927837185984806940) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 1004410481660166204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 1071964474192019524) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 105014032031887) (lf 1080980471888609364) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 7822320294045380313118) (lf 17114325179) (lf 17114325179)) (node (lf 761933) (lf 7010555456314998652936) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 8707709972986590625834) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 9371900831738748370960) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 7527109347266800336942) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 8707709956493916209164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 878297594512916496) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015240155307) (lf 900822184887795736) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388905489) (lf 7822347331036307374138) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058031) (lf 9002857866071852417044) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 15944596496389) (lf 878304193596047406) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437512784544503578662) (lf 139646432886812) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 7010393326728413020168) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 7010555471708161441828) (lf 17114783975) (lf 17114783975))) (node (node (lf 1351843) (lf 1080943082922508304) (lf 1351843) (lf 1351843)) (node (lf 12685025441) (lf 954858784151683112) (lf 12685025441) (lf 12685025441)) (node (lf 12986944728738600517712) (lf 7674728314962298044424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 8781505959779352690736) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8707800054874742849596) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8855148803294062952464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 954873077803057192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 7674512144379207122956) (lf 1876163) (lf 1876163))) (node (node (lf 109960827576452) (lf 3318163) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460059301) (lf 783713199668314136) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 13825065014) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8707601871202370748430) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 131954482479128) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 774706000279355420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 9372026969911710318676) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584211049) (lf 855777398426681386) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573011789929414664) (lf 16107462768) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150620029098) (lf 86865042800670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761883) (lf 738678308946083848) (lf 761883) (lf 761883)) (node (lf 958573) (lf 7010528451209908797478) (lf 958573) (lf 958573)))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 95667175669776) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 102266124582956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 6936714439023520940044) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 11543085080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61028331806735) (lf 139651399532616) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 9002857862773317533710) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88520417992841) (lf 139651063988252) (lf 88520417992841) (lf 88520417992841)) (node (lf 11216124826914795126824) (lf 139646432772124) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1728707) (lf 950362886474530852) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 855787294031331388) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606868) (lf 1144021520219095098) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 34638576082975) (lf 112160789856286) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (node (lf 1040481) (lf 8781587019075087368230) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 129205167022219) (lf 131951059927056) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443769540) (lf 9372026947921477763116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 7010555458514021908492) (lf 1892455) (lf 1892455))) (node (node (lf 43431850270731) (lf 3539325) (lf 43431850270731) (lf 43431850270731)) (node (lf 34637770743847) (lf 442392) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 927851479636181046) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 1098966279941685268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252850316) (lf 123158389325864) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11289920815357227327522) (lf 1144009971319816220) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 680007) (lf 1062965523153518652) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 6936723459416915230756) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843104910) (lf 79166716444688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911243935) (lf 9371864810638310735902) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101305037) (lf 9002803816279254106120) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 8707800044979138199594) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964941) (lf 86863432089624) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 9371783754641110941742) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 8707745985290935238668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124972175) (lf 878304191582781456) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 1008908577555300376) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750363153) (lf 8855446063959214129210) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 801730904363253796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558232961156) (lf 1008913530592428078) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638710399027) (lf 1080973869248479260) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023575) (lf 5460875831733246869512) (lf 2023575) (lf 2023575)) (node (lf 2007257) (lf 9002803831672416895012) (lf 2007257) (lf 2007257))) (node (node (lf 1351717) (lf 774698303697944592) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 442408) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 9002947931467330224136) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359007) (lf 8781713125362212110384) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 9003056046445689634876) (lf 1335429)) (node (lf 95668720124038) (lf 837748699420753936) (lf 95668720124038) (lf 95668720124038)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 747685508469276684) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 954849988058529816) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306960629957) (lf 17046683702) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 6936741461720796839950) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 1335324) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 918821190502694940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 950373879711924232) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210993) (lf 1071950180540858410) (lf 7584210993) (lf 7584210993))) (node (node (lf 2080612379) (lf 17046683715) (lf 2080612379) (lf 2080612379)) (node (lf 1548349) (lf 1144001175226744862) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 846764700003172360) (lf 1007643) (lf 1007643)) (node (lf 14020074998952721350716) (lf 8560081975002093977638) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 7527055287578597376016) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 8781388846397831544844) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3211631) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 918828887084204056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100948774286038799349235726) (lf 139651667968076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 8560226076996030562318) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114909770817679) (lf 900827138461597726) (lf 114909770817679) (lf 114909770817679)) (node (lf 11216124826914660876304) (lf 918828887084204060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327135043605) (lf 950362886608748582) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 1062952876890751036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672815) (lf 131951999451166) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7674638261661448142890) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 1008885487811084304) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 112161863598126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 8707655913298387664908) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 3473791) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585067) (lf 13825064984) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 954876376337989686) (lf 53331750412361) (lf 53331750412361)) (node (lf 110620845065368920025317422) (lf 6936768486617095995412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3422724115) (lf 13087637548) (lf 3422724115) (lf 3422724115)) (node (lf 102266595197074) (lf 13690830876) (lf 102266595197074) (lf 102266595197074)) (node (lf 974871) (lf 1071979319478042684) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 6567806592340562624548) (lf 16443547861) (lf 16443547861))) (node (node (lf 123705863954577) (lf 9663873040) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564861) (lf 9371900839435329765406) (lf 1564861) (lf 1564861)) (node (lf 778319) (lf 7231970428395444469768) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 7010609521500759752752) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666164743) (lf 3391829) (lf 22541666164743) (lf 22541666164743)) (node (lf 33538393350157) (lf 229400) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 8265060175009817395246) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 9003074034455920082956) (lf 15638257865) (lf 15638257865))) (node (node (lf 113811198697607) (lf 1144021517400522768) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221903) (lf 927851479636181016) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858317001) (lf 9371864833728054919240) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773255855) (lf 1071946882005975076) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14228299908) (lf 548918) (lf 14228299908) (lf 14228299908)) (node (lf 94905178124558541550665754) (lf 1080976068271767580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 6493893499862860808200) (lf 5973385289) (lf 5973385289)) (node (lf 1040507) (lf 7674692301558441803812) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 837748699420655632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 13825065000) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 720654015100207116) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490079) (lf 7231979464182001549372) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8707800059272789360708) (lf 1335431)) (node (lf 1035923583015338118) (lf 954842291477217296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1008919572671741992) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 846764700271607820) (lf 1990851) (lf 1990851))) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 327704) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 116560715481146) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194667) (lf 7674638246268285353998) (lf 7584194667) (lf 7584194667))) (node (node (lf 10035389073414974177288) (lf 107214866432028) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 26941189333009) (lf 95660598951964) (lf 26941189333009) (lf 26941189333009)) (node (lf 8265082710607389065360) (lf 1004399483322499084) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194641) (lf 855780696961564720) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671579275) (lf 131954482479158) (lf 10671579275) (lf 10671579275)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1062937482117349384) (lf 1810635) (lf 1810635)) (node (lf 8523735103) (lf 7231970444888118886438) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 9371729694952907980816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 927836086473244716) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 6494019602851450667020) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189349391) (lf 1144008871808172056) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 139651802185806) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 765699907515662356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97317584773261) (lf 1080971123556745246) (lf 97317584773261) (lf 97317584773261)) (node (lf 16174686383) (lf 11677319196) (lf 16174686383) (lf 16174686383)) (node (lf 134704470204565) (lf 1062965522348212272) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587504) (lf 1044939577892864062) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86441664369572064459407374) (lf 954875284275494988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11732696719070832476190) (lf 1144001175226859550) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510321693) (lf 7010528434717234380808) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 7010609518202224869418) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350187) (lf 7822320286348798918672) (lf 33538393350187) (lf 33538393350187)) (node (lf 5167996939) (lf 131953073193006) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 7010609501709550452748) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723245044590043146) (lf 734173610343907344) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 61026049777679) (lf 17046683672) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 8265042167208377647162) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192090831) (lf 7674692292762348781588) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 1080971124496269356) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 16107044892) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023641) (lf 720652915320127496) (lf 2023641) (lf 2023641)) (node (lf 2023667) (lf 8560054952304818077732) (lf 2023667) (lf 2023667))) (node (node (lf 303139) (lf 918813493921251344) (lf 303139) (lf 303139)) (node (lf 1564833) (lf 95661135872040) (lf 1564833) (lf 1564833)) (node (lf 1827023) (lf 8781496930589865377800) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 8707709976285125509168) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 112155286536216) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 8855364992568851546158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 747685508603494414) (lf 16175145161) (lf 16175145161))) (node (node (lf 7600842263877932630150) (lf 1335320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 1080976068271767576) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573321) (lf 9371900862525073948744) (lf 123709085573321) (lf 123709085573321)) (node (lf 9372026984762365821102) (lf 855775199403425830) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691175955) (lf 13423108168) (lf 3691175955) (lf 3691175955)) (node (lf 103916399583387) (lf 1144027563506122780) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973286937) (lf 8559928836122088685576) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 9002857874867945439268) (lf 17114816747) (lf 17114816747))) (node (node (lf 125355869642914) (lf 1008885487810871312) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111747322053) (lf 17046683688) (lf 117111747322053) (lf 117111747322053)) (node (lf 827459) (lf 6936615359831718608908) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 8781505966376422457404) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 8781532987974186729532) (lf 155655)) (node (lf 30239724216359) (lf 86871082516496) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 1080966172666970152) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3391835) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 139646432673816) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960491) (lf 6125057700878335901710) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 112163272884248) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384938639) (lf 1144030862041055256) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 8855392031758801862734) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211053) (lf 1098969579281874982) (lf 7584211053) (lf 7584211053))) (node (node (lf 1261021641035644936) (lf 14228676692) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 102816351084699) (lf 1144046255204073500) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843417) (lf 6936642379230459625480) (lf 1843417) (lf 1843417)) (node (lf 1007725) (lf 8781713118765142343716) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 6862963493724590800912) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166948361) (lf 1144046255204073512) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 123151745089560) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 116561655005256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 8560136005003482988558) (lf 7315693645) (lf 7315693645))) (node (node (lf 88520417992845) (lf 123156241842204) (lf 88520417992845) (lf 88520417992845)) (node (lf 62125695672337) (lf 113254932480028) (lf 62125695672337) (lf 62125695672337)) (node (lf 696403) (lf 104464342736958) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 1098975076840013872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537050976269) (lf 1008908582051905594) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148527) (lf 10603642910) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 7674584199774221926408) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 9002857875967457067046) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3326271) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 113259361976336) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013001) (lf 9371864818334892130348) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 8707628891700623392780) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994319) (lf 1008901980485435416) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125265038) (lf 139653010145376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 1044923084413141012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844690577) (lf 109962102112296) (lf 114910844690577) (lf 114910844690577)) (node (lf 1080961229026328720) (lf 954858784151683100) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 1044951124644003900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1071984265401319528) (lf 7852679219) (lf 7852679219))) (node (node (lf 105014031999119) (lf 1144030866671910996) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 8855337962174994251806) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7231916385199915925512) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 8781496949281563050026) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 8855446040869469945872) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 7822257252446690033710) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 8781496932788888633356) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387271) (lf 10939924496) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524510351) (lf 918836583665713176) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 8265069188806141919290) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 747687708834709540) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190542357) (lf 900827139535339566) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 1008908577555300380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 7674476113383164837896) (lf 2023647) (lf 2023647)) (node (lf 2023669) (lf 7674638258362913259556) (lf 2023669) (lf 2023669))) (node (node (lf 1368227) (lf 1143993478645219344) (lf 1368227) (lf 1368227)) (node (lf 1450145) (lf 1008901980485435432) (lf 1450145) (lf 1450145)) (node (lf 123709890961617) (lf 8560226073697495678984) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440925) (lf 8707746005082144538672) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 8781587031169715273788) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9371657637358869921808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 1008916274136809512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 10603446296) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 14227767350) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 6272640660667535507470) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 139651063988248) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781442908838841073806) (lf 783713199668314140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 630578720192692232) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 882798996190953514) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261056275853262856) (lf 16107724912) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227824150620029082) (lf 900806791724859422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 680011) (lf 747685508200841224) (lf 680011) (lf 680011)) (node (lf 958525) (lf 9002776811174164250662) (lf 958525) (lf 958525)))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 783705503623921680) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 109962706092076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 7010501415318493364236) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 94561624227864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 61028197556295) (lf 116561923440716) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 8560145012202737745934) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 97316511015049) (lf 10940039198) (lf 97316511015049) (lf 97316511015049)) (node (lf 91882494582086001678942224) (lf 11543085084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1990867) (lf 1004406082002976804) (lf 1990867) (lf 1990867)) (node (lf 132507192074417) (lf 882808891795603516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020038606860) (lf 918844288233209928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823216705583) (lf 113260301500446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1663131) (lf 6936723444023752441864) (lf 1663131) (lf 1663131)) (node (lf 8523751521) (lf 8707908129171172032550) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 139647641436176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7969930299079227113608) (lf 11677384750) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 7231916387398939181068) (lf 7449944167) (lf 7449944167))) (node (node (lf 43431850270727) (lf 3359103) (lf 43431850270727) (lf 43431850270727)) (node (lf 25841409253391) (lf 12482723864) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 954873077803057206) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 6936714443421567451156) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7674638256168252850312) (lf 131954482479144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11289920813158002606098) (lf 442396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974931) (lf 1062952873400983612) (lf 974931) (lf 974931)) (node (lf 9224480056519836713138) (lf 7010510435711887654948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8191210140627843072142) (lf 79167521751056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866543) (lf 7822347315643144585246) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 6936777487219280986120) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 8707908131370195288106) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350181) (lf 2684583960) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 7822320302841473335342) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960348811304) (lf 8707800028486463782924) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113811198713999) (lf 900827137522073616) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 1080966172666970136) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843385361) (lf 9371954898024021098554) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485231) (lf 846766900637040676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14228299922) (lf 1080971124630487086) (lf 14228299922) (lf 14228299922)) (node (lf 34638710399019) (lf 1144024264971190300) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002143725928598) (lf 720654014831771656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1908953) (lf 6936777502612443775012) (lf 1908953) (lf 1908953))) (node (node (lf 55528088969221) (lf 783705503086903312) (lf 55528088969221) (lf 55528088969221)) (node (lf 1630403) (lf 12482723880) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 8707908112678497615880) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408159) (lf 9003074054247129382960) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 8781713131959281877052) (lf 1597573)) (node (lf 126455515504802) (lf 900799095143464976) (lf 126455515504802) (lf 126455515504802)) (node (lf 15503794375) (lf 1080976068271767592) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 765699906978791436) (lf 1990891) (lf 1990891))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 1080950779503951896) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 109963645616186) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 8707628892800135020558) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 1597468) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 954849988058529820) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 1004417075240370184) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584194665) (lf 1098971778305130538) (lf 7584194665) (lf 7584194665))) (node (node (lf 3959660571) (lf 17047249022) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 94568603549726) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608356753915930) (lf 855771899257929736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 9002803832771928522790) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 7600842263873569800208) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147973) (lf 131952938975276) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 9002749775282748817420) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3244399) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 927836086473162776) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 8781695092272004923406) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417976457) (lf 954852741804097566) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702701) (lf 927836086473162780) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 1004406082137194534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 1071960076145508412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 139648580960286) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 8707610875103090622472) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 8707655929791062081578) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913991695749628042) (lf 1143993478645465104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8560262142083443753096) (lf 113261375242286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 8781442889593360089100) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 3506559) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810447) (lf 14227767320) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 1144030862041055286) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567638062) (lf 8707655917696434176020) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 107213926875180) (lf 10134659219) (lf 10134659219)) (node (lf 133053390676130) (lf 13825064988) (lf 133053390676130) (lf 133053390676130)) (node (lf 103367511432038938879508502) (lf 1098994320172548156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134706416615636) (lf 6936741473815424745508) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 15100813471) (lf 79168461275152) (lf 15100813471) (lf 15100813471)) (node (lf 12819341489) (lf 9372026940224896368670) (lf 12819341489) (lf 12819341489)) (node (lf 1040479) (lf 7674692286165279014920) (lf 1040479) (lf 1040479)) (node (lf 3490065) (lf 7231970450385677025328) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477755949) (lf 3624108056) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947140) (lf 8855355985369596788782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 720657313769357326) (lf 16175145189) (lf 16175145189))) (node (node (lf 113811198828687) (lf 13086457880) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904807) (lf 954873077803057176) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085573325) (lf 7822347338732888768584) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 765703206855852070) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 1597494) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1144026463994478620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 6936615357632695353352) (lf 5973385241) (lf 5973385241)) (node (lf 1007675) (lf 8560136017098110894116) (lf 1007675) (lf 1007675))) (node (node (lf 10773348921001831055364) (lf 900799095143366672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681079912863791333380) (lf 14227767336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 7674701321951836094524) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 8781713136357328388164) (lf 1597575)) (node (lf 26940786663461) (lf 1008885487810969616) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1080977167783411752) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 855771899526365196) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 3624206360) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 123157785346106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742765) (lf 8707655914397899292686) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035389090457605750796) (lf 109964249595932) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695688745) (lf 327708) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 950362884863918092) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584194609) (lf 936845490254381104) (lf 7584194609) (lf 7584194609))) (node (node (lf 12550660251) (lf 139651063988278) (lf 12550660251) (lf 12550660251)) (node (lf 1423171021246398492) (lf 7600833264370896437278) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 7674692302657953431590) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3244349) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 9664118800) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 1080958476085542956) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 6567806579146423091212) (lf 16443613413) (lf 16443613413))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060971) (lf 11677319192) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532684431) (lf 123159530176596) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218401956012) (lf 792721505279934484) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 114909770817677) (lf 1144021518340046878) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686289) (lf 837765192095219740) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1062972119417978928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8892402629997261095088) (lf 1062953976402378814) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88521357615247) (lf 1080976073842098252) (lf 88521357615247) (lf 88521357615247)) (node (lf 11732696719070564040734) (lf 7822257243650597011486) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241820749) (lf 7674611221371986198536) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 7231970447087142141994) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131661) (lf 8855355968876922372112) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181295691) (lf 139649654702126) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 7231970430594467725324) (lf 16040911015) (lf 16040911015))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585039) (lf 109955995058200) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434513) (lf 8855337977568157040698) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090799) (lf 8560136008302017871892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 17046683676) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777815) (lf 6051162634893771505672) (lf 1777815) (lf 1777815)) (node (lf 2089207) (lf 8707628904894762926116) (lf 2089207) (lf 2089207))) (node (node (lf 319523) (lf 927820693310210064) (lf 319523) (lf 319523)) (node (lf 12819243169) (lf 837765192095219752) (lf 12819243169) (lf 12819243169)) (node (lf 2089183) (lf 9002857859474782650376) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 8781496952580097933360) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 113254932381720) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 9371873826633658515502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 792721504877281294) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842271574581174410) (lf 1597464) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131404458746027) (lf 1144026463994478616) (lf 131404458746027) (lf 131404458746027)) (node (lf 132505178595529) (lf 8855446071655795523656) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762097385646) (lf 882796797167697958) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3691241495) (lf 13423370312) (lf 3691241495) (lf 3691241495)) (node (lf 138001394393259) (lf 1008922871206674460) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101272277) (lf 8781289765007005958152) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 8707718976887310499876) (lf 17114816699) (lf 17114816699))) (node (node (lf 1026915284114751620) (lf 1080943082922541072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 139646432886824) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 7674485122781442850828) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 9002866895261339729980) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p30634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c6f582091ace35ec82f90c31bae0ab484c839b02d1430e15490b38f1a37a282fcd1718520c246f1836f0752375c8638b96907f08f46d3825904b609546df439f847a369c1cf87c784de096c82f439f86d608f46d38d89007a077411c8dbf06f6375c0f887fb0ffa231445f8821107e0cb4195839f020a069c6b380bf052e42ca34ec23d1b4e056c6c4803d0026008440788051b6637240ee85f90bfe082c106800500be35ec3e3836b218236fc1bd8dd704de07dc3fd87fd118a22fc410883f065a0cac1cf8105034e359c34e80bf052e37a2860c1dd04b608da3e3c5f90d0208f46d3815b1b1200f40ae815f004237240f581dd1a2e0d5c30581f70ff61ff446288bf10421f1c8608de917b62fbc8618dbf0d0e37ac1848de306de0ea46eb8b8b218f0f8c0e550c18d021a1486082571b7d43163b7856ea18708f46d3803d04aa0a5c12c82951ace375c0d380b1065a11b438186b8a1831a143418dbf060237aa85fc7270cfd42f6038821aa177014c82448a3917e228a85cc6890d7542de0d181a1005542d60f08805101e0834002823aa1671c7c6f450b19bd61c4419650af90261ee46dc50ad8d0e37aa855c6170df11ece3d9800ca0ff0be4035907ea153042419550a785920cb2852c6430d75071e0e380f8a147077c15b820b041a0d7c02f8de305fa35ea850c6970b65427e45f88aca13b0134101c1e50405426e83b8332a13314cc29a8de50c630fb424ac499081d12161f586310a6a0fea1adc3e31b350a8e24a84850b6508f60f282a304b207f4151823d1b92190c6f4827904ee359c0fd8dd685470a8c6eb835b0f1e37b2848c5ad0945423e1818d7a986301b42b7471b87da103a361c0710add0a9632b867e85470d6c6f6823d1b9241bc6f28631054a18f43218de71bd21c6c0fd8d67094211d4618828d1b7e423c36141fb83ca013415181fa8d871a140f0809108ea1b0a152c35b1bda41bc6f2863107d607940fe8201051a0a8c152802d00a236fc8478d671bd236240f080910d0a11d429a823b07f6203c461884c86b70794323835b2122375c14681fca12f01ac10c47c58f8a42564628820a127085410b80190c22095a848c35b21120a3c323829103ca08046b38de900aa01446f284a11b1211d40d38b54a113191c41ec1e503f90d6e32381e503fa191c11e81e506b620f4158804d040120f66df835b1bd21a1411e9089211e0784151906f1ace379404884750c5a1b0e361823a86b736fc32381e5054a375c41e836b06e237441ad80130401423e6df823d1b92415c15e908f00d635ea41ec2a71ace0a946eb8dbf03c2191c0f28201001e01446c4883d211f36fc11e8dc903ca0adc82b82bf0432197c6f54dbd803605ca458c1e51b791ef63de88b0a11b230c402506f83ca01548375089a11237a2845c74906b1422638f8dc88f731ee4404489d903218143de889ca0bf417c6df50878d0a08e2842c71f0659420e1969077900a230c40f489986f641da11ec23d1131420640384a7918a20420ffc1e505c642040ff86070c12129a840c00f002241fe10c861104a541f63ce83ba907b069c0488269073e08dc83a883ca0f70fb402a8649081541e61f680550c92103283bc68f04a941d6461880ea0e71a3c35e5071900e231441444a78432006412944a1894e1674250506f8c920802232c46509451f0e44687c88f6b1f1c14cc8bf10a108f614d8d67053a37a414c8dd7050a36fc11e81e50402191c3c98dec847b024434281e104b20794009802d00aa01446f28d8907d618b423a81a701621f0c3e387b50f72203c428823d07f60dac1b885351ba237b41adc74906b522660f290671bca41ac44c81fca0db0b94127489980a236240268d67005a004c00883eb03ca182430586230c7a190c3238de71bd237b423a853507f6213442887b50f72203c44c87c720da36fc0f08685012209b411e80b106d6069c1d18dd6a0db094c17482e31bd636cc341864f03be18143a383591ba141ae0f281faa0d31e4c6f4506783ca015432481fea0cb22b4831c8bf0ff94186317803d03f1417e1bd8dd69b7b191c3a4835b0026080a361c6ab101e230c45446bf8d7e18243614db983c2017c167820c9b631f44080c8d10fd903fe07f8019020136ae02e865104190aee15d8dab1b720b046de42bba0be36c415d8daca0bf0b3415c8dc4a0bb027c3478256a0b71a2438050598bb617ac3d185ad0981217645e885ca0af36cc6e482b91b7d36a6113821f1b5141562ed85870be1414e2ed84f708c2130a81ec5dd2079414604c8289017d110617d904e886f110421b856ea09f1a5437d504d8d2e094a3c1c7830f021882825c19d0055115e328820e88a3115c2ad8450a0930fb429e8645081d1a4634986910b6519c646588748cdf19c42fb866ea08f170c29c81ab208b21dc46087e6a0871f94465889088f3116c23c50418b0a176c27e903b0b3a17b281fc5dd082a118427a84c2a07b1054263503b882a176c27e84c2a0731dfc3d350378bb614242e685eca06b118424e50339b8636bc1608dd28dff1a5412b46fd8dfe184437e5031831e40be3f688d10fb90e363fa889711ad0df61be80a104a90e2e1c685b1071540b6183821ca057067c0e5470f8e1e1c24808502982fe06da04dc097013616ca813c1e105aa0dbc11c502582b60d62811c1dd03e9) (ReplayFast.packedGroup 6 0x1aea0b9c23d1b4e08dc34e8172846f03246f182b70546374411e8da703ba1a042ff829f1b660d7c2078deb05d20bd41788dbf1af637a41b9805f012618fc3958211100e2314408823708af096435d440f8d021a1c3418dbf1bd20a2c31f833d0d750a7e17182ef215a36fa0b9c0c91bc60a8c6e88173053e0d7c6d982ef1bd6193c299429f853e37ac1778db30ca214ca14fc0c91bc60adc1518dd1047a369c0ee86551b660b8c1768dbf1af60dcc049823f10222314421907c82e705cc6f482f1053e37aa178c0c91bc60adc1518dd1047a369c0ee82e905de0bd46df8db31af60bc41af805f10261ee4108429f82e637a40648de3056e0a8c6e8823d1b4e077414f88c510220bc46df82e705c635ec6d9805f06be084440488bf116e07ca178c1dd06e6099c843429f82e637a40648de3056e22d40f9c79d0e0e1b4a0b9c0c91bc60adc1518dd1047a369c0ee840f0c7e1dac6f381731bae0a7c1788dbf06e607cc6d982ef05da37ac6bd8093047e204446288b506f31e7438686d283e703246f182a31ba21dac6f3840f056e08f46d381dd06be088c0f9820a85e303246f182b70546374411e8da703ba0b9c17182e90d1e35ec6d98deb0d76017c1af82230e06115c172c8090f3a22fc45b86d282e703246f182a31ba208f46d381dd02e6098c6df82e705c635ec6d9805f06be088c22b81f3a13207da0b9c2a31ba208f46d380c91bc60db415b81dd03f21fe44618805101e08e444c8dbf1b660b9c1af84951af5054e1088005047d032611e8da702a636fc064825b04c637241eb8dd682a707cc11e8da705ca0bdc6e4821f1b6503260f9823d1b4e07740a988bf102603246e4821f1b660c1418190d282a70f6c0a9882b0ffa07cc11e8da71b9208b46f381731bd21e340f7c76b1bd905ce1518dd1047a369c0ee81ef1bda1d1c0fc800302e507be11e8da703ba103c0fc415390561edc1518dd1047a369c0ee85fb02a636240aa817386a20dc486c4153847a369c3198ded0c5e37a431a8de503e607bc2fe85f9056e0774029853d209211b424c8d67012208ec40b888d0f9202bc1bc8dc905d60bc46d98d7b00be00340a9817286f307cc11e8da7043e04248478db283e708f46d381dd03e636cc17582f7060a0c0c6e48dbf1bd635ec12d90c9102622fc3fe839e83e743641bc8dbf047a369c13183791b7e08f46d3839f03e61fe46bd88c3061242d46f543798546374411e8da703d20b9417f8dc91bd61954851880511861fe41cf827104de09cc6b38dd71bd20de486b50d987aa375a1cfc23d1b4e07741cf50d78d1e026414b8254a12b42543fd506d8c7e1b02050c0a10b650bce04c906c81930bcc85680c88f8f07ac3e340c9847a369c0ee82b705e208ec0498d7a818b031400880c891330adc17188991b7d415e0f5874b20ae086a85ac6872169435634482b2a1a737ac6bd90c98d0e0b5c049823aa12f197484b41f380be0b3c0ee90d3041a17dc2ff81f321924332869c1dd100a201c46188c50ff220440f985f9219941662ad855d20b1434651087b1143d433e32b86f8a19b024c167823aa16b0b4432a90b4a187172c2a14d9b813e430a151cd9b0545226611e8da704c6077444c82371bd6024c17a8d7aa19717fc10850c9a0ea1fe2863c00f01f1422e0f5908a90a7223442950c385ce094a859c6370d71426684687f8a0d3122424d85b29b370f9c6cd505f809605aa813c79d0da50dee1bd83e11bad0dee11e8da704f609f46b38de901321a3c1bd449580be08421bdc28904a90a8e6e4823d1b4e0a8c10f8db303d608b46f3865d043601bc038801b1a2a345c1ac874b21890a8e6e481eb0546409c1b5837b1b7e125410d823d1b4e184c32f865d1bd6379c31590b2892b0dac03590991af61d248348dec86f73724151902720be0adc11e8da705f60dec6f58dd704de1c5424a505f83d6417c84c8214a16707ac11e8da703ba096c15f86870472204c45f87fd03ea00f48128d88a13307ac00d8358a0bf07ac82f5069847a369c31981dd057a096c0498237102622fc3fe81f2a0bf184c10b435783d60d5a10ec1eb0c22185c10e905780360d72813c1eb20ae409c00d8354a0af07ac3098356a04f0a8c0f5821a91331a1c8134495892a20fe3fd909506591f1e00c8021043a184c1ae42a39b9207ac6d982a3056e0b0c82b82c5058235ec6f58de3013e1a541c082568547372411e8da703ba0a8c46187f9092a375c41f87c703ea00b401e8d8902b605aa3e3c23d1b4e18cc3e38dec907f07ac11e8da704b209c412d82731ace36fc6f4809911311f1e11e8da70d3b18ac299c76b1bcd125611e8da703ba09bc1cfc39f1bda12546f4862f03e5125611e8da703ba07c4207c63f047a369c0168041007a00e46f28d891ace0fb429e8494873f077431981f2854736cc6e481eb047a369c151835506b21d246f687c7047a369c1b581dd073e36fc1bd878f1bad0e7e4078805047208dc2ff800504190a8e4078db31b9207ac11e8da703ba0084009802902a6057c0ae815b1b1200f434e839f06ae182c30b874d0e9237b431981f70ffe22e43ed883f20be09541518dd7052a42ca151d069047a369c01e8d151a2e0a5c6b381a702d214cc29a8de50546103a82fc23d1b4e00f40ee863303ee1ffc45c87db101e20146df90b5047208ec32a80050122)) (q (ReplayFast.packedGroup 6 0x176c2f845ef8bb617ba2f6c5db0bd908660f38218842f079c10b421583ce08522a3c52b0a8d150629585408a8b14ac2a2446b87e211aa204c3ed0811102e1f6840a8987177426145f58bb617d220ec3ef0839095e0f4825684a307a4128425583d20952129c1e904a513162ee84c48983177426044c78bba131a264c5dd09911e8e2ef87a28f4f177c3d3435d83d60d721acc1eb06b10d560f58354a04b07ac81241cf8bc2073a0e4c5e10391072e2f081ca839b17840e647a58bbe1e923d4c5df0f5120ae3b1882a850b07a486b41ff850a07fa81bc585206d07462f081d0a1ff06d42c984b490eb05ec0fcc57b0ba6063c43a81f8a1fb1184251484382f2210a87dc67d0ee143e60218082a1ef050c045418d80e606321bdc76506f543d641d87eea1e7081c77d47c98bc21f2221dc43b0add427e2ed85890a2a17d2428c6ab213e2142878c5c9032e0e6c0d64d678bb6359a2fcc41308f210bc2fc8860885b17ec21650ef81be039401550ed9026061a875c4610b9a13dc24e50e98bb205e40db41fd83ca07f2873c2071f21216e460885a909715f40c747eb90961faa872c07d1451438e18e82071df143864338856a1bf02e401545398a4e14e286ec0a9035d14ce0b38532a1b7219c3e8502f8b8e40ba86cc7f1106a0da2417c82f0f77003444687baa1a718dc31050cb82f2062a862c077031d430e51580a9188d40a62ec83b7205143062ec83b320511f6642587d890cf2344433474780ee01ec559419183d21d1a0c3c1910a96061a838c3b520e142fe03e82baa17b1dc4415835a8a7f14ac29f50b58152134c08f41ef8a5607ba858c7610ce61dc2856c56f0ee219f420e50a38bbe1d7c3d2508f9b8a3e4c1108f64a10f081c7c94dc98aee372283ec31d1f2541c61038368a0db13fc81e481d917a2072824c167035940be05481aaa05711842d94ded8b86059c0bc85329bd7167c2d0838e9bd312f407f4dbf8bb636fa41dc8cb1075379e29383f50a6d20c646888308ddf1bbc6f2487d91a221f42ab4de58ec61d943104de38bb614542c285ec91ab2354436c8bd10d9374603c818e9b93059c0c54dbf8a3617ca6d9c52f0b65369e32e867e9b13141c2634d678b9a143c2f64d1780f206220fec63d03f9233e2f088ce9a2b15e427685e48acf159c2b688cf878640aa464c6c50621226e29590c28fef212c3fb48998b9a14442f748778fe20d9c41ac8c1106921d644987e191821f8242cc7610eba18823fac5df0796072c2d887a48fcb174c0cc85e5111e23440bc83ad0fc91fb63fa87ec908715ec2e98199011a06da416c77d0ef61882415c52f0ef61d3a414c2d71fbd150e29585cf0a85209e29585428a7f0ff429f48158a5614fa409c1ad10230bc43ef480f832a05e414f81b6811b40bc0c5408b8116003c046435b8cee0d6a404c6570c6e42fa402c6ef0de618821bfc1670a4e0dfa3fec6db0dc218823fac8d1111d1f963f681b68c4f176c31347c9833a037c0e445338aee149c29947478d1e094a34ec8d1119d1a4633e87448cc7041c0d546278b06172c2f84605882a1152301c8cb119117f605486a11c4510ce21985fb90ea17e646588588a7b230443b45338a76062c24ac87511961f7a207c77f0ebe0e7e2ef83c50f490dfe29d837d90ee23043f381ac86f7195c3d1435b8ebe177c33986210efa1b6c3d1434f81a604821a6c52b0eaa1a44310434b912e1fd2178c8cb0fc90a7e0d682398fda23443f141f98af617920fac04103e907be2e783fd0a8105ce234903a82a7198c330856e81931a5437c400b8c4e19aa004d08b0e9200a4310400783ce198c85e40038546374411e8da703ba345468b80031b92002c003825904b609cc138826f1b7e37a46b38dd703d21a3c86b809906fa0dfc83480091b1200f40aa80c902a607dc3fc88c3104e0d443a3906d1bd9054e68b8d150006372411e8da7000e09cc6f4825b1b7e09bc6eb825903d21a3c1be82711ace435c1bf90690c461b02064c0031b9208f46d3800704e637a41168de704b2345c68a825b1b7e09bc6eb81e90d1e0df41388d6721ae0dfc83486370d81002602580c6800f002c0018dc9056e0a8c6e8823d1b4e07740038db30192379c116839f0ff21fec46188c5101e209c410817306a20024860815282e7000c6e4823d1b4e03246f3822d073e1fec46288210ff2230c40780071b66002c15b81dd0c0608e40a9cdbf05f642c2064c35b1bae1e3c0f74071813202fa003c0031b9208f46d3821f054637440648de306be002c15b81dd073e1fe44618805104e0824003834a801703246f182a31ba20db41ad8dd6800703246f182b70546374411e8da703ba05cc6f686330e8e002c1b583731b7e07a417382e305d235ec6d98deb00be0d7c32a8211100a201c46188c50ff220a41a7800306f607e2005c2a31ba205cc6f68747047a369c31982b703ba345468b82f11b7e054c6d981e705de0bb414f8deb1af6024c11f8813117e20ac44d835100161814326864f0436379c038806f0ed243120a9c2f11b7e0a8c6e881731bda1d1c11e8da70192378c15b81dd06be0d3441688b9101620542078d7b05ea37ac343865502a5103e049805f219608fa178c2a31ba205cc6f68747047a369c0648de3056e077417382e305d235ec6d98deb06be017c32a834d20e2084211bc28b0d1e) (ReplayFast.packedGroup 6 0x5d46194459a35e1132208c6e90f5105d643d8b2f1b9207640eb817515762a2c4e88aaf02fe06542ec85c30a4e161c6b38ab50152289c55e8775076e46143ad87ef0fe20d2c44088d708b2116c3cf8ab70d8a140c2608411082a21fc2ba8ab2944f0654207919d15621fbc1cd82f1035d05d66e481d703b22cbc0ba8b970aee059c2e18c2b076e44cc8c24175972e059c2e18a271cde30e20b7c175002605ba872c07721c9468e6d587f09b93468c6e451cb8b1219f422651a38f5a30d26e4cdc91559461e3f590f0a28b1e3c0d64dc9965e30ac0bd81671b921f7c1788c3921e2103c6165133901e1fbc3c7914490f721ec6194a2b8022021243dcb2f1456470a331c179032a15dc0b385c3228214ec439887b02021fac33181b494572ab40eb81d90f5628ac5cb50c385e206b2515c1670b86161c5138a2b1cdf15dc20791a2945705e40ca857702ce170c38191cb0d7e430c0628c47230e13ac3509133189239bc27e8c44944f2894515840f2382289a8e5c5cd206e17b462284cb09ee01e46248413228d472602680be9157027c45551c781ee13228e2c3210241470e3d88c34a14b1a3c85251c187360ea440751bf8a061bac3a151bda25212e28ddc59d0bd946e604c8252a36f20c43ee51b58dd613e426251b380ca43e28d8c7fd0f4546be024871aa35b0fc42d951ab81ae06d28d4c3c50dd240e28cdc3b92335469e2db85e4a34b1b9c26051a3985605e45ec8077031e1f740809153185946861e486f50f51467e32b882ca33b103c5589153155d466e06881baa33320b43d15197875a06e28cac63f23271a24310519180ee07e2183c3070df5164e0698593096d463e069811ca31b034c0da514b8332452a8c5c07710e9215642a88028de301dc2dd88748ddb1bc43768620a3131904205518789d6116c06981b50fde1fcc430886d08fa1c1c25b517b8f461e9436283a522f612e28c2c1952051460e0ca81b6a30310742b7517f81a6446a710c0a907ea38828bec777110545ee43787f7037145e63f1810110ce455e8ab81b4a2ef42d4385847ca2eb19142035173812a02fa8b8c415098145be0ca81aca2db0c04827516b8dce1e8a8b4c45b1105459e0278408a2cb16bc2515163809e1914206516181a606e28afc413212503ce2068641094503c607880f3005508ee035823aa26b104c89a503589f240d23f6c7ed0bc945763af87a2a2b721b444a5159912217928abc5530969455626585e4a2a70ea40cc91008b27164c0da5151882a14828a7c5cd20a945362b484c888670fd42df84330a71452e1d890e8a293013c205514782f2034c0c4911f8fc2447a8a2c6710a75450e2b681caa27f104c069913f223d450624a853aa27f216c218513d90b610ba89dc47d10c61fa289cc167030d44de0308084a26b034c46051338afa0fd40b388790b2622fa898c3d1225944be00d816aa25b1dfc3d2512b8f4a1e8c1d286c5037612dc894c86d0fe5449e02480430941449602580be8dbb155c42e843088cf119c36e84c0a247067c0e85121804205aa88fc7f110d6230288ec4150985446e20984b4a2330124204511788c616ca88ac5870bd9235602780c689672354259487987ea14e423b886310f110b62df83f5085a14e2889c18100554446322840aa21f1184260510d8b0e17d2885d023212a0cd2884c593096917ee2fd842ea20f21f44395105a0c6408a881c63b081543fe38284b2892b12540c450cd8b9615fc2f646498c92080a849c45b096541fe2de90d6a0e3118426150618b9a17b2823c6c7096540b60bd8dc89b571f846e44da98c76101a6c4c4150899345602280490a8123462018814919718fc32087710ad21132462c4d10d4211dc25988c390ce217a1a6c753069923062ea90fe901f1764407437f8b860dfa45fc527208d22f63ad90708fcb15ec3f2400983d600221bcc64f06f122ee2ee8d889173174c68a41f58c6a07d2459c1e9212522ae0f4907e85e70a2417948a783be433244bc2251b5122361148daa86a3077483041b98bb206e2104c1df041108ee0f3902c83c7078c1a8420d83be0832108c1df0421082e0ef820a83c3078411d423f83c208fa1fbc3eb07ed0fe61f583f887f70fac1fd44b58baa12d229dc5270a7514de2938536837b17640de41b58bb206d20ddc5d903751e7e2eb879e8973175425c44b38baa12ca25bc5d5096d07de0ee81f683e307740f847d7912e1f5a006c8bf00191efe45f87be909f231442747fb918a1fea445c8c51155218e45e88628fab22f43ea487f918221fa440c8cb11012186465886091072344441483991a220e2424c8491175222642488a690ab212442a47cf911a1f3a3e0c88d0f81211645c88448fb722e43ed47b391861eca443c8c31165210646188408f97230c3e545979116165a442c8890b2d220e44285969103221c2cb45579106155a43fc8810aad1ede43f8556801b1edc006420f83be083a880c17f036f17640db50d78af617962e985e4a0af1d240ae83588a7f16042e7853e86f7177c1bd48998bb622626dfc1d91b7d12163309056807f00fc242509783ce425a864c1e12191366e0f48d9aa0bb07a482e44418cbe1102826c1e9209940e62ef90388dff07a437f420183ca0802203c3ed080d10361f6840c8e9f14bc3a7421b83ce086a127c1e9049d17ce2ed85f28be3))) (q (q (ReplayFast.packedGroup 6 0x18f484e4d1d8cba085a68dd2f51a3a34841378d1aa5eb4bd469582751a5d4bd6138827b1a754bce84c8208a5e3066487452ef808e080a960c7c11001344e30886bc9563097c5584245895a2982121cd13045634ba109c2450486084c960821aa5db24a4975c7ad12594ba632f821aa5cf112415252e5a5320c42971c449010d084e30a821300554b8632e821aa5bf0194030830ea5bb197496dc06504354b6634281e0a5af04240d389eea5ab197c10b52d380d60852967d2cf19114b463d88c86a59f1eb43d58c84a59b1a0c35552cb9a5e34ec10f8d36a593019410c4bff80ca08525c6cb8d172a0ecc5ff4b8d87720ed45c6438d871a1e7a5c8c0d501a22e42963d09521514b1608281daa587426495c52c1803e188295fc05d2569083e02e820ea57b1c4495dc64f0cd94ae602f82dd25694ade32b85dd0bbe1a2439386f6a56b195410652b38bba177c34a86570e014ac604f86fe983f13742788c1ea34f223c2b9c573234d4abe51187ad143d1556444880c86cb133c50c436386ca15541b152ad8b120222955c09f05f2094a954c0332045366e347828b1b354a9e83286aa9563024455843078d12197c39484bd060d00e601c9022a54b10fc83d4ab18d0e0afc1978ab103c14a8602f92a0a5470c0412947c5865e1f1405752a18ca20b0c197907704194a7e2fb85ff0d5548061e39200a53b104c26a84b4937726f44dd802aa403074c900529b8ada1e8c3d2865f060a086292ec043024a497294cc6890d714a5e0318e3e8dc71b8c20c84c0a52b173c23084f90d62100c24e5293888618ec024840ca31f134c8c752918c6e18fc3b8409d82b20274015528f9c963d8c13f8fdca51b094412b809905694a2e024863b0886102a863c28f009a031a7dcc29104753d2e17482529b43005401180be9b3f368411682270462367a6d0cda1045e088c6d64da19e9636827b7cf6d04f639627aad0c70181396e34a91b89ca7394c7bb8e6304e23f6a729ce5b1ca609bc7184e5b84f609d47b44e3f808a0222715ce2b1cb63ee413d8e3e9cb7098c1328e5a9c573d547b782691c5549de94592771c82099c716527784da49da945ce651ef209947e25289a51209a413d8f5ea513391c1318e32a50f0ecc04652858446089c7b15283804a005c0634e6ba5064a147e582691cd54a1613582811c854a0e7fd8fbd04da39727f1c01d003e37927bfcfe325063dfc13b8f70a50709bc1398ffa9fc73d947f1827d1fa94a063218202a4ff0bec10b527d8152048a93dc4f70bd949e670b82631c2549de13f8f56a4eb0134835527386e63972938c3a9074e2e82937d043035d45661789158a4db1a541284f4b84523d2a2c6c3a7040e3bf211dc643107906c632f823a835306a42c681b0a4d712dc934c58b0bc9499e0b081eea4cb1e9c3d487651059498e6f2882d23ed49861e590eea4bf013c92ec0950181496e04c80c0a4b31d1425e873ca4af01442a3525580a201542a052538c2a186437d5251873a06ba927c09b018149360f581e9071625e22c7c7f310da1fc42ec80d3082621fc2c784b485070c9c3518282a48720549218826a4970f8c2f8524986ae1d343a587a4a48f067c0ed5245904e20540ad924380a605aa920c59f0b420e4291fc241055948f600780c0a4770e6c64f52398ad6060c2618469005548de65881ef8b0207ba91ac58108a948ce12986950d1e1d02918c2bd05963c52917c2c31e0948b61da84b2a457012c027854089671b44209845b09661e7a877d21721de412e90b81cf039a060c82552299bca1ea2070c0e101ce00aa8eac04d23a9489e3a287430d661ff2912c09501f9488e41686ef8f4a1bbc3d351d789da475a1cfc77f073d48864448802a43f074c1e183e8a43b03ac06f86fea437067c0e65219876a316a074c41b01d2130a90bc19b0302072a42ac85507ed48561e181cca427060446752118ae616f43f7810105e219c444781ab0a7211c42f2520f8cda01fc906c7c11149441619a862f220a208a905c0430181482622d84b6a40f16b43d3520582f605e45d351138e9a0d6287fc1832225411e271845b0826411a43cc4e308b643fc43c520387860e841f4520181d607328f8c5cd23e147fe0548e02811b059c2bb8195011947f60bd8179162547ee1e380eb039d450e8a185f123f315742af87f4a28716842cf83cb228647de1e587a494c7175c2ea8a629b9317346e451f58b0a145c2fa46dd8baa104c36e485d90ba155a299c5c302f614ca8f9c19521d147c628885f2a3df03dc0e651078826441a8f6c34b106d47ae06b91e9a37a06f2046c17f011a4402258c4130961479e2cf87a4a3cb157c2f851dfa3be479c8f28fb104f638f28f3c25b04e209bc72051e584c6099472551dfa3be3d8c71482691ea5477e8ef8e2704ea3d5a8f1c25b04e609bc7e251e184c6099c7ee51df84be09747164dbd801e36f28eec0510c8e080a8edcc5d194208d461b51d982f2023487451d780f207e28a3c5bf08b610b438b8878896301e48a3444589621e7a21cc445087215ba32dc65b0cb215ba219c4e30865475632182a70405062e0bd818aa3a70fd429c51d181a621ea8e7c38f209a0e2a8e6c01104a546be28185f2a33b0a5c0c85133878239be12083909b93143c2f94ab1894e2082513c1970b920e6c0d7487b9bea35bc0898e7e82eb) (ReplayFast.packedGroup 6 0x1ac43568db2a36b11848da53d9909e22829bdc0d30b27164c2a984b8a32f06648cb526988c213d48b8481d8fe60404436888f24d212d2170c1b905c220743f94467a52a4dea1ffc4f908c21b8c2ee841508ce36cc35883ff206936ce31087831b65455e22d80d322ad4f5e3f9810110da223c935519781a2465a9eac13f027a1d129e9c415277548fe362830e86730ce491f510187660654880482b90561ff229dc1670a754f0605293c08b030054013816a8a8f209c2a3858120f54c4e98987a4a7a3099c78553cf806618bc0fb53cd85fa049415553cb84fe3c8a104d07704114f26424880ca22315048888826a78f014483553c5911622d29d1c33927454f0e19c8148a78305240a880cb099612d29dfc225257d4ef60f581e907154eee07786eb11754ee635a834305694ede2ee8461252a1b8c3c185b301d242da217c413099a10ba9dac311276701ac10d53b18c8218fc40a50d982fe0ecc860820721b14ebe43787f703694eae26b841301ae4eaa838c4fb20e14eb630886baa7570eb436591e8a753101424f53a7a1ea0dda996d32d111d4e962898150a747090415553a1832a22fa9cfc41b20a503ce079849ea73b171c05681aea73736c4090411f823e06e29ccc51309414e5e289814c936306644d85395814e06ba9c9c06b01f14e4691580c0a0b3416437385030b3a167c26085690f45457e266915ea71f42dc2d9538d88064c4289ed13d11251d8e2678b5682bf0e2c1c8876302be0d629c5c17903694e2628c8744a2f3034c22d9179035d4e1e28d85f4a27702a489d90dca6ef116c9bb512981a6116c8945385851e4d029c1c641080d4e0606b917aa6ff104c21653738b0a4dba205d07b26e6102a894c1bb22524dda235c69908d54df62698478a6f71e0c2d95379a00211d4730537789a612d28bfc4e508b645fa44dc57f11354dd62c2841509fa113a9b9c641055921963ec8864a6e31f440904ff18afe48ac9ab445989fa10542c284591fe146be32086370899047e6d8811ea0b31b9c28191af20b217b22ecc5d908b6034c2698fcb036a153444087eea6df13f42f6536d88b6248a9b5c2330555424e22d88671106153484953698d66191c1575367809a4cf29b2c15304354d2e303934aa61f187430c83f1261d3d4630a83ef0c320fc47a85363801e030a9b0c06101f12a961e4841093c32a9403d89e0a6bf1ca43d1535d88b6104c43f8884a6b70144100435d812a03e20adc15b06b94d6610a821700de054a9abc57f1136444497b5355887e345420553538146095a2c5c68f04a911fe0f281e9055511ee23d858b08fd440e88183b107523362881ccef076e332a610c43d22052996610832914c94d460ad838ea69f190c100534d8d1e1ae29a5c6110d714c1e98383b1076e29429a4c06101054d1e0bc918ca68b182c30b86b8a2fb17648be53438d1e09429a0c09901854cfe3038200a67b191c100533b8836132299cc24106194cde04f8312a66b0f141f45333878a40e2998c6790d814cbe1d692f0a63313fc98c532d90720dda357c6af0c414cae35480ab08f94546229915108a14ca60328086a64f131426484150a494c9611a83769fe7003c00880f89fe3161427e86049f97116c06981b5225212d27ddcf6b23c23eda74bcea91d1a098c74b436f86de3f2c7f983711ff50dbe1b78fc506da3eea1b7c37306de3fc2991c3ef0a5a15ba990c0b3016e00aa72cce590a6a381a7ffcfd71fc214d476a471b9db23fd429a8ffe88ab1154227863b0e354c7e0308043010d248e29385bf1101246e49189250055246648d8919005545f60cc917ca63b0f3490d51e5839a073c2d091e4a637140488e53198dd640f2464c0cb119117be28285ef0ab6157c26193178b5e07228e9c5bf23a54a8611392a0a1bb171c86e44338aea10ca216c5750859232e31b88caa3c3096c8f05133874244ca8b7c5bd22dd49fe32f927ea4f7173493d529b80de4a6a7a5c6951e95431e04c90c6a62b011c83551fb83a647ea0fac1dd03e90bce0f482f2a5ef15fc97b514383ae450a989c7650ec620b43fe87a6918b116c2e288c4a38b01e48e2529d88b64a72804c513093d2576804901908ea39a24adc95b0d421aa44ae495b937e1a8c4ad53118afe172c40a526f87e218641f786150a0a49bc261530f8f0a16ca937c0ef0df213027a8c6f90991372e368896e9b6b1b2c3638970912f367c6e588971ea208ac6da516183da49dc13e928887070e0c2d949b9a51a0ab24d8c3b122c126be4d784cf09c226c24d7c9b909aa26ba8d2c5071f2b0fc41f791a49b97367c6e58f6904423e528e5c3ed07de472a2dbc5b724de15ca985c7b126154c362c18540a617262c310530987820fa2234c9c1136e0fd44e340e381c611a42615299a5321ae434587a290f3104c2e3857d07ea059c29c842d10e6219c43c52f78b9615025cec0a701522e721e7c3cf22590dfe2bb837ea547027c34a92a2a33b02648ce83c1050935661218d3a9a7f0a141884d33801e00640614d2ba5ee34ac137827d1a7d34ae69582771a6518c602786410c611b7e37286df0c4135166928d590a6a3512983ca5b0752295a982c09923394c0e3a78620911b077c4465301827246ca97fc06501054bf63088252a5f7488433552f983d2095430c802aa5ef354469d82731a5d4bd604c824e9a43)) (q (ReplayFast.packedGroup 6 0x964062549784b252640629496a933526413c826d1e115266789825f1e45525e70c8e2304c2385a8b8c58509fa46ec8b8525780aa495aa4ad0ff0add4f06209845b278211e29d6c17f0eb60edc9d654938826136425c54918b524572995c45b265542f63af90bca91f1eb44c9548d840e250aa45c1670a7144b63af912ca913076482a548783b2189aa42c0eb21de48ac68a8148a40f067c2d9453b8b8614ea8a6d20722994d5e05485cb0afe43743f387e1031205849ab8ff11ac5463e05491570fa2463a9b7c5cb0afe4dbaa41c019018106ae2e18167035552062c381d70be951fe0eb8626a42b067c90a547d8da21e7a9bec5c701524df2a3dc75f2261196e32d867ea2f3065405484d322f151e68cb8239144d49460539250a8ef09e46ed54758ea61d54402531d81d64c72a39c17928bd51c631d8770a8df181c32b946d8eae1dc26d5cdab0fcd51ae25e86fca7f7191c9ad51e78ebe479c82a4eb785b61e745f54eb58c524fea759c19f0efe0f441c840058caa1a1c16880049d6308342aa866a9aff13646bf87311d623ad26bfceb71d6610a46bf4eb19af610a4758546989c215caa33c7ad1401519603582f90429518e04b80c0a8c3007401180fc872707ac0f48392a75b163c0de47b59c32041c6c940b18f6a02c238cc7191dd5457e1368f52a2b7181c9d647199e12099470c4659a2be15e42dc915a881b196432d84370b061032387c7190e1e402c382900c8e33403c8098719202d4786a3091e323c23ec2a30cf631ef209847ab545f80ee15dc81892f0a8bb104c26c80d323d1083e019820f2132408aa2dc62f04fe00e2a2cc2c50da948560eb9214a6d70e749ce5325832e0e6c5138377014a4daa8f5c41323d543d61d6932f21ea065c1cb9324a8af1ddc1cc932486eb1ddc1cd819706e9456e8ad85e4a8ab0d6c3bd915ca8a7161c3af8770a8a31ac4310513d8af2104c26a913d0bc94d5e2e58d1526ad42be12983c104a9229e85788a694bb1d7c3d44a1d85f2425a4f0c9e1143a01f403b8a5c93c3278457b544f88de10941fb44f38e1212b427943738abe512a1b6d44f1e5a0db41b98f0aa89f0db41b88f0ca89b1ad4250544b800e086c037856ea893065486c52c3a58607da917d4491e4a48bc7425449a8920b2c16e8ef8a89339fc1628e7ca0431c54392871f204128ae00c8a2aa88f511c75f8eb9043e3aeaa23d4471dde069c7095447a88a069c70c821f1c29511678d821f1df54a2600c8011010549de93b9289050209ac71352c18e164b32225c44b011518ce319803d03ed205e01a92c100fd036e04990c901b61f3c40b4005841a00140f0525fa4be497422754438b620742a20c1d523e937462be8dd0a87f16e427490d6a3df0f1c8f7543d80c248920cdc19b0391455e4338101032a455a2f7c5050bdd4546a1b91510a4950ee20b8452a87319148a454378b12161c29254358036008407e54338022027c9f754318f622d72960d2c103e950be83782010c7a114aa16c09f04ad50ae1e8819f225a40e42b692a303a150a69a782b120d5509e18f8f92a84b011ca11c63d040150861038bf8a83f027c12751598b8a02a48ac8a26a83b18a444683f7109e201aa0dc6350ff607daa0cc061010a4a3e00880fc9f5b0b041648fac981b4a3c606533784a24cdc12a54178d2e095267cc4dd19f1505626084c5083603e2a09d30d0ead50460238200a81f017c161820ca81b0194044528fa81a4a3c13782711cc94a3ea068e5504f64a3aa06c27d04fe09cc7254c0da81a30347148281251d303613b8c0ca81b3dac71982751ef11f16047827908ea1f12a05c153230150263ad8368a1b71a5c1284d8989ea362225bc45b09a6035425b90db216905660ac816aa80f14ac2978756a38b13bc8e244af8a9a12bc44054058ebe4154886859f0e621e8a2f7c0ed0bde07542ce85a10986500e2b581c8a8031bac9ef517788b6134c06985c7015206540da93af0fde1fcc43087d522ed3ea61da82071f514ffe3bf87a2a7fb004c00783590c26086a017c02f0c4a11d49fdc42907ed4fe61c086fea7ef146c88646998d32094a9ebc16723b14dee0b3880ea6a719ec33a882ca63f219c080937a8b271fcc9eb886d0a9212e20dcc0d30202219c0dc83a50f521b142c95239803a008c07c48d18eaa160c46845ef83aa17ba465c5891195474e2ba91d2a28f049498f47c78d324d4a10ec2f707021f1c10e8256a15b42c4856421383ce084a26bc4d7228d163e26c858e89671334259522d8eb648b28a0c181247144d626c913490f315dc8a045f9899a17e2268c4d110f14fd60f7875699f313c42768cf8954b1d7c552514da29a1ea23a4c7490ead469e26e93f5234d4ebe06993af096d4fd626e81b891831ac43a2481d89ba034c2bc88b90826223c40e886711814fce0c29180a7e31ba48ae53ef85624d3c1554c0d84f238b250eca1d00f230326ffcdff02263a72298c5310a5e0d629f6c7ad27d71ec466453e9a07e0bd4934533b88c24cea9f3c5830a854f9603e8874a213007c01283ef01f2130a0dcc8670202034c0dd81b90aa644229f1c17903754e160269384a35b14b48d653e1a0323f241308fe0a7bf03bc27d93dd88c213129edc46109f2128a233c52b0bba118427c86e308cd40ae2ee902a880b10142a04db38bba118427c86e3206a) (ReplayFast.packedGroup 6 0x298e0458d931b1e363410f8bda834f2e6c0eb909f158e0f1c04583d50c4e37241e58a351682298c00880950812069a531ca6301f92d06a1a8dbd251e05b2531c627001e10240458dbd018228d40d3cd991aba36546c181a7146f2d045a183f5168d28d656189e113a615dc51a44b5812a4d8c912442f88260fd422d842f21c212d242ec41310ba10ba51aca2f147a27bc4e98a49146628d45318a3702f61de43ad81970a4e170c9ae4c3d832e15f41fa80a902ce22fa561cac3153601e45f04ac380ee01ec5614b9b987a0f1c62d4ac7878e30f462d8ac703a60f1c1e585ef173630fc0bd93f7191231f42eb875b0c4e32045a591f523e2149c2bb816718e231dc88391d2987f4fdc64945578baa155a5cdc5ef158e074c1e383cb0f6e1eac8f88c7f10ae2e6c2688c78973747d463948578c4e320a3dbc7ab1699155e26684130a4e16fc1fa87b710fa155c430885710da2e6a563c3cb078e2b2c61e8ac703a61eac9fb8ac8987b0f2c1e38c3b8f5a317a61cc6b50e8130de6d182251e9930d68e782530c2e0d62619c1e903ce03ac1e3833b061530be07b91b4985b00441014c2b89a6463a614c85f08f92e7e84c92a8973b140c2fa4b9b885e01cc9e045fb8b8615f42fd948a973307549fb4b978eea12ce3ad83b509652cee20986c701a646f48c648818a0644323ccc5c7032a175c22d84d31f9646349d7854d0fde1e644404ab58afa345a26cc0d309b2104c0bc911f1ba12abe2e2845b09a6455c054917910be2ad20dec17901a22abc0de4b37815237d2599c7510cc52cc62be8b0d80f244fa55ec5c320912aee0e180fe95734a6c361c6c328152ade0549478823f0654068811e956b1e4423e437f832a0dfa0dbc19522de08e40db48118e8a46543a1418990220622559c17b11792abe6d891c4951741940fa4a298b7a06543f690c0944b00d475a411f864202a408f4a038cf223024f6c16b0a81254e00f8029030a4c8a2a5c1b5111e152c2f2484b8ebe29748cf87a48bf301f442543718bf20dc45528953238630da4a9c5f90ebe0dc41e48a5d0f4a479c3bd81750b0e1d7c4aa895328ea20143b8863b26210dc62fc83710b0e255c6148bd9081e0e8c5978c2b040e30b41d3839b1df60f747cd49d19f223a641678fb086e317e45ec83710b0616242b8840f02ea47e45568c2b185a49c45cb94b1185e066403e903121d10dc62fc895706e230a24abc5df25aa52449ac437186e20f541ee83db18562f641038efb1df21e443c78f031e0e08ec3b58ee7045a3c021b8d1c30bf22f6452e912d24da30d48968c2d225a49244f6837113a230aa1b8d12d24921d7c3d285b10b3e297436285df12a60dc45578957187e1b9c37090bd187a0d3444a8175144a0d141f44371840e0e9c7c683711f3527b689683a293a3081c7cc4747860a4b522fcd4bd2986161c5ec8abd011630e43d589ed221a189c2f8816f0b6a17342fc8b2f21ca30cc6c145f994e22aec55a8ab31572274428180a90aea0fd43a385f9156d27b60eb8175186e43346b38503099627b45458a71156a2adc4e88747231d27b687289ed173631046218b33231e28a24f6c0c514062cc459a8b3713da2c348fe8413076e44a2501ca0318762e64512918f1879280e2be85d70eb605ec0c787dd020246145cf8a0308262e74687887c957b161c0ec8899221a4fdc3138505298a311455e8c47189a312c62484d1167553160ec93f72989531e0bd8dd0a98752f461c94c3298b1eac61b54c3a13e378c2e58174a7af06542bb93d6a98330cc59754bf840a5022a5ecc350f5a30e28f6c17b2189119e2e78466a33705ec45e91ed2335227644e90c8a977073c0e6856d0b6247daa5cc21725a6085430a800f20953e661d38f98a8931d6ca245309867a4c228d6c025005206948d654b1985605fc5cb537b9aca38bc1158e4ca31713a48c5537180ee43b2935c0d3263e4dc244ac57b00ee0c7426e80d502421f443ea8867112a49aa92bc5c326f547662e391789867059c6195149832a476278bc7550ea61ff2788c5b90bc912de36884b69e1f18dc39386ba8d7b1a2439586bc984312346104db98c7645222aac141091a031229fc651045219b42aa8db883f73c3c29f826d04c252c47888eeb03f63862788c3e11e1f1a6ca5894af293e3af60268d9184b241aa29fd4b10d360964774853f24ea527a29fd4b91e1e495ca588ee904b2529c78b906b03f620f40078051008e385c303863d1d7a364423a8f110a6a14fc114821b1ded14fe5f9853f17ed52e6a588ee90c93015412c8648a4af52c4774825924ae07f47885257a9623ba412c93c729723644a588ee904b2419c78784291d7a49d470b847520d6422478b8535194e32942e79256a97352c477482592629018e0318082a96f006405f54b5808628ac05f54b3813602faa58c69b27a209cc13383e11e11527ea4f8e1d1c2e09ac71154af9dd23bcc1358eeea7a352bc13e93d0a95f3c4c1318f34a95b506c45054ab8ca23ac2a51c75d06b1525ea4b94a3295352a4774827b1e1552a613482651ddd525ea4e949707c2527aa53c647294b096441e54a387c2525aa4fd49f1e2609a479a549f850209b47855497a932527ca5082590476525aa50d4a11c2e096c70954a184e2097c774549fa932525c7848e1904ca3baca4ec2590475526e9ec866ea933)))) (q (q (q (ReplayFast.packedGroup 6 0xf3a26dc7ad132d040e68c898307da009400f8103081e359c4748513068a0dc43d684db12e224fc4a880d706323a726b3c5e3081e185430c861d0c3e183498587ad139534664c186190c2a007c0e9931d043251ec38083c30c3a187c30685e30c32185498587ad09b625c44e58513068a3cec7d68f1e933f1eb44cf4d17840e3aea687c179032a46aa2a5c5bd032a13740698593263e152a644c6190c3a187c30a860d0bc64c2a63ec1d923e131de2de9048988b0fb41f885cf2011261e11a820706323e224b1cfc11f6a09bc7ad446983aa47c431384689283171c89d48f9929223e2474c51301765132378d2f723ba4c421bfc199275505c64c188e918ee137463e810506fe0dac1f680170c32009430a801f191202140b8890511f201ec622825701fa086447d80d5063a35ec6b98d711aea148c16887391afd05c61bf88e918fa31dc6448d0f0ebe177c9918583020a005c00f8085130613741f68029004a252462280fd0eda1bc40b880d51ada35e46c08535130d1bc64a086f112c5252603c80771291343e0bb88e91912260c63b84dd0b7623fc8c891d71291322663e875f0bbe162499188e9020a343c1bf898318ee186430e861f0c2a183464484dd0c32187430f86150c1a4c2c4a786f11925343e2c483ed002e0fbc33e806308a531165528c4498fb0dfc4dbc9970f5a262a474cc7d11d2265a26dc4d509b626dc62389ca91d3245c64188e899134c2c4864c83802e00a40b58c7e91d323fc474897782ce261a474c37f11d2005c014816d1316320c4b08977074e05ec1cd81b712620f2c0e98ec299070dfc474875f12320f243d285b1240225dc8e0893098ff1d7c2ef83ed0b0615042cf91f712a531f63d68c7786fe262a636c21b0625242e3d6890a98d74c2c4954c658c32187430f86150c1a24f6985893c966f0dc48b0927695971eb449f499995963d947ac825f1c5d1fb63f69182923316ec2e48928910b034c59b437f9306005c0148025003e0dfc5a08c6b110a24e448d94812286075c0cb84cb0eee271c82a89990b420e6c6328a49288248044d9922d12d522164c1837f18d623fc22d846d002e2d04014816d0bb60dac2ea80250a4e16fc44281d703b2244406088df032e059c26980a9205e38343f185e911061dcc8d6488598d616fc293898306fe23fc22d85d5221a2464488819702ce1ddc1cd8597110a1fac29e90dd23a6237c28b89349233260c88684cb18d623fc00b802907da009400f91430eee31b448c892d075631dc5cc8c6311b6021448f83f500f248b40e48de098ef24b43d5892a98db1ddc2df852708b617540cb8167230e165a635c36b1302173482a81d718d526ee6d590f086ff260c1bf8b4118da26ec48488d911ee17041cd9178937731b45a08029004a06cc1b581a508b606642ed852d13761ddc9878c770b6a318c2ec88ef149211de2668476937706cc4dd4c77804a00a40d9836b034a06642968777261e16d42ec8c7391e61eac47a4c6d968206cc0ec93f723ea26ec3bb8c6d12122434482890f18e31b1c42b4c6d98da31c24ddc5870bb626ea638c92d138e272c26889b698db116c0cc85d522961fbc3f9892310da271482389b28bb305e42ec437f83660dac4c1837f18d717342c385db0a5a00a401281a5261e26ee3af895286ff0dfc0cc80170052009400f890702f246345a089210fde26ec1cd85c902ce430a1bfc0170c3200a4012860d003e31ac48388f10a6e4fdc313816d12421ae44dd839b02ce0dfc3c68ec898d7173482a81d911d114de0ec88f088ef171429383f50aea45f442f887308ee1e3429b4c65820a1754236845b0b8e437405480c10fc634644414c638a2a472a4f6c3ed002e00a42c185cf13d931866249037136931364788c4911e5312e2678f109893161c6b34c478a32472a622c5230005310e03c842e9027065440990ca988344c44a94bdf8bb6161c9914b9ba7a252ba5a0c3ed002e00a40b592f69663187430f860d0c32185498545a58b5216942b7408181020542565cacb04e209947d94acb9c9a096c7214ac781a631fa36cc39727291b5e36b85ff0db1298e0bc8b30918b0e8435f47cf827e0312357c6b30d5d1f0e1bc8849103102be3e187cf015e000406c485788260fd446247498c8e1d220e4c3dd1736069e8a78a630392069c56383c70796215c56586270f563202565c52703920f2c1e38ac7034e298c42b87790bae17045658a3b18e231dc8868b4b09fa065c1cd8c7d08b6220c3f190dc95970f2c1e38ac7034e072453187ab10af28f442b8c8918e631e4293910d0eee170427586a1169a13f40cb80a918fe175422d88831851298e0e48ac7078e0f2c5318b41147a41545a685cd18f230f45654b4194c607240d38ac7078e1eac51d90551696173463b8c3d1591298e31381a7078e0f2c64087ab190507261e183c7079631b40d387ab18d5069e0d383c3078e2f7c5608ac707860f1c0d38a311736075c84f8c6300f6189c6338dc918ca31840bd81c9092b15d424a91d28393059c59f41a79736069c2819480834f2e6c0eb81c9034d28d60848d5c8393168482a41a79736075c84f8ac7078e0f541ed86271b920f2c2f081a70392157c2b2856d26b228d40b78b410022298c61fd423168f4cf43b84b41946a022c5a08d5d1b2636546c192d71add2d06060804d146a) (ReplayFast.packedGroup 6 0x3c5229bd05d0a6e1e447814537858a1e447a44445856e3be479282d11e1248bc82e83d5088a0e3228fcb1f08d3081c5a744458f223c8a1c6cefb1e360b1479b41b986760fa20b8ce091c0e09bc702416d8e6e17d2042c1b9010a24c2081c1d927ed02160b8840f132e05c40b681030109062e47c88e28207187401483dd07c60d646f54085820605b400b80250b9a062c060801f037203ec22285a10b3e1e5c0b889830c2a443428f808508d20e341e0833d18d90e36368838d11ca221448944698a3e260c30c860d010a11a474286c101a6035c89988e4810b260c00b86190c2a183400f87010e5a1cc489982030436021444b91d111c5062e222810302da17342e585a10b3e1e5c0b889830c32185430681d927ee1bdc35c818b1e92256c1d087911e6d062e30686190d720fb4363818b138a26fc4da913307ea256c7a1444582061114258c1d923e91116081816d0c1a18642e68c630d721e5c30a86f70372260c00b8025003e03ec060844508d21b1c49589bf110a23ca234c3ed1d0a3d247a28e2501a611d447844458b0e0fb400b83ef003e17a4041844e82db040c2c38983291217b45a084cb02da24945248909032a05e42228c49206e271459d89b2888b24943cc89bc82db245c00b810300522d040b6801f291241543cb89830c32185422288d902ce11a429b8c4d189240dc36386f7010a23bc6c5807d11c511a6a4481950baa116c23487ef230a23aa234c7751245111600b810300522d040b685870bda132c00f81b9004a522407d8983088a2abc2e18195120e05e40b38663231a1fbc1789144888b260c06981950f2e040c30c8615189240dc37b8445120a15d49d68900888b034c2bb8167096239e43638c6082e305c44bd438d831631244b441d5876e1d6c1c69184837707ec79141b98372040c0ea914318e6005c01281d720aa1734060862703aa00a40dd89bf12562714054890d02da059c70141bb8c1a18640ea81d720aa173435c8017004a03048a187ab037617f449641d598c631240b88983002e00a4012801f03ae520431384cb03aa236c48e8921123e246c90a85750196310c47b41d583ae189c00b802518920304631817107da07544d188ed134238844d241d583ae520426586270b0e318c6248983002e1874014860d003e159c042816d0eae1dc433388ff12ee075447888ef26fe29220eac9491b05040e081898a8373040c0b889830c32185400f81b91352067c1e1840f240227244cd896d0e0208643688fa9129906e62c381d5113206e40dd81d50c1a18642c3889917321ae40b8898307da18548a189ad0dee272c8fa8469263a36d4350901e8377450c4e041b98b0e075444c8b9902e2260c30c86150f2e1bdc0dc87ab137d06e60ea8b9903724c742c841b9973206ec0c58445037216463d589aa888b1eac4b741bb899652020dcc1d50c1a18642c3889917321ae4a2081b90f5626720dcc3b503721dd491641b9936a0f0c350901a83171b1c6e541038316040c3d681b928f6265a0dcc171002e007c4d689030796074c52e94bb243a03ac0d8894512ca494c62383451342022485f41038206178c30c861d0c3e185430681b903764c2c4df41bb8372178c30c861d0c3e1854306930b037605c420789aa8377260c4ac8c891396243426785b90baa15ec0bc90d7111e040434e8c93076e40a43ad81bb0b221654222887c837324c44c181710206062c0dc8c4712fe25ec2bc89811896223c433929d0196035c1a2896107820c4c30a801f043506e64c086c5188e26bc4c1865912fd062e08181711306062c388881d112624cc3d681b89127103c362898311262b2a40ec7ad103a24cc999893e903b06e499989c1155e4baa0dcc4dd134626b43af81b9111e50fc481471182061c423c9c58908a51c462dd8983031613740b8871113462474481857b21ae224417888610ce21e4c4d28c830f5a26b2388d47b1306062c40e947b0b7613742bd90d711220bc443086710e2223d448b89810f27116c05481670a7611f43c981a891eb1eb44e347118b76137486b889110c20f0c388932b13011c461f680170c3a00a40b58359261a37ac1d08954871f0d641c7418b82e223d447641038316040c38888f5881e1eb447a48938a964baa0c5c18b11fd20763d6890e831724444c189ed0e2220740c5947b133d062e2bd84dd0bc624642f288930fc2223c2ea80170052009400f817b0316246c48f8527082651ec43e875b1259062e2bd8977031524462bd898309ba178c6b389190bca224c3f08c89192605ec862894e903b040c2f189830c32187430f86150c1a24644f6881d1ace24f42bd84dd0bc624642f2888f0202186430e861f0c2a18340bc918d032a31aa40ec57b09ba17944478101002e00a40b685e303b6007c042891102f2463440e8195123d244649a8911127201e468c49598bc63192388c5e302e2186430e861f0c2a18344ac84da8973048438884b892b3040c0b88d671342256448e4d678a16472a4acc95911d934660b38d8292b3240c2de88b911261f8403c89ed22722692081c17113060fb400b80290206240c68c8c4711d2144c4d08959123a27b426a839d20fe05b44d2889102ce0bc4762916f03a624ca68cc10302e2178c30c861d0c3e185430684da92a30f2452e44dba61626aa1e7c5cf2619040e08184db0ebe)) (q (ReplayFast.packedGroup 6 0x41542c39489162217b44f8817909960f9c1ee8983163e2d3c52e8b5d00ee0ca41d486c51b8a49aca2f808b16ae4dbc5ac4983a2862c446f190591b7e2d4c5ab84d913e126069d889770e7925fe2cf83dd20a925de31d86391029100630385a90b3e490c40a801b02ae10048c0497581aa0c8474c4971875a047a4b7c5bd117125b612c86aa80bf017c32882c31d6125564aa8fa092d71d5444d49698052005c1f6816b2619259e8378647282525967c882dd1fbd258615591df06e1256e15691e106e125666e182291fb525561178f4c929b3e6c7ea821f044e08947b88ff9284a374a4a4c6a11669251617c941e927f2fac1db8b88927b10fc88c493985960cba499c29106e11c2e385868308ea1aaa296c1e90a5e14b449949359a5a08b46a349338d1e434a48fc227123d24c618192d2925721243694925808e020a491c46d007d24861ce83708a1b14340a5491f8ca2503a336c62b04461944336491d8892022a48dc6370e6619fa48cc2c5277d169e32b85a691df10a4477491396ba059c66045a78a5e14b431b91928813016c086807e81e7169c295859b01e61022488c2fd157513ce08784f2921b173c25144f388de13ca484c25d1cc9241e48389091c7a09ac7254909850209b47d849079caa3edc1348fdc920b2414138827904be3d7a482c9051c66096c723490584c209cc7134903a0f64fec40a49018c0e182437c48ff803e009407c48fb8aea379a08fc4eb023d23e604f80f891ef006c01080f891eb1be406490d491e707d40f9900490e31a1c1688091257e42040f04383870a0e0a279c8d9084a0a6443884f291cb39647274719a9421c622fec5fd1fd61c5c7f645fd8e0e1c347f445f3880e45d4a3845518aa202142fe850707e20fbc012801f0be625c437384c914ba0f2c07c45fd8aa21fb44b885f38be61eb44b645f38aa2021428185f303b2075c33145f3810a22042a8c0850bfa23944b484f70b9a17cc04285fd11ca25a427b83ed07e2173424f83ef20a6154409391430cc5239647985510bfa1d7c5ef88f512ce23945a0896a91eb02141f683f1004a40ec9ba81c1025a4d82472c5510bfa25bc350860d0c3211b435c808507da138c1fa901d0a0a23942078965122630f447d48f392de1a84306861908da1ae42fe808507da005c0128627221a25ac28284fd12260304472896701520fd473645518bfa25bc042801707e218641f780250c2a183400f86f910aa211c26080f911ca13dc4b481d70d72154448945fd966225ba2a8c0c10bf90fe621483f886e715b41b940db85ae036a257c551095d23c60e9926091df00d4a0e48ed807a506a475c0952865238e274915889af104c26b428780820a1a01bc5c5006d16e62dc918a91b70f2ca5d48d98c5a513a1fdc63507f5024e130809291a30a4485241a783ae069a44cc6891e1d14ee2bb853a9127011ca06488585fe4fe2331c3f10cc521567a88084908f49bc042446b808e4cf2051c0a308d51a660518698903b173c46847ed9f2a02123e6d1a501091f2e04290ac825f04bc9e647b38baa424a26bc57509ad1c4605d93b88cc7442404246598b963fc21fdc04107f518c611c90dc8c0350940a845378a161a42202c5bd0fd90f4e0bc8b0c86a3065492842c7808645ca14acadd02ce2d7a149cc0d056a0dc2146c043013204ec05f42878c6a21540fa421183920f4a104c04f0c62126491a918883e718bc8114093857a024c96c41f184e609e470941df8b9e10120e7cc230f5630920ced3ed17f103760f48011004a027c82540d9907a41ac304801104a902be31792a8801b00341d1403789a64caa006c1e9074207cc105819d015e073c00680dd0dfd00360ef8287052a0e84146829304b206cc15b83c7242e0d540f88209006e39ec7788eeb1dda023c02f81090a6e055406c87cd0f7200343008210841338a471982271c621dac3c68e3683e339ec7788eeb1c26017c85485370411073e057819d074207cc1058287052a0a4c12c803d058e1bfc15b83c7242e0d540e78e191c36387c6fa821f06be017c97981f0839f073c2af81cd0b42485c1aa803d03be492ca5d8595043e3c8c73f8f191e3a0d44047805f02aa0d7c3fc89750f6516565fc87ad17f90b1e10581e901bb004401283d5209502be0ce83a103e60a1c14a828d0526096477c8ee7041607a470a8f0307aa39f4084808f03663bf416383510ff220043e580af01ba036423a84a900b63bfc0428d8f0092412a222cb5b05931eb45af419d83e60a1c14a83a1051a0a4c12c8ebb07aa082c0e6819d0dfe0adc75f8e031d923ae473b862f043e4b1c01c420b86024ac20f9c287052a0e84146829304b206cc16484450392485c1058f1d1e4a3afc7758f230caa1a0c1a887f9110e07ca105c20b1e923bd47658351043e1fec41090848417165410f820b1c063b24a2d870b107d165632a8ef31de21a0c38585370f3a0efc3698849108d14de1af83551dd9082e32a821f007a07c43fc87fb211a2084105832d0e160d5479f835f1e5511161648f051df23aec70a8ee71e060d44341870b0c5e200c3fd87bd10421aac196846d08ea08b41158eff1e024a2c6c742c9888a14dc7828efd05923be229bc53705820b147a045379e3a0b6c7924445888a0f541c6444587860adc91784450a6e16462c88f05057e3bda2c8c2c50572) (ReplayFast.packedGroup 6 0x1ff41d2839b0b920a7c6498c5d15b629340bf9153101e51e405487f102c2244c65987e103de3744655429f874a0e6c0cb85c90f6225fc62d8a4b15b20a7c4b881bd24ae05846588ca903de32fa413c2bf05963c34a168e828ffb0f4c3fe85b78b6e49c462747fd86da003448b83d30736065c3b9859f14ba4b543fa83e31e3a142482a8efd095e454c3f7883b06ee0ae45ed8c5d065228b23facfd5129a2f6c5fd832114250db61f083db06d912be2578c908b6f0eb41d38ba686db0db41f3800d122e0f4c1cd859f1e5a268c28445739e6a1e3479c45499bbe1e346ed4509976a1ec44d0436d87c20f9c3bf877b06ae0f2c48b83d307361df42d881cd285a0db479444af8f62324a252c1e703d20c320abc77b0efa1ff4914400d895e0f2c52e86e7010a1b14552875f2286245c1e9839b032e1dec2cf800d11fa2afc56a8ad90ffa267428489d515ae137406a85b70ae6029c054888f155a2b4c43383410d6614dca498ad0801b12bc1e58a5d0dce0214552875f22860f4c48b877b0efa1dfc2d885ad0b3e15241ad87fd133a00342528aa50efe1df41a08251095e0f2c52e87310e561b9c042877b06ae245c1e9839b02ae0f9c1b644a58a120d5c1cd83e9094a09440ba87f50c7e191c8f047f582ea09443b8855f03a215c48ef823b12ed15c68b9800f2449129628485c90d661d144dc84cb118241bc3b885710b12147425280a5144e1f9c17887e11122179465f902d192100362cf875f095e0f2c52e877b0dce02142a487fd0a1205bc4ce877f154a0d5c2d883a306824b541f191f90fea073400690bd030648949b44549895e0f2c552891707a60e6c0f3897312be0e9c2a4894310230f8c2c6454983ce52347cd44af922e0f4c1cd877b0b5a167c408875f154a12e42a485090b0625a49028827125e12bc5d048278736065c2e487730b3e268c8c1880f0fde0584178883b0c06209c0d783770ea2029411987950d3609b41b88341056125a62d68aa509721dec47e8abf095f1ff452e83dd07b612ba2a4c81107a6245c4d285ad154a12e43bd88fd06b62a3c4d18abf159a2b5c3af839b032e17243b989690fde0404178883b111e06bc1bb9457014a08cc55683410562152435a877128a62b4c2c48ad928d22b424d2c16f0b5a2a9425c875f1022245c1e9839b032e17243bd8773134a268c92b880f21d2261462c87ef02020d6c178883b111e06bc1bb9457014a08cca60834105621acc3ab87fd0ee2514c3a1857122aa32fa4d2caa5174e2ec493881671db2059c1ee8ec092d32a3c8a98acc902320443bf83a306821dec1e989170ee6167c3af8aa50a1225a42c189a5004e07940f488fd24861d4449789ab8736065c2e489a325e21fbc1788603035e1e54052869b055d26963fe83d514b920463bf83a3122e0f4c1cd85c902de20424cfc58724952046552899f134a2b3455f83d507c62a7452e92d50b1915260bf88fd0ef6167c3ab86070d66204439e84cb0d8a1b9c56a80d723d647a456885491bc628a456c49a5954a268c2d684b906821dfc3bd8357032e1dcc90292f124ae1fbc3f8898505e220ec3f0835b035e0ddc0528233134a4da43ab49a5954a31644c290bd28a615c42c48cbf07aa0f8c0c78ca70fca10ac79e49a387520eb4627499f954a2e9c5d88a8f24e2059c4cf49a1a0aa2eca4cfc3d507c63b0a4bdc3a924ad25de128817506de1e349f04967801e44ba14fc197053e465a4aac7b1131123069fd8966912b25546d7486d845e3bba2f6cdab18ed164e00891208a13160c4bb44b987de02143e688ff0dce1322257c95707190f4e3bf83d3194225ec4bc89170b921dec1ad8acf095e327428484b9193d14263bf859f22865224a298ba91666290225cc77f07a632844bc897b159e245c2e484af193a2a9462884b917520f2c4ce8a5d14821b143738c9b112a2fba25cc77f12f21dec4bd835b159e2a9462884b9032a059c3bf897b12f21dec36287fd0dce326c2a580d71a1e29042c99211068a132c4608c98897329741d2808d191512be3bf875f12f21dec4bd835b159e2a943be85a90b3e177c2c18977191618843fe8a5d17de4d641ee83db0cca41543a18417193e132c9f28c9687a71dfc1e98ba9228626821e9c77f0ebe245c2e4859f032a268c2c39489159e2904645817907a60ecc4cf8c51193a46848d1918d19350f4e3bf859f159e05e42f681950ee60f4c64c9177023e326c8d08c5087a743a43f987d510da1fbc0bc84cb0a1249ec64b8c9b0afa01e4a2e80d3095e12e41e949a38efe26863d88c9e933f1dfc4bd89791916167c3af858312ee1dec1d283b314ba2014628497792ee1d543b84917922e29d24cdc4d527c9055e3bd877f06b61d141a083a307ce3ca2029c75f0b52167c2ef8c830b06209c40a87712486014c9a9897702ae103433f4983a0aa522407d83e7061510062c186f3010a1d7c3bd85b10b3e177c402834d0802209a48bc98316b650c44cd8b1107962974362898316b6245c48a8aa50dce2cf45ab899d13e2225458f499d8efe1dec5528357079629743fe877d0b62074c4788345039a47e41f4942d217a0e8c05b93689337260c5ad877f16a21dec4cd83ad167a2a94a18499b833216ec48b891521d21fbc08087b11076223c5ae90d7154a0d6c2658b3d28ae2cbc1a0922693071dfc5a8859f2286))) (q (q (ReplayFast.packedGroup 6 0x9bc1388e68974f3dbc7f049639efa3db413a8e3684b7258c5d3826304b52e9e5d38f7498974b4c5ff8148988f04fc7774c43801e00640634c3d80ba19449074c259f8e0b2c74a415d82ba0612484c3f112112f7e48c8f8a97bb1b7c1864ba792c609747b3425b9f82096c7ec4b8d9dde3c2c12d8f1a89830fbc1f884c101092cee1b88b35a3c22cd459d825d04ee3d7a59dcf6b04d63d4a59ad1e123c609f47dd425f84be0dc2599c3ef07e202142838b3189822cbe95186eb0d32130a586ccb7099e32ba47dc1f106e116fe2df88fa959707a436f86fe94471d0432b874492130fbc51180848dbf1bac04286de835706540bc8dab035513862ea936c880b13842024907920e3a4c1188d70920f089c1128d7c84bf241c5658b0d04be2422586cacb1f8a09d47234acb84ee09e41308e40955b0b0c7c54a29808e0522511c5070985272e023928081e303c482544e389c60fd423d49c799861ebc66049c583f63c4a0f8c9c503e23bcc1388e22938b3bac9e58e1893833164482cb3d02ce2afa2d8c9050b6126fe1d583b7175126f60218070936b1a2439390ce8b6316c44da827f22bd26d671482671c7926ce0b38ace837f06fc0d249af8042004c05f49ada73a410c62549ab98be41fc9e984e119592696022816a934706649d3915286af0d5c1aa8617004209524d0c317023204346ff499d84820dc2408c8111e59263e0bc857b0809261603c8b8e9307288451187af143d25fe7648ecb0e0a3b1a4bec6fd120211624bbc7af144525a6364877503a9255659587ab165924fe30990aa89d30e2c889839089cf13a451084e7143113a627884e9182d056e028815b0c16080248bc7ad17d524363d78bea91fb2fa43d88be6911f0f6c44241cf839e1eb461348858ebe1e9600687a4904f02a470f48118f223cfa402cb8d127e2f7214fc3db06822fec14f87ab17f90a7e8f3829e8ffb16b43d084c88feb173c2c188148c6318c48c2437597162fb45f78b1f0b2a2fe41cd83a902fe454c0db87ef02c220ec54e837506920e6c92b87b117ee31fc2c1894317f6003485e8f1722b91dce3d68b2c8de71dfc98946b78d6a23a405d85130e220ac483c87c71219180e1a293a48bcb161c93d45b1920a3dac7db82651ca916a692a906a8a7316243af90fa8a1341148e944af8e0a4b32255c62d00760fda227c09f01f910d6315822f204510063038d1287a704a491243ad83d22214981436d83f6388c78982651de507362c1856e838f01a40e341bd8b12113a029c0850df6488c37b400d837a014c1e4891707a60e6c0cb85c90b52167c2ef875f14ba46843798401001a450c82a94890b0e07341f3944b06da0eb45478a071716059c9b843ad832e0eb40bf91530752468c4a68a9c875b2b3451f8c8d240a468c8c6436d9762323c5fb83a9129900360de80530ebe46841e48a5d080200341b68cc10f6232fa1b6c36d122e0f4c1cd81970b92059c0d6891707a60034029875f23420f2452e81bd08020214379882d06da1f9c29e853b0f1a17241d68cb9032e1dcc29385d50fc6220c22d8cb1198a059c0b7839b0efe10d452584df09561adc94883a30b12148c76e44ab9d920f8c7704435922e0db43f383ad00a61f842bb8167001a16c42cf9201219614221d6c36d0aee149c48b83d3001a014c3af91a1079229740de84010736065c2e485b10ee6174c3d88c77075a32ec3f182f1149a04044418891240217945da84ab27150db60068adb0f622b62183c77b0efa201491441bd80a61d7c8d0800d131a07a401181e7003a0f242cf87b11312450c4c1405380a61604006891707a60e6c0cb898d12be25cc1d3895511fa009c00e85a90bbe450c497818524ae2614a43857f219a4bdc473875f037a15bc21a897c839b167c4cf405380a6450c1e5836d001a245c1e9839b039a0c1c62e8a4d198a0eb42c184af12ae0e9c5fd88110fe90eb600683d315b615ec48b88e31966263c1cd81970b9233044898c770fce0bc429e88910a7241fc4b783f309ba32ac65d858926a63622183c0532286073400683cb06da245c1e9839b0f62292c56c8c5b06420c1c0b78cbf02ce3afc1f18ed4860f316c2c184af12ae0e9c8438bf8839b014c8a183cb06da00343bd877d0b62167c0e981cb039a47e42b680ed12ae297404286fb21de195ca378d1524aa225c5fd829f8f622fe2029c36d001a245c1e9839b032e17243bd877f0ee6167c14f8827060e31745da83ad265e203c3f789131076014c1bb8751118208cc4d591da860f167c48b800d053e209c301836d07a60e6c0cb877d0efe1dcc3d8888f0a120eb499792570fde0bc441d837728ae0dc44b487fd1e3a1c9438f82b9057a3cec79f8efd060e3a0a4b4c00d07a6245c3bd87730b3e076465f805307c6230499245098a1207645d9482795b61ec44b447fd875a3c744138f408c070e9414f800d122e0f4c1cd81970b9216b43b9859f0ffa317456d8bb5101e4bc448987ef2912014c1788603198a1d440d787e50f2a029426584730d36128c65947fd853e167c3d8888f0ffa25a6a448ad8911f522462d47fd8f420e941b6800d122e0f4c1cd81970ee6167c1ee850925e21fbc41d837704661ff491882bf0e46164474290971e8d1ff6792870d05a20b5c7908ef9212e39fa14fc00d0b3e1ff414f83dd0a110a7e48b83d3001a) (ReplayFast.packedGroup 6 0x29240548431034e1f6484f9309074203144f0837a8dcb0484657854d149202a421881a707821f648d486e50a061bac8b891150b3e16844f0808b2266000c06284e51aca35a43ce8cfc8dcb15345248121195e02a4218833d034e0f043ec86e50b3e16842f49133018a05d41f192410f36092c34888cb0d811b960908caf08621f640d3854d149202a419e83c11bc61ecc1d082410716278404587490f160c4418586e50d9e086a3a4c2ab1ac61d243c78d6a8f671f642188de3024232bc2a68a49015203140ba83e30f372784045839d1ac51e2e04a923d01f51b3e00794828d4f171c5ea8d09032a134c2ec91d90f1614a22a6c43102061f62294c0a90b8e116c8ab8c2888fb13f42fa44319982069c3d5840f19850dee0458d5c823b1fcc3ea811c834f1f641bd8121195e10c464e8ad70eee0e6c0cb87d903ae427c0908caf0b8e11f45cc8881149243743f187e70fc2069c66a94c719ed069e2eb81d708b632dc441879d0da2069c693447da286330a218d1430f3610c467487ab19d510c62948a490eee0e6c0cb81d7228641542d09481099643743f187e910721a743ea847d086213f48f78a650f56324c67d8c8107561d6c03c83770f3e0afc93e447d8736065c86e87e910c6116c9be894107d61a8468689c308f914a63bb81d7228641542d085ef23ea480466187ab194d0dfe3af91a086f725d43ec812106f60dfc64e8caf020629241cd8529152a18c45714529873632bc0818a4921ba1f8c080914b176111f61cd90dd0fd2218c3f1886710721dd42eb85c708b6134c65b80370d9a1b3c4a088830f3a1a9c2a6852906ee22749bb437f8f5633021bdc9750fb20484657837b08fa040c524837f020629241cd8121195e43743f18101162e0484657839b0206292486e87e302021ddc82c808514c643743f488630fc6171c22d85d909a632dc01b8941126e1b141b8869b28aa0d0439e447d92ea2bac5df8ceb20b22a046728a4903b236fc8fa93870b3e336c2ae93f1082613349c08c6686ff2a545838aaf20b22c021bdcd0112ea1f640908caf06f629241bf8a95160e2c1455789710ebe2c048d08ac486ff1ddc1cd8121195e171c86e87e30fd60404466837f138e298c35087950ea22c5ca298b7f001a2214886915d07aa13f44048f3486ff43743f185c708b6176426987b312821c1c5e9437b8fb20764886850523ea1ddc1cd8121195e0dec2188d070ebe479c1e4837e86f7330c22d81d9221a132ca44859f0b8e457436287b310be231c1bd86a119810dee0ec91e7079252242cf915d221a141426591f50b8e1e5423e8751014a02b4a29837107aa0f6c1bd8809209e0ac265bc4d30f65329e6498d0719f612cc6404b1797aa454c66b4b0d8ebe2bde9489298950302a44ba85c7177e339422d84d30bb247648ab878b1851298e66a9153179d25d60ca8197177d216e99385208fb32d6456b8cbf0fb232246bc47d9997e04845d887b10f5a330c3af8885001a0e944c78cc122d62c322c7d1ed236e2aca090c121229e35c21ecc08b1b0504863ec858f07b235c42e6903703b2075c5248bc5081e445462484cb024233ea2c7c58f0fb317946b8458f87b235c40eb840f1892163c6b88c4907b2103c0ec8a49086213643cdcb070f562c12218cd070f5634221eccd71189235c40ec8a4903ae0f6481b85cd0bca445426584310b1f2f4c3d58bd4886304846748b0519f6343468381790afa0ec48a5858f0f360664a2e41218f562c1c67e8d0914c615f403c80d30e1a04821eccd7103ae11b46be85e508622efc58b8bd3073622140eb8bcf03b229241ec83c907be2e8c07f89748863173488a84cb0bca1d7c0ec8a49206e10c45408af71602065420980d3001a45ea218c5e5206e07645248ca709b232da090c4ef0826524c435886f10b61f642188723024135c62368d7d197d055e0ab931286ff0dfc6b84c8fa1b645725bfc3dd1109298e5838cfd1a12298c5ea4b1796fe075c58b437f991e329c65b8c5902fe0dfa6bec54b16b135ee105873e9ae708d44e249c79926454c5e946d9832e1b622a5c54b138e343e1e48884938f271c5528d788a97152c6874d71801a35ca687c7b11981152e6578d0f1ae229246bc875f001a45ac3d191f70d8a2ec42a58cb69af31eb46614d73a3ee2ec26b8c7ad068a144c2de8ad718b2323c66183a70ebe00343bb839b23ee45ac5d88cb70fca268c26a8235194e0dc435a86909adf00348ae4d6d8d5a5142388c8e920de1c426b3c75b21b1351e26480849407142c5014d19816a437a68ac48d056934066808cea9a274c543014d0f8f5a330c680c40f193932261e5888499071ddc9924c7f814e380a532ca650bca3402532c197073622048868d0d099613f42828cfd1492437403c87e90faa299493e4c7398e631fc7bb82811c6131fe13e827f1cc531ce7388f8504f64042636c2b505564ec49a6490381460e0a2a3d25512064cf42a34c6b907a18f4844877098cb1734815494b83d207ac1e0838a928f23844a384ed1295318697b848d21991d362f0835906aa14c43a6920697b3477c1558bd8989b0134a114ba79c123b841368ed291774b5400388ba805703b44848507068a074c0a7814d008600ac62686e7174d31360768507098a22ec2d79402805703b40159141262e03a25d3c5ef291e26224b1c963174e)) (q (ReplayFast.packedGroup 6 0x341e6838d8f1fba3f7c3838b2a9b1f362c6838b2a9ae335c47a64ce992b628746748f910e3e3e8a6c5c71f0e2a405a683cd071b16363662380c49b17341c3e7837104e636260628d81827e3cd26bfc13f1e351f3e3e78f1a9afb3a641398ea89af304ac0624d719f2209cc7d14d078e0609646748d071ac935ae01988f310061ef46b4810d1fae3f747ef8635259935a67518e991d563aa431a92c09acb3e447a68fa31f4a3a4405790951271341e12c870315d6256c68e82f71a0e35767bc878d0ed63df2683c2b70066341c47987fb1042349c6a0c10d065d349e7ee8d098f1a1dac7f04d079d463a647558ea11a0307d484a90a699fb3f7467dc78d1fc133de754878d1d5933ae92d895a99d309644ad8a1d1f223d347d18fa5015e1fec41090a71f363bec672c2fd025602640e18f5499b70ba434a8cd7851246e266ac065194d33461828052999f28949ec8704998721445124cb782820a840624caf887a41ea336c62b0ca219b444f88a1211a1fec1068001204518a601a86290812483495e4c818e721124640444780c6021c2239364994f010c09d92e2993b11bc1434c8792324f241b44939821a24e2382c705257510de3b484368163190c14e92ee807700ec05883f6990305142924c7b895a2dea537c9eb14de01e45914c678ed2512a5a2c9ff16da01e454245578aea155a3fec4bd22d91b2603b8c668b0b1b9c3fe447d8b0a11f2363c6cb0d8e1b245a241b9878e06e2637c69728590e9e6778cd9074e321a4c2c985152601ec5444a33946601f4508498580ee2612633c079181d31964f58a6f164e136459149fb967227ec06b89ee967303440698b448d972e1c5a686cb16f90286050825695ef1d7ca1b8af69293252459c86a916e9252635189488f8f0ab44dc87c72141310631294aa985b1a8c3548d0482b305ac0ac9350985707ec79a4c2984e23bba557cf35155e3bba571c07915c530860b38ec097ef09641d1439184b22fda04bc0bf0132025c1c84c1b9ef6399c1328fc697ef30348ef93b120e52fd61a180bb272d2b1e0688ac697af05840b393e70241039689380e501112f5619f83a1243d14260b3850897a709042274bcf878e075c1f44bcd9e6e0b447854bc5a592052a5dfc12d062522ee96988ba90ab0214076890910a92eee6e181071d312ec6343805d0caa0b445d1c20d27921b4a5acc34301764e92570cadf07ea2b821bec16706f919662bf85cb245603042c9865886d31954a2c420f8442083a05ac0b506d112be31284ae89e700d427943f98c520fe21b9c56506e5134e2699156958b0fbc562406d860201b221ac033086912ae23a84aa858f049416348d9806a2362575c04f184128d637086db0dce0214310487b88da4d5a206c607081920e601e94ac9063177c62047b583ce52e21a8c5c906a11bc600782148d3b21ec3da810d14690ad62e5857f056a0ab404c939088cb419c378437781d62baca4243698a261192102c75b0ef220c441c869d06d20ddc102879e958b183430e8ac48ddf0fbc1f88d46860f0c1c3774205840a08cc91f4b3b8ebe1d543a9875f001a46c24f0c9e1216e3192597c0850a0e13023aac5830eaa19dc3b84b17a4aa08024e1c24113852c1e17d870080db01b425f844e960b1d8442c8783222d038e071802a960331d466882071829130e261808495d7079c0f4830a86fb170c1be442f8aea13342174ae389de048a070c08501c117562ea91688337066c0154ad78ec21d74357450981521422562c6df07e2471c0424aaf84fe3872284c50903512a5624180c4950300840604a6582ce2b6a531c4f7221d278607a939e879b067c1e68e6e886710cc5eb437d86fa474a219cbcd172a10cc5e449c78c6e369a219c6690865270e9da9338885b104c266842c92eb393472b82db1c7125c62e684f721f925966168252926f0184227489d9d823cbc29a8f38910740fc35c47fd8ffa1e8a414ce9910523ec23f9c9651d3115b63d487a70ada510a1e8d13107a215b489147d99716284c5f98bf50a53134c29447b39df23c841148d928f37010c51580c08f170ab462682b08e930ab49b382b08dcb0ab459d46c3840e38ea353cee50f1a3b8225cc3f1097119e638e8fd8887310e436145afa51a256a2a6c82d22b914466a0856e896f5084648443181da41c220bc51120c10dee0bc819502ce170c6d581ac8547116c06b917b0aa644aa0d3c21f1ee904860908b5882eb16b42d7913282432b5c3ec8431034e04846578175033e0f0c0eb92150396427c2af81830bea146c2818a4901520dec912941913c235720bac54d149210c43ec8175213e1b940d38121195e103c44086a7096e105c15184d9183512de5ea8bc5179e2e8c5cb8bba82eb0f740ba42a38b8e33dc5e28775032a17620bac7d903b229243728431034e0484657817507420d042078bf7082e140c88a8deb054619f412684588547292403b808b054613945e28cfd18de466c667441780ee1a9c20b831d096e2f3c8cd8cd4882f2e8c6158c7a849b1acc33c874482eb048465787d903b210c40d380c502ea09341f18a4901521e6c2818de322e210545979240849b05d409087d903b203143728431034e0f8c1f38caf149202a43cd85851bc61454920923300224a2412684550ad2105c1cf87010e864cc43a046e58a9a1b941bdc121195e) (q (ReplayFast.packedGroup 6 0x964163829282ab0e0c0aa402d805a36aa03fc04319d5012e2118c9c805b362c01f802d1bba012c672402d852600fc4ad802d04b201fc1468da280ff0964149895b04e60a346ed402d852600b42488483091a11b46c5803f12b602641b880bb00fe34bc6968f791b463dcc341862d0d561ef441290a71ee20e0c0aa8e8905960cb20aac2fd038a4d8203fc02d1b1600fc0aa8b2a800301fc45488ad211a418c0fa81f31f3a000416292b482ab11b4149848d02aa362c39e850b19aa451c2048361077601fc41f88a903ea423495c8ea282ab376c6ea8a8b00fd00b601f895b052602640168ddd00b7010c09d80c08097112487b8f36805b00fc149802d027e04ec6ca402d9b1600fc4ad82930132117c12c80c1005a012c021804f1b46376c6c38dd511e618bc3ff88030ff61f6c3de8889104201fc8538dd300b636bc10e8dcf02aa05a41fa870505ca376222fc3712682010c213cda304e6376a210c8491049102616282cb1d210ef632786551f410eee7549005257242640fa43619b5e112487b8efa85cb2bac66a8dd503ea1fec41090a71ba6095617b8d1c812f025c41f81f503e63fd400090a720ee4ad204bcf9d1a023e6a02dc2c5065900fe149805b007e1d0412a8fd91fba3f7c38480971e36049c143ce9927ba31ea04bc46d1ec63f747ef8fd90e121a0c05782590526025c14391730ae2013c9348fd7084a2db2143cfdd0d06256c17c82e51f21025e7ee8fdf1fb21c2474c810f012d095601f8daa812f35f49ee8244807f016c2368293091a09547b18fdd1fbe3f5c317803f1fb610a4667403f84aa0a4c02d848309223f7c2368f631fba1a0c38380af012e3a643178033007e4b0c7c8403f84aa0a4c6bf895b0526016c241849104aa34ec69c846d1ec63f747ef86830e0e02bc12c83bb0cba025c143848d1fae02648928ed5279e2004429803f1fc218e46c6836087770bdc1c192f486c33dfc3d3879d16590cbe82687a716990a1e1f78d46812f09647ee87070d0634e469d895b0526026409586d51f220b9482692f50b660e0c04b819f1fe502be31792a7015d095602d82930922120c246846d06c20a1c1b882551a0e0cbc7bb8f730c523a22197c2731afa40443149004850f0a4c2488483091a11b412c80bb065e404c7bd900708520a1a1b0cd8b00b60a4c2488483091a11b4204825506c23a2408689eb0a262caa1b0c3711afa0a4c1b882731b0204344f5425586e2341c6958d8b0996256c1498099025609546968f790daa1a0c7a682e5190e12a42b8425586e2341c6958d8b12b60a4c04c803304e635346a78d4b200a18d436a8fa31232321c40384a9109e0fdc21084270ae224644058845058a032c1b8829301320bf41728f7f0d02117c366825522360dac43583bd077605fc1b0887e8dab25149558db1033e4282204cd8b00b60a4c2488483091a11b44ad809904b202ec19790171ef618bc05787f910061fec84687bd10424a7c35586810daa3e942048d6b13d51b566a98d5500ba08346c782b71ffa0e0c12b4409943a256a197c2591b16256c1498099081234bc6968f791ee61a0c31686ab11521ef48468825123224e48538f4d1d120cbc7b8440984b2362c4ad8293013200cc47987f910061fec84687bd1042246449c90a71ad201fc6a68d511f463fec197cdb105f20e0c0e2c1c50f8d01fe31792c080b70a4c4ad832f1b120dc441c870f08123f647b18fdd1fbe3f6c21580330c5e1c1445088a5109e1f0446c8fd7009e4d040828c3d00fe35c402d88ab1d3110263878d0708123de47bb8f750d061894327842b257a227c8468887123235c44558e89059612b436a4409806609cc8069011023210ac31592bd187a22946b887c1081222ac6be483985261f3c1b8895b0526341c41c8f771af23a243148f73009e311c9a0483986e20a4c4ad8273202220e47548629200a013c6c093408c5310a431448398c5609cc09593410096013c7709005085220e495e4db185f24e4a6c4c32f04b236241498f631fba3f7c7ed862f015e1e344018fe111121c1420f842928723f5a6c4cd8b065e339639e8b2a865f256c149809919ca1d046d8832f1b123f647ee8fdf0e1236d26ded00d1ef20464019807f083e10946dc9004865f0a4c12c8d2700ba362c1979017201e3dec08c8033015e200442987c111b201fc803841f1b710cbe48c82c5100e42343fd881f065e04647ba80af201936c61498ce50e82256c04c8d891fb23d8c7ee8fdf1f221c246d882591b6b031c5ba804f08de3f5a6d8c0331fb202bc40088530f8223647eb8db9083e287474c805b021e01fa6d5c7411b162caa6ccc119021a3a926c4cd8b052633943a08b2a9a0f405c1398f7a99cb341c6728d890f9d0b9632a82b705fa4afc1728f7e92571e744954d8d83d21e0ca0b4d899b120dc41398d8c990f0dc44ad8d99202e24641628c87101a1a0442482530dae0bf43ce8f7e9b3309cc7bd8d418d06321a672c05d15d6256c12c8d411ec63f7c01988f30ff2423495c92b51d320b6c7ea8ce51e35350612c8dab0e3e09646d58d991b623aac7bd82c31a8200cc84a88f29b632464403908d0ff6207c05789391d1136ae80b8f79123200cc84c88f29b3309646cc8f7b1b4f246416290829b3309644ad803311e61fe43fd908d104224646c78ffd19ca3cda6c7c2c10659) (ReplayFast.packedGroup 6 0xb96016863d050e097c6c5907b26b61dac3b79423001e004497082e506d315241b489ea85cb151416382e5095203ec22785e105fa2f3c1f4851d024207043a080cf0cb50da61128e3b1f463e7423a89f885cb0b946b18ddb1bba0b2c6ea8daf0d0618b41b493c50e150eee7d38f9d0a6a3b421b9cd631bb637741658dd509561a0c23a862d10a10d866b1832f9bb611d46ea423d9ac6045c11e42e58226399c7328d411c750b1e1638d63021235da12fc2b104bd0b2ea3b8d62858f04340898dfc851b044c6ee42879b1600b40268287051a1cf41638125218e01045a592df061e4cfc10d42c7850e00b4026928901810a36143942500590a1e016804d1b160a1c39e8b2b267a08c6146854904624052146c5490f1a08c48084287989a00b210ec1f31bb2089c6d741f3846208947d0406980d203ea0eed33d038b1e347d3417d82d21b2403c87ad182505a655387ad1555033e6ab8d430a6a348a002cdbb1bba36bc15c832d1046207c3dc9075000903361ee8310817b35dc1188ea6812704346ca407f8cba1dbc63340619b76376c0498d7680b72e245088be717c6469c5f24041984a0afc15e8eaa805b00b40208fdd1fbe1c1c02d8061017a01fc7c892851fb6112c48e87411fb241844ff8b8309da13745b6926916f502f602d8041013b012c149407f80b6019487c829280c3016c020829300960a4c03f805b80823f747ef87071ec600b44ad82930132370c110822f1f223f6c12a8a1d1faa3a643ce82df00c2016c12c809d065e3c6c9ef813f0e8231ec7ec409d805a01047b1805b04b2256c6e182211f2208bc7ed82930132027405f405b80c211b40208fdf12b63d8c0168dc304423e441178fdb04aa3f543ce8a1d00663f7438386830c5e0a4c1b886ab017622b402d8299091a3f5c1fb807b14ba2802030c0411b8601047ef895b1ec600b41108f91045e3f6c12a8fd50f3a287474c8fdd0e0e0a4c0308f1b027e1d047ec8b87095a45345bd40618082256c7b1802d04423e441178fdb0526026404e80c080b73a647ef87411fb2043c2568a6b229a2982020c02d0526010412c805b00c235c410f82430526010c038895a80c300b4020805b019a341c12c8d8b0526256c45589bd027601843a093dd017a2dec74484ad1ee90336149807304b2256c22f81371dde087c05e80611ae102f6116808784e64042030c293026e197496482f707d1016e01680410632341c12c8d8b12b60a4c04c8427007a055411588ab1d1209547bf879d00b6018419793df010e1d0463d8f74810f04fc1f440618082256c016803d02aa197412c8293013202fc007821a80b70104683895b005a00f4213822b04b222ac7448f7905260264a4c8eef027e3dd427988d51ee501066c5802d0526256c119837100b602ec05e804100c24bfc06780870e7a0332067c95b052600b46c5837100b602ec05e804125fe01841198741019b27fc18e8b4b04820c4c0e483c916d20e9458d8b870ef2268c649408786e20a4c05d891c80c301041b8829300b602f405d934880830dc4149805b0176362c016895b007a055450e80411b463a2408689ff0e82142c4fb807d1399010650e866708da362c0ee822b1bb637746888d770d0618bc35581690596095445488ad115e1ef4265848d1ba621044438299104a37543ce83fb07d6010436b86d306620fdc06780cd01a6194c2ba87bb077e05f436e405b9b1600b44ad8293013201840f98f79010e3d349428f7725163dcc02d8741043a3dd2043c06103e63dec6968d2f0526010c6c5806525ba1cf40e28f7524ba3a242568111010e090e09b8eee83e7362c016895b05260264116821f03e63e847d1928b1f3a016c3a08f9f043b11bc5ba41f3852600b46c5925d045a010c03292dd0e7a404c75389351a9240440e2900b095a2dd45bd846f098e131481e90030ab616748b38e3f2221021e043903d14c1071603280430276111a030c02d00c23dec1158ddc80c300b401e81550cba256c50e82431b160a4c03081691a5a3de47ba8da31d1213cc7b98373086e36e20b4ca1d045635dc6eb82cb022212b412a8dd30f3a1b5c210833082ab05546d182311eed0556116822b1bb10186016803d0486362c4ad806102aa34b46d18e89046204341658f770cba0dcc3b782551ee21e74198881f110e1b5c2548769087105560aa837100c200b401e8d8b12b608b41158dd91aee0b2c12a8dd30f3a2d2c5c382410ada2da458d83a91925055639e8d5d05261cf4016803d12b60264115809d018204fc6ca409d801e4b82030c02d007a362c4ad829302560be450e873d007f27fc18e8b4a807b30dc115821f1b5d00b601f802d1fba3f7c6e18707007a0964030809d0e823f640b48286813b0964149828d12b50186149804312b64d04025c1371e3500f60168fdd1fbe1c1c7b1862f0d0600fc6e1829306e2071426087411fb2012c23680bb0d5622b483181f503e63f5c01e8487092e3b54143829300863f743838d391a76256c04c81e900c2055404e8fd50b661e740068b8680973f747ef87071ec60a4c0258fdb25163f5c2378c1680973f747ef87070c5e193c0258fd7043a228400587051fc2107ca1c421d9fba1fec0f98cfd007a42ec76a41c5852600fc0168dc300863f747ef87070d063d8c4ad809902760304317846d091a1aac5458fd682d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14041b886f70d2a1e2a22ac32f00c200b437e845510720efc28286c983b2443222ac0610d9200b448086fd065e195c37c80c90d26256c12f804d12aa0a94690831f0b12140498d841501760efc866812508a90cbe1978d0f065e018401686c50e162f3c4aa87b710722e1c58d8775150a324c8fe83b70eb61e7c46988d7106a0d2ca04914b044e2da41e08ff88f6f0184385832f005a195c3db863d054a1aac34a830120821bda3dbc02d0cae0184385832f12b60a4c34a83010dee1794820876b126a1e6c53785488e17120c4a28329077d0cbe030832f107227fc3858b4a865f00b419787a1881e1d54355840f0d2a095c00894228eab256c34a85ae8e132d2c3d88b48865f018401686fd065e161c2f286c90e1220e44ff870b863a2caa384c9010dfa195c15280c9208213f420a925f04bd1b263db8b4a865f120c4958321077d087632b80c880c300b4381821d020a0cbc15b86e90206251433386c904be013483582590662207c83a87090e8a4f5409d812b07d2018418281f28e1300b433386ab0d931c0c17f830107d215643a293890a2643dc3ed45598e5a31342ac466792b621144ad829305f622aa197c21d005a040c333832e8d57313412f460180320044044432f8d560874081802d125618043a293890a0e144c83d8421065e097c9ea812b07d21d1c15e432f8206251434a870f050e1c0436481f30c0e0804023832e8c030874081892b128a0c641b8878b005a1cb410e810312562514355870f25aa1c241ee86008e1319dc3b5876f26b641bc4a6854505820eec09046ab843a040c016895b05261a5404c8e5b016e16bc20789450d560e1496a803d113e1b5e34a86570cee19f4044801f0ed61da41d646ab87d204dc3854559a84a052a050c6e70ebe1b6c2ef88850f421aac32387550ee2156405046ab910a1e840f286e70db6177c51a82010a5e004405087530dad0d561aa896481431c3c9cc85d101410da612f812b05790286051890301410876381802d043a1bac3558c49179e1c241b487450a2a022c40687db1272097a3edc2fb0602431c0f98907058e1f6a406cc6516150da6016821d0d561c240fe836905f61e2a384cc49005a24d458f46ab805a087437580850dd2120c4a2832306e220340f2840900ee278c42083dd03b627dc023808b124a4a249a482010e12280c03294630d5527de6ec82271b5e0bec3a4823093c71cb46269425047920364ad893505f614dc406495d8e5a19f40458438843b00b44ae821d0db6103c2d792d506d2514c99e936700221bfc12f421d92ba312401689e325aa0da43a285030a2a022c10e8b1d165a2c945918b27172e2c821b4d06f18921cb43b59425189a08f41b449e392ba3124016895b05260264060804325aa00f458f495d805a2574333c6db081e16bc96a888507ba0f2c1ba8667137b07f41aa878a92bb120c495831d128b1dcc5944939a6ce1e6c118493592b60a4c17d8099241600f2495cb4d0f5a2d22479c04d0e1e030404a82bc91ab033c090423d8ada08f2457c5db0bd2143c92748ad826e022a455c137007922a60f4800d0dad22961618ea0913f227c10f82271eed227e7a6822d1f4121fe7cf846f1f3921ae309946e90a30f14105484984b20942422c2ff07d121061f483050ccd20fe38f8725201920e638f872320212036045803c901728f43d68a388a734cf429c43558dce02140f286770dc220b43b586d7105600841238354900716243bc80551005201e4f387ad13c5200e2c4943b008e1de23ffcff51ff611d472e47db859636bc9508dd88f8f0c046f446658cca4aba3e0c5e129291eee61583708ef34cf4858470f851e396a385d2d500791c2687f81d08e0b18bc02f46dd810e3dda36bc6e7010a1b8436d8de5075a055a36ac01904a51b4e37380850dc21b6c2ef8a351bca20b42978ab88d9b03fc898820a8d571b2408486aa8d93398c1138e3a8d573a9c1138e908ccf3ccc1138efa8ccb15240868cf6857b0af474a82b91d2118d63038700857b0af4556456d8232044c73044399b32375c0888d768127024c74042878d2a197c583402d850e3f747ef87070ada18d421c849116f640dc2e6802d0b0e105c2f889ff03ae2d1458d8dc301a6011c89b8e98887315b41438fdd1fbe1c1c21c8b828c6b15b41438fdd1fbe1c1c0168b750f1a3f849b3906f0c69194e2358dc28c9f011c97f46359fae11d4725457588ea11cc7eb8caf1fb115b61438fdd1a121cf2279d06f1fad12ae5878b3913dd12a6026933d19f510de32a8ba2850f362c1438437150a10e45c185cd206e1794a44914f03ae2db45bd89ff09b22c6a248ca630ab649ea21bc287005a07943a0873d0a1e13e404284368907519c4fe445f813e01a607d80691861113e68587ad1a19111e53587ad14cd0a1e6c582870e7a2d7221cc7ad1ade2e1a1fdce67058a38ea172c55b0aba19948cc4287805a509401682871b160b945ba906f005a18f46c5935b0ed61dbc4ae854517021e341fd900485cb0b9401681e50e822cbc28d8437a8aa1112210cb730f5a2dda204ca830f5a2a1a1fdc3f70a6a25721fbcee11c1211d476d437388123e941618eaa85cb00b483782e5083e0a1c12f8d8b06e60fac33e8a4c87d7362c1638113143a399c7328e1d1c761a0c16289190caa0f74406892b1cb90efe5c387ad1705) (ReplayFast.packedGroup 6 0x15c4957891707ce0f6c90d8584893b2cdc1448099018a02fc02789af0e720cf466b92f50d32413424e85a10c2e0e3a48bc91717cd0e3e1ed838e966f0f9c59b829b0f752cde1a08a6394c60dc2596c52326761492593c7ab14792c9617782eb14b92c8e2c4808a964318f41524b1da93e0dc2530c3e714c111be68187ad1a090bce66d933305e611ba585caad16152c3e9f68cc496174044383901288df4ccc2374b0780ba52aa556c70d0e2e405a0e7d2cf155a073a55cc3db09512ab61ed82de954f04e40219328921b29744868be68d27195c37e86f912021a4c88e82a494670a7c5198be895170f9c535cefb1b2a08847774a6387ce2e6a530d0f3192521367cf8fc105a2403a3cdc79b0e0e3de47d182211bb51e6e7d28f7b0442377234fc69f201a1c5c805469f8e3a1c8480846538ca6403c383900c8ca71c4c38e901687a728dc19e846d0e7613e424683d30136194c5128429109a221c530822f07b63de47bd879b1ee21a7c1bc4a6197c2302c06a8a1694670f7c16a453f9b7614fc6ee42679ef6099c7e349f98c0e08623d3cdd71ac6042c6bb42df8f4e404c75382df1ff1179e5618a3313a510ae8648e88884b179c6ee43d380d60f4a211c9f91b45026e04d9004859f108c801842b1ba90b3616682ce8847108c2128dd8807300e432884351ac51e4e3c98efa946f1c248084a03a0163dd41178dd685b33bbc77d82231e650b4e3288434859b0b4c74882cd1d290b4e16c82d31f1527f66d18ddb13f3099c6dd42cf9d423e6c1678fbc929b01848064935a0263f0c16b8ea6915f3ef47b882671ff5229e63c87ad18e9225610b82150c0e003c101487f9cce38ec1688e4088ab0b541ef850e8843108480684551cc91ff68028e5f04da3efa3d3c79b045e37746bb82df1ba51e6e7bd8e8905be3dc23c9ce1d00723bba3c3c8b3042a085c12493ff0c0e3f8a01cc6510c5619ac91080388a37146c44a4779a66631bc8ae427f9d5237f413f8e888ecb085410b801925f91c2e9998c8e8e133ddc1338fc28a37146c11182291b451b4e1f38c2a8ca73aa4316ce8904ce3a5221ac62b045e4bec21a45e79b7643246bb458597223a022bacdbb1bba0b5c6bb453f85a236ba28dcf771bb208847d041cd8a560732287cbcd1df50b5628782d51f4a0b347e3450f9f7a3ff41688f9a89eb001c10b87650b0912a6a4885df0f5215749ac4473a28e13fca1e42d585b60b547c5447189921e4c28e446fa82e1e9a22ac47120090ace1598b3688434de4239846f1cbd0d567cf8daf021e3a42143cf9f1b5e3e7443f842519e21eb467a409b9ee6099c7df40619f82099c7ba403b809a431c06280c11f62096404a8685114e3a62016c02d00c23f7401d8fdb0e2e2d7201dc0611a4d00b601682870dd21b6c01d83550e8a140c042850f0a2a146c0308fdd065e1084385907b1bca3f5c04d8e4b04be11d43668b71168627e406a8e9881371454287907b1fae1b842818085105a1ba428d8d391a76013486380c1115e025404d86270bce28dc36989d088431b843748fdb12b60a4c72d8099056a03048b3800f00863f5c10c8dc3112e10a4591428780760d543a285030a1e145428d80611fba00b4143907b1fae108422a8e4b04be11d41808b7113f23a640698b1503ae3c6a22acfdd018a431c3a48cfa8843018401d83550e8a1454287802d0a36140c143907b1fae161c7ed8fdd0842392c12f84750d2a2dac38084290ca642c2210d07b1fae161c7ee86250e06013486380c11f62006404a8e990f361de46e18219085214fc7c842879fba3f6c312895b05263d8c14380c50f363e446cf82591b86194402e8b27164a2c8c596820f126a1e1c25944078afe151a1aac03b005a1cb486680611fb23f7462486770cfa101c7eb846f16d610946e181030115023e2e69034807701847ee803b1fb61c5c1aa8b5c80771084687835500c21c2422a803b165634748738c92807700b41aa80611fba1c747ec803b0952097a01dc6570c7a19fc21e8fd70c5a107c34a904f0e1e25943fe84f51c96096474c8575011e00ea22ac421005a103c3aa442186aa01847ee8421005a195c22a835500c23f741df89450e3a3f644a6863d0cfe162421e8fd70ed64d6c7f089f79daa24ae2a2892a929b256c1498f6305f60bfc7c883e9044204fc48e8dc288433f6c38b83be86ab01847ee802d08421ba43af840f0eaa0d547ed800d25aa47dc7c883750452370c456c46b19f50d5601684210dd20d52210c0611fba00b422a88ad128a25347ed874520de3f5c2548e4b04be11d417d82ff08423e441f48537045243dc6e1494d915a018433b89398ed61dbc9ad906f1fc2151476a8fd7125714d409048ad805a1154030895b05263d8c17d82ff128a3e441f4928504423f6c6e1867d11591156030802d1256251496a8f91040e2d943d68b6286ab00b436d832f0dce021433b884b08aa31341aa825e88ab0cbc37086e7010a19dc416875f0db6256c22a8292926b1c5c483d2852955240e4558fd491af03444c248ab87ba3c6a420c2211b851f6e38b8fda8f6f2eec725470b8c8e33ea333c10f1d310cbe0f281e912b50c96105870f058d0186030832f064a343c01687a10649115604c876b07590c960308325065f20e45ae432588aa0cbc030802d0cae2554333863d054a12c41df883f064a)) (q (ReplayFast.packedGroup 6 0x4057894f033a343c20787550c7a0704425400180123e8c0a28f910e3e36bc02580010e5a3e7c08c809d0cfa01b44de906f03fa1c44143409d9f223e8c6b8809d1e99000600481451b5e012c3a080010c7a19f4063851320f64d6c3b5876f0f75031e025814500123e446d78741000212746b780c704bd00067d28fa31f221c7c1498d711e9a2bac1b88d65000211b467440098096051400480af033a343c3d040af833a025e207837500670f2c52e40098096051404b872d001200cc83781fd0f1631342ac89bd0e22108418088a68067349c004872d0cee19cc381832f0526256c04c876b0ede1da445480af07d2074c093837512121e0c0198805114a245a019c105056e0ce419983711046109c83187bf00ba00cc7bc90191b7a18cc05c81591dc100ce019878d1ef902be4ad86950526026417f92b30eaa487c1c289530759002600480af137a278c95741c187960dd2057c72d0cfa370c7ec806d022a3134725406d943e285c95784d50dce286a004c6770526256c04c80090ed61dbc3b488a9255e25742b9830100da0f740ed92b3122e07041608510801300246e140978cee19f40258145065e00b43a08097015e2cbc289945520f605a49ad876b0ede151409081670d4d02be04b87030096051405781fd0f1631346b781f7018f0fac95740af8e063f746e18fdf00ba02ba04bc1450e82012c1978293018e025c597812b027e51541b983e90392245c107c3c106e9025e0a2804b018e1d041498aeb0cfa1c0c3b58d6f255e15cc1ee817d1bb6368c2138ddd2066025a063c29312b602643a08dc31ec6002428980c7016e1f3a0e2cd8b038a3f720fbcddb1bba0b2c16286550d06365419683dd103e374c4439026815f02bc481403384e600cc31792a922161fec08c88211b1e3fda063cfdd0c5e3f7c3a085130256031c74c8259173e4ae2004cfdd1ec618bc019805d05261c0c004804f1fae22ac7ea80af1fbe1cb47ec88d910a620040fb40af8d061e7416d843680133f747b1862f00ba34e469d829312b6026438180c1017e11b412c80af25521a042ff86830ff220041078fdf211a214c3968657041a3f6415b878d11b21d547f08fd70c72121c24b800907063f4c1af8fd4813b00cc882404b828a02740258f91044e227c2358584844f0274a128145009634dc69a809d05263d34021883d00c5012e04e8145009610ec1138653113d10ee7ee8fdb115a4a12025c09d284a012a121ca3b1a1e111a025c09d028a0a4c96580430096087c696824300c5012e14980431a72012c031c7690ede018c21d808a813b02740a2802d0d863e8c7c88daf0e3e00f40f9863d26b63b443b7876b20de29943d7449d83ba3e8a112c959044e08946ec41c58e0e3f7a04ec521028a02747d1849d038a0a4c7a6883d826e5112290c145013a3e446d7883d0079077602681dc813b12740a286c3013a089c290874502863cca290c6c3284a051424e86c3013a087c1218292813b148404e46c3828a08a4237449d893a1b0c7d188411b5e071623581c4908305143618f91093a20f60f9863d26b61dac3b7906f0f770eec3d7c54502411e6e1ee81568d8712740a28229008e1b0c113846b20de508c0458083200640542c4896712563b7a361c229008e11ac7f0906f0116020c7eb858912ce27da114c229044e08946ec863d0ede1dac9ad906f1bbe361c4958dd48453370c1148fdb0c7a24e2329d01108d614963c690148a4322b47ee449d828a0a4c4ad80990a423e4424e803c8a430514149895b013211bc24ec043018214dc045446f807a21047b14145911e0512229d2890dfd0a26023875f16462d1a10ec3cb01fd05165458653033a08741f38289028a022c22482d908d615ca144c7af07ce0674144849d1df50a2683783e70c7a1dac9ad87f50e390876545819d0ca60a241f3846f043a051464092891616114c19b890128220b62229d3151e960aca10ec19d07ce11bc361833f066e14942909437043a1054837942f08a601443b585450e3b227409046c38d860cec10e883d03fa2404585421d8566146c10e879a8d870d1c361906f03fa4542361c2b305d21e6a237c6c306e20cfc19b846e8d871a7c70e446fa59e11bc3618c9288df0efc23780a9088d1a7e1df80ad08dd194e54582890f76194c47a869f0e3a0a2454587bb0ca60cdc8378421114d1c767d1871d1f3d1a7e54587bb0512194c34f88f5a0de128234fc46f20de1082329c33714c21a7c329865711e929860ce8a61259d1eee54582890f76419c250842108de07f434f47bb8f760dc2545c34115160cf45968b1c914f229c58087ad1832081c6694b2d907a41ac30491cc963b0f9c144834116392a2e1a0837105121eee1f38aae8c2f167c84845398b42459224ecf3304523652179c0470a72022a144c61701320a2424e82f30f7604f409c833b19ae182484e8a6b03391eee30b828901320bcc24e819d0c2e414402180990512472454546178c2e1a4e09e833f0f75185e59c804326922ce430b849d111e0cdc14d83db059a4b3c3498b43122d1a4e349865308922cb4653469392024b9c3494b4387ce0b6259cc61705362a2c59bc3e7053d1ebe545819c8e730b345f58be90f5e2f9a30bc6d306e116160e28fa2893b0d1459b80990512336c06291c9017e010c24e873b0a3613e419e82f325ea) (ReplayFast.packedGroup 6 0x9541f4415b80c21cf40008d1d00c21cf4000895b143a1bbc149809905ee0fa4063c1e70ed21dbc00392e103b6003c03781d10b561f0204dcf631b863f5c40b8fd708523f6a036c439018e370a025c04b1b2900be01787a680c30004030927f013601b40ad800100c25194585800100c207fc1718bff0f0e073a0adc00100c20b8c68e409b868201b2048c6070c121b5410c406d80020184171876480c30004147815b067e01b400080611f8a026c0ad82871cca02448088259202e07845ff82bd1bb5078634382b705d607843e18ffa82b70004147806100020acc44a806d1f8a405c343828716160dc403080010566419c3fe90110136399404882b705d639ac1bc88b7116a0a64253823f06d60dbc24288b102b61ea480c8ba712461a7a04dc341013501b6000828f00da0cfc00080610566225419d806c813b4ab45a3406d80020a1c036809d05360cdc15ed2d300020184585824507b612a4223409d80020184159864f053601b412c8287161600040308dd91ac60af49698ddd084a15d440c8a3b16961ef404e42bd856e0bac17682bc85370d04036409d815212ba036c2871616000403082b306e2193c036809b068e0bb404e824587ce012a04ecb25088d026e030800105660cf444a406180020a3c030809b06820a6c7bc8001013a4044057822f2602376a04ec09b048a000204dd27514c50186000828f0d26018414d927480c300049808001050e02745858061015e0cdc12c83db25a60b7c51d82bd00ee2b22030c09d06e2018498089fc80c30dc43848b0b068e0dc41338683018a11b415b82eb05da22bc03083790aaa22dc04d8299144902761a28341067a031404e82cb0cbe098410c409d813a427400c89f885971cec2858aa706820dc41a283d308450b0e1618d94858f3a040878f30858721b479942bd9b7637642128ddd1ba61a143e1428f85de4b52143c0010da60dc4122c3371a390186133862d00c24f74087824484c3003ca5b420d858e1eda0fbc099051e47220eec579080905f609085d11a8a16ca0acc3fb2136358c48c8e66828b3f747d88fdb1fae18943428cc2818f199c7ec409381263c6a050c4292936289204ec29b239101b66b1826d1b75012e70e81071d0100be0178e61020e3a92017c115021e37f2004c2c32106247a000c145065e012c000800900da00b44a780af005e02740ce840f0eaa011c4788374813b02bc017819d081e0a243aa406d801200040258145015e0674687840f284a1d5202ec83f0cf23f72004c001028a01743a2873d0012050c09d85130a0e0fa412f8293254a1a5417f80a1008e18d41004009828a017439e8745000201b4144800880db012c2ca405d828a000402e806d284a0274149895b0eaa010c04c813707d20e1436b409da84a0a4c4ad8137108901b601d800080bf0af44e8405d800205143a0803b02765094149403b8cfa022a01ac3730fe500c616583e880131ba41498755044e11cc1e283d103b60fa2000c04b028a0004004802d17f500be687819c805b20e43ed8fdc80130024000804b028a1c0c3a2802f020a4e242898035007600c448b802d06d23e8c6d78fa1013a1c3c83d8e3b1f3a10a423a8c088063103c0e08884805b0514025800100121c0c017810527121d1428980350076141c0168169122e0ae416182c100ba41ec02f83690d2a1c3c380860712ca4d6c12c833510460a6445387ff07ee0f7401881671e5e0fe4799405f9b761c3c1b088a680bb0a4c095813f1d0100ee7c88dc31fb60a1c328907b065900d600081450e8a00bc2899389020a012c0048703056e0d7c1998823114600d46d78fa1013a19bc83d84291f3900d615b833310461ee4831805f111a0174808820d0bee00ec83d826120060c0486380351d4e1f14731403b9eee1b74954402f828a012c00080090e8a1c0c016806d1a1e103c3aa906f00762f6c0638fa31b5e3e847ce84290cde22844278a25005e11b44798e3a818f132c15c82c1018e0c940fb8fbc818f287c50a89cf20fe065c3bb932c80771c0c01d835e80db0514025800100124abc0ee8917007601b46d78113021a38ec7489259244a1b3c29b817c80db1d1415c82c105a60ce408980c70e1e01b40ac8e5c818f0af478580c71f790ce616182b90e8a40cc6dd8d77018e01b2169c2c106361d14381895b05a61a540369259018e1c048198f711ff2193421a403b8e063f747c88dc31fb61944312866b1142222c427832d00761c3c725802f09e500ee7ee8fdb0c4a3e44328870304be3ec44e8803b0d0a49642b8846d12d90cb6149895b1ec6396c12c843483bb0514025800100124abc38182b706720d7c1968fa31b5e044c0ee8e3a865b0adc02f805d021a09841808ea718823aa2130c25f26ce0134100862329561494808405f856e376c6ec86510c4a19ac02f88891aee2094180832d04c236ea1afcfdd1f22370c7ed805d18810ce615b895b06020ce41698daf021a3a42169c35f021a3a247538ea904e60b4a1afcddb1b4637643828d7686733f747c88dc31fb60174312890685970f2c162c3c506e90a1e7ee8dc31fb63f5c3128429006a30f2113c2930eaa04fc99a41f787960f146f483250579056612f82c724b22442063d259157501b604983e90f8e0f0c10540098002012c0a2873d015d00060258145065e00247d18f910e3e))) (q (q (ReplayFast.packedGroup 6 0x39e14e803d0002001438187330ce6039c12c829704524abc0a881d307ba0dd44e18917100a0a3481982991f35039e002829d007a000439984c103d21a3c33986370c4221642968371044a08f40a886c11a36052c0e9809f03223634a0080e70ed61dbc3e5815d0e9d08961b8800500021ccc26086730a5a18dc34781e9057a4abc112822907d24cdc3c1924720d217840ed42bd8e661c0c062822902b227ac0568a18853b000431b80050d1e1cd414586ba8533369c1608ffc851b3e447ef82db1fa908a6114828d1fb215b46eb428d822a045c6e1423d850a4c148ce9309024e0c4a114ce4b0ada358a112c68f233a42bc04f820c812b0a3415e4005812a00040028051808e4d3a002cd6f000a014416f81fd83e60672028c051000a000404a8643033a4d6c3b5876f20de15141148120821b083c0f0844680a3000404a829d03f9001600080950c8607940028a5d22ba2a941e5859f0d161dec25c862128aa0892002c001012a4754381810d020a0d1411d825900a200140f98f911f623f7c6e188711c950146000810d012a0d1411d86b523aa1ccc33e815120f64d3c028876b0ede0f742a2830d05aa04841148916821b000404a91d505960b7c0f992af0532245c11e810c85bf000404a82d3853a08ea165c001012a475432187350e66083c957935b0ed61dbc8378545149208a611483ba813b011c04e42c7808e190c0f28203255a2b5c5a3422585ca230485841f3844a07cc7c842bd9fbe1c347ed428d8e2a1c8c809400583e600140ac41f3844a07ca11fc28d1ccd07ce0f98dae800b0cd400288230f7208fc7d28fc720260ae4446429b9c12397c29a8e68847f2ac45ef423d90fe044c29f420f847a370c72581151fb1056672581591c7507de05d8b8d06e107860f087130e4a3f7a0f0cfd90e2a403a0e8c7b103c1069e96787ab25a102f63908713202502be477900a812f1a3442d409583a2025c04a81d103ee258405781a7122d02be187830d01d6083a04ac1f712c2074400080af017a23f402f82d5012a06748ae83cb0b5a03fca0a81c789262bda05ec0af03ee25840e8830d0792260c05e83dd038e4b7c87c41c7847e3cdc38a8f1a817b25840008371018a2584249825b017a308c19387131fbd02f627884ed183e49a460840af83ee25840e8800105360af435982c70f2e177ca488a5d015e1d7c1e584b917b6017c4268095017a48e407f84bb038e0b942b742c780021ad448b805f05aa04342c881c30d9e0d7215ec1d103ee258414d800106e20af452e80af0796096c2498d3306ba017c5ed42bd922e0dc4086831b255d0a6e0fb81d105330c341e082b703920dd211fc2591e6e365477d8da71e3507de0e881f7068a0cec22a88fc83ef07440fb823f05320d1c51983db05aa243214cc33706e20a1e1f381fe84ab3ddc73182651f85090e7b88fbd04ca397211fc001047e124c65b423f83a207dc00082a1068e2544113823187ce3cc2113c2271846287c26f84eb09de307460a93e9181d089e11384f112ed089e2738a21183e13b49f48c1083ef074419e83e707b6297479b8f2d1d6e3bea0e8c1d112c200f40fb81d112c200f4021805d259607140318d35043e34b20e8c1d1067e0dc41f38a6b027207fea548e1c83a32d0c0e883e707b62974535808b08924fb46628f310e263cda0f0ca690f56299a0e8c1d112c200f40f081f7826e511477741e183a2017401d803c83a3000439a8b42838b017401e92cb1a72018a0d3c05f024e143a086cf911f620b447ef40bd8e061ccc33e900f1f3e3f048a38bb11bad02be8ae877b09961d0c260867d128e0d6a030cfd9034e3e7a02ec89f1f224a147ed403d88de00f47c8402d858e3652000c00100c2043405780bd03a20714016805d0c7a0a942808c4d0882097a0e8c1d11a1e000496a8d6e82a7191c99e876d280e003c009821b030a184c0a985991181036e96a8040818f3f7c7d88e991fb212b406d40bd815e0434030800112b6031c0e2805d017a0bec11340c780c20a4c4ad809900020744687840f0dfe031a0e8c10d161d05166ac807e818f1d7c4ad8a5d22ba4ffc17b877d0b5d02be0308001015e097c0638145039f49fc99988b2828b343c063c061000202bc14980c7042e0854303800f0401031e030810d000202bc12f80bd038a0a4c15b824305f2193c10640bd8cbe0bec0644041808220a2057c001015e4b546878061015e000417d895b009a4cf48d982b7036204340ce906b04b24ba43c5906f0d9e00b423682430a9202f40a240af800202bc02680c7267e085a063c0af03ee018400080c707921ea418886612765031e057804d03ee01840e2810d0002111c32782010c0e4ecc18883dd012502be030810d0002031c057415b97fe0552063c0c71a3a0002063c06112b60264086800105f20bdc37783e9018e02be8d980af02ab05547b18dc3045e3f6a086c0610002056c0e8810d02b6018400081cf0e8e0fa462693d4828b05146e1410d8002056c030810d03a349fc12f410d8002056c32f8217000201840ad81d103ee013499e86e9036207843a2870325d2019413086cf04b211b42468549028a08c433240bd821a02f20f0c00102b649fc0e880610d550746000815b00c2073e93f895a82b70184000873d02b64b84007942282b701843a0873d00020a4c4ad815b027e) (ReplayFast.packedGroup 6 0x25840f492a304161acc1e286f281870794321879a80cf3f64752900b25423e7a031c689216602ec44c40438ab615a4948403d807a223c01d403d818600ec2ef80050002039c0e0815902e2074424c803d21f2010c033801d0b4e018a01ec03d21a201b40fb80f308a2324c5548c23182205ec2dd91d683ef1a2432b88090df612fc0de41d1800a039c0b88159018600ec4b081d1081e114a0e8c03d045243420b8c1590382039c061803b0002190c8ea88d126b61d7c100906f008e0f3c1078a49145a017c0b88ff30eae1dec8fb41598382039c061803b000a00040ac81d1038a4c140fb41c5838a25820e8cb7f00750566073803b0002190c8ea875f02b208040238150838b0fa4428814c8383039c0008005025e0704079805d17f5070634490b282e33ffc1dd82b91f7e3b4c29a8fc882b30f743d2412f8d12190c35c40e7818600ec00080050d12103c073812f02e2122c24981c10df6148c30385892876056414492890dfe2f620e0c493097a40fc04581f3041a43420b8caf7000104be01d80e7018600040028689025e13ec37d8607081e22140ac81c0825f030c00080050d1204bc9a586fa825f00ec073840f0002001434484bd0d72190c02e8b7f11b60dd2073c0c30002001434486370cae1bec25e88831235014e34481e50c86014a061cd0f007502be0e8844680770004073864328220004002803b015e030c07381fd0d1226d432b88090dee03bc07a84bf097a249483781bc81cf030c057803b000a00040738689136a195c18486f707d203bc094c0f703b5030e01d80c3033903ce07987250e423f6a079cfd90e46402a061c00101e6190c06180af02b103ce06180af01e5039e02e819c818700ec00080050d1218dc32b880911061bda057c001015e366c061813302520b4c19f81ff06e1030e002803b00021a2405782f50df21bf420c946b01ce0d1c16980490a362cda024c08b26921624024844c815f00ec00080050d1202bc19f833b0dfa1be420c9071080102be000803b01ce0b4c5a180af05160f6c19b8738815f02bc01d8001000a0b4c1b8834705d20a1a057c03b0002039c1698b4313060a841a382270186001400082a1068e0adc05786bd0c82454411840af88da126424990011bae02bc1aa40c3a5120a8402180c30932124c03340e78076000400286890c6e26d432b88090dee4fa435c400b801604bc073403b80020014395803b0d661c9c2ca815980ba50440f9403b800200ec4e58001000a1cac39380f380ba1652033c08b21f21624033844c8077000400287270e5607cc2ca40358b061d4c3b8401987de0fc4261400b81e637f2002c001000a002c999801912a2417200cc03b006a001400580010d1e4ccc0b881590522006404a805d12a22fa200cc03b006a1bbc0ac800500021a3c005933302e20a440f4915d12a24d4c12b88fd00320044044803c82b30014005815900020014347800b266607a401d81710d661bbc93283cb0522071402e8374838b1bbca2a4171a66e0f2412841598ef20bf452e4149832246a42c540e79d32042c7ec403b80160004002868f05164ccc4a8825080170004002800b11a200ec073805d00160672079ce4b02223982073c0050002002c01d88d107ce0b640ce404b87ce012a005c00500023ee4073800100161ad41b8803b0e86124c729850b0a2601743818005255e022c106809f03220adc4a280a71c5a18ac0e240e7868a0014000800b0d6a039c19e9289032100e67eb82711ee5002e01d80f300ba1d0c38180050002002c12c8297007205240a187931e65052601d805d0002001414b825902b2052409a83e905fa0e3448b414982920dcc1ee8313122d00e6000800b000a0a5c12c803b01e6017414e8703255e00e4045841f02e202a44a2417180ba392c71d8e2d1cc60fec336403980ba056411f80390226369c71d40399b4636bc01c8dd882b301747c88f6300723f6a005c03b01e6017414e87430e06000400283710016041411e8519128a02b40ac86010519002e01d80f300ba0004002868f0d8218fc320862306e20a7438192af0156031472989631c96399c71d8e2d1cbe0c6c1de94ab038a002c02c8083114201144768170838b38ec5838d6281e70004002868f05161b0439b88cb068a022c073c0050002366c39b803b0d1e146c957833d19ae00ba01dc00500763ee400040618f56331a01dc001000a039c01d823705320af40ce806101e6122c0a1876b0fea05bca23844481e7000400280e7007608dc14c82bd033a4b2c31b81e10ed6071494993e70886012433f80f3252e10320e2c3bf0fea113c0b783bb14ca087c7ff406180020014073803b046e0a6415e819d044a24740ce81e100c2111c08b81c508961dac022804903be3ffc22742bd8002001401d863726990a6604c829700860a3405f42378076000431b8237000904be08b81091d4900ee00281e900021a3c39984c10c6e039c39a82990d6a4a2c01d86730c42216433e86010ede1dac097812d03a60f7418982570f061d3c1a989a50a8a04847ff83bb0e360dcc4028905043f087c767412f852e0fa40a6812f20ba0e141c0874e853b30643d68c14853300ec00080050e6a039c146867d0c010a3634790af03222efc1f4403b8076039a112ce4b1c76087c71640e781ce0a7401e819c82bb34b469c82711a3d)) (q (ReplayFast.packedGroup 6 0x2e000802f001600c68ea8155001200040ce90d1038e01b2005c00505f600043448009041a2584321800b015d00be000802f0e4e1bbc39987350e06001415b800903ce515497092dd00b201b4957803123aa00f41304031805e00140f380010e4e1bbca2a80090e6a1ccc96e806d255e4b84007863700620dc4101815d028900c6017800503ce000439386ef28aa002439a873325ba01b495792e1001e1974357852f028a4d3c000402f800a4b740008031066e1afc002865d164a002405786370cfe00e4017849900c500e60008031066e1afc0028b25001202bc249804a80630004002865d0c6e00240f392e125ba007c018854d007201b40574039800a079c00086370cba4b8400f80310a9a4b7400480af041a124c04b86b880634b8400f865d0c6e19fc2c481e70d12169c95b88592895002600483450002001401c8009028204e40188d1d027a0a84147930523aa001c10b8209080211b4161805080ff0b3c67f405191fa24d42ba80f3024a0282018c33b0013000401c91d5001200c40289305008201fc3a1813b027e0554061891680ff014468e800480a300245528051000200e48ea800900621d0c09d8155027e4c240dc837480a3001496e80050cba086c02c800900021ccc15b803112121c0c01c91d5020a079c028803d1ab2310c6b6852f00fd00f612c8297018e0cc440f9075084a08ac01e40518012001401c8909006204144a28169000219f4399865d056e475410d805101121ab462140898cba086c000863703ce188429786c10ed601fc4b38bd71a49014602c800f04b21ad414b840b018e01441954031800a4b54002830500121ba40008727007247541f4813702aa1652004c001007247540028009260a00c4004806fa5aa0012018c04111fa34740ad4009800200e4004803126660f2469f406783ce197431b93530cfd00c601880048013000401c91d5000a00240ce86bf0172124c24c806702aa01949568007089a0222033c65d0c6e19fc96e8063800e06f2004c0010072475400280bb052e06749a5821b00360194037815523f618dc33f806321660c44346868b0782002405981a50b1202dc05d843d0ed605ac2a288d502f9017612a814d045e2ffc2ba40538c221b0201cc14900a600141a2803902a2052402983450002001401c80670e86144c02e823b12c21a3c04886c080bb052402983450002001401c80670e86144c28c8259025e053c0828bff042a312c0aa800f00b2074c1ee88052312026c7fc805d1fe904be37893ee80cf19743998bc480730524552812f06e205241a28053000a00040a587430a2608ec4b08e530d1e0bdc36083e90c82050c01c815500ce0a740568944825f05240298345000200140a58743025e3ee417b824107d2074c0a1815506e9052e1a2873325ba052a0a4c149000a000419f833b07ce0dc411d876503fd05367bd8e8905ae3d5a0a4c053000a05340a4815189520f746254149829a014c0a48004829f1a3c148864312c9052610b8d1d17fe08546258607012a003c0e982010292324a0a6c05312a2014c0028001033a04bc468814d0c0e18dc10d806502a905360ce814d029e0254587414f8cba19fc96e850c825f2584188812f2851053635f93452696086c007801b00ca4fbc9a782130c6e05520a4c14b02aa132c6138c2316562e4c55483b7131d04be1ee8a2880a70014000865f00a61cac39492db0295014e002828f000a49fc4b0865f00021d1c0978053207e13ec449814a825f00040978960824b02f4386900e81e7401c75182d71f7d039e74a82651d11019e7258dfd1ac618a4733405d9ffa3a843148dd2807300e472f40519046207c8319075007a07d48038ea321923efa01ecf7b08563d5a01dcadd0f5a2b62018c3051109002e32f81e70dea3342004c3dd029d00160008005007600f437486e70062002c00480510d661ac425a40518076001401e86e70dd200240008729006203fca3087ed0dc21a249314009800a000401e87270e56014402e803b0dd2002c98280310dce1ca4381805f14222f9c5f184dd1fb23a94805825b00123e7a028c03b000a00f4000800b00621ca43f686e10bbe1a240f28643009a0a9c51a882d0d8214bc24d94b2801700c401d8005007a1b9c37480010e5601440738961126e0004002803d0e56039c4b0872700ba1ca4005806681cf00ec01e805100620bca028c031007a00ec00080050e521fb437386e90e4e1cac344822903e601444b088e100ce1b3495186b31bc9019e01d8005007a1ba401886e71436287c00087290e4e1cac033840f24d9019e38182590d6a0d9403340518002001401e8729006200ec3f686e70dd207943218157043a00043218005007a1cac39381f30e5208a4018803b0dd21a24508805f05222592018c03b000a00f400087270e5600c402891d5024a04dc02e80c391b60b141f44051806200f401d8001000a1ca439580c3025a01440e240c3806200f401d8001000a1ca43f686e90e561a240a680c312c207a4073814904a218041cf855d0ad246bc6f240e78e5625840f487290fda1acc3cd40c38002001401e87290e56053401d87ed018500c607380f3024e00ec002803d00021cac39381f3006103ce01d8005007a0004395872703e61ca40a781d3081e0dd2073c001000a00f4395803b0e521fb40a581510186) (ReplayFast.packedGroup 6 0x2cc5da407fa19a0482025c095096201943d580390962025402b83e308fa41542da877500e6012c1d088c5018a2524067837080972c6c5bd804b16d1015e1ca80730072025402b83e30c4e04843d58bcb017a324a02bc09500e6033201cc05700722b7202bc03903ae41542d086270242015c03f84b10bde2e649008089195a33242688cbc81132dbc5be8b870d96215a03fc1d70c4e048403f803900ae01cc0b78097149d01fe01c8b5e80af00e40398cb4807300e45cc80c300fe00e402b83a3067e075c5cc85ef0962189c09087ab19261d6c0bd8cab0aae32ea02bc1d70c4e05bc02b407f80722e6403987ab1965015e01c85ef010a12c40eb90550b42167c31394810b0e01cc1d092150ace0f0c09581310be60e4c8778c6b00ad00e601c89d500721eac526877500e6161c0eb862702424154086803901e229140b7857702ce175c29385b529022e740448a4323a621cc03f875b02f621f42098a4680ff294c03f8a5081130e841e180c506e202b43548e0b1c1e1e743948e10807300e404480c38f562b6a044c0f1021a075c313812100e605bc04b8128807303c408681d720aa189c09085270b6a161c0398b9d02de1dd4096809700720e8456883f515aa0224567403980e6075c313812101e2161c5ce816f2902132c086812d012e03141d18371242a0f0c06583e1011600e43ce8ad5006e230c904409781520e540b381250352030c04b412d80e62b4c0eb862702de03c4086812100e604a60b38ca500f20f62092c0c518fe0dc208bc7ab15f904360eb909f021a1eac52641158f56297a086d48109fa075c84f80f120aa189c09085b500e605bc3ba87ab14ca32cc0548527072a47fc0d480c519761f8c1d085d5032e3282078c0f313e2075c3138587173a0434078812114ea044e2bb85d70a4e2d4c5a78b5707ea05ec03c875b10b904360eb909f01e71eac5ae40f180e62d52067ce2301560192066c7ab16e9031e6d493830e89030e3a887e70a7a14ea059c195035e1f8c0809185016502f61db925681671eac64940b190ca11ea057c07714dd028626685d510be11e204ec45b08ed026e66485031979025e0b38ecd23fe1e341548ec88113065c044409587c6427a048c1950c6102262ea885f26f901fe0cb85d480e717344cf406f93ce1eac4f2406d950e01ae3d58a8480cf2804032c7ab13fd018e3d58bc880bb2dbc02dc7ab16d900b60bd802c80b306540bc80538aee2af40b3818880a3137c1a7404b83321762020d4971c4500f603e849480733c7470f81131b2d00be90b80f0805b059c4dd400b81d64f0a004c111022e356a002c1151bf50006002800900020bb49694001800a00249698001000a002417c806b005a04b449291b312c10006002800925a60024002800b00024754181806b03ce4ecc97086070c2a0554183859480170014004800105f22584017802d036201ac9d992e10476200c3a186b5026a002a017c001007200bc8ea800500120c0c0d8806b14ba4b840aa819c807300149698008805f002400282f912c20004321830326b600bc01681b100d629749d992e1021a08ec9a7906f0c22184c9a5809511d6004c9fe8481091e0f3c227838b1182033c6a28785037e16ca017c005001200b40d88135024e078426092d3001200140f3800105f20c0c4b08643060e2c3a016c93107d1002e094851c80130014004800b17fd00260028001005e00e401e800900162ae439b802d008101163038052805b0f9c0164041a55e202c39a834106e21d942ba8935008208bc8ea814c8083225402e4039805e00f40058009000a00041a382a105162ae40d380af048a15d2017c03d0dde002c004800503ce00040178045095251541d2804b041a00e498280410796255c27a858300b5012e01e802f000a0004004800b008a079c37794550e86132c0e78957008216242c18a2f1472274c2f38a490b8221d2022c045041a01b49828733008200e448b4045a55e202c020814f1a3a0552017c03d0dde002c0048005000200bc0e7915d0082019c47e8095007228ea017c1a7005e02ba01ec00b00dd00be10693050081002e005802f007a4c04002403d800a002c017800101620cdc1b882e3050d00be0058337067a0014177802f0012000435f80450912124c2628001067a0cdc35f8493093211448ea800505de2c9401e819d140602f467c807e808b002c19e800500122c9402580ae807b47544c183e7058500c62ae8980801700bc0028009001600f401887430996000403286ef058e0144039869b0436181c30886130cc2022c87c808320da162421f850b12c201143b886c12826501c12085990b6a4d940bb859500b200ec8c88cb9193e32c422d8445032e250202cc80703f2292a028c03d00ca29743af82f7013a43e44b0403d80ca4ba2018c0050016019401780090002086c30386110c26198404580830b1201143b893f50d71002e017800b00621d0c0048001007a124c0288297018901460188aa5001200bc000803d23aa055495780930016033201ec005000e00c4552802f00161d0c0048001041a4abc0aa864326b63ee411d906f06221ad423883c707ba16740a9930d0e3900e610691d502a900c60178001007200c410640398016254400480ae801700bc00480050002197c00587290dd201b400280010436003c9a78155255d)))) (q (q (q (ReplayFast.packedGroup 6 0x18c08285e300e600ea025c39b0bc600043d6804b27d5018e054806302a203b40b5802793da00343af916b004d018e2f1815d0d6a0d040a885cf0a2602ec47480cf00c602d462286170946100c2d184631446160c83782af03d22b2c1a68859248a1d3a054c0a90f6232841cd87b10f5a054440e89ed192605fc1d48adb131a33240db898f0ebe00343d1816117ae07bc3a98cab0dda135465d40a982a2173c07687ad0f6202a450688dd11be283c40e81a881531ec43d681510b9e03b42de80a9074602ec0be86b511d231149ed83fd0bc6009c1ba8a99177a2f244cd8bd081531eb40a880ed0bc60514000839b01522f0c552812c804f35bc370875f103a177c2e781a9003a009c2c0818503de10740e641a99ade160c59d9245105505460a8840f02a204842f1803b01da069c0d48179032a17b20d3c7ad081e2eda0cec40f27d9066e52b90c1147905460ce81510336221409081a7159e06a63c78dec833b05440b8419b81da2ea20a8c19b0242067444283a5034e05440b38842834f178c0c4419d833604841cd87ad15ba25ec64a419b830222142f18199873606261ea8000830303b43d68bb682fb03b45da41718f5a328a0b5c7ad149d00be1e3802e82bb0e8c0a240ed991203b2078cbf701e103b63d6815d01da16f464a804982f6293c9f685e30b2a01dc43a85b923ae132c26e8cb5195a32f42c4867d207e105402440738f5a15ec2de85e327da328c52788e3073632d400083a306821ad429b8cad00f222e444882f121e2289c0398161014a173c1e793db07e644f465e4169848e13a2098c1390b0614ac0cf85e10b9e207461785432486259c2c0818102621f2a0aecc8902b7178c01d40ed991203b20a4c67d271103b69f681d30bc2178c076931d119e2f542af856506e24d642ca87ad192a317c1038319029103b69f685e30076074c07180850b7a1eb464a8ca3197a264c1cd800107460f542ca90ef1336020465640e38a0e03b42b5818101c503b607687c9033505663ad83b528f9054e04d812082a30e6c567414f986a13a20a6c3430a3219f401a86af0e8904b647483fd0259036e1a186b5025a2fd428980bb056219f46bd405f81b6017a0a5c207076a3e4a0a4c1d3068a3be204dc1d3078e47ec04d9200828b24840004129864204a2057c105015d050e9aa893c80630cf401840638686018a09ec5cb080d04ee01b8bce806b1d7401a41398c3e2b1209bc03710f504d61d582048263158c582412f8d2a0eb2096c3430d6d04ae2e4925082530ca454d4125a5a608540c19122822b2c241da8ac882271bf45848ac915522c0c3688fa8821b0e7400040f1872e0002072c4cf0545033e35a80bb0a2614e205ec6b516b22fd428980e481030d0c05b80808167144c3a087430ce635b2040c519010102a63d88bc081433b5c7f385351fdd02761d489a2813716842af8376812f49b4385404980921812039c54b032e31da031c5131871016635485c50f2900c637483c9094a1ba49f883c908220c1c2cf8030806f012c01b405781a20c8474f404b87aa221201cc07b085d00de0398395006e012c1f1910d0c4e048402b8cb50072018c02c93f70a0a019665e829509ae2c2202cc395009601cc01b83e300ae32d431381210072018c88689e7032a02a48ec90dd01361fa4350886309c500e601c8037176d015e01b8057096232b202bc07300960f8c01b8039072a32d45db8a4f23b232f423e8cac80972d7c01bc395006e01641f1910d0c4e048403281950096018c3ba87ab00ae4fdc282809706e20e84581809d1941025e1fa85270b8e02b40508cba80af00dc1ca87ab00b20f8c313812100ca012c03180570b0e025c5ce89e4812f1dd41ca8063032a025c1b883a113be0274520409787ea149c2e380ad0142291a025c3e300ae012c52193f70f5632aa032c3e3007201949fb87ab1769019601c8057140d018e0ca837c80b3015c01b8073072a01640318115290e04841bd811680c7019402cc05700e6040c5224057806e0e5403180570152139402c819521ba1f9c3f4853d10c60f8c313812107ea16fc3c6847a80b3018c02b803700b200e41ca83e30c4e048428480958f562a5a032c03900e61eac5e5406380b200dc0258039072a019405480630b8e02ca031c063178d019602c804b00e61eac6794059806e0e5402b83e3110201640ca91d90c62323202cc395006e015c02c83e30c4e04842848039151d016602b8037009600e41ca83e30c4e220402c806523b22bd2032c04b072a00e401b805707c6189c4408a9300b30484054857702ce06a43f387e100b2476405e8ccc80b32ee48f68b8e80af00dc039805707c6189c090805915a5016e178835080b300e4039839500f201645d64057809601cc652403780e600dc02b83e3019a189c090910d00b60194282806b96ba31c45ab405b8096016c02bc037020627c201bc05700d6015c1f1803900e6220453e8a6d012a00dc53f4095809629ec02bc0f300e600e402583e30c4e0484440811316d62c5426c8b70806f45fc434886f10c21fdc01b89b114e20e8453c404b8096015c3d580950962279202bc7ab00ae025c05485c9009602541ca80b3012a00e454b40978f56012c04a807315f9015e02587ab012a2a12025c7ab009602542588a4c8097012c02b85c7012a00e41ca80a90f56) (ReplayFast.packedGroup 6 0xe8401c833f290e0764090933500ce040c4028955016a01b49eb80c680db2a7c5558a8912d22aa2033c3a1000e00e419f81d9266a521c0908067221a040c8a785050a2e0fa41d2806d27ae2ebc5d58bb509a22eb2037cbc900fa10ca036d14f00da03340358b5280db02245bb40678742001c01c833f03b24cd4a43812100ce4434081914f0a0a02545668add032a01b43d58ac880db1dd40bf88bd0f5620cc57e84e11605019e081806c8073001c01c83dd07ce103c0338805153a01bc0548a13019e01ec0608b8a819f103c4028a130b0e0e8403990370182031e5ca87ab172503060bc91f30fe21f846e88bf0815304849eb8b8a80df2c7c033c0070bb600e42c3814d081e0f9c1ee83a100de019c624807b01160304090816f0176059c0638077030e02a46c340c7940e059c2bb80c727ad03061d080c0817727c45888b4f167a466c5af406780de001c2ed80390b0e05341d083dd081e0f9c05d8073024205bc0338167019e01dc08a81871daa02a63ef86710f1e14ea039c0750b9602a48378073102902ee03780070bb600e42c3814d081e0f9c1ee83a1206e1734830808b017604840b7806702ce033c03b81151b09033e0b38577025a281c063c19521961f74080819b230a00ea033c13100cd02ee40e8b17112e02bc3b5881480df001c2ed80390b0e05341f383dd074201bc624807b011602ec060c5cb219a151c09482b48177001c01c83dd07ce0e84037807b081e048454785db0b0e05344ea816f1892022c06080cf0a064454063924105221d14a118ff30175033e0a6816f0116275407f80c120de02ee05d80e51586235c0928e9a8183033c05dc31d157d01ee6248587081e0e849de8de318c6145433e85cb24821a44126874304922b5c22c886b0e01012e4e68a7714da012c539406f8bb6161c0a6840f00da01bc05d815d0182058c045807b1b8a2b7404a83b70772313a03dc07b15e62be44c28ac3024a047a072cdc71b5a361457082071209033e0a6908f112e1dac56e80cf01c9058e8b89373208224fc6f588f706b105762ed8587029a1794060414d842e34749ac86070ec2501c3b841298e66225a067d08f019e0496561807b07662b7a067cdc30f1e373205dc129063a2b22057c48b1a29019e4f589e913e627bc06789fe8073001c2ed910d0c4e41542078587229e04842cd816f26b2019c1d283db024a00e4057909f011602ec55f8acd21c62a72057c0af02ce4f5c75f8b8b022b0ca418e8c5c815f02bc05a8aa91512047c55140af8bb64d6408a8a651926345c56440398c4e05bc090914f0292427c440808b101a00e40578d831b260c74482403994da29f453d8a7f13f600e20a4c06d163e04c62bb8b4f167a163c5af4125874a189c090914f13e204b484f8881024a279c4e989df13ba275c5cb89da825b01bc092d3d7140d019e0b78121074249041f4828b06820a7c033812502ce3b043c88ec8824b044c08ac7ab15b9044e5328c93022a3b0a060cadd0f56044c6494095812a2a62033c0c100ce01b403b8d950f223672060c16f011611244be881116ba25fc482829507722c4205dc16727ae26146c140b597124f5c54d4075834600840b440638c160d62024c31d063e299a01dca2f07722822003c3a1000e0f0c03a824107160f343c090252482067c900833702ea018c01d840f0002331c3a68ad90042004c64893ef01821e3c3d58533198a04842c18049026101d601d800700ea0f0c0928bf918b612dc64883b50f562f546628a4b068241f203ac03b081e331a031c03b16b5012603a930c80771eb400380ed081e2d7a003c40f074200ec1e08241066e0e2c1a480070092331c56c8bb3192248140ca9029076e1d6c43b404987820e2c1a48b19170a1dd4541817916c60edc3ad8367106e20d41a588d327c623243cf4007874200ec1e082410716490419b894b009205442c1924501761d2431f87530ece0fa482b85a503b6018c0038bdc8093103c164403b881e00ec0248bf9198e316c5d994491921012601d840f07422a0c5948b19169224a45c2892707721dd45b1875b040e466c55980010f1e1eac2418835077e0cfc46981590f3e2de436288bb0a0e1d0c3a086770ce61dac3b486af0f063eac7cb874f057e0e047c7403b881e1654096840f07420dac00085bd0ba61eb43d8878918be2edc56e8cc9192a26444ca9205032a15ec10383b32202012486c80b50fe21fdc388854f0eb205940b187e1106a32d42cb818f00760d8a096c40f0889039654883b51519033e1d98207284d02ee1d0824122660e2c0d0908a816b15ec8a440a9a72231b203ac07307161d24155908b245612645404073a0de4fec99e85410026422c6f54063848249043a488c1274602ec09392e48097081c1d9907c807701d40f1845d105d00d60ed9308804f00d444285e3033200d401380ed175222141d2800d0ebe343c0ca806322d600ec4c78c99099e326a01dcac115ce0394574403582e21eb456e80270f5a32d42bd88e302d6178c1cd800107464fb41a087ad0302009c65a804b02921acc28c867d0e86054401a857b11c60964076948f192a00ec36f865f07aa0f8c1ba858d18bd012e0bc8c95195a0ea40ee403b949e265c4c98c9506e20ea40bf814d03ba32b2013c0ed02a2012c01d802700c71ec4650404b8096054407680270077)) (q (ReplayFast.packedGroup 6 0x124649817b007a32aa025ccb30093059c1cd8ed50f560c7c0e4806e807f453c01f804901860192024caf90f562bea01fc11715fd00be5aa805d00d62d7a016c33f161a0f243af915d10d6413c15882ad0f1602dc5a3402b82422d444d9802b193200b4017807d007a0fd42a985fa805f33843d58cde805b0e948a1805e80572bbc5738ae515d219a4216400b800e00b40138bf9000e006c19f802d005e01240158027007e0f5491d8c910eee065c00d81d3242e0cfc0038ad902f6012c61991fb01d6060c4c58cc701364c8409a812100161f742bb81670319012e62d8069063e331c66288bd01c620d465c88d302b100ae00d81d3000e00b4013802f007e0f5490b833f134e26a467790ef0eea1eac0088ccb15da33b4015875b02f602046738cdd017a338c259855702a631a2024c0490eee009c01f83d52476012c6488ad9176605ec8819153198e02740ea87f104661b1441a94bf0619012e62d8c91032e2ecc6b38cc68093009c64f402f800e00b4013923b03122212016c02d19121112016c445005a2d6c44283dd07aa343c00d8007167a1d7c687800d0b761ec45ae8a751622036c8b587e50ec62d52016c00716a1006e00d8bed009200bc00d804b00ce0e6c54e802d0242189c0eb8a1317fa2e2c04887ab17e631245fd4067805e450c00d804b0092221468783dd229e284c5c58bf3156e2f6a025c01b000e2fba024c01b163d00be00d8bf9005e001c013402f80362ca400d800706ea32243b9401b803601241f3862702420cdc1a083db005e00dc003888f00960e6c0b78c2100a7030c56e404b8c4e04842e1803720aa05bc2d0804b00a6019c0e5817700ea01dc0b388790f1e3b0203acaf10f562bba033c0670129014e313816f024206cc02981130f562bc2025ca5b0f562962024c01b0b0e00bc01b80070b9201240258197073601d403d807721da05840b381210b9643344b592f7113641bc3b580af0286055203dc39b0b0e00dc2ed807b151e075c09d83e9029a072418e8f91040e2b3203dcadd0f560e6c56d8acd189202445694075800e006c017804900960e6c2c380370bb6275403a8a0703ae04ec31383e904220534090816f02ce3b441038a3e80eb0e6c0cb85c9006e001c983837b21d2203c09087ef02c20bc441d92f720de320a025c03714822b3c03381d70276189c1f48211024205bc18e804a80cf2ea4029c1791946322c4df918527ae1eac3f8812119421f842e58dd11bc6325a024c01b0b0e00bc01b80072286343c442875f001a255c1d283dd0f46189c8a7910d1bd204840b780530092017c1cd809301164a24905909f161a0ac202fcc8b159e02345d44049809228b41cd805e80a71bfc0088099187e511a025c1671d7d012650589d914a24a1c518402f803600bc1ed834107ce0cdc4428627024205244f8402f8036001c02980490276015c03383dd1892161c01b85db000e2d444f88a7516be01dc017804b024214ac5a085cb219a378c281808b027a19646e28da5056a11fc155937b045a2b5c399845f02123aba033c0370c4e0fa409083a5009727c45a8806714e90126029801b0b0e176c003814d00920f740eb80bb009501262ed8587029a00dc1f4914f0422015c5ce909f011627c418e80490eee01d403b84691b5901d65438a7714fa29fc2598a7a80af03cc5af40538036161c01b80072286343c442875f001a255c1d283dd0f46189c8a7910d024237a4029805726be427c36d872d011626e4a2989f126ce1a7202bcb0d00ae27c4033d4731621015e4e68a7314da2a1402b8a7c80a727d459f8049a1c62d82017c3b107562c4a00dc00700360f6c1a083e1005e00fc442806c805f006c1a083db000e019a00dc00700ea006c024803f07c60f5491d807b149632440cb85c91a1e022456c807702f643b402989891316331c0b08121005e0eac2c1800f1b2e077c87c8827196102260cb85c915b201dc0bd90ed00a6331c4df8bb302c204846cb8091246e022a03dc007193d01d60248b5a80e71e446f94049800e006c0138d0f0889006e003801b00920f541f1888518b601cc6658a5519b20c741d78f1c80e701a418e8a4a8093006c003804880d3081c03483b5074d01a67c988b325aa4b4c7d98fe505ae3a6a01cc3d50071006e0038027003601a41ee8b3d169e081c039848308120c7403b8ef917fe364a039c75f1ade0f2c006916b25aa01cc07f8207063a39f44fd89e880e703fc77c8e7f040e12aa034c007004e00e644284448037001c00d83d507c601a401c8885198a3c743d583a680db2e0c3d58b8480d30f54033c02700cd006e003801b009300fc5ad401b8002009c00d806707ba0124006915d00d24b543b58ef91e421ecc111846b1dd501a63c78f2680cf2214024c7b1077d00fe91d80008037006c01f4039809228e41948c8480370c7c19489ee800f006c003803907820e8412092412911006e1d08039078209041c59241066e001c2ed90550b0e44540eb807500ce006c2f28503097a01cc036401b8a6203ec00d806880db270c99c86070c2619743b0946c80cf14c4188830b0cbe4ba4a25801b8036528a01cc039000e075c46781830abe485490985670786067c1d0806706820cfc2f885f50b3e37ac920905717a613f43b8838f0c16184c33f40678072001c0eb920280af1a8402b4039800e) (ReplayFast.packedGroup 6 0x234137827d1fd102367c282771ed100ee01d8b5e81130004032c39d00c9019e003806706e1021600b915b0d76186c344854c81073d8413d8e488103001c1b8806f80de2aba025c00721110126003837117ee00fe207802d806e00b2011c0070745007600386be802b00541f08943002a00dc4c4800706e207a40f3948f0f6200cc2078aa512e625e44c3895e802b007492680150066001c1b8861b03d2183c0f586bb0d460dba00ec01d002a00cc00383710c3607a40f2860f0d762cd415983df02821ec48868988803b00744af80230792264c00a87ab0065008e00e895f129625e4473800706e207a40f281eb122a368401f8397014e49cc715401d803a01244bc83c32499007615b88e70046007449780f901a20054019800706e2186c0f481e50c1e1aec3518e96802b001c1b8861b03d207943078015068a2cd43608c7d028a245200ac00706e2008c00e88e7002a257c0258979249a0f0c4b9892f01f20344a4681e903ca079c7478e9104c63a1a025c00706e200544af81e903ce0e6411a8f8b1286081c4b94015800e0dc40f481e5002a008c19e80bf23bd01260038371046a00fe473800706e207a448a8da1072e029c720402da7da00b2019c03f176a00cc66281d70c4e00cc662803f176a075c003837115b600cc662803716ba05bc489839d1d8100fe01f8cc9006633145ae819515b605e40248a4d0096172c0408cab26e640dc65d8799196502060258033198a02040b0889b25ee19141f98b5d219a132c2bf85cb000e16a41b8819515b6012452680a702f200dc20f857d00f2020c65d927b196603140a181370722357c18b827d0162048a041c0d3023a4d1a040c033198a012c2bf8b5d032a2b6c0248a4d010240bc659903724f632ac26c8cba810305e40198cc50fc61f9c08087e1036a463455a80cb19764104655404b96ba001c1b8819515b6012452680a703563302024cb5d000e0dc40198cc5290e07642588cc1122647c4655857719660fd405688be807f00cc6628b5d110a001c1b8840f22860f246508bb518ba2b6c3bb90f480670674650800706e2178c0788b5c805308ec835804d04bd009628f8b3c803f09ec7ae401988da02ac35486bf018a399200bc017006626da00bc00700324a0c3068017081e024a00cc0070066009400f808507da005c30c80290c3e0fbc30a860d09f610c400c84c100921be420786bb0942049c0484033810a161c93d8025003e021430c860d006e14142c388470032130435c875f221a20c409381330416097a012c01f02060fbc042801f277615443e68855009600fc0038371068a2ccc01289ed024200cc49d892907720e7492b403f803e1f340038345166600fc4f680248097007c3e6890b121d00ce0a892ec804b001c30c860d25061b04046401f800e005c30682030066186400f8007004a094c30686bb000e005c01280bf06e2020c046401f8066001c00b8025017e0214014801f009603dc1e3808125f2486c04a80070c32183435d83e30111020601986190c1a001c35d8007002e009405f83710c1a0272025c007002e009405f83710c1a012c04e8033000e186430686ba809700cc00383710c32183402580950d76020204ac007002e18341014081802e009405f8089006e076c0f84033800e005c01280bf010a1864306803301020cf437581390982140c0ed86c1040623ea019c007002e009405f808507e218641f782530066198c47f809b099100ce30c8007004a094c00b80bf06e2183404a8033013b0234101808381120f941b6403380661cdc39584c080671864003802504a600cc00b860d0406154404280170c2a007c0418219057602a427f8733013902a600f86150432005c04184c1239626d404ec8970315025630c8007004a094c00b80bf06e2183404a809b0032070c101809d0e561c6204ec007011a0f5c044409b8e521cc404640958786001c00b8025017e021430684c109f2024e10186190c1a0e8c36080888067021430e861f0c1a0dfc0498a35006612e2049c025000e103c042837f049e005c05f86190c1a1aec046808506fe001c30e861f0c1a0f6c1a38a3514b902460038371003e00a4012801725f2021430c861d0c3e1854306837f0aa212e435d8d7309b502360038371002e183410185b080db01b4615408986e2186401282b3181a012c1294081810a13e437584c080fb124c8304027881e009a03dc1d9006e4cd203acfaf044237ba038c0711bee0a04746407184fa09ec700406f80de09f413d8e2280df384c1408ef280db06ec12e89c480d701ac137827d1e4501ae77582771de501a670c8e1d04de384a033cc0d25ea2cd2032c39916a1018629585cf01724e3a02fcc0d00e22cd202ed4a924f207fa025c2e905ce1bba024c0ef01c100fe4968151139100be5af80ed198d006e00d802e807b4e6c9f1403b969e0edc588401b803628141da803a805f295c50783b3147900b60308cc4805700ac3d6806c80572e143d88b8680370edc01d400b8f5a3252003c01b067e001c0058037290e076409081032912161c8a7910d02de12c41f4859f0a0a00b40158b1f005e0e6c01e81671daa2fec391871f0e2a3b7c77088091dc500f655487ab155500be5508c07180630042688c04805700dc1f483a5221a132c0b7914f024200ac017803f27ae012c1d293d702ce))) (q (q (ReplayFast.packedGroup 6 0x97c4b080f9008e003c0088061072e2cf2030c105041e083427b80fc80b3009c62d4019967a009c62d80590066312403080190392075c08a91e480b3029c082800b00b23154a4c80190d4a314407b83971cc90166193802718b6029c119839d050640dc40d8abf18a61f5c571401980b2018459e800b00323152030c02718b62e8459e81051892001462a80d318ad016e02c8ba1189e05fc59e800b00b60d443f18101230a317c1cf877f02bd016e59e805917420e948c1805b0fdd0166005819f167a03b40e48c5b03ae484c0a080dd09d1009e61d8027167901562f180db1679014694686e480873af4003403f80f6015a01ec11d000d00e61f0838e805f1b1c019402389ca00f200bc0171a5234c413b8d2c802f005c137827d1a79005e6a682731a7100262a4878f00e5001600280170a06001c089812f0ab6106c5ce88f9098a1a541f3874500860382002c0170a06001c089812f083623e426286950e5e001431e8130800b00fc0284003800a000c01180091ae9005e28186eb007200ba002c0170009013602a806904ea30a201cc0ef05ce00e400380510d1e1bac0268637237d01560348f1b04f63baa028c037181a017ca4c804f011d0136281849101c21d02024cc490e821d0c01fc68f0c6e038201cc2e7013e1bac28180390e82049449940398a061bac173804901de03d404f899d049600e401f80e10a061bac17387408093190c049403f83d2443c2e6897108c2158420c8643093e031c02a80c2807307a402693850136173404e80a920f202ba017c4c7098a156c8dd400993420022015c0510fa204044339134804704440858d60802f043c08340059bfe0464002400b801600dc56c8049002e0514003800b006e00ac0c9802316b600bc900833d1496029c1f188cf17f2060c03b83231c3243e46c9402f87c6002c01b8c5b000e005c0a28c89005e008c1e18c9117f21ed418c83e1029500ae005803716b6005c0a280370016001c1ca8023081e00bc3ba802b0fce1fa43f587e10faa233401c8cb100b21d442ca8023002e0514005803707c6233c2b3855f02ee1dc42fc867d195100e600b814500460f0c20780370016001c0608a4b014e2fe419180770236032c1f1921a805700dc0058007072a04ac9ce8a4b005632c200bc037004600fc2078595006e002c56c803700162d6c0ca840f000e00541ca8179007232e403087ef05e20d4455e939d149632fc00b8cb080c300dc0058b5b081e06cc030403982f200dc0058cc7036600e40808061812a460a01cc0370016001c3ba81950b9200541ca87e3118e0d4455e81af035a4e745258cbf02c232c41a293e70ea601843a880b318b61e5436283b90632035c13682e08017008c207800b000e1eb401c8145029a0654011814902b615ec1ca803f029e32d49b589ad0fc60bc465e8101112244044d5414f829a0544011803f0f5a16f40a4815b0af600e40a28015072a005c65e8bfd133632b49338812829b00dc2224149806e1114005816b007205140ca85bd02fe001c1ca80a7035e1f8c1788101112244048c281b5231a25bc62f80cb197a32b43d89319006500e601b80ed0071051601b8bb3000e069c5fb4107934237fc0838e5081d32d4c3348b1e812718f439f4091808a416a00bc5cf252a141c23080e90dc617740498091002e4ea208bc1171d65006612c80188287096485c408584b20212014c2590051017e12c805e800f001c1b8404584b2011204bc259012d050612c814e827b0964a5a413b84b22cb209cc2590ec904de12c8a94818f0964063413584b21192099c259032104c612c8964825f0964598412d84b226ba094c25906ad049e12c92f4824b09642c540d984b2036208fc259278d047612c90ae822f0964a15411584b2507a089c2590d31042612c91ce81f3096494040f784b24d0a079c2591cb503c612c92a281d709641a340e584b2093a071c2590d7d038612c86c081bf09641294019820a0dc41ce801881a7134c29491d901a61f4413b90b481b70dac07840cd800e0dc42a280cc819f021c2498e5280d701ac0348f1b1dd60a141318f08819b0484050c0cd014209d413b8e6d1cea14d470740a181420a0447240cd9ffe0a6c13c8ee1200a14d480c401b900a0c8c00d40959766331c1db8c9080d701ac79a8eef04e63c6a016c007266646a436d82528057015c016802b005a015c58c8057000e0dc404a83a316ce02e61cc8000812b074c289834500ae001c1b883c3263a486c5c2892716922d8c04a80df076a02e49198d13133100b601680cd0183074c289834500ae001c1b88145074600541e188cf24264c7490d81830182037c3019233262a266466392191921033602b8bb280c320749f387530dbe02ca016c057000e00b40a24017802e0182059c017016500c600b8030818f005c6c640c5802e1532061c01713c1030600b8d18817f005c6b640bd802e216205dc017025d02de00b8156816b005c42540b1802e4d4a057c0171b6502a600b83fe813b005c233409b802e42da04ac01721dd024e00b87828123005c28985cf0a564eda02bc0910206015a048c09118fa001c1b8839d290e048401b81030d7e30b40b782951dc102463d5800706e20e74a43812103b200dc081816f14ca3b02046c08d1f0a098c7e7408d84fa09ac7ae4087811a3ddc0438fda811b) (ReplayFast.packedGroup 6 0x3e1c6f88cd7085201045f84035804200a601b80248017008401b864b001600961f382928017003402b8007006e013ca4c805f20a23124246802500161c8401940218c12181c003803700a20a4c1598c7300520cf442480df0042182c82a859f0b4200e2014c03705660a4c0068007006600d43868717005101460068057000e453ca4c404b817e007200dc3e30dca0a4c04c80e501e60f747bf8109033e012c09f90390035012e372829301e640840194049a0be3182022d03721d613dc8669162807700ec121403d8926038a015c02b007a09ac13e8f60808309f402082e300ea08bc1118db6808309f413181ed001608bc6e0403d84ce00aa016c1fb0081003601e802d001a001c68780ea801b00f43af8587000e00349488084801b103c687800d006e012c033402d801a00f42c38417008a012c01640458d92051c1ed91e6807f1a5434486e4801b011401f9453001a103c01e80372146457415288091642182437282ff00a10116022859f07ce4152022c3db214500264c28008807f514c00a867b016a0f6c3af803d28a619ec33a8015016202d4062803f0b0e40dc58680370dca010c12f403f85fe413c05d809f02e500f66248037110a2a94003840f003a040c04b949904be0f7ca0240018f56000401940198b0e00dc00383e7003100ee01e8f5904f600ea01ec24304d200ee1218e4304c638ba01ac2e9019100c660d808304d2098c71a401d80020072012c94d004a09ac13e8f5a804b3f341318f828047039c012400384aa000c1348022805b001c01b81d900ae00fc1f483c901c6019a015cfd1202e098c7c340299ce6405c13d8f86804f2b1c5e880d5174900966fc8df704c637f2011c2631c61007ea4c806e8017023451b40058f562d7a001c01f1c89000600580070006008c000949d1b22529475e80110c1200f4a4f4001800231240038027020a526401180270002000c84f800507b6000a002c105001625841498005013e28ac34e402387ba000a002c68f0079000e0008c49000e009c082800b00060014a4c858700330a4c32494a7023e0332002c003000231240038027020a002c19e94990046075c002804d02760e2c0124005804e04140008c49000e526400c800b0566001407f802900e209fa014c0d101aa2eba012c02b1cd5008e000800b004e0414624800729320cf400190551102008c6c8804d0276003c0088deb1cd603f48f2802a804700040058027020a3124003949900de000e000800b00462214001402387d2161c0b64003800e002c000800300460cf4a4e81d7004e04146249499004a1a3c002869b01c218fc3208963262205bc0908029014e1f6419188e48053002c01d878f0e35008e00081d7004e0414624800729320094347800500160064424831b1bd6378c04881390046029c4ba87372229008e00081d700462c42012c00b071600a419e801900560092014c00700160152012c0070e56527401a824304f6098c721400387ce14c4013810500023124003949903ae176c0058055000a1a3c0948389070e028c2d985e9008a038402488cb01e21c040458002800300940148059001600b44b08001000e009c082801529321ac405b803080030f74000402d80b200b2014c059004a001c0058028800301640008025000e002c036805b04ea09bc12e8ee923aa385a02dcf0904d2098c70c91d51dd5016602c802500160f6c1c5805b0e960e7c018405b87ce002c02c802507b60e2c1ac8007009a009c082812d00b901366c894a50026018a000c00b000100d67ac8f8105ae0b4474592d31e9d00a601486e4805b0094003800b005100ae00c85b717520ecc6454025804a2a9419e8027000e002c2ca8323005a00ac0268f1b1c323ee402d402b80564b14013402d804e001c0158025154a1654191833d020a002c0528ebd005a076c035402d804a00ac0138105001600d2012c02b004e04140ed8007004a0264093802d006100960038019001601840998011013e03e4026872b027200040128e151bea0b747124025800e009c053827b004a3b9a030c007027601ba02dc2811e4500ae003800b00b2045c0154059800e002c044405580522582011c02701a2001c18d8c4914ea2d545af8b53077201e40114027804e040c023c00700160004018840f00c900c6003802b8016043422240278016001c0138a0700563124a3f81d7148a27c4a4c8a49213e02b452183f50d520e7473293831cbd00ae0138a07149603b44f84027947e009c5528a4f13e200ac5258c49148a065400383b713aa47cc11c936a805727c401381510f5a00c45274027804e292c6248a450032001c4f89499073a02b401590590a06293c03f83b924ae2752015c0190366002c52380ff01ae37f2013c5e30f5a293c2078007001602e45204019957e0064516802718b6001ca43805703b231648a18577174247d48f88c5318aa0fd459e89c1015a4e8200cc007020a002c00c805900562e84a4c81c903ae312407583e88057011c019832700b200640528055206e314c55f84ef00f205e4091802b0fa6315c3f0927b156a15fc4e0405580320414a4c404780b200640828c492931006659e802718b600646288397008e31542e380ab00161b6470e87e303ae04045d09153189d011e0238c510033006402d4047820a015462d8c4901d6015462d80190016)) (q (ReplayFast.packedGroup 4 0x3402b83e70015003e004800d00ae001c09680492931002e02f922b052500260008007294a0f9c0008007006e002400e8c490016002400e858700f9002600481d70002003402b8007006e176c00b805f0526003c0099499008a40dc3ab86130eba161c9f940098002003402b8007002a00dc00482932932173488a800d000e015c01b82932932312401990370b9a017c00980110dca005c0eb85db0bd604dc00c8611007e1a5c2d981a5070e092c00d867f0bf90066003800d00ae00dc1499499206e312402f8013001e005c0eb85db017a061432d8770801300040038037003a3124004849300172584002c68f08ad000601b80010c8e190c0038649026a003402b858700860484026811f014200641ed914f0be237ac06c802c80030004002914f00390006002801d0c7e0054303860b009618dc320938d206e00340198057000e00dc090816f001600f41f380cf0e4603a400080a711c9002e0028009803a173488a4005801a015c0038037001618ec31c93110242007c0eb8021014a52646249037006604f40028053000206ac00440018002293a010c029003f00dc0068057000e453c00f400b8c1200340038057006a526462486070016011437b8021206e04f40198645006e00ac1f380868057001c391870d0e2e2ab42fe802b203e) (q (ReplayFast.packedGroup 2 0x40039499003a0202000c00700025292001c003000e002409a80371892003c00e80248007001c004813503ae00040068057006e00cc866800f001600740a18005206e1244245803112c20f3c38683df12ce164c001803b01f6271c3ce8315005e0e7401182cd004e2c9a005c0090afe172c0038135006e) (ReplayFast.packedGroup 0 0x47006e003402b8003229e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30634 : (runProg 6 (evenMask 217) (s30634,get4 s30634 0) p30634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h78 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1457 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7776,(R u1 Z3 1)⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4767 u78 78),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1771,(R Z5364 u84 84),Z1771,Z1771⟩,⟨(R u49 Z2497 49),Z6897,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1115,(R (R Z4915 u76 76) u78 78),Z1115,Z1115⟩,⟨Z1972,Z5573,Z1972,Z1972⟩,⟨Z2681,(R Z7059 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z351,(R (R Z4076 u76 76) u91 91),Z351,Z351⟩,⟨Z1190,(R Z5036 u76 76),Z1190,Z1190⟩,⟨Z2082,Z5827,Z2082,Z2082⟩,⟨Z2839,(R Z7315 u16 16),Z2839,Z2839⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4440 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z5179 u78 78),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6746,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),Z7465,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,Z7837,(R u65 Z28 65)⟩,⟨Z992,(R Z4795 u84 84),Z992,Z992⟩,⟨Z1841,(R Z5407 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R Z6925 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1137,(R (R Z4941 u76 76) u84 84),Z1137,Z1137⟩,⟨Z1992,(R (R Z5604 u26 26) u90 90),Z1992,Z1992⟩,⟨(R u62 Z2748 62),Z7137,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4160 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1211,(R (R (R Z5076 u78 78) u84 84) u91 91),Z1211,Z1211⟩,⟨Z2099,Z6068,Z2099,Z2099⟩,⟨(R u64 Z2857 64),(R Z7338 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4520,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 Z1547 96),(R (R Z5222 u26 26) u90 90),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u109 Z2317 109),Z6781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3252,Z7534,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R Z4827 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1877,Z5473,Z1877,Z1877⟩,⟨(R u113 Z2554 113),Z6962,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3861,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1153,(R Z4968 u76 76),Z1153,Z1153⟩,⟨Z2043,(R (R Z5639 u26 26) u90 90),Z2043,Z2043⟩,⟨(R Z2785 u126 126),(R Z7179 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z395,(R Z4260 u84 84),Z395,Z395⟩,⟨(R u96 Z1242 96),(R Z5106 u78 78),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,Z6570,Z2203,Z2203⟩,⟨(R Z2890 u128 128),(R Z7374 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z755,Z4648,Z755,Z755⟩,⟨(R u96 Z1600 96),Z5264,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6814,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,Z4885,Z1099,Z1099⟩,⟨(R u109 Z1918 109),(R Z5521 u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z7003,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R Z3986 u84 84),Z329,Z329⟩,⟨Z1172,(R (R Z4994 u76 76) u91 91),Z1172,Z1172⟩,⟨Z2060,Z5724,Z2060,Z2060⟩,⟨Z2818,Z7261,Z2818,Z2818⟩⟩,⟨⟨Z459,(R (R Z4372 u26 26) u90 90),Z459,Z459⟩,⟨Z1378,(R (R Z5127 u78 78) u91 91),Z1378,Z1378⟩,⟨(R u107 Z2232 107),Z6719,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7420,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z5331 u84 84),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6856,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7658,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7780,(R u1 Z12 1)⟩,⟨Z957,(R Z4772 u91 91),Z957,Z957⟩,⟨Z1779,(R Z5382 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2507 113),Z6908,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3737,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,(R (R Z4921 u76 76) u84 84),Z1124,Z1124⟩,⟨Z1979,Z5583,Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z7073,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,(R Z4100 u76 76),Z356,Z356⟩,⟨Z1194,(R Z5053 u76 76),Z1194,Z1194⟩,⟨Z2086,Z5842,Z2086,Z2086⟩,⟨Z2843,(R Z7320 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4450 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,(R Z5194 u84 84),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6758,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u64 (R u62 Z3162 62) 64),Z7489,(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z4804,Z999,Z999⟩,⟨Z1853,(R (R Z5418 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z6934,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3810,Z262,Z262⟩,⟨Z1141,(R (R Z4948 u76 76) u84 84),Z1141,Z1141⟩,⟨Z1996,(R (R Z5620 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u62 Z2754 62),Z7141,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z382,(R Z4172 u78 78),Z382,Z382⟩,⟨Z1220,(R (R Z5083 u78 78) u84 84),Z1220,Z1220⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6302,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2869,(R Z7344 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z692 u16 16),Z4536,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1584,(R (R Z5236 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2323 109),Z6788,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3262 u128 128),Z7543,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z4832 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1882,Z5493,Z1882,Z1882⟩,⟨(R u113 Z2558 113),Z6968,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3874,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1157,(R Z4975 u76 76),Z1157,Z1157⟩,⟨Z2048,(R (R Z5649 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2796,(R Z7184 u16 16),Z2796,Z2796⟩⟩,⟨⟨Z400,(R Z4280 u84 84),Z400,Z400⟩,⟨Z1254,(R Z5110 u78 78),Z1254,Z1254⟩,⟨(R u43 Z2212 43),Z6584,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z7392 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z772,Z4708,Z772,Z772⟩,⟨(R u96 Z1607 96),Z5284,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6823,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3378,Z7603,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1103,Z4897,Z1103,Z1103⟩,⟨(R u109 Z1931 109),Z5537,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2647,Z7007,Z2647,Z2647⟩⟩,⟨⟨Z333,(R (R Z4000 u26 26) u90 90),Z333,Z333⟩,⟨Z1178,(R Z5005 u76 76),Z1178,Z1178⟩,⟨Z2064,Z5739,Z2064,Z2064⟩,⟨Z2822,(R Z7294 u16 16),Z2822,Z2822⟩⟩,⟨⟨(R Z484 u26 26),Z4392,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1385 u28 28),(R Z5144 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2238 107),Z6728,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7429,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4751 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u96 Z1675 96) u128 128),(R Z5336 u84 84),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨Z2476,Z6870,Z2476,Z2476⟩,⟨Z3455,Z7678,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7787,(R u65 Z20 65)⟩,⟨Z962,(R Z4785 u84 84),Z962,Z962⟩,⟨Z1784,(R Z5386 u84 84),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6914,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1128,(R (R Z4925 u76 76) u91 91),Z1128,Z1128⟩,⟨Z1984,(R (R (R Z5593 u26 26) u90 90) u91 91),Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z7086,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,(R Z4124 u78 78),Z363,Z363⟩,⟨Z1198,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1198,Z1198⟩,⟨Z2090,Z5993,Z2090,Z2090⟩,⟨Z2847,(R Z7327 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4465 u26 26) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1516,(R Z5201 u84 84),Z1516,Z1516⟩,⟨(R u45 Z2308 45),(R Z6766 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z7503,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,Z4815,Z1008,Z1008⟩,⟨Z1862,(R (R Z5435 u26 26) u90 90),Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6941,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z272,Z3817,Z272,Z272⟩,⟨Z1145,(R Z4955 u76 76),Z1145,Z1145⟩,⟨Z2015,(R (R Z5627 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2772,Z7152,Z2772,Z2772⟩⟩,⟨⟨Z386,(R (R Z4204 u26 26) u90 90),Z386,Z386⟩,⟨(R Z1225 u32 32),(R (R Z5090 u78 78) u91 91),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6334,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2876,(R Z7364 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z697 u16 16),Z4596,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1588,(R (R Z5241 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z6798,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7569,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1090,(R Z4838 u91 91),Z1090,Z1090⟩,⟨Z1886,(R (R Z5510 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2579 49),Z6976,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3881,Z308,Z308⟩,⟨Z1161,(R (R (R Z4982 u26 26) u76 76) u90 90),Z1161,Z1161⟩,⟨Z2052,(R Z5682 u91 91),Z2052,Z2052⟩,⟨Z2807,Z7206,Z2807,Z2807⟩⟩,⟨⟨Z405,(R Z4312 u84 84),Z405,Z405⟩,⟨(R Z1279 u26 26),(R (R (R Z5116 u26 26) u78 78) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2219 43),Z6588,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨Z776,(R Z4736 u76 76),Z776,Z776⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨(R (R Z2381 u78 78) u126 126),Z6833,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3392,Z7627,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z4906 u76 76) u78 78),Z1107,Z1107⟩,⟨Z1956,Z5555,Z1956,Z1956⟩,⟨(R Z2654 u60 60),Z7027,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z340,Z4020,Z340,Z340⟩,⟨Z1182,(R Z5011 u76 76),Z1182,Z1182⟩,⟨Z2069,Z5791,Z2069,Z2069⟩,⟨Z2830,(R Z7299 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4420,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1471,(R Z5165 u78 78),Z1471,Z1471⟩,⟨Z2242,Z6734,Z2242,Z2242⟩,⟨(R (R u124 Z3099 124) u128 128),Z7453,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4755 u26 26) u78 78) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5343 u26 26) u84 84) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u128 128),Z6878,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3463,Z7701,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,Z7792,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R Z4791 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u107 Z1827 107),(R Z5396 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R Z6920 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,(R Z4936 u76 76),Z1132,Z1132⟩,⟨Z1988,(R (R Z5600 u26 26) u90 90),Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z7109,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,(R (R Z4142 u78 78) u91 91),Z372,Z372⟩,⟨Z1202,(R Z5068 u78 78),Z1202,Z1202⟩,⟨Z2094,(R Z6037 u16 16),Z2094,Z2094⟩,⟨Z2852,(R Z7332 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),(R Z4492 u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 Z1528 62),(R Z5210 u91 91),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2313 109),(R Z6772 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3213 64),Z7514,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1064,Z4821,Z1064,Z1064⟩,⟨Z1869,(R (R Z5442 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6947,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨Z1149,(R Z4960 u76 76),Z1149,Z1149⟩,⟨Z2021,(R (R Z5633 u26 26) u90 90),Z2021,Z2021⟩,⟨(R Z2781 u126 126),(R Z7173 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z391,Z4232,Z391,Z391⟩,⟨Z1230,(R Z5098 u78 78),Z1230,Z1230⟩,⟨Z2177,Z6458,Z2177,Z2177⟩,⟨Z2885,(R Z7368 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),Z4624,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1592,(R Z5249 u91 91),Z1592,Z1592⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,Z7579,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨Z1095,Z4855,Z1095,Z1095⟩,⟨Z1890,(R (R Z5515 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6980,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,(R Z3976 u76 76),Z321,Z321⟩,⟨Z1165,(R (R (R Z4986 u26 26) u76 76) u90 90),Z1165,Z1165⟩,⟨Z2056,(R Z5701 u91 91),Z2056,Z2056⟩,⟨Z2812,Z7257,Z2812,Z2812⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (R Z5121 u26 26) u78 78) u90 90),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2226 107),Z6596,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3015 43),Z7415,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u96 Z823 96),(R Z4740 u76 76),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1654 96),(R (R (R Z5314 u26 26) u84 84) u90 90),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6851,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3399,Z7654,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,⟨Z1111,(R (R Z4910 u76 76) u78 78),Z1111,Z1111⟩,⟨Z1965,Z5565,Z1965,Z1965⟩,⟨Z2666,Z7050,Z2666,Z2666⟩⟩,⟨⟨Z347,(R (R Z4060 u76 76) u84 84),Z347,Z347⟩,⟨Z1186,(R Z5025 u76 76),Z1186,Z1186⟩,⟨Z2078,Z5798,Z2078,Z2078⟩,⟨Z2835,(R Z7308 u16 16),Z2835,Z2835⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4426 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1494,(R Z5173 u78 78),Z1494,Z1494⟩,⟨(R u43 Z2247 43),Z6741,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3121 45),Z7457,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z908 u26 26),(R Z4760 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1755,(R (R (R Z5347 u26 26) u84 84) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6888,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3488,Z7771,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7777,(R u1 Z5 1)⟩,⟨(R Z934 u90 90),Z4769,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1774,(R Z5365 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z6901 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3721,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R Z4916 u76 76) u78 78),Z1119,Z1119⟩,⟨Z1973,Z5576,Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z7060 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z352,(R Z4080 u76 76),Z352,Z352⟩,⟨Z1191,(R Z5038 u76 76),Z1191,Z1191⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨Z2840,(R Z7316 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4444 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,(R Z5183 u78 78),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6748 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3151 109),Z7475,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R Z4798 u84 84),Z993,Z993⟩,⟨Z1849,(R Z5408 u84 84),Z1849,Z1849⟩,⟨Z2522,(R Z6928 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R (R Z4944 u76 76) u84 84),Z1138,Z1138⟩,⟨Z1993,(R (R Z5607 u26 26) u90 90),Z1993,Z1993⟩,⟨(R u62 Z2749 62),Z7138,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4166 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1213,(R (R Z5079 u78 78) u84 84),Z1213,Z1213⟩,⟨Z2100,Z6198,Z2100,Z2100⟩,⟨(R u64 Z2858 64),(R Z7339 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4524,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u126 126),Z5229,(R (R (R Z1570 u78 78) u90 90) u126 126),(R (R (R Z1570 u78 78) u90 90) u126 126)⟩,⟨(R u109 Z2319 109),Z6784,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z7535,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1071,(R (R Z4829 u26 26) u90 90),Z1071,Z1071⟩,⟨Z1879,Z5474,Z1879,Z1879⟩,⟨(R u113 Z2555 113),Z6963,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨Z1154,(R Z4970 u76 76),Z1154,Z1154⟩,⟨Z2044,(R (R Z5642 u26 26) u90 90),Z2044,Z2044⟩,⟨(R Z2786 u126 126),(R Z7180 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z397,(R (R (R Z4262 u26 26) u84 84) u90 90),Z397,Z397⟩,⟨Z1243,(R Z5107 u78 78),Z1243,Z1243⟩,⟨Z2204,Z6574,Z2204,Z2204⟩,⟨(R Z2891 u128 128),(R Z7379 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z758,Z4677,Z758,Z758⟩,⟨(R u96 Z1601 96),Z5267,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u45 Z2336 45),Z6820,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3372,Z7600,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1100,Z4888,Z1100,Z1100⟩,⟨(R u109 Z1924 109),Z5533,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z7004,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,(R Z3988 u84 84),Z330,Z330⟩,⟨Z1175,(R (R Z4996 u76 76) u91 91),Z1175,Z1175⟩,⟨Z2061,Z5727,Z2061,Z2061⟩,⟨Z2819,Z7262,Z2819,Z2819⟩⟩,⟨⟨Z460,(R Z4376 u91 91),Z460,Z460⟩,⟨(R Z1381 u28 28),(R (R Z5133 u78 78) u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2233 107),Z6722,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z7425,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R Z5333 u84 84),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨Z2435,Z6857,Z2435,Z2435⟩,⟨Z3451,Z7663,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7782,(R u1 Z16 1)⟩,⟨Z958,Z4773,Z958,Z958⟩,⟨Z1780,(R Z5383 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6909,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3741,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,(R Z4922 u76 76),Z1125,Z1125⟩,⟨Z1981,(R (R (R Z5587 u26 26) u90 90) u91 91),Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z7074,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,(R Z4104 u76 76),Z357,Z357⟩,⟨Z1195,(R (R Z5057 u78 78) u84 84),Z1195,Z1195⟩,⟨Z2087,Z5853,Z2087,Z2087⟩,⟨Z2844,(R Z7323 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4452 u26 26) u90 90),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1513,(R (R (R Z5195 u26 26) u84 84) u90 90),Z1513,Z1513⟩,⟨(R u45 Z2299 45),Z6761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3167 62),Z7492,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z4812,Z1001,Z1001⟩,⟨Z1856,(R (R (R Z5431 u26 26) u90 90) u91 91),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6935,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3811,Z263,Z263⟩,⟨Z1142,(R (R Z4951 u76 76) u84 84),Z1142,Z1142⟩,⟨Z2000,(R (R Z5621 u26 26) u90 90),Z2000,Z2000⟩,⟨Z2757,Z7142,Z2757,Z2757⟩⟩,⟨⟨Z383,(R Z4176 u78 78),Z383,Z383⟩,⟨(R Z1222 u32 32),(R (R Z5084 u78 78) u84 84),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2870,(R Z7349 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z693 u16 16),Z4540,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1585,(R (R Z5238 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2324 109),Z6793,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7544,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,(R (R Z4833 u26 26) u90 90),Z1083,Z1083⟩,⟨Z1883,Z5498,Z1883,Z1883⟩,⟨Z2574,Z6973,Z2574,Z2574⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1158,(R Z4978 u76 76),Z1158,Z1158⟩,⟨Z2049,(R Z5658 u91 91),Z2049,Z2049⟩,⟨Z2797,(R Z7185 u16 16),Z2797,Z2797⟩⟩,⟨⟨Z402,(R Z4294 u84 84),Z402,Z402⟩,⟨(R Z1275 u26 26),(R Z5111 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2214 43),Z6585,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),Z7399,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨(R u96 Z1608 96),Z5288,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u109 Z2356 109),Z6824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,Z7608,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1104,Z4900,Z1104,Z1104⟩,⟨Z1939,Z5538,Z1939,Z1939⟩,⟨(R Z2650 u60 60),Z7012,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z334,(R Z4004 u91 91),Z334,Z334⟩,⟨Z1179,(R Z5006 u76 76),Z1179,Z1179⟩,⟨Z2065,Z5742,Z2065,Z2065⟩,⟨Z2823,(R Z7295 u16 16),Z2823,Z2823⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4400,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1466,(R Z5157 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2239 107),Z6729,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7430,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4752 u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5339 u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,Z6871,Z2479,Z2479⟩,⟨Z3458,Z7679,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7788,(R u65 Z21 65)⟩,⟨Z981,(R (R (R Z4786 u26 26) u84 84) u90 90),Z981,Z981⟩,⟨(R u43 Z1789 43),(R Z5389 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z6917 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R Z4928 u76 76),Z1129,Z1129⟩,⟨Z1985,(R (R (R Z5594 u26 26) u90 90) u91 91),Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z7090,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,(R Z4136 u78 78),Z365,Z365⟩,⟨Z1199,(R (R Z5061 u78 78) u91 91),Z1199,Z1199⟩,⟨Z2091,Z5996,Z2091,Z2091⟩,⟨(R u64 Z2848 64),(R Z7328 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z618,(R (R Z4466 u26 26) u90 90),Z618,Z618⟩,⟨Z1518,(R Z5204 u84 84),Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R Z6767 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 Z3176 62),Z7504,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,Z4817,Z1042,Z1042⟩,⟨Z1863,(R (R Z5437 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6942,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3818,Z276,Z276⟩,⟨Z1146,(R Z4957 u76 76),Z1146,Z1146⟩,⟨Z2017,(R (R Z5628 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2773,Z7155,Z2773,Z2773⟩⟩,⟨⟨Z387,Z4212,Z387,Z387⟩,⟨(R Z1226 u32 32),(R Z5093 u78 78),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨Z2878,(R Z7365 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨Z1589,(R (R Z5242 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7570,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1091,(R Z4842 u91 91),Z1091,Z1091⟩,⟨Z1887,(R (R Z5512 u26 26) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2586 49),Z6977,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z309,Z3883,Z309,Z309⟩,⟨Z1162,(R (R (R Z4983 u26 26) u76 76) u90 90),Z1162,Z1162⟩,⟨Z2053,(R Z5686 u91 91),Z2053,Z2053⟩,⟨Z2809,Z7218,Z2809,Z2809⟩⟩,⟨⟨Z406,(R (R Z4318 u26 26) u90 90),Z406,Z406⟩,⟨Z1299,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1299,Z1299⟩,⟨(R u43 Z2223 43),Z6590,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2975 124),Z7411,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u96 Z811 96),(R Z4737 u76 76),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R Z1624 u91 91),Z5299,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6848,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3394,Z7634,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z1108,(R (R Z4907 u76 76) u78 78),Z1108,Z1108⟩,⟨Z1959,Z5558,Z1959,Z1959⟩,⟨(R u124 Z2659 124),Z7031,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z343,Z4036,Z343,Z343⟩,⟨Z1183,(R Z5021 u76 76),Z1183,Z1183⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,⟨Z2831,(R Z7303 u16 16),Z2831,Z2831⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4422 u26 26) u90 90) u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1477,(R Z5167 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6735,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7454,Z3105,Z3105⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4756 u78 78) u91 91),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1731,(R (R (R Z5344 u26 26) u84 84) u90 90),Z1731,Z1731⟩,⟨(R Z2485 u128 128),Z6879,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3464,Z7708,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z7812,(R u65 Z25 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4792 u84 84),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z1828 107),(R Z5397 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),(R Z6921 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z4938 u76 76) u84 84),Z1133,Z1133⟩,⟨Z1989,(R (R Z5601 u26 26) u90 90),Z1989,Z1989⟩,⟨Z2734,Z7110,Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4144 u78 78) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1204,(R Z5069 u78 78),Z1204,Z1204⟩,⟨Z2095,Z6044,Z2095,Z2095⟩,⟨Z2853,(R Z7334 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z657 109),(R Z4496 u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 Z1529 62),Z5213,(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u109 Z2314 109),(R Z6773 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3216 64),Z7531,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,Z4822,Z1065,Z1065⟩,⟨Z1873,(R Z5446 u91 91),Z1873,Z1873⟩,⟨(R u113 Z2551 113),Z6950,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨Z1150,(R Z4962 u76 76),Z1150,Z1150⟩,⟨Z2029,(R (R Z5634 u26 26) u90 90),Z2029,Z2029⟩,⟨(R Z2782 u126 126),(R Z7174 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z392,Z4236,Z392,Z392⟩,⟨(R u96 Z1235 96),(R Z5101 u78 78),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2178,Z6460,Z2178,Z2178⟩,⟨(R Z2887 u128 128),(R Z7371 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4626,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1594 u32 32),(R Z5252 u91 91),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6809,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,Z4858,Z1096,Z1096⟩,⟨(R u45 Z1892 45),(R (R Z5516 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6983,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z323,(R Z3980 u78 78),Z323,Z323⟩,⟨Z1166,(R (R (R Z4987 u26 26) u76 76) u90 90),Z1166,Z1166⟩,⟨Z2057,Z5719,Z2057,Z2057⟩,⟨Z2815,Z7258,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z4340,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1305 u90 90),(R (R (R Z5122 u26 26) u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2228 107),Z6713,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z7417,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4742 u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R (R Z5327 u26 26) u84 84) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6852,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3417,Z7655,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨Z1112,(R (R Z4912 u76 76) u78 78),Z1112,Z1112⟩,⟨Z1966,Z5566,Z1966,Z1966⟩,⟨(R u124 Z2668 124),(R Z7053 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z348,(R Z4068 u76 76),Z348,Z348⟩,⟨Z1187,(R Z5028 u76 76),Z1187,Z1187⟩,⟨Z2079,Z5803,Z2079,Z2079⟩,⟨Z2836,(R Z7311 u16 16),Z2836,Z2836⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4428 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,(R Z5174 u78 78),Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z6742,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z7458,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z4761 u78 78),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1756,(R (R (R Z5348 u26 26) u84 84) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6889,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3489,Z7772,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,Z7778,(R u1 Z8 1)⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨Z1775,(R Z5366 u84 84),Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z6902,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3733,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1122,(R (R Z4917 u76 76) u78 78),Z1122,Z1122⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨(R u49 Z2688 49),(R Z7065 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,(R Z4088 u76 76),Z353,Z353⟩,⟨Z1192,(R Z5043 u76 76),Z1192,Z1192⟩,⟨Z2084,Z5834,Z2084,Z2084⟩,⟨Z2841,(R Z7317 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4446 u26 26) u90 90),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1507,(R Z5186 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2273 107),Z6752,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3153 u126 126),Z7479,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R Z4801 u91 91),Z995,Z995⟩,⟨Z1850,(R Z5411 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2523 49),(R Z6929 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z1139,(R (R Z4946 u76 76) u84 84),Z1139,Z1139⟩,⟨Z1994,(R (R Z5617 u26 26) u90 90),Z1994,Z1994⟩,⟨Z2750,Z7139,Z2750,Z2750⟩⟩,⟨⟨Z380,(R Z4168 u78 78),Z380,Z380⟩,⟨Z1214,(R (R Z5080 u78 78) u84 84),Z1214,Z1214⟩,⟨Z2101,Z6200,Z2101,Z2101⟩,⟨(R u64 Z2860 64),(R Z7340 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4532,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,Z5234,Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6785,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),Z7536,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z4830 u26 26) u90 90),Z1072,Z1072⟩,⟨Z1880,Z5480,Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1155,(R Z4973 u76 76),Z1155,Z1155⟩,⟨Z2046,(R (R Z5643 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2787,(R Z7182 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z398,(R Z4272 u84 84),Z398,Z398⟩,⟨(R u96 Z1247 96),(R Z5108 u78 78),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,Z6576,Z2205,Z2205⟩,⟨(R Z2892 u128 128),(R Z7380 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z764,Z4680,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5279,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6821,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3373,Z7601,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,Z4893,Z1101,Z1101⟩,⟨(R u109 Z1925 109),Z5534,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z7005,Z2626,Z2626⟩⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,⟨Z1176,(R Z5003 u76 76),Z1176,Z1176⟩,⟨Z2062,Z5732,Z2062,Z2062⟩,⟨Z2820,Z7263,Z2820,Z2820⟩⟩,⟨⟨Z470,Z4380,Z470,Z470⟩,⟨(R Z1382 u28 28),(R (R Z5137 u78 78) u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2234 107),Z6723,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),Z7426,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1665 96),(R Z5334 u84 84),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R Z2457 u16 16),Z6863,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,Z7664,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7783,(R u1 Z18 1)⟩,⟨Z959,Z4780,Z959,Z959⟩,⟨Z1781,(R Z5384 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6911,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3756,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1126,(R Z4923 u76 76),Z1126,Z1126⟩,⟨Z1982,(R (R (R Z5591 u26 26) u90 90) u91 91),Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z7078,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,(R Z4108 u76 76),Z359,Z359⟩,⟨Z1196,(R Z5058 u78 78),Z1196,Z1196⟩,⟨Z2088,Z5859,Z2088,Z2088⟩,⟨(R u64 Z2845 64),(R Z7324 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4454 u26 26) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1514,(R (R Z5196 u84 84) u91 91),Z1514,Z1514⟩,⟨(R u45 Z2301 45),(R Z6764 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7493,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z1002,(R (R Z4813 u26 26) u90 90),Z1002,Z1002⟩,⟨Z1858,(R (R Z5432 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6937,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1143,(R (R (R Z4953 u26 26) u76 76) u90 90),Z1143,Z1143⟩,⟨Z2006,(R (R Z5624 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2763,Z7143,Z2763,Z2763⟩⟩,⟨⟨Z384,(R Z4188 u78 78),Z384,Z384⟩,⟨(R Z1223 u32 32),(R (R Z5087 u78 78) u84 84),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6314,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z7362 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z694 u16 16),Z4552,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1586,(R (R Z5239 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7554,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z4834 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1884,Z5505,Z1884,Z1884⟩,⟨Z2575,Z6974,Z2575,Z2575⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨Z1159,(R (R (R (R Z4979 u26 26) u76 76) u90 90) u91 91),Z1159,Z1159⟩,⟨Z2050,(R Z5673 u91 91),Z2050,Z2050⟩,⟨Z2801,(R Z7186 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z403,(R Z4296 u84 84),Z403,Z403⟩,⟨(R Z1276 u26 26),(R Z5114 u78 78),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2216 43),Z6586,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),Z7402,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z774,(R (R Z4733 u76 76) u78 78),Z774,Z774⟩,⟨Z1612,Z5291,Z1612,Z1612⟩,⟨(R u109 Z2357 109),Z6827,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,Z7619,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1105,(R (R Z4904 u76 76) u78 78),Z1105,Z1105⟩,⟨Z1943,Z5541,Z1943,Z1943⟩,⟨Z2651,Z7018,Z2651,Z2651⟩⟩,⟨⟨Z335,Z4008,Z335,Z335⟩,⟨Z1180,(R Z5007 u76 76),Z1180,Z1180⟩,⟨Z2067,Z5743,Z2067,Z2067⟩,⟨Z2827,(R Z7296 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4404,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1467,(R Z5161 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2240 107),Z6731,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7432,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z883,(R Z4753 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z5340 u26 26) u84 84) u90 90) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),Z6872,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3460,Z7682,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7789,(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4788 u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z6918 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R Z4931 u76 76),Z1130,Z1130⟩,⟨Z1986,(R (R (R Z5597 u26 26) u90 90) u91 91),Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R (R (R Z4138 u26 26) u78 78) u90 90),Z366,Z366⟩,⟨Z1200,(R Z5065 u78 78),Z1200,Z1200⟩,⟨Z2092,Z6006,Z2092,Z2092⟩,⟨(R u64 Z2849 64),(R Z7329 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4467 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1519,(R Z5207 u84 84),Z1519,Z1519⟩,⟨(R u45 Z2311 45),(R Z6770 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u62 Z3183 62),Z7507,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z4818,Z1044,Z1044⟩,⟨Z1864,(R (R Z5438 u26 26) u90 90),Z1864,Z1864⟩,⟨(R u49 Z2532 49),Z6943,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3820,Z277,Z277⟩,⟨Z1147,(R Z4958 u76 76),Z1147,Z1147⟩,⟨Z2018,(R (R Z5631 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2776,Z7158,Z2776,Z2776⟩⟩,⟨⟨Z388,Z4220,Z388,Z388⟩,⟨(R Z1227 u32 32),(R Z5094 u78 78),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2175,Z6366,Z2175,Z2175⟩,⟨Z2879,(R Z7366 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),Z4608,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1590,(R (R Z5243 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1093,(R Z4844 u91 91),Z1093,Z1093⟩,⟨Z1888,(R (R Z5513 u26 26) u90 90),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6978,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z3884,Z310,Z310⟩,⟨Z1163,(R (R (R Z4984 u26 26) u76 76) u90 90),Z1163,Z1163⟩,⟨Z2054,(R Z5687 u91 91),Z2054,Z2054⟩,⟨Z2810,Z7229,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4320 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (R Z5119 u26 26) u78 78) u90 90),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u43 Z2224 43),Z6592,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2986 124),Z7412,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z812,(R (R (R Z4738 u26 26) u76 76) u90 90),Z812,Z812⟩,⟨(R u96 (R u92 Z1652 92) 96),Z5302,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6849,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,Z7652,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z149,Z3708,Z149,Z149⟩,⟨Z1109,(R (R (R (R Z4908 u26 26) u76 76) u78 78) u90 90),Z1109,Z1109⟩,⟨Z1962,Z5561,Z1962,Z1962⟩,⟨(R u124 Z2662 124),Z7032,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,⟨Z1184,(R Z5022 u76 76),Z1184,Z1184⟩,⟨Z2076,Z5795,Z2076,Z2076⟩,⟨Z2833,(R Z7304 u16 16),Z2833,Z2833⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z4423 u26 26) u90 90) u91 91),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1489,(R Z5168 u78 78),Z1489,Z1489⟩,⟨(R u43 Z2244 43),Z6736,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7455,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z906,(R Z4757 u78 78),Z906,Z906⟩,⟨Z1742,(R (R (R Z5345 u26 26) u84 84) u90 90),Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R Z6885 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3465,Z7769,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7819,(R u65 Z26 65)⟩,⟨(R Z988 u91 91),(R Z4793 u84 84),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1833,(R Z5398 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z6923 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,(R (R (R (R Z4939 u26 26) u76 76) u84 84) u90 90),Z1134,Z1134⟩,⟨Z1990,(R (R Z5602 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u62 Z2736 62),Z7112,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4148 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1207,(R (R Z5074 u78 78) u84 84),Z1207,Z1207⟩,⟨Z2097,Z6056,Z2097,Z2097⟩,⟨(R u64 Z2854 64),(R Z7335 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4500 u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 Z1539 62),Z5214,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u109 Z2315 109),(R Z6775 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3220 64),Z7532,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,Z4825,Z1067,Z1067⟩,⟨Z1875,(R Z5447 u91 91),Z1875,Z1875⟩,⟨(R u113 Z2552 113),Z6959,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨Z1151,(R Z4965 u76 76),Z1151,Z1151⟩,⟨Z2032,(R (R Z5637 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2783,(R Z7175 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z393,Z4240,Z393,Z393⟩,⟨(R u96 Z1236 96),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2201,Z6478,Z2201,Z2201⟩,⟨(R Z2888 u128 128),(R Z7372 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z750,Z4628,Z750,Z750⟩,⟨(R Z1596 u32 32),(R Z5257 u91 91),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u45 Z2333 45),Z6810,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z7597,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1097,Z4870,Z1097,Z1097⟩,⟨(R u45 Z1899 45),(R (R Z5517 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2605 113),Z7001,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z324,Z3982,Z324,Z324⟩,⟨Z1167,(R (R (R Z4990 u26 26) u76 76) u90 90),Z1167,Z1167⟩,⟨Z2058,Z5720,Z2058,Z2058⟩,⟨Z2816,Z7259,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1306 u91 91),(R (R (R Z5123 u26 26) u78 78) u90 90),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2229 107),(R Z6715 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7418,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (R Z5328 u84 84) u91 91),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6853,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,Z7656,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1113,(R (R Z4913 u76 76) u78 78),Z1113,Z1113⟩,⟨Z1967,Z5568,Z1967,Z1967⟩,⟨(R u124 Z2671 124),(R Z7054 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z349,(R (R (R Z4070 u26 26) u76 76) u90 90),Z349,Z349⟩,⟨Z1188,(R Z5032 u76 76),Z1188,Z1188⟩,⟨Z2080,Z5806,Z2080,Z2080⟩,⟨Z2837,(R Z7312 u16 16),Z2837,Z2837⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4434 u26 26) u90 90),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1500,(R Z5177 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2251 43),Z6743,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),Z7459,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z4763 u78 78),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1768,(R (R (R Z5351 u26 26) u84 84) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2493 49),Z6892,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3491,Z7773,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,Z7779,(R u1 Z9 1)⟩,⟨Z941,(R (R Z4771 u26 26) u90 90),Z941,Z941⟩,⟨Z1778,(R Z5369 u84 84),Z1778,Z1778⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R (R Z4920 u76 76) u78 78),Z1123,Z1123⟩,⟨Z1976,Z5580,Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z7068,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,(R Z4092 u76 76),Z354,Z354⟩,⟨Z1193,(R Z5046 u76 76),Z1193,Z1193⟩,⟨Z2085,Z5839,Z2085,Z2085⟩,⟨(R u64 Z2842 64),(R Z7318 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4448 u26 26) u90 90),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1509,(R Z5189 u78 78),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6755,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z7483,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,Z4802,Z996,Z996⟩,⟨Z1852,(R Z5414 u84 84),Z1852,Z1852⟩,⟨(R u49 Z2524 49),Z6933,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3800,Z261,Z261⟩,⟨Z1140,(R (R Z4947 u76 76) u84 84),Z1140,Z1140⟩,⟨Z1995,(R (R Z5619 u26 26) u90 90),Z1995,Z1995⟩,⟨(R u62 Z2751 62),Z7140,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z381,(R Z4170 u78 78),Z381,Z381⟩,⟨Z1217,(R (R Z5081 u78 78) u84 84),Z1217,Z1217⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6261 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z7341 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z688,Z4534,Z688,Z688⟩,⟨Z1583,(R (R (R Z5235 u26 26) u90 90) u91 91),Z1583,Z1583⟩,⟨(R u109 Z2322 109),Z6787,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),Z7537,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3612,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z4831 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1881,Z5487,Z1881,Z1881⟩,⟨(R u113 Z2557 113),Z6967,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1156,(R Z4974 u76 76),Z1156,Z1156⟩,⟨Z2047,(R (R Z5646 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2795,(R Z7183 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z399,(R Z4278 u84 84),Z399,Z399⟩,⟨(R Z1250 u84 84),(R Z5109 u78 78),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2206,Z6582,Z2206,Z2206⟩,⟨(R u49 Z2902 49),(R Z7389 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z767,Z4692,Z767,Z767⟩,⟨(R u96 Z1606 96),Z5281,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u45 Z2338 45),Z6822,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z4894,Z1102,Z1102⟩,⟨(R u109 Z1930 109),Z5536,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z7006,Z2628,Z2628⟩⟩,⟨⟨Z332,(R (R Z3998 u26 26) u90 90),Z332,Z332⟩,⟨Z1177,(R Z5004 u76 76),Z1177,Z1177⟩,⟨Z2063,Z5733,Z2063,Z2063⟩,⟨Z2821,(R Z7293 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z472,Z4388,Z472,Z472⟩,⟨(R Z1383 u28 28),(R Z5143 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2236 107),Z6725,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7428,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4750 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R Z5335 u84 84),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨Z2472,Z6869,Z2472,Z2472⟩,⟨Z3454,Z7669,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7784,(R u65 Z19 65)⟩,⟨Z960,Z4783,Z960,Z960⟩,⟨Z1782,(R Z5385 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,(R (R (R Z4924 u26 26) u76 76) u90 90),Z1127,Z1127⟩,⟨Z1983,(R (R (R Z5592 u26 26) u90 90) u91 91),Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z7082,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,(R Z4120 u76 76),Z360,Z360⟩,⟨Z1197,(R Z5059 u78 78),Z1197,Z1197⟩,⟨Z2089,Z5953,Z2089,Z2089⟩,⟨Z2846,(R Z7325 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4456 u26 26) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1515,(R Z5199 u84 84),Z1515,Z1515⟩,⟨(R u45 Z2306 45),(R Z6765 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7499,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z4814 u91 91),Z1005,Z1005⟩,⟨Z1859,(R (R Z5434 u26 26) u90 90),Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6938,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3816,Z270,Z270⟩,⟨Z1144,(R (R Z4954 u76 76) u91 91),Z1144,Z1144⟩,⟨Z2008,(R (R Z5626 u26 26) u90 90),Z2008,Z2008⟩,⟨Z2764,Z7147,Z2764,Z2764⟩⟩,⟨⟨Z385,(R (R Z4202 u26 26) u90 90),Z385,Z385⟩,⟨Z1224,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6316,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2873,(R Z7363 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z695 u16 16),Z4592,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1587,(R (R Z5240 u26 26) u90 90),Z1587,Z1587⟩,⟨(R u109 Z2326 109),Z6797,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3272 64),Z7557,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1089,(R (R Z4837 u26 26) u90 90),Z1089,Z1089⟩,⟨Z1885,(R (R (R Z5509 u26 26) u90 90) u91 91),Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6975,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z307,Z3880,Z307,Z307⟩,⟨Z1160,(R (R (R Z4980 u26 26) u76 76) u90 90),Z1160,Z1160⟩,⟨Z2051,(R Z5674 u91 91),Z2051,Z2051⟩,⟨Z2804,Z7193,Z2804,Z2804⟩⟩,⟨⟨Z404,(R Z4300 u84 84),Z404,Z404⟩,⟨(R Z1278 u26 26),(R (R (R (R Z5115 u26 26) u78 78) u90 90) u91 91),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2217 43),Z6587,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2942,Z7403,Z2942,Z2942⟩⟩,⟨⟨Z775,(R (R Z4735 u76 76) u84 84),Z775,Z775⟩,⟨Z1613,Z5292,Z1613,Z1613⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3388,Z7623,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1106,(R (R (R Z4905 u76 76) u78 78) u84 84),Z1106,Z1106⟩,⟨Z1955,Z5553,Z1955,Z1955⟩,⟨(R Z2653 u60 60),Z7023,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z336,Z4016,Z336,Z336⟩,⟨Z1181,(R Z5008 u76 76),Z1181,Z1181⟩,⟨Z2068,Z5746,Z2068,Z2068⟩,⟨Z2828,(R Z7298 u16 16),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4408,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1468,(R Z5164 u78 78),Z1468,Z1468⟩,⟨(R u107 Z2241 107),(R Z6732 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7435,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z899,(R Z4754 u78 78),Z899,Z899⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5341 u26 26) u84 84) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,Z6874,Z2483,Z2483⟩,⟨Z3462,Z7683,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,Z7791,(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4790 u84 84),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u107 Z1818 107),(R Z5393 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z6919 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,(R Z4933 u76 76),Z1131,Z1131⟩,⟨Z1987,(R (R Z5599 u26 26) u90 90),Z1987,Z1987⟩,⟨(R u113 Z2725 113),Z7103,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,(R (R (R Z4140 u26 26) u78 78) u90 90),Z369,Z369⟩,⟨Z1201,(R Z5067 u78 78),Z1201,Z1201⟩,⟨Z2093,Z6008,Z2093,Z2093⟩,⟨(R u64 Z2851 64),(R Z7330 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4468 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1527,(R (R Z5209 u26 26) u90 90),Z1527,Z1527⟩,⟨(R u45 Z2312 45),(R Z6771 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z4819,Z1063,Z1063⟩,⟨Z1866,(R (R Z5439 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2549 113),Z6944,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z285,Z3821,Z285,Z285⟩,⟨Z1148,(R Z4959 u76 76),Z1148,Z1148⟩,⟨Z2020,(R (R Z5632 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2779,Z7164,Z2779,Z2779⟩⟩,⟨⟨Z390,Z4230,Z390,Z390⟩,⟨(R u96 Z1229 96),(R Z5095 u78 78),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2176,Z6368,Z2176,Z2176⟩,⟨Z2882,(R Z7367 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1591,(R (R Z5246 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6802,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z7574,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨Z1094,(R Z4848 u91 91),Z1094,Z1094⟩,⟨Z1889,(R (R Z5514 u26 26) u90 90),Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6979,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z3885,Z320,Z320⟩,⟨Z1164,(R (R (R Z4985 u26 26) u76 76) u90 90),Z1164,Z1164⟩,⟨Z2055,(R Z5697 u91 91),Z2055,Z2055⟩,⟨Z2811,Z7234,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),(R Z4324 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (R (R Z5120 u26 26) u78 78) u90 90),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u43 Z2225 43),Z6594,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7414,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u96 Z813 96),(R (R Z4739 u76 76) u91 91),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1653 96),Z5309,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6850,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3397,Z7653,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z1110,(R (R (R Z4909 u76 76) u78 78) u91 91),Z1110,Z1110⟩,⟨Z1964,Z5562,Z1964,Z1964⟩,⟨(R u124 Z2665 124),(R Z7037 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z346,(R (R Z4052 u76 76) u78 78),Z346,Z346⟩,⟨Z1185,(R Z5023 u76 76),Z1185,Z1185⟩,⟨Z2077,Z5796,Z2077,Z2077⟩,⟨Z2834,(R Z7307 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z512,(R (R (R Z4424 u26 26) u90 90) u91 91),Z512,Z512⟩,⟨Z1490,(R Z5171 u78 78),Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z6739,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7456,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4759 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1754,(R (R (R Z5346 u26 26) u84 84) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6886,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3467,Z7770,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7827,(R u65 Z27 65)⟩,⟨Z990,(R Z4794 u84 84),Z990,Z990⟩,⟨Z1837,(R Z5399 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z6924 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1136,(R (R (R Z4940 u76 76) u84 84) u91 91),Z1136,Z1136⟩,⟨Z1991,(R (R Z5603 u26 26) u90 90),Z1991,Z1991⟩,⟨(R u62 Z2743 62),Z7114,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4156 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1208,(R (R (R (R Z5075 u26 26) u78 78) u84 84) u90 90),Z1208,Z1208⟩,⟨Z2098,Z6066,Z2098,Z2098⟩,⟨(R u64 Z2855 64),(R Z7337 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4512 u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1540 u26 26) u32 32),Z5215,(R (R Z1540 u26 26) u32 32),(R (R Z1540 u26 26) u32 32)⟩,⟨(R u109 Z2316 109),Z6779,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z7533,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3601,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1068,(R (R (R Z4826 u26 26) u90 90) u91 91),Z1068,Z1068⟩,⟨Z1876,(R Z5450 u91 91),Z1876,Z1876⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3854,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1152,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1152,Z1152⟩,⟨Z2041,(R (R Z5638 u26 26) u90 90),Z2041,Z2041⟩,⟨(R Z2784 u126 126),(R Z7176 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z394,Z4252,Z394,Z394⟩,⟨(R u96 Z1241 96),(R Z5104 u78 78),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2202,Z6480,Z2202,Z2202⟩,⟨Z2889,(R Z7373 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z752,Z4636,Z752,Z752⟩,⟨(R Z1597 u32 32),Z5262,(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R u45 Z2334 45),Z6812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,Z7598,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1098,Z4879,Z1098,Z1098⟩,⟨(R u45 Z1904 45),(R (R Z5520 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2614 113),Z7002,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨Z1168,(R (R Z4993 u76 76) u91 91),Z1168,Z1168⟩,⟨Z2059,Z5721,Z2059,Z2059⟩,⟨Z2817,Z7260,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4370 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1371,Z1371⟩,⟨(R u107 Z2230 107),Z6716,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7419,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4744 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1659 96),(R Z5329 u84 84),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6854,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,Z7657,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z164,Z3718,Z164,Z164⟩,⟨Z1114,(R (R Z4914 u76 76) u78 78),Z1114,Z1114⟩,⟨Z1969,Z5571,Z1969,Z1969⟩,⟨(R Z2677 u84 84),(R Z7056 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z350,(R (R (R Z4072 u26 26) u76 76) u90 90),Z350,Z350⟩,⟨Z1189,(R Z5035 u76 76),Z1189,Z1189⟩,⟨Z2081,Z5807,Z2081,Z2081⟩,⟨Z2838,(R Z7313 u16 16),Z2838,Z2838⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4436 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1501,(R Z5178 u78 78),Z1501,Z1501⟩,⟨(R u107 Z2269 107),Z6745,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),Z7464,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4764 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1769,(R (R Z5362 u84 84) u91 91),Z1769,Z1769⟩,⟨(R u49 Z2495 49),Z6895,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3493,Z7774,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30634 ok30634)
